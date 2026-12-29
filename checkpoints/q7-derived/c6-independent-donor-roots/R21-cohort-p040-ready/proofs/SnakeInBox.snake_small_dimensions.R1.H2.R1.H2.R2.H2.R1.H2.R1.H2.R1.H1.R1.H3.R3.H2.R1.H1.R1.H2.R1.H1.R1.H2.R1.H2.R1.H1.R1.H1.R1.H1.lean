import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x6312fcc62238e5f88e2d6283865892d50710b50587ad642601ec5a707ad6921ea5a419b8c4a63c31f0ba10c286243b87903c41df42f87643b01d73fd1ff41d80e33f38380fc00dd3ee886c43c22411d19ec8ea4e023893b49d04e40da06c435e1ad1be8ddc14e19d else 0x8443a820f0e5df46f7f7a1bc4ddaee89420d6b515a86d430a8f54a2a39fe2ff64eab49de1cf0568cbe5df2cd2177cafb5258bca5f26f7b74282141ca089052b635b121996bfbc2dd01e38f1eaff3ce1ffdba3b9f2502c809464ab28413dd6ba504645ad6d6b5b9e) else (if page < 3 then 0x9d0ce7a73a7673af1cc4e5e72e3a69d2ce3e7563939d24a245112884958a3450f8976fef7e5beadf0ee9089846522711607bf24cdf8efa77c1bd1de2ee8c68c3471a60d7c6af20c87844a224912c0fe44c03f61fa89387e224c1f688fc3ca1d210f086842c2150ee else 0x9c3d666aeb385ad9cd72b64d4c9add58a6b5591615b0a98b4c2862ab0a58af4ab9a54d268973479fe26a25d12e79f94b927e12e34b5c81d2cf1f88fb48012e71f5dff6fd37c7bc8889210d088846dfeef8a7f07be3e61efcf827c440520090128089f2c3f100e805)) else (if page < 6 then (if page < 5 then 0xe016fe37cfbab7d83efdf6d6ec7cdd1e6b27650e11706b82dc0ae00efdf7dbbe6debef2f754f547ac3d71eb34557913caa8a5454790d9e9e59453ab339fe81ee7ea005031cfb3ffb31ba3e80ae7ca01ba36805c19e04f0037edbe5deb6f2b752da16dcb695b68da8 else 0x471238d1e08e84c465110a088344165810ff849c2465772b984740b204aff1945bfbe198ef877fc85934c9a9842c7f60f48dd88dc45dfa30654bb84dc20a145085848421e12909e844c25a13f0a4e1370937f2fdb7ed3f65faf0057ffc00e0010048037097847c0b) else (if page < 7 then 0xc046b21fc100a80666b749500fcc26607304ed27703b4ddaf968cb3e5ab42b966cb4e4f9c84e50723ba6f2a59516e437974cba64c7cb3799f8ce0673641f0f8c7b64231e9906c7964131f98eec8163c3201681858c2be82f0ada0a55864632e79774e4e6030e08e1 else (if page < 8 then 0xda7ec328e146bcca6637325434cb765c32dbae19cc4e5725b926d76e4a7613ae7c95ec575d3b059934c9e66990dd6fe4475fbb0796a4af655b2b297f63d35a12fd924499b5f9afbd7d620235f1b58d8c45a22f1438a145130bbad986cc36e215108c06441f01510b else 0xb3869f36dba7bd3d6e334bb622b0d587ec39641b23d91b653b77ad3568ab7d5c1d29e9574a5a58d90d70f4adb7eab768a344fa2cd12e8ab453a2600068aea55518a90d47aa35b25ce5671b691b23ce3ed27393b47a5252ea96d9b1d8ded0362f483a4fe68e937b0e)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xd3fe9b9a03a09ce1a4110af941c89e3e86d5c2cbdadedb6c1b61db1ed8b6c9b65bd25e82f3b79cd54deab6b9b85d4edd8aebf75cbaf5db754176edabddbf6b36e7b79ea736a9a8fb64db12d8f6c6b39d9fad01a88d455a0b51db45dbaea3371d659b2b69e6cd5a78 else 0x49ba4d926a934499a4a124a870437a1b90d48673fa1fccfe47f13f81fbcfdc7ed3f59b0cd846c035f9af4d746b935a9ab4d3662e30b94089fe4fc27d93eb735b99bb56e5eda3674b2d58b6b4fb76a966d6e90db46a236cd673737bd89ec135cb11c86feabdfc7a90) else (if page < 12 then 0xc672bcc812c72638b1c18dec6a634b1a18ccc65632314d8a4c51627b139894c49624310d880c3f61eb0d9868c32618b0bd85ac27613309583ec1e60eb071830c1560a304d824bfa5fcafe17eabea5f02f7d7babdb5ed2f517a4bd05e22f0d7809454a1a50127c93c else (if page < 13 then 0x700b94dbf4dea661b309982cbf65c32dd968cb3658b29d94778bba32bbed48aeeafa2bb55d73d65752ba638cae757b3b795c8e4e57133e6e59695af74f1658b1c571f5e0080b72a2025a508075e42010ffa7883fd1fe4a987f71c41fce34c814ecd1fa38e87e63f2 else 0xa11d08684141c9ddceea7713b59d74c6e6313169894c1a60728b944ca1e50b275938c9b22e91728b845ae2bf15b8aac53af430cbbb3432ad990c9b12c3228850c69ebc3161872d18e4c301d8aec47603ae1d6aeaf7573ab5d54ee271738adc52e1c70a3845c1ae0b))) else (if page < 16 then (if page < 15 then 0x6edb241f30c916ed2ef6b38fce2433f30906b1c23f2c65930c9364cb2296260f95882b855beade56e93cc9dd47b7cea775356f994d0921c8f047405c0fe87e23ea1f487c03ba1bb0db86d55ea20108b07d03d01a508103d8163c4be25711edf368eb44d75eba95cb else 0xccde33332d932bfa63b2fe18d1c64e3230b584dc25e10f07d7fdbf8def70b9855c2360e700f801bfb5fbaf9cdde6f0b781bbf64c97d4bdaab32f9acc55625f1590ac7b25592f26064b497eb24b655b544f96d3594aad559674f25786242fa17afc54d139a9f28c92) else (if page < 17 then 0xcfdeb0357fb71cfceafb6d9b69db36c076a5b00d5deaeb33ba74ccd6a5b4e5a6ad1cea63475a69d4a687f241a1bc70e3db5478f2d3063c74bda41c7868f7407a38d1de8df46da02c0168033ed9f4cf9e5972c9900cb1e54329f8edc506a671ab8d2cdae6bb19b9a2 else (if page < 18 then 0x46ce76ef26e3d119e7333aae2cb60a22d9d249d9a5a116ef4343c52da351f88d1770b2f314fa2d6d7e537174e8023d545c6cc9e4518584d9e92d3d36e9b371fa6bdc6ee2f625b11dc1edab621a3ed81e8ff605b7fd0d6b93433ae3db9eb8b6e1b6ed6b6b576d19e8 else 0x4cb490a1a4e41678b94aec34f2bcf9c4aa018af14188f743960206a5f7eeb1768477603db0a2b1c3fcecaa391c71204fed4932cc23221e302a85264343c6f8f74d9675af06a547db76beaa3fb869c445432a112ae95cb8cb3a779171e2066c5681a234a2a88279ee))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x85dc2e688933a99dd1ce8e93ddbd35da7891c46e21f10b881c3fe1e70ef875c38b6800be72c2b027553b65a55059f8d5c2cc15096a5ccb41aecda46435e523f2dfacdb619e8424d390b926a515faa1e36adf646e847918cb88b4a2388534ea328cc3d7213c690e48 else 0x3cce30894c8e6c4c62563478067a7237dd9f73bb8e50352d8ae3876a46e5043d25682c1883a06921890d486643421c10dc84842121185842a41590ab05602c007603701d40f007203a01c40f807303f01c00f69bc56da66004c042093d539f22f9072b42ba15b0af) else (if page < 22 then 0x3cd67bddb6e3578b56e6c3187e40ed951c5ede27f3b7bc8a0f0abdfa30d42a49145d38dafb0e9d65f386efea8e0462dcd717ea4db0de1e6e68e34ba85739ff0f0c784d802be2ff53db67a9d619eb7c2239f08a82a7f35f3f3d95f5656a3e65d6e61be8338599775d else 0xaf303ff53f5116bd5ff91451c159560883570795f76051196e5410cc65418b68749104ac516361363ca8258f6087d7083557961978e8db404f9d0ce79e74eb179b99622ee6e4ce2aa6db02eb6ad712f624b186fa876b6ae70548de7dcdac5f52e1daf91eaf3b2796)) else (if page < 25 then (if page < 24 then 0x1e9bba440633f6c2289f15a30ce26b915bd950665d5a6462729806b22b67f49b7c36e93b05973ebf58a7c4aa90eae557be8a0e311ae625c3859f1c3c45aae98fc7cf85e394507a107561e9d180dac1b3912a4c8b71d4dcf51229e74f63c91fd4295765e0dd37162c else 0xa815542a146dd6b6d9994166b6b444545f6acfe35a5b159ceb431468b9ccb0a083278abe3fd876502290d3cd8b07fd5a8c27488e95a01ac46f50184c9b391b07514d936da2f97ec15b4d351a5772c30a6d2634455b7b5d3a30f6178dcb4f91d974f8c5dad439f308) else (if page < 26 then 0x9808802e01600a002c0700281de84a4094abaa7f46fa5aa44679ea3e917e1365abd3a058e72584c62fae602917fa0a4f4895c8a93b884dc26f21a035e0dd82dda86c69062433ea92b5ccdbc6f0adb5a6df56d75b5745004bf50774fbd484895123219bb8ce246a else (if page < 27 then 0x71504d719e0550740966814193b7eca45d902db9de4810022d7ca03014adae51311fcb5d91d8721f62b982e225815a8876be6ec3c716502359693aed910891ae4c3240b55fe40971dd907a4023c07a22af9da09017f802d93f57a5ce6c6f42499311e48ee8010010 else 0x45b05424f92dd94ea3dda67424a5f4a4e9f0ea657949a91cb702952ca34a3f31d14381865ca1d231a98d25a12c03968d1048b269b3dc8de46c0c46c400c6641691bb81248dcd653beab8e4e9cdee24cd02f12065ac3161be142e9e8471d764f67483a6069e528d80)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0xb9c53dee895ed3386752170342c9f8818ddb86c12e896a9831f7b85e9c4cdf68a3910acda09974061828cce630589c27d546517870f43ac4c6239c1184804a4090ae919184a374ba131cc046a29675f1c14f974d8a5e5022a1c3566644a92e022dca87b3d89bf317 else 0x318a6cce0d6fc6c70152295171ae9c79a139307c14dc26c2c8480f057f6ba362110f8ab45a12e66560b4646829940e3d0ddd48a50b9ab466238710cb0d754834c0b2ec9bee0013c02f289233c16e98abc650a2fac015d0c275ad62367c7e5dd72116ba5cc4cdaeec) else (if page < 31 then 0x55abb05d58ebf7f40d65a28d1268aa35ae655104250a529ec3e24dd1bd250c030c0cb5c9ac94ca17019d41902cf8efccb87340d119c0244e400c6b0399dc5ae34fad60ab19b07578660b24df92aa1df26ede654cc09f5365f420090233ef62c282fa9253ad18e0a4 else (if page < 32 then 0x3208720f641bd06082f2b6e8a13fe03a5cdd17671808aa8d0148b868b582eedd60eb45f5d8ccc7b8753141d75fc087483ac415ba03062845c2718c65d6a21d83ab9ea26bc2958d80e302d4ccedcd1f801387d014d1d38ae41aa03eb50891c40b8e3082039e542131 else 0xbe2d6c4cd07918d819986d203a01d93ac7a006a3b13a4ce569b056ca66937cf134170a5c14409cb3ca8ce88002c011d9e112e9b9581e4e64fb4fcbef4570f2a2e3c144848e5272a752c4ac1180956634dbe8253bdbff996daac2e406502f4f517cb4669ecdd04ec2))) else (if page < 35 then (if page < 34 then 0x1be2d2ceb843b12789a4128cdb1bf2fbc6d811714f5f01e6716659a8be0c20bba847827d776d91bdf45f8eb31a758ad7d8c523311609ff888a2480c00d0467626146a85fc7c87d11131f600d929209e9cd480c02e67b814c09621510646401f005902c5f0d31b179 else 0x40fe9f59f6f344992f850971a66d5363db5cd5b679ad316aa76d664af88c352811933269fdcfed67d5900535a5a118a7959b809a31649e64f4dac3284db9114325097b578d5c68720c9a1883669c0c48a6c8f23063b98514d5840e2148aa0510a173268839976143) else (if page < 36 then 0xe69cd93d222173a8120d600be18e0c88ff298faecd718f9a60f02b319d8f816f0600031dde3164f54552c54170afcbfac2d029d936bcfebc24db7d2d1bc2eb14f704bd00d2f87534cad48512207af1ba41d222c3105b26c530a26b4bd7e067a040c1c01341a0f03 else (if page < 37 then 0x2f9a8e9922ba3559a382f887e73d39ec41e6a50c60aecd526a83c680c8d482c4138185875a26f0e587303146963509a80d6216b63a0cc8d081869343b7c0547e97f600b70ef5d612a30d4320bd319bcf04482364125052c66b314342898a5363b80c11cd1aba1ce else 0x71382ed6853535a184f06aa6110b2c0aeb0102e1a9c31a6bc))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x8a24d8ad2b3b01fa8d8a927e0351729a0aee543bbe417c0b41c90e6ec35d2200f0342a8d981c4f83c82012251ab943906e16e9346b0b0398a0143a851820ccfc00b25a5680b9444024a00009b07509d4485637259c4f001 else (if page < 2 then 0x1204c520831be540668471a427c850c818a2482f09a15821c4b84d498591481483ab1c03f85809c0bd2e8b149c2a045b610ea3b89602515c1cc6100a526670b106f12009c1091b35c3253c10d3342744b0cf446adc04016 else 0x4644781301e12a344400fb0942505a9e74681104694e00e29517a0dca63a0a3a2d1e6a494895b1969e93e88500808c0f819030148241a7396798aa9520860f00106502800c380ad4cc1681b8c706858c5f9e009203867036)) else (if page < 4 then 0x3a2281a8ff1fa328360bc2ca7f0b49689f66593d82e118572ccd8dcaa2ad978ea19950c47ac720428ce39ff4ca0e0600114ea3a4f2a450cc1900d8634261b4ab08e11212c2e8320180a018012164150260b31b81e1418fe else (if page < 5 then 0x1f842c6c0c44f22e42121135a2e0b096a0622050b09c13011902149aa7744bd8911e843cfea8b504218579ce1741f02e0f0458acc208f6510088080d5274644a9adc0561544c8bd41e2813b0d018c220350d34143b0f1079 else 0x510e11cc30c3e8de3e636c339d25bc374280240404006d5e30b23513f5f0)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xab55aac92ab01c5ade44a01fa870933266c9313c05d5687d5aacca272f4b1484f4589b474eaf1fe246a89d389b06902ac8f3f321b915142086ccb08150fe4157d5aac9f472440009 else 0x328eaa31eab55a00c218d58b7562b076ac8d28071a4f9ab416ad56a6b5d20d66a55aad56ab1c59b1dab22a8664198121cc6ab26aad49ab18cd8c5672dd06993c4b87eb249ce63221) else (if page < 3 then 0x428be18f8ab47e75360dd596b566231cc0189095d186f75098705eab5595c7d71556ad0a3b0048d30041c21b2f3691576b61f1ca504f72b4162ef2ebf99f063748941563e55a64b9 else 0x7e301f73f5c55aad56ab462ad275388aad1cab16aad02ab3a1b4aaab54ead56ab55aa9563dd4294c3a7516ad3d150662942821dd750822204f2e751be894744441ce73ca915426dd)) else (if page < 6 then (if page < 5 then 0x1bd5aad56ab44ead56ab55aad56ab55aad56ab5581e59ab55aac0aab55aad56ab082ad56ab2faad562655aad56ab55aad56ab55aad56930b091569f1d6ad56ab55aad56ab38ead46 else 0xab55aad5694d5aad56ab55aad56ab55aad56ab55aad56ab4d1eaf401559ee6a431466b56ab55aacee5203aad56ab3452b5688a52ac7aab2c2ad56ab55a586854d5aac0cab55aad56) else (if page < 7 then 0xab55aad56ab5580756ab55aad5612d5aad56ab12e6f56ab55aad564c55aad56ab55aad56ab55aac52ab11ead56ab3caad56ab55a2556ab55aad56ab55aad56ab55aad56ab55aad56 else (if page < 8 then 0x7055a4af6ab55aac11ab55aad56a7d5aad56ab55aad56ab55aad565a259b356ab406ac84ab55aad56ab55aac3bab558cf56ab532ad56ab482ac174bd5aad5670d5aad56ab55aad56 else 0xab55aad56ab55aad56ab55aacb3ab2fead56568d5511bab55aad56ab55aad5621d5aad56ab55aad56ab55aad56ab4c6ad5669d5a715685d595956ab40ead56ab55aad2dab5581756)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xab505422378a8a7649ab425b756ab55aad56ab55aad56ab55aad56ab22dbf56ab55aad56ab558c356ab55aad56ab55aad56ab55aad56ab17c346bab55aad56ab559b029ab55aad56 else 0xab55aad56ab55aad562155aad568d55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab0d2ad56ab55aad5629a994a69ab5583f56925580b170ad58295660c8eac16) else (if page < 12 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab5583d56ab55aad56ab52ead10ab55aad56ab55aad56ab55aad56ab55aad56ab55aad567255aad56ab55aad56 else (if page < 13 then 0xab55aad56ab55aad56ab55aad56ab55aad5674d5aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab5587b56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else 0xab55aad56ab55aad56ab0aead56ab55aad56ab55aad56ab55aad56ab55aad56ab558b956ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56))) else (if page < 16 then (if page < 15 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab5586556ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aac30ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56) else (if page < 17 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad560355aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else (if page < 18 then 0xab55aad56ab55aad56ab55aad56ab55aac66ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0xab55aad5679d5aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad561e55aad56ab55aad56ab55aad56ab55aad561cd5aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56) else (if page < 22 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad5695d5aad56ab55aad56ab55aad56ab55aad567355aad56 else 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab559db56ab55aad56ab55aad56ab559d956ab55aad56ab55aad56ab55aad56)) else (if page < 25 then (if page < 24 then 0xab55aad56ab55aad56ab55aad56ab55aad40ab55aad56ab55aad56ab55aad56a255aad56ab55aad56ab55aad56ab55aad56ab55a5556ab55aad56ab55aad56ab55aad56ab55aad56 else 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56) else (if page < 26 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab559d75655d5aad56ab55aad56ab55aad56ab55aad56ab55aad56 else (if page < 27 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56) else (if page < 31 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else (if page < 32 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56))) else (if page < 35 then (if page < 34 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56) else (if page < 36 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else (if page < 37 then 0xab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56 else 0x55aad56ab55aad56ab55aad56ab55aad56))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x3a4152069014dc82a40720299401a00700300148098048008a903480a40135206901c80a6a4072029004d481a4052025a90148094013520390148096a40d2029013d480a404e009a901c80a404f520290138096a414e029013c9814c06601b00b804e02200367014809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809f081040420118202100c80460808403a0118202100f80463005801c008003201600a0022640b201900bcc825c0320179702b80dc02f2e05700b801e5c06e017003d701b805c00f5c06e01900bd700c805c00fb806402e007f806402e007ea05501a8056540aa03500aca815402a005aa03500a8016a80d403a015aa01d00a8016a80d4032015aa01900a8016a8074032015880140060020008803801800888024006002000880380180088802400a003000880380180088802400a0030010004401800891028808402344042011006d1010804401f4402200f006c8823c02200f8f027804401f3c05e011007c7804401e0079e011007801ef008803c00ff008803c00f24052011004d201900880269008802400b48044012007,0xd060cd70ca80c440c150be60bb70b880b590b2a0afb0acc0a9d0a6e0a3f09db09ad097f0952092408f708ca089c086e0840081207ae077f0750072106f206c3069506670639060c05e005b205830554052604f804ca049c046e044003dc0378031402b002810253022501f701c80199016b013c010e00e100b50087005a002d0000) else (0x55024811400b940aa049022cd024811400b5409a049022d0426f4109ad0425f41094d0423341088d0018004101f00f007003001050018008002080f807803801850018008002080f807803001050018008002080f807003001050018008002080f00700300104081040720218102080fc0430407e039010c081fc08203fbf03f810407ffc08203f00fff02080fc05f7e04101f80dff810407e0378203f01b80befc08203f01dff02080fc0770407e03b017c101f80ec06fe4082039014c101c80a403304072035014c101c80dc0533709acdc2233605b00f8070037019009802d3605b01d807c03801b80c802d3605b01d8070037019009802d3605b01d807c03801b809802d6e03f01b809fb80fc06e027dc06602700bfe037019809e6a1299a84466807401e00e006a0320120052680b401e00e006a0320120052680b403a00f00700350190092680b403a00f00700350120052d40ea03500af301b80d40672f088cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e0260076f01f80bc01fbc05e027007ef01f80bc04fbc05e02b007ef01f80bc057bc05e02b013fe02f015809e52111,0xdfb0dcd0d9f0d710d430d2d0d170d010ceb0cd50cbf0c5b0bf70b930b2f0acb0a9c0a6d0a3f0a1009e109b309850956092808fa08cb089d086f0841081307e507b707890773075d06f90695063105cd059e057005430516050004ea0486042203be035a032b02fd02e70283021f01bb0157012900fb00cd009f0071004300160000)) else (if page < 3 then (0xea05902a814f9815c0aa053b605702a814f440e2051008f10308144023a2051024804788144092011c20510248047440a204d008f102881340234409a049008f1028813c0234409e049008d102781340239e04f023803f7813c08e00fbe04f023803f3c0de04f025ef027812c01f3c096047007ef027812c08f4d0a4d342834d09bd3426b4d088d3019806c028013409404400653019806c02e014009a04a00653019806c02e013409404400653019806c02e014009a04400652819406a02d01380960420055b0278134097490a0d2426f4909ad2425f49094d242234803401600a004902301100114806401600a004902301100114806401a00b004902301100114806401a00b005002481180114806401a00b005002481100119206902c8127240d2049022e902c812408fa40a2049023e4831c092047c7027811c00f8e057027811eb813c08e007c7024811c00f8e057024811eb812408e007ce057024811e7812408e007ae04f024811f2418a049022d902a812408b8a05502280172815408a005aa04d022801714092045002e28154092045,0xca40c760c480c1a0beb0bbd0b8e0b600b320b030ad50aa70a790a4b0a1d09ee09c0099209630935090708d908c308ad08970881086b080707a3073f06db067706490633061d060705f105db05c5056104fd0499043503d103a203730345031702e802b9028a025c022d01fe01d001a201740146011700e900ba008c005e002f0000) else (0xf103881a40a3e208103881b7c40e206d034f103681a40a3e20ef03881bfbc0e206f027f781fc0e206ffe07103780bff81c40de04ffe071037819f881bc0d604ffe07103781afc81a4092029e206902480a7c81c40d2029d206502480a7881a40ca029d206702480a7881a40ce029e104081840bfbe05f02b813ff817c0ae04ffe05f02d815ef816c0ae04fdd03e81740abf40ba05500eee81740aa04dfa05d02a8137e81840ba055c205d02a8137e81740b6055ba05b02a8137c8164092019f206102c8126c8154092019f205902a8127081640aa049f205902b8126c815c0aa019b205702a8126ae149ab8506ae135ab84a6ac0d603b01780b0057029011aac0d602f01600ae052023005aac0d603b01600ae052023005aac0d603b01780b0057023005aaa149aa84d7e81d40ba055aa03500b805802a8148088014aa03500e805c02c01540a4014aa03500e805802a8148088014aa03500e805c02a8148088014aa03500e805c02c0154088014ea05d02a8056e815408a015ea05902a8056e81640aa015ea05d02c8156e81640aa045ea0550298056c81540a6015,0xce00cb10c820c530c250bf60bc70b980b6a0b3c0b0e0ae00ab20a840a560a2809fa09cc099e09700941091208e408b608880859082b07fc07ce07a007720744071606e806ba068c065e0630060205d405a60590057a0564054e04ea0486042203be03a8039203640300029c023801d401700142011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0xbe8526fa141be84d6fa111be02000fa07a03a01b00b803cbe03f010007d03d01d00d803cbe03f010007d03a01b00b803cfd07d81f40f7fc0fa07b01dff03e81ec0b7fc0fa07b035ff03e81ec0e7790b8de42af790aade429b790a4de42837909bde426b79097de425379088de010007903b01d00d005801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7b81fc0ee057fe07702b80dff81dc0ce037fe077039815fdc0f207702bf903b815c06fee07f03c81dff81e40ee037fe07903b815ff81e40ee067f503a815406bea07d03a8157e81d40aa035fa0750328157d40f207502af903a815406be40ea06502afa81f40f2075fa07903a80d7e81e40ea055ea07302a80d7e81d40e6055f207503980d7c81d40e6055b8855ee214db88526e2141b884d6e212fb884a6e2111b802000e206e03601a00a0030b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103601a00a0030,0xbe80bd20bbc0ba60b900b2c0ac80a640a350a0709d909ab097d09670951093b0925090f08f908e308cd08b708a1088b082707c3075f06fb06cc069e06700642061305e505b60588055a052c04fd04ce04a004720443041503e703b8038a035c032e030002d202a4028e02780262024c02360220020a01f40190012c00c800640000) else (0x6c028013209604a0220031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c50826412e019d904c825c12bac0b604f025c12408600b6b826412e017b704c825c02fae0b704c825e6412e08700beb826412e087b704c825c10fae09f04c825edc13e09904bcf826412e087b504c825402b320950428056d4132095042da82741320959d04c825410ba00b0050024411c08c04468824411a011d1048823c023de0cf057823f3815c090047822810c00ece057027811e08a043003b3c15e08f043e782bc12208fcf048823c10f9809c04802341140840066482a4132089a904c8244113520990448216a4132089043e0020008103f01f00f0070030404102071020c081c40c20418082040f20418103c8184083020790388106040fa061020c081f40e20418103e81e40830207f0308106040fe071020c081fc0f20418103f81f40837f0bcdfc2e37f0a0df81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f81fc0de03ffe06f02f80fff81dc0de03ffe07b02f80fff81ec0de03ffe07b03b80fefa179be85c6fa14d,0xd8f0d390ce30c8d0c370c080bd90b830b540b250af60ac70a980a690a3a0a0b09dc09ad097e094f092008f1089b086c083d080e07b807620733070406d5067f0650062105f205c3055f052f050004d004a104720443041403e503b6038703580329031302fd02e70283021f01bb0157012800fa00cc009e00700042002c00160000)) else (if page < 7 then (0xcd064831410bca0cd0648317f81800bf05d02b813c03eff05f827c07ffe0bf05780fffc17e0b704fff82fc16e0afff05f82ec07ff20b90548266e416a0a904cdc82dc152099be05c02dc1640a604b00dbd817c0b805b82c814c036f605c02dc1640a604b00dbd817c0b805b829812c036f705b829c12f7e0b7053825fdc16e0b304bfb82dc1660a7b7059829c12f7e0b7059825fd01780b805a82c8148094bc05c02d41640a404a00d3d01780b805a82c8148034f405e02e016a0a404a00d3d416a09501afa82f416a095f505a82cc12be40ba05b02cc1440920195d82d4166033f305b82d4167760b705a82cfb817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b0057829811c02eef057829c11fd00b805802a414c0a40447482a4112029e905c82a4053720a904480a7a41620a9014d882a4112029b905882a4053d20a905280a6a414a089014f482a414e029a90538224053720a905380a79816c0ae053828810c026e7054829c10f6e0a9053821f9c15e0a9053d782a414e087b705782a414fc20a104c808784142099048f0828413a099e1050827c133bc0be050027c12c08e00f708364142099d805c028013209604a0222e014009904b0250110018,0xecc0e9d0e6e0e180de90dba0d8b0d5c0d2d0cfe0ccf0ca00c4a0bf40b9e0b480b190aea0abb0a8c0a5d0a2e09d80982092c08d608a70878084907f307c407950766071006ba0664060e05b805890533050404d504a604770448041903ea03bb038c035d032e02d802a9027a024b021c01ed01be018f0160013100db00ac00560000) else (if page < 8 then (0x1fa0e106e836f841ba0db066fd03781b80db06903280b5c20d904c8167e41c20d904cf08364192099e106c835c133bc0d806b834818c09602b7b835c18e097f706f835c12fbe0d7063825fdc1be0d7063f903581a80d306102480a5e20e10688147c41c20d1048f08344192091f10708344193c20d10668247c41c20d1066f0834419a0c9e1068833c123e20e1068833f841a20cf064f0834419e0cdde068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013b7c19e0c7047f7837c19e0c7ef067832c11fde0df067832f841ba0d1066f603701a00cd0650310099d80dc068033419408c02676037019a0ca0620230099d80dc068033418808c0266e833418a04ddd066831411bda0dd0668317341960c5026f5036819c0cb0610228095d60cf065812fac1b60cd065f5833c19a0cbdb0678334197d00d8068032418c0c40447403601920c60620220091d00d8068032418c0880247403601a00c90620220091cc0d6064031c18408602373035819c0c7061021808dae0c7043811f3c18e087023e7832418e047cf064831c10fce0cf064831f501980c80628308108044e406a033018a0c204201139418a085022e6831410a045e5066831410b920c50428117941920c5042e6832418a045,0xea50e760e470df10dc20d930d640d350cdf0cb00c810c520c230bcd0b9e0b6f0b400b110ae20ab30a840a550a2609f709c80972091c08c6089708680839080a07db0785072f06d906830654062505f605c705710542051304e404b5045f040903b3035d030702b102820253022401f501c60170011a00eb00bc008d005e002f0000) else (0x7e83e41ea075fd07c83d416bfa0f907a8397f41ea0f305afc83d41e60b5fd07c83d41e70007883b81d80e806802c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107603a01a00b00387883a41a20718083c41d2071f107783a40e3e20ef0748346020f107783a7f81e00ef075039819c06efe07783a81cc0ce05701bbfc1de0af037ff83bc19e06fff077833c15ffe0ef07382bfc41de0cf057ff83c41de0afff07883bc19fe20ef07581bfc41de0eb057ff83c41de0ebf807803a41cc0e406401a3e41d20c9054f883a41920a9f907883a4153d20e506482a7e41d20e5054f883a41ca0a9e90738324153f20e907382a7c41d20e7054c001c20de06e03601a0060e106f03701b00d00500182000e106f03701b00a00304001c20de06e03401400608003841b80d806802800c10107083641a3010708374143c20dd0688286020e106e8367841ba0d9068f0837c1a20a18083841be0d9e106f8374143c20df06e8367f81be0da06b033813c05eff070837c0bfc20df067817f841be0cf04fff83841be0cfff070837c1afc20df06b833ff01ba0da06a033013805cfd07083740bbfa0e106e8277841ba0cd02efe83841ba0cd,0xe170de80db90d8a0d5b0d2c0cfd0ca60c4f0bf90ba20b4b0b1c0aec0abd0a8e0a5e0a0809b209830954092508f608c708980869083a080b07dc07860757072806f906ca069b066c063d060e05df0588053204db0484042d03fd03cd039e036e033f031002e002b10282022c01fd01ce019f01700141011200bc008d005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0xdb82db6a0b4d780bb4e0a6d0828332018cb805b2a094c882431e08ec48022000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b834c1a00cc06583281900c70622020f10708206020f90708206020f90788386020fd0788386020fd07c8386020ff0788386020ff07c8386020ff07e8386000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1ee0df05fff83dc1de07fff07b83bc1bffe0fb07b83be000fd07d03d01d80dc05e4001fa0fa07a03b017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07a83740fbfa0f506e82f7f41ea0ed03efe83d41da0ddfd07d83d40fbfa0fb07a8377f81f60f2075036817407aff07d83ac0f7fe0fd07d82effc1fa0fb06dc001f20f607a03a01b00b88003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f1fc0f807b83c81cc0d603b7c83dc16e077f907b835c0eff20f706b82dfe41ee0e705bff83e41ee077ff07c83dc16ffe0f907b835ffc1f20f7073fc83dc1e60b7ff07c83dc1e7f80f807a83c81c80d403a7e03d41e40e406a02d00e9fa0f507282d7e41ea0b503afc83d41ca0b5,0xf480f320f1c0f060ef00eda0ec40eae0e980e820e6c0e560c5e0c2e0bfe0bce0b9e0b6e0b3e0b0e0ade0a870a3009d909820953092408f508c6086f081807c1076b071406e506b606870658062905fa05a405750546051704c00469041303bc0365030f02e002b102820253022401f501c601970168013900e3008d005e002f0000) else (0x6682a413204d01480672c15209902580a4033920a904c8124052019c7054826408e02900ce282a41320450148066d415209901a80a4033660a904c80cc052019fd054825c0fa02900bfc82a412e079014805fc415209703880a402f920a904b8124052017b5054825c06a02900bff82a412a07f0148057f415209503e80a402bf20a904a81e4052015f105482540e202900aee82a412a05d01480573415209502680a402b920a904a8124052015c5054825408a02900adb82a412a0370148057f415209103e80a4023f20a904881e4052011f105482440e2029008f782a412206f01480477415209102e80a40239a0a90488134052011c90548244092029008e282a41220450148046d415209101a80a4023660a904880cc052011a904c8244052019008d4825412202900a8047fc15208f03f80a401fe20a904781c405200fcd054823c09a029007e582a411e04b014803f2415208f02480a401f008403fe0fefe81f3f60fafc81e3ee076fa81d3e2070f781bbd20e8f08183be0deee8173b20d8eb815baa0d4e9814ba2050e7833b9a0cce483238e046e28113820c0df80fb720b8,0xd130cca0c810c380bef0ba60b5d0b140acb0a820a3909f009a7095e091508cc0883083a07f107a8075f071606cd0684063b05f205a90560051704ce0485043c03f303aa0361031802cf0286023d0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 12 then (0x14608b8b011d1802ffc1f20a903f81e4053fa0f905481f40f2029fb07c82a40f6079014fe83dc15207d03b80a7f41e20a903e81c4053f60f105481ec0e2029f907882a40f2071014fb83c415207703880a7d41e20a903a81c4053fa0ef05481f40de029fd07082a40fa061014fc838415207903080a7c41c20a90388184053fa0df05481f40be029f906f82a40f205f014f8837415207102e80a7c41b20a90388164053e20d705481c40ae029f106982a40e2053014fe833415207d02680a7e419a0a903c8134053e20cd05481c409a029f106582a40e204b014c041920a90408124053f20c905481e4092029f706482a40ee049014f8832415207102480a7bc1920a90378124053c20c90548184092029df06482a40be049014ee832415205d02480a7341920a90268124053960c9054812c092029fd06382a40fa047014fd831c15207b02380a7c418e0a9038811c053fa0c505481f408a029f906282a40f2045014f8831415207102280a77c18a0a902f8114053fa0bf05481f407e029f905f82a40f203f014f882fc15207101f80a72417e0a902480fc053e20b705481c406e029fd05a82a40fa035014fc82d415207901a80a7c416a0a903880d4053c20b5054818406a029dd05a82a40ba035014e682d415204d01a80a72416a0a902480d40538a0b5054811406a029f905982a40f2033014f882cc15207101980a7241660a902480cc053fa0a904c81f4052019f905482640f202900cf882a413207101480678415209903080a4033ba0a904c8174052019,0x11a51190117b1166111d10d4108b10420ff90fb00f670f1e0ed50e8c0e430dfa0db10d680d1f0cd60c8d0c440bfb0bb20b690b200ad70a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 13 then (0x32016804801a6182d00696804301a5b02d006c034fe05701f805df80ae03e00bbe015c0780177802b80e002ed6057015805da80ae02a00bb3815c04e0176602b809802ec8057012005d6c0ae01b00bad015c0340177f028c0fdf80a303e7e01f0047f00a303c7c01e0047e00a30387801c0047ac056011ea028c0a9a8054011e70138047900a302464012004786023b605180dad806c023b405180d2d0068023ae05180bbf012607cf804981e3c0126070d404981533012604cc80498122d0126034fe04581fbf80fc00bfc04581f3f00f800bf804581e3e00f000bf004581c3c00e000bd602b002f50116054d402a002f3809c00bcc04581333009800bc804581232009000bc3045e1802ed8116036b601b002ed0116034b401a002eb805c00b,0x90208d308b1088f08600831080207d307a407750746071706e806b9068a065b0639061705f505d305b1058f056d054b0529050704e504c304a1048c046a04480426040403e203c0039e037c035a0338031602f402d202b0028e026c024a0228020601e401c201a0017e015c013a011800f600d400bf00aa00880066004400220000) else (0x7f03580fc056fc06b01f00adf00d603c015bc01ac07002b7f03500fc054fc06a01f00a9f00d403c0153c01a807002a6b03500ac054fe06701f809df80ce03e013be019c0780277803380e004ed6067015809da80ce02a013bf819807e0267e03300f804cf806601e0099e00cc0380133581980560266a03300a804cce0660138099fc0c803f0123f019007c0247c03200f0048f006401c0091ac0c802b01235019005402467032009c048cc0640130091fc0c303f7f01f8087f80c303e7e01f0087f00c303c7c01e0087e00c30387801c0087ac0c302b6b0158087a80c302a6a01500879c04e021e6030c099900c3024640120087fc0b603f00dbf016c07c01b7c02d80f0036f005b01c006dac0b602b00db5016c05401b6702d809c036cc05b013006d900b602400db0c16c036fe05a01f8069f80b403e00d3e016807801a7802d00e0034d605a0158069a80b402a00d33816804e01a6602d0098034,0xae30ab40a850a560a2709f809c9099a096b093c090d08de08af08800851082207f307c4079507660737070806d906aa067b064c061d05ee05bf05900561053f051d04fb04d904b7049504730451042f040d03eb03c903a7038503630341031202e302b402850256022701f801c9019a01780149011a00eb00bc008d005e002f0000)))) else (if page < 16 then (if page < 15 then (0xf603b019f6033015fb01f80eff01d80aff01d80ce080c4053da06dbd01eed006ed01efa00dda0259401be8097680afd015d580afb01780af280a404b4809400ba80a404b9808eb011ce02394047f807c01ff00b803f6c0b77603b9f00fce8076d80efb00ec680366804401bd0088036200d002cb005d600bf005e802e3809c00f3805c00f1c01e0079c01e007b803c00f4602387003c280161801e3003d801e180163002d8017811bbf771b6f621ac7f81f807e03e7f03e00fc078fc07c01f00f1fc0f003f01c3f01e007c0387c03c00f0070,0x694067306530632061205f205d105bc05a70593057f056c055805450532051e050b04f604d604b5049504750462044f043c0429040903ea03d503c003ab03960382036f035a0339031a02fb02e702d402c302b20291027102500230021101fc01e701d201be01ab019a018601730162014a0132011a00eb00bc008d005e002f0000) else (0x2ec13b3a08b9f04eca824f3411a085cd04882364411a085ab045c7822e341178e0a7043e3825c10f4e097043e3823c10f2e08f043e2825410b2a08d042e1028812408a04302130c10f4608793043c5821f0c10b4608593042c582161c10bcc0a6033f6073019f703980cfa81cc067dc0ea073fa06d026ed0328137e81b40cbc40da04dfa071036f10368197681ac09bf40da06be206d035eb02580afd81ac057ec0d604bde06b015ef035812fd81bc0d79c08e027ee067013f7033811f7819c04fd606be5032f3033fb02d814ed814c0974c0871c08714087f408203d8203d00ec101e80d6080f4077ec07602b,0x7660751073c0727071206f006ce06ac06970682066d064b0629060705e505c305a1057f05360521050c04f704e204cd04b804a3048e047904580437041603f503d403b3039203710350032f030e02ed02cc02ab028a026902480227020601e501c401a301820161014c01370123010200e100cd00b900a500840063004200210000)) else (if page < 17 then (0x3cc147e60c3e7061f5839f94147ca0c3f3072f583979c1cbf60db065fd837c1b7be0db065e3830f14187fa0bd04efe82f416b7a0b504efe82f41777a0bb05afd82ec167760b3055fd82fc1777e0bb055df82ec1677e0bd05df882c4153620a9048d882bc153d80bc05802a814808ced046f682f6f411bda0b1b1046de82c7b41575608dbd055d58296c4157d60bb055f582bc157760af055f282a414b520a5042da82a414b660a3a7051d2828f7c13e097bf04f825e7c12e08fa104f825f7413a095bd04e82567412a08dda05d02781380920456d82ef6c1177608bdb04fdd827e7c117b609d,0x72e0719070406ef06da06c506b0069b06860671064f062d060b05f605e105bf059d057b05590537051504f304d104af048d046b04490427040503bc03a70392037d03680353033e0329031402ff02ea02d502b30291026f024d022b020901f401df01ca01a8018601640142012000fe00dc0093007e00690054003f002a00150000) else (if page < 18 then (0x7c835c1840b805a82881400990490228110018f907a83a81cc0c205a828a000ff07d03d819e0be03f5e02e016a0a404980d32012006802c0140092044018008002200c0047b83c81d40e4061029c145e40f107783901840af0514001fa0f707a03cc1700b503e00d2000ff07c83a01b00d705c01e3b81b00c205f02e016a0af0510280132092045022005c018ee05f02bc14c08e0174b815c06e01800bc04c02500773035819c0c706102180ae04fab03580ec05e02b815408c0168003fc1e20eb06f02f813c09c04902280fd48034015c0aa0500248118088008ff07d83ac13c09c049022a000ff07c83d81bc0d806102f81700b505101f80f1b00d706102e016a0a205002641240910450063601ae0b8050026412208700c7f83e417c0b805b82c814c036ff05f02c015e0aa05301bc05dfe0fd07d82781380920457d02f81780bb05902aae00f004001fc0e206b02800c3501680a304e0257f41c20dd05d027812408ad405a027012a092042015406bfa0bc058028c02200d8003841b60d806802800c14806401e40d0057028013c092008a0030008203e01a80c0052020a003000fe07d02080f80600208003c41d00e106682c00e1dc0da05f02c015e0a604f027012402edc06803341940c40267d83cc167ee0f3059fd83dc1e7ea0f3059fd83d41e7ee0f5079fe83b419be20ed066fe83c41dbe20ed072f683ac19bd60cb055fd83ac197de0eb055f783ac197f60ef075fb839c14fee0e7063f7839c14fde0e7063fb83bc1cfd20e7063fb83a41cfde0e9073fa839418bda0e5062fa83a41cbe40ea07303901840a2,0x125b11c4116e111710ce10370fe10f8b0f1a0eb60df80daf0d4b0ce80c840bf90b880b320a8d09f60993093008cd0877082e07ca078e073806d5068c063505c4056004fc04a5042803df03bd039b037903570335031302f102cf02ad028b026902470225020301e101bf019d017b01590137011500f300d100af008d006b00490000) else (0xfd070828013a0940460073b01d40dc06d03341880c2046022809804aa603300b80500268128089780b805182500697c0b0051827812002efd07982f016e0b505480d3f41f40f4076038417807c8003fc1c20dc06b82801320608003fc1f40e907382f80fd4c06601b00b804d02481100230007e83841b00cd06482800c1fe0e106f82e813809204578030012008003881a009204101c00a4040011004504120050018008002200c0044001e20ee07603841920b0054ff83f41e20e805802bc0e14806401a00b00500268124022005cd06482d41480990440216000fd07d038419a0bc03e4001fa0fa07a03700f9b00b5050026412c08800c6102a414a0a2049022810d7007801e40e206c0280124082030bc830012008002801040700200088023e41e20b50548298111fa0de06c03501a00a00300153f41c20de06c0340140060d8068032418c0c40548122200e106883240600200088030011a00c303e81740ab40060020008203e01c0083401860ab0265301fa0e106e833018606c02801240192e08a04200dc02f8c0a604b0238110087ff07c83dc13c097049021802dd40b305702ac14408a0157c031410a07802481173013809004682281090007e83e81f20ec05e02d40f9be0dc06783341880b10264001fe0f907383601920b803c52019006802b81400920440045f01f808003e81e80e805cfd07d827813809204501eef80fc04001f40f406c02a80f3901a80c80628308108055024e7833415e0a00488230111840a9051026412408a044c001c20de06c03341400608003fc1c20d80678334140060ec06e033c19a0c40460133b01b80cd065032411804cf405e02e016a09904280d3e41ea0ef067830816a0af0514001fe0fa07583781960be03f7a02e016a09404680d3601ac0b805b0278132094049022010c01800b4001e20ee07403400e1b00cf064831c1840b805b02d414409e04c824811401800b5301920c504281b00b80550280134019f00d806102e016a0a2050026412408a04401e00ac018f004802000e206c02801240520200088033f41f20f507503981840a2,0x17fc17a6171c16c51689164015ea1594153014d91475141113bb131712b3124f11f91188113210db1091103b0fe50f740ef60ead0e4a0df40d9e0d2d0cf10c9a0c6b0bed0bb10b680b050aaf0a660a1d09b9096308ff089b084407ee078a072706d1067b062405c0056a051404be045b03f703ae031702cd020f019100e000560000)))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then (0x1a28cc20c202168832f8308085acc1ac056d64689067013b45833809dbb8d8a0da02d6db06d016b5983500a9dac1fc07eed60fc03e6da359eb2345e5e31be5c31ae36307e34306e0e2e9e0c2e8dd02d4da62bff6b07c01e2aa02181080060026f03681b00d706a031818409604901580a58009004001b40a004101c0080022008d406702b80a8011007f083701ae0cf0668280132060dc068030c099c20dc06c035c19e0cd0500182f80fc04001fc0fa07402d8157e01e00eb07483200d1780b805a829012807d03c81d6000ff070837019e0cd0500183e01c20cd06302380f007103780bffc1dc0e1067833418c08e02752019006802c01540a00490088016f81600af053029411c02ed805b82a4140099044021c031f00f004001e40e807103601a00b005001c00c2680f005a01d00e005501e00e0048019e5813c09be00cc03e81b6e00f003e81e40e205002481040617807c02000fa0790340154092038a40440190090034014009e04b02481100600110060022980cc03601700aa04d0248047e41e80bc05a82a4128034ff07c83841b80d8068033c0c1f20f10708334152070ff07c83841b00d706302580ad7007802000fa07103401400614107e02000fa07403601700797007802000e206c0340124060011d805c02d414009d04c822003140060020008203c01c0064023ac0d13fc0df064831c13a08702f53019806c028010c023f80f807803841b80d806803001400800307f83841b80d806802800c1f20d805b82801320880438062680b403e815408203c01a80a4029be0c705b027812e092043005a9a0c802c01400920460220023d01780b805a82a4128034,0x12fd12cb129912741242121d11eb11c611a1117c1157113f1127110f10f710df10c710af1097107f1067104210030f790efc0eb30e500e210dbe0d5a0d110cae0c4a0bda0b770b060ab00a4d09b60938091508e608750804075206ee0698063505ec0589052504c1045003ed03890371031b02d1024701f1018e011d00ba00560000) else (0x1f00b404001e40e806802c00f00700350120053ec15c0ab051022b0015c080037010407c03c01c00c005e0260076c02dc14009904a0220031fa0fb07303901840a204f027012408afd07d83981c80c2059828813c09c049022ba01ae0d006783241320880247603141780b00550216f00f804001fc0f206802c015c071b00a004c824c110018f607982dc16a0a604c825806d0007e83bc1d80e607203701840bc05101f3fc1fa0f407882f013c09c04902280f9f20bc05a82a412807d03a8157e01a80590248066680b403a00f0070035011ee034019a0b102a812408b3405a01f40aa03801a80900339c0cc05701c40de04caa03901a80cc06402100e805c02b011002b0207203501980c80420115041c807403601a00ca0440124e01b00b803c01800a804802000e80500190806c02200f006002a0120050018008002c440d803c01800a804800ca481b007803001500900193503600f006002a01200328206c01e00c00540240065e40d803c01800a804800cb881b007803001500900197d04e017007802000e80500194104e017007802000e80500197104e017007802000e80500197d043011804c016007002000f11043011804c016007002000f49043011804c016007002000f35043011804c016007002000f41043011804c016007002000f79043011804c016007002000f4d0420110048014006002000b110420110048014006002000b490420110048014006002000b550420110048014006002000b350420110048014006002000b410420110048014006002000b2f0420110048014006002000b790420110048014006002000b370420110048014006002000b7f0420110048014006002000b290420110048014006002000b710420110048014006002000b748b4e0a204f008803d740b4e0a20115a82bf82700395f8114086042002800c004aa808a0420028009550114086005001b8183a81cc0e403501980c9980c6e0ba01d65e31a82e80758e0c1e0b401a68a32f832018404802168832e83201840480216610640308090042,0x177516de16a2160b15b5153814ae144b14021391134812e5125a11dd117a113e10e71091102d0fe40f5a0f030e9f0e150d8b0d340cdd0c860c2f0bd80b810b1d0ab90a5509f1098d092908c5086107fd0799073506d1066d060905a5054104dd0479041503b1034d030102cf029d0244020501c6016d013b010900d7008b003f0000)) else (if page < 22 then (0x3f016808003e81d00d805c01e00e006a02400a7903c41da0e6061028be41ae0be05c02dc14c09901b7c83d01780b504c82140697e07f02000fe06e02f015c082037f107781fc0dffa0f107403841a00b00387402e016a0b005482981113605b01d808203801b80bc04c016fc07c03d41c80d405981d30816808a0430210069b40b5059827813809204500cff81980ae026010407ffc0b4057010407e034a603300d805c027813408800cff07702c015e0aa053010407e037c2059822810c084d805b82d4132094044021c031f00c004001e40e806802c010407803801800830015c080037010407c03801800bc04c0200077c836016a0a004c822010a018fd07c82d413208501a6202d41320910440217f81ec0c005c02dc15c0a604f025807c036f007702f814c08e03800bbf41f20f005c026410a07001a7602f016a0b0055024410bb00b804c824c110018d706482e0132094044021c031fe0fd07a83c41de0c205a82880f9e80ea05e02e016a0ae05582901440940455302800cc06002000b805002681100820380107f83c41d80e806802c00e1d00b805802a4146088ff07e83c41de0e6072030816a0a203e7e83d01700b504c82140690007e83e81e60ec05a81f3fc1fa0f1068030816a0b0051027813809204501f00e1fc0b6057010407ffc0ae02080fc06ffc0ee053023808203f01bff83f41e20d005802bc0e10007f83c81e20ec07203401840b005101c3b817a0af05301fc08203fd406602d00e805c02c01540a004d02200f007003500a7f83f41f60e60720308145e009904b81c00ac036ff07c83dc1d40e4061028b5918d41900c205d012008403ad705c028013209404400637817c0a004f8264122087a082d80ec03e01c00dc04c016b4e0c804f01fc0b404802080ff10148094046022010bfe0f207883bc1c80c20514001fe0f1076039c1600a90387f03b81800b605802bc14c09e04700f805dae0c905c02dc1400990440063d41a80cc0628308108055026ecc06e035f50728250118088042ff82c015e0aa053023805dfe0b705802bc15408e04380bbfc1fa0f4076037017807c,0x1826178f174616e3168d161c15ed1597154114d0147a143113ce1385133c12d81268122c11c91132109b10380fef0fa60f1c0ec60e630e0d0dc40d610cf10c670bcf0b790b300ab30a5d0a060955091908dd0887083107a60750069f0649060005aa054404ee0498043403ce0385032f02cb024101de017b0158010f00b900560000) else (0x7f83c41d80e105782440e13405a01d00aa03c01c00d400bf40ee075832817b0007083701b00cf0500183e01e008003c81d80e206c03401600a003801870837017809d04c8217a01b00d006482e01400990440214090018e806b834019a0c9061028813209204501225c0ae03f81c4076030017809b3c19a0b005002441100878802400a004901800bc02200c003fc03c017208003c81d00e206c03401600a0041d8050026412c08802080e4053a00af0500244118088043fc832416e0a004c822010e018afe0b401a5540a4032011406802c014009e04d0248028011d00e1064831013209104401222009002801240600200088016000fd07c83d01b80d806102f01700a905101f00f13605b01fc0ae03e01c00dc04c019be05301f80cc03f01d00d805c027011007800de00c004802000e2068028010407003001000440114803401600ae055028013c09a0490047703441600af055029810c04f0170047841a00cf06682f416a09e04e024811808a0265a706602740990007883b01c20cf05781c2f80fc04001f40e806c02d80f2aa044012008a028013c0600200088028011980b4e0ba051027808203f01b808a000f1076039c1a00b00385f81fc07f03d01e40dc04101bd5404500a402200a004d54045002800c004f907903a81d20c2054828bc81e20ea07483081520a2a082d00e803c01c00d4048014d104f023c10c04f008ff83f41ec0ee06f02f80fddc0de067833418c08e0276c03141700a004c82140317007802000e206e0340142ec16e0b0057829811c02ee0607203501980c9fe0f907883a01b00d705c01e2000fd07a03b01b60bc03e6602bf82e814409e04e008a20090028008002200e0047403081700b005482981480a204c8248115de0bf05582881157c07e03e41700b5058825010007d03601700aa03cf305f02e016e0a604b00db31830b3c18c0b70578264110087b8050026412608800c5f01f20f505a82000fa06c02e00f3fc1f20f107403601700b703c5f01f80f504001f40d805c02a80f3f01f00e406a02f01700b504c82140e80348003fc1f20f707903c41d00e406102c01440709a02d00fa05501e00e006a02900a4001fe0f907883bc1d00e406c03081700b50517e02d010007d03601700aa03c01c00d4048014,0x19eb1995193118f5189e180717be173416aa164615f0157f14e81485142f13cc13a7130d12aa124611a1113010990ff50f770efa0e630e310dda0d760ce90c760c1f0bbb0b6f0b300ada0a840a2009d70981092b08d5087e082807e90786072f06d6067f05f505b9051404be04a6045004070396033302c2023801a0012f00970000))) else (if page < 25 then (if page < 24 then (0x2a80f6072033019008403a01700ac04400abc03e0100079034015c09203801bd54088024011404f018008002200c0050023e019008003c81d00d005802801240880380045c01e007903881340920410184a418007d03c810407003001070837c19e0ba04e02481151007f02400fc05001800bc040008ed4703f405e02dc16a0a404a00d2f80f906d02f01700b705a829013c09c049022810007d0360170078034fd07c83841b00cf06682800c1e00ea07303381600af055029811c06e0174001f20f406c035c16e09903c5040d003801800a404c02400475833c19a0c904602140994806401a00b004d024804400be00d805c028012c0880380062000e106c033c14007d02e815730169c1b60a201d008803dc20cd058028012208e0447f83e81d80eb06502bfa01700af05482901100878003fc1fa0f907303701840bc05101f3101840a90510264128092046022810b10048013c09a03001000440115502200f0048023c0e003001000300114006001f40f204101800800330007b03d01e00d805481e00e1fe0f00708284132070f005b01e40ee07002bfa03101700b5052025011008501a52019006802a81400920460047f83ec1ea0e6072030814409e04e024811510048013c09a030010004400ffa0f207683981840a2e805a82c01520a604c8223c01d00d806803181320700247e83e81ca0e105e02d40f90007e83e81d80dc02080f7f41ea0f207683981840a28003fc1f40f606f02bc0fd4006001f40f204101c00c00413405a01d008203801a8090029b00b804c825811005500a8017a01700af0548298148088f907a83c00ea07001ad2019007903401540a004900880173c1920c205b82981440990490238114087bb05c02dc16a0a404a00d3fc1fa0e106f03601a00cd0306c02d415209904b022010a018aa8110048022809e049018008002200a8003f41f40f907303701840bc05101f3601840bc05c02dc16a0a9053828813209204500d003140060020008203501800a40414006002000fe04101b80a4041ac0b604b824811e05701bf802a414e07f038010407f1004801340920300100044011ec0be05c02dc15209904380db3c19a0c20548288140092048822810f978b4e0a201d008803dc0c1e0070,0x1996190c189b180e1777171316af165915e815d0157a1494143113a7134312df1289122511c2115e110510af106610100f920f150eb10e310dcd0d690d200cd70c670c030b790b150acc0a760a1309bd0966091008b9085507f1078e073806ef067e05f4059e053b04d8045803da032902c50261020b01b5015100ee007100250000) else (0x4001fe0e106c033c1920a003070303f81f40f60660327f83f41c20cf06682800c1e00c004001c40d8068024810407c03c01c00c002371060020008203e01e00e0061fa0f503c81d6800c004001040780370180083c019008003881b00b005002481180520118003fc1fa0f907a03981c80d806102e016a0a203e01e3e41ee0f506c03501980c9063030811008402a81340917107e02000fa0740360170079dc0be05e82c015e0a601752019006803081600920440148047fc1f20f40740360170078ee07582c015e0a604700bb1c16c0ae053828804d9809003601700a004d02200c00400110044440b0038010006402c014004780240100071028013c09a02f0100046800c004001e40820350180083e018009004001e40e806802c01400920410148080023f00c004802000f207403401600a004101c0080022008e906a032018a0c20420154093f20e805802a414c0a404c8223e018008003c81a00b005502080d4060020f806002000fe07903401600820370104d418008002080d40600290107f83f41c20df05e827012408abf05b810407f5fc1f00c205101e23410a04c0037c83c010a07c03800d0031fa0e1068033418808c0266401a00b00500248110048014006002000b1006802c014008c04401400600200088030011fa0f907083341920a00307c83d81d00d805c02040e2041b803c0100071034013c05e011e106b83081700b5051028013209204502200317007483241520800388134023bb8b4e0c2051016808403a011007ae00e906482a41000710360140061d00e106c03341920880428123341920c2054828812809204502162009003881340400110047f037c1b40d606702780ae04fd805c02801320940438063f81f20a104381fbc81e20ef072033c10f980b4e0ba051027813809204500e804401efe07883bc15e07e02753019807d03881540a004d0220033f81f20e106682d40fc07cfd07c838419a0b503e6c033c19a0c9062022010e0488003c41d80e806782c00e1f20f1070832418c0880245c01e008003881b00a004f017fc835c16e09904a0220031fa0f907603841b80b503e7403841b00cf064822010e0488003e41e80e806c02dc0f1100480134092030017804400f0007f03841b80d805001f80c004e,0x19d71973192718d1182d17c9179a173616ac15fa154914e5148f141e13c813721329129f123b11be115a10a90ff80f950f320ea80e2b0dc70d640d350cf60cc70c710c1b0b910af90aa30a4009dc094508e1086e07fd079a072a06d30670061a05de0595050804bf044e03f803af034c02f5029f023b01e5018f012c00d500710000)) else (if page < 26 then (0x8a810804400a003001302042011002800c00499810804400a00300124e042011002800c0048b810804400a0030012a80d404201d00b805602200500180096808403a017808803801100780280095e05a02700e805c01e00e003c00c004fe07d03d81980c8042011007803800a8b02580ac01e00c005c00d1404a015006801c00a8012640b203900e806c0330117f83841b80d80668324140060e8070836019a0c906102d414409904b8248114048afe0cc0265f02980fc06602000fa06c02d814009a03c0067e03e01ba08003e81e40d806802a8124082038f906b82e016e0a004c8220031700b705002641280880438063b01b80cf06682140980450037402e01600a90520220052027f907883841b80990488182520cc06402400d005c028013c09a04902200c0022008a603300fa0550268124023fe0f907383601700a904081c4083fe0fd070837c17a0920454001fe0fd07603981b80c205e02d414407cc804801a00b005502681240600200088023b816e0b005782a814c07f02080ff3012007d02a813409203001000440110007883b01d00e106782c015f0007f83e41e20e806c03081700b505802880f00708003841b80d806b834019e060fd05e02e016a09904281e40ea034f807802000fa07903881a00aa04901c00c00237007802000fa071034013c060011f806402000f207403401600ae0500278124070008f807802000fa07903881a00b005502800e00617004001c40dc06802680c00234806401a00b00550268124022008fd07883841b00cd0500183a01c20d706783241320880244d40d003801800a404c0240047c0320100079034015c0a004f02480e006e008ff07e83841bc0d806783340c1f00f006002000f207403881a00b005002080f8070030f006002000fa071034012408203e01c00c00237007802000e206e02680c00230007f83e81ec0eb05f01f80dffe0f9074038416e09903c5f02000f907a83841b00cf05a828010007d03601540794006001f40e204101f00e0061fa0f907403841b00b805a81e33c14c096047022010e047b882b812006e02800f806002f0088038011fe0f9070836019e0cd0500183d81700b7054826410e04101f80da6a08003c81d80e806802c00e320120079034015c0a004f02480c005e0110060023fc1e20e106c033c140060f004802000e20490148094040011b803c01000710340134060011d805c026412808802080840234c06603140fa07102a814009a00c,0x1c1c1bd21b881b3e1af41aaa1a2d19b1193418b81861180a17b3175016ac168715ef155814f51492142f13cc137612c4126d11fd11a7111c109210220fa50f410e9c0e380dc80d310cc00c1c0b850b210ab00a5a09f7099308fc089907e8075106ed068906330581051d04ba046403d90376030602a201fe01a8013800d400710000) else (if page < 27 then (0xfc07c03901a80bc05c02d415209904281e4069f808503e010800dd80bc0580290117980920450210098004b805a8280132096044015402a005c803401600aa04d02480c00400110070022e016a0b204a01e40ea055a403200d005802b8124088008003fe021810807cdc06a03401900a2049021810804cb6043021006de00c804001c40d005802a81340920110046a0218108054d6064031c1840a7043015c093e606a03301900840220050018009f00f005e02e016a0a404a02000fa07903881a00b005001c00c3f41780b805a826410a07903a8157f01840a2049022810807c0210013f81f00f707903a41ac07f03ce782dc152099044021c08e00f88033c11e087018008002200c0047d03b81d60dc068033c19a04ccc063707602d41600a404600bc057c20d805c02dc13e09904a02222009002800c0040011005da8264110085026012004741043015c08c02f0130064022008003e002b812008002080f807002f013008002200e00478024010007103401340400110045c40a0030010004401c00c00457f0780308144070fd07983b01b80b705a829813209603e00dbb01780bb05802bc14808cfd07982e016e0b50520253a01b00c30440123e015209904481e3c010c0840387e033010007d03881b00aa050026811007803500644012007102680c00400110077b83cc1700b504a00d3c015c09004001c40d804f01800bc04c020008fe03200fa079034015409a04902080440116e0b0054822c0fe04101fe402400d00580268124060020008802000b7c07e02000fe07d03601980c805502100f004401e00e002a8209c03e815407802000e80500197807c02000fe07903a01a00ae049ca035016809c04b02100e803c01c0055e01f00d606a02000fa07903a01a0092038afe0ce06102e814409e04e0138084022ff07982dc16a0a604c825806db00b80500264126018fe07c02b80f004101fd3019807d03881540a004d0060017c018008003f81f40e206802080c005e020afe0fe03f7903a81d20c906102a4145520990450224091c80d406602100a404a022005001abf15541254b02d00e803c01c0057203501980c805a02100e804401e00e002ad010807402200f00700140060027203501980c8042011002800c004,0x19b4191d18e118a5185c17ec1762170c169b166c15fc15cd1543151414b11441137613061296123311d0115f10fc108910260fcf0f790efb0e570de70d830d440cba0c640c0e0bd20b960b670ac30a5f0a16097f08f5089f0815075606e5067405f7056c04ec0489044003f7038602fc02d70281024501d601b1016700de006f0000) else (0x3841700b5054826412c08804280632010c06802c015c092044013005801c008003c001d80e106d834019a09904601800990007f83f41e40ee07603ac1cc0e407083381980bc055028810a07c0278137f41d80eb070834019a0b50580214099c20d705b82d41400990440063ec1f00df03f81e40e807103401600ae041017ff83841860b704c822810c08402b4001fe0fd07883841b80d005e02c014007c0380183f41e20e1065031010c0840264001c20de06e0340132060c8054829c10804801b548264112023fd07083501900a2049022810c0840270133841700b704f826412808800c4001fe0fd07903981c80dc05e02140f9d80dc066832411604cdc068028812408a04302100999e0c905b8298132092045021c01f9c086042013bc012008003881a00a004f0178080022008aa808a04302100090007e83d01d80bc03e01740aa04df006402401000710340160092044017804400fe00c004802000f20710248104032011f8060024010007903a01a00b00500248104032011e106d833c19a0b10267603841b60cf0668230099fe0fd078038414007003001440920118881a00b00500248118088008f004802000e2068028013c06002f0088030011c20dc06a0320144092045021810804e0267b82dc0f2077e906b03381900c70610127981ac0ce064031c184049c804801e40d005502801240600200088017c01c20dd066821810808003c81c40d005502801040612408b0420018009c20d0067832818c0ba04e024811c08a0277c0218108078fe04302100fd800ae04001fc0e204101c00c005e026010003ae00ff07803bc1900800388134090030008ff83ec1f00f507303901a80c205101d3841920a904c824411c088042fe83841ba0b805b82d414809e04a0248114034a6032418a08503881700aa04d008dc02d41640a404a00f4069e00c005702000fe071034010406002f010003af01700b505902900f207502af083681740a104c8248115f80f0067033015c09204802281080800388130060020008f083241520990488238118088d805c028013209304478038414209904081e4083700b7054826410e07903b815c08203f01b7f03c01020790380106000fd07803841920c004c82040f20600288046000ec07083701b00d0067833411e08c0300133381980710288130023e00ce0288134023100480140060020008803000f980860420133f01e008003e81d00e206802e0140078030,0x1bce1b5e1ac71a49195618d9187617df176f16ca1667161015c71598150e14ab142d13e41381131112e21258121911a8111110940ff00fa70f510ed40e700dd90d4f0d200cca0c740bea0b390afd0a730a440a15097e08f308760813077c070b06b5061e05bb056504a7044403fb03a5031b02d2023a01a20159011d00b9008a0000))))) else (if page < 33 then (if page < 30 then (if page < 29 then (0x3fc1fa0e6072038419a0c205e02880f9fe0fd07083701a00cf04c8182bf83f01840a203e4001e20ee0760384122070f9070830816e0b5051026412408a04401040420118003c81e20ec07403901a00c2057828b1c83080fe07d03d810bf019008003e81e80d805802a814009204602200f0011e80bb05c02dc16a0a404a55406402d413209504501a00b0050024811004800c0050022820f004001c40d004d01800478419a0a9050024411c088a483c0100071034012404001100700222006d02800c00400110070023fc1f20f0070833c19a0990380183e41e00b704c825011007002c8154093fa0f907303841840b805b82d41480a204f025012408a03e7f83f41f20f607403601700b5d805b82a41320870208084023f20f107403601700b704302100fc078a603300e205c02a8134092011a00440180090040014008203e01000440118008003f81e40e806802c015c08203c01c00c005fc20cd05a82741339009003401600aa05002480c0040011002d2019006802b81540920460040017841b00b504c82581100410108046900f9064028c13207f03e81ec0d0055028012406c02200f0070011ec0e106c035c19e09602b011fc018008003f81c40d805002080f006002f0107f03c01800ae043021010007d0340140082030010640218108048fc07c03a41a80bc05c02d413208503a00d33414809404402140aa049022c4012006d02800c002200e0044401a00cd058028012208802800c00400110060023c419e0cd05002441100878e03901a80cc064027010805c02200f003c014006b8838414209902800c002200c0046a02100f205c02c0154088035006002000b0007e83c41c80dc06803081780b005101f00e1800ae04001fc09e04101e00c005e0260100046200e105082640a003000880300110007e83b01ca0dc05e02d40f9ac086042015a000f107603841b80d006582c013208604201440920118803c41c209904402140a00300100044018008a0824009a0490180080022008f8054829c10807801b4001f80f1074038416008604201e40e005502481040235408003f41f40ec070835017807902a81340920148003f41e20e106682801320970448182000ff07e83c41d80e106e034019a0bc05802640f80700305e02d415209904a01e40ea0558003f41e20e106c0334140060a083200d00580280124088008ae043021005dd80d0066831011604c8003f41e20e9070833416a0a905102140f9980c803e81a00b005502681240220088003f41e20e106f0334140060ee05802bc15409f04b80ba900c80340160092044010804401ff80f107781f80f804e,0x1dde1d611cfe1cbf1c681bc41b461afa1a4919f3193218ce187817fa1796172616a915eb1588152514a8144413b9131512d9124f11de116e109510320f9b0ef70ec80e3e0ddb0d770cd20c7c0bd80b670add0a4509ae093d08d908aa07f8076006fc06b30601055c04de041f03bc035802f402c5027c01f10174011000ba00490000) else (0xa0030008203e01e00dc032011db66602d382880b403a011007be41980b5054826410c08403e81e40aa0490208047e41c20cd05a821810807cb803fc1e00ef06402000e206c0340120061f20e105a824810e07c0260013e41c20c805a81f0098048f907083341900b503e0123e41e00e106682d40f8070e406a03301900b505202641180880428134093f00f107303901c20cd05a82c010207c03c0107fc1fa0f8070837019209903c018009d9e0c6053027c132088043c001fe0fd07603841740b5050027813209204602280f9fe0fd078838419e0b00385581ac07f03b01600ae04f024805b841700b5054826411008501b805c00ffe0f107083341600af0384001fa0f1072038419a0c205e02c014407c0387e83c41dc0e807082c00e1800ae04802000a004101f00e005e0260088038018008c0048020009a04902080f80700200088023841800a104c820009a04902080f80700110044001fa0fa07602f00f805d02a81370016c0b0057829811603e0177c032016a0a904c825010c08404001e40d005502681240700110047203501980c80628308093a80cc064024010c08403401600920300100044011800b604001fc0f204101b8098040016bc03e01780b5054826412808003c81a00aa04901c5e01f00f107303901c20d606a030816a0a204001e40d005802480e006fc20c205c02d41440a004c82200f205902480630015c090040010407c0380178098040011004001f4515541840ba0510278138092021008bc41dc0ec070836419e0c605802380e004ed806b82e014009f04c82501117906401a00ae0550280124010007bc83200d0055028012408c008f806002000fe07903401540820370107f83f41e00e106783241320700304001d80e106682d410c08403e01e40ebd80d006102881240860420150099fa0f1074838419a0b5054828810a07cfc04301f000df808703e0013e018008003e81e40d005802a810407003001074038419a0c90630264110048c804301a00aa04f024809802c011004001fe01dc0e1066831817409c04701e009d7e07c03841be0cf04001e00dc05702080dffc1c20df05b027812e092043005af80f1070833418608604001f40e807102a80f3580b405602100e803c01c0030013d81b00d706182580adc20d904c81580a9f00c004001fc0f207403401040780370185c01e008003881b009e02f008e282e014009904281640aa049f807802000fe07903881a00b005002780e006fac0d403c8164093f00f006002000f207603881a00b005002080f8070030ff07e83981c20cd06102d414407ce106c03201700b5053826411004802080840237807c02000f206802b8154070037,0x1e781e141dae1d0a1cb41c291bc61b701b1a1ac41a2d1996191918c3181117bb174a16cd167715df158914d8144e13b7134612e3120b11b5111110940fef0f090e720dce0d4e0cc40c610bf00b8c0b0f0a9f0a2109b10934090508d6083f07dc075206d5064a05da054204d20489044d03c3035f02fc026502290178010800710000)) else (if page < 31 then (0x1980b4e0db051010407e02f0117e02a414e08403e00db301520a7042013006df00d704c825c0f0036d405b02b80a804101fd201900a404a022010a06802b81540a00490228022f20c0040010407803801b80be800c0040010407803801b80bfc018008003e81c40a004f02080e006e02fd806102dc16a0a9051028013209204502200310007e83e81cc0dc06102d414407c8003c41c20d806b833c1400608003fc1c20dc06c02d814009904b824810c06000b4401e20e10610288132092045021409a0490180080022008ff07883841b80d006782640c155016a099048822811004d0248114015bb8b4e0da061028813c09c04902280b4042011007ae00f004001f40e206803080c0023f008d04281e00991608400300135c19e0a604c8238110087a483c018008003c81c40a004902080f8070030f8078030010007903881a00ae055028010407c0370184001fe0fd078838419a0b504c824811407c030780320100079038815409a0490088023841b00b804c8258128041010804700120080028012408203c01b8080022005e10600284132080026812408203c01b80440115405a826412a07d03a01600aa04d024ff83c41c20cf066831811c04ea603300e406c03301900a004f026811008403a011007803800c0057c032010007903b01a00aa05002480e0022005f004001f40e206802c014009204602200c0011410420154088035006002000b4c06601b00b60550268124023410480140092030010004400bfe0f1070833415e0708003841b80d80680264082021008fc83c41d00e106603201700b504c824010c08403c012408201100452019005702a814009e0490220022f81540a9047021810807f03881bf00120080038813408203c01b8080022008ff077036817c0af054829013c09c049023805d9c09e048023c10c04f008c302100870007f83f41ee0f407083601980c805e026412007c03601a00c005702a814009a04901800440117e0a603e41c20d806602e016a0a0043021010007c03c01c40c004902080dc023d80e1066830c11804cfe07d03d8154092047022808803c01c0055a7061028812408604201fc0fa07b021008803d0007e83e41cc0e105c02d414809904281f00f00378003fc1fa0f707a03841b80d805e02800f8060aa80c804802280d0055028013c0920300100044014008003ff83e41cc0e4070836019e0cd06283081700b5052028814209e04e026412809204602280c18dc2f80f907083681b00cf06683081740a0043021010007d03601800aa04201e7f03e81ec08402200f00700140060025c415c092048022810c08403f81f40f607102480f806001e00e00440097c07f83e41c20d8068033c19a0b504f027012408a04001f40e806c03000f3e41c20d806783341900a003f01800913605b01fc0f606f02080e006e02600b7f83e41c20dc06c033c19a0608003fc1c20d8066827c132060e106c02d413e099044021c0314806401a00ae0500268124010005,0x21cd2167211e20d5208c20431f9e1f3a1ed61e4c1db51d441ce01c3b1b7c1b191a9919f219811945191618c01828177716df166215f2156814d1145313f01317128011e91185112110bd107410030f2b0eba0e4a0dc00d290cd30cb10b7d0a7d0a3409ab0911086c07d4071305ed04eb046f038902960219019b013800d400710000) else (if page < 32 then (0xf80640308144092048022810807802a814006a0300120080023e00e906482a41200800388134040011003fc03c016808003c81d00e206802c014007003501800523005801c00dc04001900a004400f2008402a81400920350180090040011002c802100aa05002480c004802000a004400b0007f83e81ec0d706781f80dfb00d406402e01680a704e026411008402a8120031b00b8050026411005501a8056e014009904b02200aa015002fc03c010007903a01c40d806802c0140082035e806c02e01440a004c82281100860420122d010c08401a5f4120050018004401c00c0047c03501900860420167e019009004001e40e806802c01400920380180044018008003c001fa0f107603a41c20c205e02e816a0a9051027813809204501f3e41e20e807083201700b5054826412008604201e00e004902080440119009002c014009e0490220080022008003de02e016a0a404a00ec06e033ab03580ec05e02c015c092016003d7f06402781380850245f02e01640a604b0218108036ee05f02c015408e043021005d0007e83c41d80e906e03081780b5054828813c09c04902280f90007e83c41c20cd05f82f016a0a004c821c0f8060d805c02d4140099044015402a005f1074033c19a0b005781c3a01b00c906302200aa045002fc03841a80b805a828013208804381e40b20498003c41dc0ec07083741b20b00387883bc15c06ffe04381f8009fc0fd07d83c81d40da05d02781380920455201e00e1064022c10c08404001e40e206802a814009201100452019008b04201a00ae055028012408e011d605b025c117f80ce05701f00e206fcc045021c0aa049022d540b8832012008a03401540a0049018008002200aafe0d4061028813c09c02a6602d383201840a202d012008403a011007a20090028011c060011006002000fbb8c6e08ba4044019009003401600a0049010004400f4c06e83300d80550280134018005fc078033012008604001f00e20680248080023e40bf059829c1240329703f815c07101800980176c0a204e024811408401b0012aa022810c08400544012005002780c002200c004001eaa044012008a028012408e03001000440154907802401000710340140040011004780320100071034016009a0490088016aa03581700b605a828013c099049022811005701b80600140048003fc1f20ea07403601840b805a82880f1e009004001c40d805002780bc02200c0045540a68228108044012005001800a0047583341780b00578290119d00d8064831811004d024011400bb00b705a8264128088043815402a005fd076034019e0cd05d02781380920460228099840b60510278138092045021806c006,0x1e9c1dd11d471c961c251b9b1b111aad1a0919a6194318ac182217f3178f1746167b15a214bd143313d0135f131312b0124d118110dc106c10160fb30f1c0eab0e7c0e4d0dc30cf70c6c0c3d0bf40bab0b040aab0a1e09ad098808fd088c07f507ac075506f206b3064205b5053704ba03ec036102d70257020101910114007d0000) else (0x6a02d014409e04e025410e084ce05701fc0e206ff8078033815c09004001e00e205002680800233405a00ec07003701a8090029d00d806783241880880247c03c019809004282000f00710340124040011a4035819c0c804302100f206802801240113605b01d80b404201f00e006e035011007803801600780280096808403a013808803c01c0078028009600a304302100fe071037804401f5fc1e40ea073039014409c03f81f40f6066032016808402200e002b2010806802b81400920440120050018008002e402c0140091044021c0e2051008c001fa0ec06e02f00f207501ad201fc0d6066032012408703f01a00a0049008eee061028813807d02e815408403a011007ae8028813c09c0115a604e0072e8028813c02200f5f81fc08003f81c40bc057027810406f3607f03e41ee0e605b00f8070037013005a200cc049024010e05002480c00400110047c032016808003c81d00d0058028012407803801a8090010005c803401600a004d0248090028008002eb02d80fe07903bd7e088024010e05002480c00415fc1ac0c20510278138056d602d015807401e00e00180095c07f03901c40de06400500180093209704302100fe07903bfc835c1700a004c822010c08401b00633016a414403a011007be01b00b805a028013208804001e40d005802a810406a024afe093e106e03601a00cf066831c1880a00300133841b80d8068033c1960c705001831014809d04c822010b900b8050026411008703c81640aa0489a02d00fa05501b80d4048014f0070832011607d03c81a00aa05000880231817e0a604f8264110087f807083501700a004c8250110059024d201f00d6064022810c08503c01a00aa0500248046980ec06e034019a0c404601f40d805502801240239c0b6051027813808a043021409204701b7c033811408604281e0092047a682100aa04401a8090018008002dc41080440120050022008002f702c01540a6047021810802e8003c01c20de06c03381900a004801800a1a80b404e025412408a0420157501680a204f027012a0920420153f41c20bc04e826410bf00c8051024812008403c01a00b005502800c0040011f807802000fa07903881a00b005001c00d4061e00cc06401f40e006802c0154022008c803401600aa05002480d4048011002e401a00b005002481100480140088016680b403c81d008203c01a8090029ce0a9053828812408a0426b83241700a004c822010e018f807802d010007903881a00b0055028010406a03000a7c03d41ce0d405a015406bf809904b821c0f8036,0x1d471ce41ca81c111bad1b571ac01a35196918ed187d17a2170b169b1637159f151214d314ae146f13f1136612db12101193115710f1109810350fc50f6f0ef20ea60de80dd00d460cd60c8d0c100bac0b220acc0a4f09aa0905087b081807a7074306e0065505f205820539048803f1037402f7027a020901b30150009f00490000)))) else (if page < 35 then (if page < 34 then (0xb404900d0052011004db02d012408601a00a404ff80f807803841b80d8060028010007103001440237106002c015e0a604702000d804101e00e006e030017009001910057823c10e0500180044018008f006002d0100071034013408203c01b80d405202400a0044011e00cc04802100e2068028013c09a04401800900280110040016f815e0aa054829811c02e8b04200a4022009b605a0104072029afc09204500a402200a004dc02200f907a03c01b00c806002e015209004001e00e40710320140090038014808002200800344019c0cc049024011407102600c004001100473035819c0c7061022810c084ff07c83a01c20d805c027812e09204302100f0037c805802a814c08e03f81c40de048f007403201800b8054829811c08804382000fa071037814009e04801c00dc04d7106002d010006802080f006e03501800a40480140047803381980b4049024011408404001c40d805002200d005202400a0046800c005b02d015c08003e80d0060029fe07802040fa070020dc410804d0248090028008002fc03c010007d03c81c40d005802800d4060029b803c01000710340134092030eb049022810c084a904c822410c048df068823c10c04f008f883841b00c906302a4110048b404380a404b0007883841920bd05481c3301900b404c824010e06802c012406802900c8047e01ac0ce06402d816808003c8140092034014802220090028013c09a02f0088023601700a004c82580aa03500afe033010c08404001d00aa05002480f001910048014009e02f008803001148067032010c0840340160092011004001fe01ac0ce064021810808003c81d00d00580280124070008f806402000f206802a814009a04901c00d40119009003401600aa04d02480c002200e0047083681740b805b82701320940490228110018a403200d00580278124022008003d7e049022810c057024811c015a80b404e02541080149a82400a00300088038018008d806a02e01680a20500264110087042006002bf80d606402100f8068028012408802400a0030010005e106182f410c0840267f021810a07e00353019808604201f40aa049008d4826411200bcc049022809800600257f06102b814409e04e00bb2013c09c04381200099801a809c043815007402200257e088024010e0500178080014008aa811004802280a002f0100044014008afe0c804f027010e048f805a02000f206802c015408203501200175013c09c04381500099c09e04e021c09c004f907b83c81e20ef072031c14e0a204302133015fc14409c01d008803c01ce807203601a80c9063028813c09c044021c108048,0x1e081dbf1d691cc51bf91b881abd19f2199c1960192418cb179716ff169c15f81588148913d712f21274122b11c7113010cc10901054100b0fa80f790f220e7e0dda0d760d130c890c250b9a0adc0a4509bb092408b3084d080407a007090658060f05d3056f054004f7049e045503ef037c02fc02b0022601dd0194010a00a40000) else (0x1800b604001fc0ae04101e00e006e030013005bf81ee0f2073035816dfe0ee05b82c015e0aa05300bbe01ac0b604b824811e07801bd2019007903401400920440148066900ce06402d813c09c049022810c085034014009204401b00a7fc1f20e8070836017009e04b824810c07800b7883841b00c906202a4110048b803e41c20cd05482000fa07103401400617007803301900b0050022010e08003881a0090030b803f01e00cc04001c40d00500187c030010007f03c81a00ae04902080f007003701855506102b814409e04e024805dfc086042810407e037014809ff016c08603e00a404f0007083701b00a00478218108060008df02c014c08b04300bb0010007f03e81c40a004f0248104070037014c001c20dc06c02d814009904b824810c08503f01a00c004901c00c005202400b0046000f1074038416008604201c40de04c9401a007003501800a404c008a002a414c08b043020008203f01e00e006002efe07802e01520a304c82180e204101fff03c019c0c3054829811c086038810407fdc0be05782a81520a60177f03f0180081038d042000f1074038416009004382000e206c03401240600200088022000f107703a01c20cd058708300142099040014008203501800a40400110060022220c0040010406a0300148083fc1760af054829811c02e90034014009e03801b80c005e029008802000be00c005482641000710248104052019008c001fa0ec070834019a0bd050826410e0600264001fa0ec070834019a0bd050826412408a0300132e00f807803000fa0710340140061e00c004801e40e204902080a40400118003fc1e00e106e03601980c805002400c0050d8054829c14009904380a4031fc0f807703581800b6054829813c08e03c81c40de04902080f006e0290120022980e406a0330190084036017009c044006a0030010007f02080f00700370187803841800a904001c40c204902080e0052011fe07c03c01ac0c005b02a414c09e047021c0f2071024810407803701480900231007f03e01ac0c005b02a414c09e047021c0f2071037812408203c01b80a40480110067c03c018007d03c81c409204101b80d4052024008c401c20a903081240820290088033f01e00c005b02d015208704001c409204101c00d00520119401a007003701800a4048008003fe03c019809004382000e206802480c004001100466021c02200d888300168074034010407803801b80d406002901200800117007803381600aa053027812008604202000e2068008c40120030013808002200c004001fc41c20c806002a414209904382000e204801a80a40234107803201800a9053023810007d03881a0090030013809004000f0065041e00c806002a414c08e04001fc0fa0710340120078030012008001910067033012008703880c00400110047e03301800b404802000e204101c00d00600200088022220c004001040780380180083c01980b4048021c10007103400d0052020008d54088024011407102780c004001100500233c1600af055029811c06f01763824010c05002780c004c0160088030010007,0x236522ce2285222221bf214e20821feb1f881efd1e581de71d431cdd1c7a1c311bb31b6a1ad319c6194818e4184c17cf174516ef16b315da158314d2146e1418138112f7125f11ba114910cc10340fd10ed20e480dd70d400c410b270a830a12095408e3083f08100751069f062e057d049703b103330282021e018700fa00970000)) else (if page < 36 then (0x25c0ae03700f806002f013004400f4c07f03f019807e02a81240231106001fc0820350148082b812007f037014008202f013004401c00c0047c83d41a807502a00d73103e01800b605a028812408a04202000f2055024810406a0290120044009e20e8070835016c0b004382040f205402481040520119a82100aa0490120050022005a483e016807903a01a00b003c01c00dc06a0300148090011f00c005a02000f207402c012408203701a80a4048008d405a026412a08702a00d402b5fc1a80c2051027c13805402100ec04401cf1074038419a0b004081c3e41e20e105c02a4132097044021c0f00708003f41e80ec06a02d012a08403e0053e01e20a9053026411008703c01c409204401800a4048014008fe83c41c20c4046021c098004f907883841b80da06c03581700a9053028013c099044021c0f0071014f08354152099014c4410c04f024809802c011004001f2013209004201a009a0490148064022005b2039010807403601980880140060025e01f007903a01a00b005701c00def206801c00c00520260120022800c003f810406a0290107c03c41c20d8054822010e0780270123fc1e20e8070833c0e11107c033810c078024809802c011004001ff41e20e106482a40e1fa0f107402d816008604201c008203f88835c132097043011804c00e004001e200f1070834412008702480c00400110047883841a204e0265e01f80f1070835816c0a904001f00f207003401300920388003c41c20c905c02a414c0880387203501980c805a02100e805602200e004401f8d42f80fc07883841b80d00610288132092043021010007d03a01b00cc0640300138079bb8b4e0c2051024810c08402d7883a01c20cf06603001700a9052024011007d03c81c00d004c02080a4040011004001fc41c20d10260123d01c20d006783341700b5052027813809404381300697807c035819c0b604001e40d004e02480e28210007883a01c20b0050826410e07d03c81c009203c01c00c0052011f907402c01520a304c8222200e1050826409a04901800a4023fc0f8078833c1800b6058029813c08e03c0104052027f1070830013208503e81e409a04902080e00600200088022aa025c114086034011807003701800a404c0240070028011fe0f107603a81d00e105e02e81600a404602280e10007e83b01be0dc04b824811407903a80d6000fd076037c1b809e04902280f207501ae0024010006102681040780380180044011f80f8066032018009204802000fa07903a01a00ae04d0248108082038018008803c01c008802801140074030817c0b805802a414c0a404f0264124090043020008203f01e00e006002efc066032012008703e01a00b004901800800220088883000fa07902080e0060020f907a03c41c20d805482640f1fe0f107603841920a90387c03381900c005702000f206802b814009204101e00e006e008d6061028813c09c04902281080560050013f41f60e6072030814409c04c825c12408a043da021c068004f806402000f206802b813409203801b804400bfc0f803c010407e037,0x232622b5225121fa2163211a20251f741f101e511da01d3d1cb01c5a1bd01b521a871a24193f190318921808178b171a16b6165f15e21599150e14c5144813ca133f1303124411d3113d10210fbb0ea20e660db50d2a0c440bee0b7d0acc0a0e094d08a9081e0793070905c904bc041803b4035102fb023001a6010f00e000490000) else (if page < 37 then (0x3f810807e0027083201800b4054826411007803881a00a804902080d40520118003fc1fa0f9073038419a0c2051028013209204501f00c13507f83c01a80cc054821c0e206802a014007803801800a40480110047083201800b4054826411008003c01240820350148047e41e00e106683001700b4050026411008003a01c00aa04902080d4052026008cd41e00ce04c825c10c0700248098022008003f8026412e07000bf803a01c20d805c01e00ea07002a80d7e41e00e6072038419a09e04e01d40e005501ad540a0822810805502480d402200a0047c83c01c20cf06683001700b4050026411008003801800aa04902080d40520119a83200d005502801240700300148090010007f007083601900b804c822010807003401540a004901a80c00480110047e03e41c20cd06403001680a904c8220100071034015409204101a80a4023f20e106683201800b4054826411008404001c40d0055024810406a029008f802d010007d03881a00aa05001e00e006a0300120053c01a80c8062030016809c04c825c10007d034015009804902080d4052014008801c009f20e106683001680a904c8220108080034015009204101a80a4023e00e1060028413208003881a00a004101c00c0022008b883841b00c005c02d0152099044021010006802a010406a02900c0044011b00b804c82200aa04101a808402a011aa80b404502100e805502480f00700350120044015c20d8066032017009904402100d0055028013009203501800900300110044001f20f0070832017009904401c00d005902a813409203801800a4048011003e603200fa06802a813409203801800a4048011003ca00d004701c00c0052024004001fc01c20d806402e013208804201c00d0055026812406a0300148047c01980c004001c40d005502681240820350148047841800b4054826411008003c01a00a804d024810406a029008f883841800b4054826411004902080a40232803400e0060029012003c010007f9078838419a0a903c80a7a01c20c906002d01600a904c822010a08003c815409804902080d4052008fc078838419a0c805802180fc07c03801a00b004f02480e006002901200465006801c00c005e029012002000f0007883901c20cd06102c0144099049023011407e03e01c00c004e0267a83cc17c0b805b82c814c036aa03581a80b603e81d00b005502201080740360110078038006002708360170099044015406a02100ac001e20ec070834019e0b004302100e004101fd7f0be03f010c08404001e40e8066032017006a0330110018009f20f105482981480990444001fe0f607883b01c20d905b82c015e07e03844015c09004302100a004f0088030011fa0f10708324152049014d201c20d406402e013209404401e40a804902200a404e008003cd01c20d406803101680a404c822010a07902a013006a029a403e01e20e106402e015209d04c822010a071034014009202900457f06a027010a054a083c41dc0d405482980e206c02a0140078030014809c0480110060022900d406402dc13209703c81a00a805002781240112907883a01c20d406002d81600ae03c81c00a805002080f007003000880300119009003401540a004f02480c002200c004001ff81f00c005b82a414e08003c01a00820350148023e01e20ef03f01e009d0007c03c41d00e105c02a413208804301e00d004901c00c0052024008c401f00e406a03301900a404a022010a07802801240600110070023f41c20d0066825410a04cbe03f010007f03e81c80cc06402d015408403c01d008803c01c0055201f00e106a03201700a004c82501100780340124088018004001e980f806601f40f005502480468010107c03c41c20c003c010407803801b80c25c0fd07c03c41c20cf05801e00e00410180098022007,0x2b562b272a5c299d28b728062707266f263325b6251f249f23a0230822232131203f1f8e1e751d9d1cec1bf91b7c1ad519e318e3183f17ce16f61652158714fd148c14361344125211e110fb10980fbf0f4f0eb70de90d930cfb0c7d0c270b5b0a9c09c30984089e07f906f9066205be0575048f03b60360028701ae014a00b20000) else (0x10007f03e41ce0d805c02a413c09704902180fc078003c001fc0e106e03341900c504c82400fc06803001540a004d02480c0040011004001e000fd07c83d01b80d806102e01520a204f027012408a03e01e3e41c20cc06402d01520a104c821410207803881a00aa04902080d40520118003fc1fa0fa07c83d01cc0e106c03081700a204f024811407c03c4d01980c805a02400e206802a813409203c01c00d40600240100044011f20f007083201680a9050826411008404081c40d0055024810406a029008fe83e81f20f507303781b80db06a03341900a904c825c12408c04382100aa049014cd41e00e10640284132071034015409e04901800440119c09e04e021009c0049a02d00e805d02c815407803801a8093f011408403e0013e41e00e106402d01520a004c822010207803881a00aa04902080d4052011a683200d0055028012407003001480900100078003f41f20f407803981c80e106e03301900c2054828814009c04c822811007c0300140052011,0xbad0afb09ee0922083007570671057f047303c1037802fa02be01cc01340000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2383 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (7247+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7247 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7247 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7247 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7247 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7247 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7247 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7247 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7247 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7247 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7247 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7247 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7247 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7247 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7247 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7247 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7247 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7247 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7247 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7247 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7247 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7247 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7247 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7247 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7247 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7247 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7247 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7247 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7247 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7247 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7247 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7247 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7247 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7247 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7247 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7247 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7247 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 7247 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 15, refAt (2368+i.val) < 7247 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2383) : refAt (i) < 7247 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := seedPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_28 : i < 1792
    · by_cases hp19_23 : i < 1472
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases hp26_27 : i < 1728
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
    · by_cases hp28_33 : i < 2112
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
      · by_cases hp33_35 : i < 2240
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases hp35_36 : i < 2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7247, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2383) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7247, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2383
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x128708b981f640fb60bd08315c18b41a22062b0370834240e761253038f81bb416750a5780b9807940f0a00c103ab8001c0eea1247092f8338c0c2a0613036f8342409be04a1011a8494c013e071f0108802a4014e0b3b051bc26640f93007b0395c1dbc0ddb072700104074e02e601e500c98152407ea00c109218001c0eea11db030d819440d5e06f3030c818d406de044500e980c3c0612030b092c83ebc0b9602ab0152830dc1a1204a1037a81bdc23ee047b024982a840d32049d08d382e5c16b6001f036b81b8c1422073d05f0412760f0a00c103ab81dd4223101d380c98476c0de6044501b7805cc03ca05c102bd80fd40f0a00c103ab8490c000e0775017c8156c03a60c39037a81edc05560201063c8496c041a10dd0413801ec0d320065064e82e94082b06f700ecc03540cd901d380c980fd423b606f301b7815ec05f2055b0222805cc03ca054902e081e140182075709218001c0eea06d7039d849140b9602a5025081bdc23ee0c7f004f81b8c015200a7093c842e400f60d67033680194104e0ba480c9c1e1401820757092181dd423b6127700e98079400fe063703108195c0c3e06b7037881c041a8603f701b7813941a12126f02518494c0e3e0b3b00c980c3c061a0bc5038280a84054e11cf0381803b401ea01ad08d382e5c013e09b3036d81b9c006a02fd020080f4424e20deb02098102c0df201b1012483f5a0327124300e9807940c420637032b81adc1a860d09030f81d5c0182078508ed81bc40e02036f003f80fdc24de1253038f82cec0f96127702728128c00da0fef004f806ac0326049d03828124c09220495034e81be4008201b1008a80684082a01d9048e4127601ea03f7000380a84054e11cf03818014c17d2127305ee4064e0182078509218074c03ca070101b78476c0de2007f01fb849bc0eae0fef004f806ac029e00a7005e818840c6e0657035b8350c1a12061f092981c7c1676127702728128c09420655035a8078403ba006d036d833440e7607030891811ec03260705015c8124c09220495055081a740df207990020802d403620115052b8116e0f9201a280c9c07940db600c103c281d5c0de203f707f78027c029e0cd10381803e402d6019d009d803d4017a0621031b8195c0d6e0d4306848187c24a6071f059d81f2c09ca0655035a8001c01b611cf002980144009e0bdd09388116c080e0aa704bd8064c024a01b103c8828dc0df20cdd024d841c40d39045b85bc810bc0dce03ed01d5c3cc40df101d3893b803040eae1243000381dd423b603ab031b818840cae061f035b81bc40e020d4301fb813941a1201d3018780c340612030b05e281c14054202a708e781c0c01e200ed0935801ec234e0b97038f801940db606e7059d81fdc1156040101e88016400ba0d8b07c1819c40d3a03ff842482ca203a70637032b81adc1a860d0903808139406de03f708ed81bc40c3e062103c2803040eea0fef022d81c7c167601d301ff805c402ce06e7073182fa40e0a02a1038140ffe0c6e0657035b8350c1a12070102728187c0c420785006081d5c000e077509338027c04620ba3093781c0c086e043d02008256416b20aa5043181c1424da02a7048e82fa40856081d037380f7417ba0053078b4074e0c420637032b81adc1a860d09030f81dd40182078508ed81bc40e02036f022d81c7c1676082701fb83fbc17020711032a81ad40eae0007036d849340e76016b092781c0c24ce0cb1004f804dc026a01af05d1849bc00f6112305e3810dc087a005d039381cb40e560ecb034e80094206e049305f28127400a60051002784a040e0a06f900d082f7420ba03ff00e980b8c1ebd045b831b8195c0d6e0d43068480fdc0c3e062103ab8001c24921265092981b6c02e20167011881b9c17d2070281d5c49dc0f0a00c103ab8490c000e077500b980ad4055602b70152849f407560623032d81aec188a0639031281c1c0e120d0900bf80c14061e030d07ff81c7c16761267078b81ba4081e0ca7094981b7202ff0639035d8196c188a0d090383818940c46017303ab8001c23b6017f038f81f2c104e0b3b03768100418f609710374840ac001a0215009b804d400f60065002c801740ce6069f042480dac06e6033304fb820d410c6085d019d825a408b60deb010280f741c7509f78200822ac097e095b0801808d411060da88376c001c02e60625031c81aec0cb60c4506848188c0e3e0b3b094181f2c0dba073b007c81ee4028a01cb04b8840ac042a013705268081400f6075f00428019400ba0673034f821240917045b08bd405fe0c7206bb032d831141a1206250311836c414221253039b803fc0062100f0516841a407f2017f05df81bec05d2039904b88103407fe09d281d5c49f424ee02a5015b80aac056a017303c2803040eae1243000381dd423b603f701b784a14061e030d018480c2c252207d103e781f340e3e07cb03e98209c252e07f703768333c1a3a08df011a8027c14c200a1001a800ac179e0a87017e80404177a048b04558100417a20475048083c1c10ba0d9b04b481d2407560bd501fd827dc163e08fb03358002c109d09f783e981f2c0f9a07cf006081d5c0eea00810076804d400f608c10095802ac03021175017680f9a11f70b1f06a782d14002211668427c185c0d5609f7075e82cea091703f701b78333c0612030b05de80c34061e02a5015b80aac056a0173000381dd423b60627073d83aa4090e0d090245830dc06560f1703758103c1e0e08fb026b80ff407660b1b06cd8213c108d08df800381284094e043d024981244154208df094a83aa422c606fd003d806c40102013707d34347606160309018680c3c07ee01730003802a4014e013b093384a3400f60d4f05df83aa40ea20b3b03c68100417a20d090783821741a3906ed83fb81f4c0f9607cd03e781f4406160309018680c3c06de03f703ab8001c0e16109f0688818ac1156040109338342425320235023d8027c006a002b05e780bf42536129d053b8256c10ba0d9b06e483c5c0dd9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a1048e8171c046a05bf01f68027c24a606fd0054806ac1afa01b1003d8295e0e5a01a08315c15ac088a036f00b9807940a9205c101fa81e1401820757000381dd423b60a5702e580aac054a0c370250808d4013e00a900538053c00f6062b06678124c09220fb7054381c7c0f96115b02de8395c0d2a005d084c42a1e119211f103fd820541026) (ReplayFast.packedGroup 0 0x2dfc2d8c01a206a080d5c170418720627035e818a40ad6044503ab8001c0946))))
def a0 : List (Nat × Nat) := [(191,0x8003fc1f00f007083201680a9050026411007c03c01c40d006002a812407803801a80c0052011), (201,0xe106403001680a904c82200f004902080d4052011), (213,0x2aa04001f20e106c03341920b805a02a414009703e01e00d005502480f007003501800a4028011), (233,0x1c20c005a02a413208803c01c40a804902080d4052011), (236,0x1a80ae03f815008203f), (469,0x5201e00d606401c00aa0500278124088008), (511,0x2ec16e0af054829811c02e), (522,0x1fc0d4057015008203f), (557,0x15606b01d80e605802b8118066016), (581,0x7f82dc1600af05502980de02e), (590,0x4441800b403a01a008203701a80a4040008), (735,0x7e03e41920a004c822010e07f03e010407e018), (789,0x1f20f007083301920c005a02a414009904b8254124078038815409204101a80a4028011), (886,0x11004801400600270088030010007), (917,0x11004801b40a00300138044010007), (996,0x12808802400da06802800e00600290120044010007), (1063,0x6703081740a204f027012408a027008800c004), (1135,0x2000ff07c83d01cc0e106c03201840b8054828813c09c049024011408603e01e00d005502801240700300148090040011), (1149,0x4401840ae051027813809204802280a004f0180080022008), (1275,0x4001fe0fd07c03a41c20d406683081780b405101f00aa035), (1307,0x17009404401e009004001c40d005002480e00600290120044010007), (1323,0x15606b01d80bc05802b809c02c007)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68900b9807940c0a0641033e8180c23b60685000380ddc01860069087682d9c05f202e7017780b8c19ba07dd050783a840d0e0827016b804540d060bbf01e8828e4001e000b03318212406220b2905d28203c17e6043701d380e74079d037780ab802140d16036f01fb818140c82067d03178490c0d120be503478136c06ee02ab015a8333c1667127b034640dde010a068b05f281a3c09b6015701b780fdc2486068900b98079423b60685000381dd4227e112b017d8246c1e0a091d0341810340d0e01b1008782efc18e20215009b804fc0ed2076d03db82cac186a007b007481a3403ea0663003280ddc080208eb04c581f8c16650be580ab802140d16036f01fb818bc16c20d09092181a2402e601e503028180c23b60685000381dd4054a113f017d8061c0ed2076503ac8266418f20b3b010a80344177e0679008a8329a030f06890152844ac07ee062f05b08342402e601e503028180c23b60685000381dd4030e068d05f481a0c03de0b2b01068085400f60bbf03968043c141e0b1b817481a1a030f06890152818bc16c20d0900b9807940c0a060308ed81a14000e07750651845bc01a2020d010a819e400f60bbf017381cb4141d01578042818bc16c20d09092181a2402e601e50345818140c0611db03428001c0eea0681039d803e40f720187018780c340612030b08d3833141f620cc90481804d4029a068d0102806c4056e02a505df8052c0d0e068f00ab8124411a60b1a80c3c02140d02068b01b78490c0d1201e508ed81a14000e0be506b4844fc030e01b108768329e19ba068685f2c1a240d0207b908ed81a1401f2036f01fb818bc16c20d0900b9807940c0a0641033e8180c000e0775015580adc054a02b5034681a3c199e0aa70203810141cae021700aa808141962092b00dd81a1c05f60cdd01788124405ca02e9087e8234c141e0ea1058dc3fcc0d050aa782178333417a1019d834281a0401f2073b000383f9c0326054100dd8430a03270605031782d841a120603050883f9c0c8202fb085280ba420d2068680c3c02140d02068b01b780fdc0c5e0b6106848490c0d12017300f2818140c0611db03428001c0eea10d106b4844fc22560215010b806c405f60bbf06688395c0d0e068d00e580ba409be0a0f05bc8049e022206828042c490c23b60757006081e14032603f50042818dc0c420657030f81adc0de2070106a180dbc088a0d0909378494c030e0c29001a8027c01ea0127018782f14025311cf03824049e030e11db03ba81d5c01820785092181bc40c3e0637032b81adc1a860d0903108494c18520035004f802a4000e036f02228209c0e3e0b3b0315801ec024e019d009480644080603d902e080fd424ea05cb0215418ae00ca005900e9c2e940ce1018783c28030424860775036d8061c061e0bc508d3847ec0e09018788ed81bc40db600f900b581cec0c420637032b81adc1a860d09030f81d5c24a6071f059d80dbc0a9205c101fa8001c1fde009f00548029c029e00210668800340e4e07030373801ec09be03d30094810ac0b7a0aa68042c064c0b82057b006081d5c2486000703ba8079402e601d30042818e40c4a018701ec816ec1636062b018480c2c24b205cb015580a941bd607070384825a417c308d305e3c217412b5062b81ec80fd40c560ba384c581c22163701e503c281dd40b7a0401038382a1e0462065f8155836020c5703d90312818e40d76065b00b980fd40f0a02a50315830a424160035092f81c1a0c570639035d8196c188a0d0903128188c0f0a0db10935826dc01d200d1034f4061e010a01d300b9807940326054902e0815ec0f0a00c103ab8490c000e0775036e81cec248e07b902e580a940e12018701878469c0416008100768293c040a007b046081d7c010605c300328168c229e067280c3c18e40d76065b0622834240c4a062300f280fd40eae0007063f81ba4024200350018829e405fe0a11059d81a7c0f96102500068017423410121837481b7401f2073b031c81aec0cb60c450684818940c460173009081c7c0f961025059d80034004200a7009a80534013e013300c38395a024310f305084021603a6017300f28064c0af603f503c2803040eae1243000381dd406de044505648048424b205cb015580a94186e04a1011a8021407b205bb03158333c0926065f03e881f340f9607d301bf81fdc18520c3f001a8458c0d870cab004f4197e0922049302dd80f64061603090187815ec07ea036f0564815240b82075708ed823241fee02fd02b583edc1272128703ec81f6c08f608ab089e839fa0c5703d908a6830840cc2062d0361836bc0357120b06144021603a6036f00c98111407ea077500038490c0182017300f28048424b205cb0250808d4054a030902bd82b240a92078503ab80214035607cd038f81f2c0c56009f001a80bf40ad611728315c0c3c02e601e50003802a4014e007b08d382c7c0b7f0727084c406ae032603f501b7811140eea000709218030402e601e5009084964186e075703c280a94010a049102498074c0b9604a1011a80c2c0612030f02bd82b240a9211db046483fdc05fa056b08b983edc0fb21055024e83e72010b036f00b980794000e06e1061081cec0f7211a706d78082c01020a4f04138081400f60085003282e940ced012180c9815ec07ea036f05648074c03ca05c103c2803042486077507f780be405f6062b061c804840b9602ab00d5806a60cbe06bf073d834220243019302e08490c03a6057b01fa80dbc15920fef017c80bec0c560c3901ec805cc03ca0785006081d5c0eea125f032f81afc1cf60d0900d58048409b6070a8090c15ec06de0ac903ba81d5c0182078507f78079402e6125f032f81afc1cf60d09035e80bec0ad6044502a48001c0b7e08270596835f4074a0121051b8027c046a04a502e380fbc0dfa01b100d4801ec00ca005905d2819d20353020d0078806a4165600e90147c0a3c03410a3780b980794000e021100548029c146d05bf8313818a40f0a126b06b7816fc01d1) (ReplayFast.packedGroup 2 0x849018881a0c17cb0cc7045d820dc1b9103cf818580c24061a030f034580dbc07ee062f05b08342402e601e50302819040cfa060308ed81a14000e0775015580adc054a02b5034681a3c080208d3066783c1c2532095b03418210410ba0f1706cd825a4141e0b3b03e58431c1fea128f05d340dde02ae0085034580dbc07ee062f05b0834242486))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc8504ce80804165610ed034681dcc0eda076f026f81004003e12990076811d401ce0c47065580a4409260c9d04698327c16710cab8623818bc0d1e0ae500f7807c403e6) (ReplayFast.packedGroup 0 0x291818780c340612030b07d880f3c24b2))))
def a1 : List (Nat × Nat) := [(66,0x7083001680a904c82200f004902080d4052011), (144,0x3e01e00ce06602d012007803881a00aa04901e00e006a0300120050022008), (147,0x19c0b4024811c068007), (148,0x14007f03c018007002080d4052020), (171,0xe106603201800b405482641100780248104052011), (195,0x3e41e00e106683201800b4054828013209703f812408203801a00a4048011), (201,0x1b00d406402e01680a004c822010806802801240880340120060018008), (206,0x1b00d406603201700b4054828013208804201a00a004901a00a4048011), (212,0x2aa83f012407c), (213,0x7e83841a00cd06483081520a2049022810a04c), (233,0xf007402e01520a605202200e002e), (327,0x2ac0d603f81d80de05802b811807e016), (328,0x15501f20f0070836019a0c806103001700b40548288142099049022811007803881a00aa05002481040680300148044014008), (443,0xe106403001680a905002641100780248104052011), (735,0x33012408a026009c01e004), (789,0x1e00e805c02a414808803800a404e007), (815,0x3f01e007d03a01c40d005c0280104078030), (865,0x5a01d00d003c01c00d40600290130090028008), (1307,0x9a83c012008003881240700300148090022007), (1347,0x7e03c00fa07103401700aa05002080f006a030), (1363,0x4001fe0fd07c83981c20dc06c03081440a004902280f8060), (1421,0x16809904b821c0ac034), (1433,0x8003fc1f20e607083341840b4051028013209204501f00c0034), (1489,0xf807083701b00d005001f80f0060), (1507,0x4001fa0fa070833417607c), (1520,0x4001fe0fd070833417609e04e024811407c), (1522,0x1dc0ec070833c19a0be05b82c015e0a604f027012407f026010407e02e), (1619,0x1f20b805b82d01400990440158068018), (1621,0x3f81d80e106682dc1680a904f02700e206f026010407e034)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e700628001c0eea0bf7039d81ee40416020d0522831e40042007b03af8020c0b4605350032843c40cd90157804280abc02e6078503ab8079c018a1243000381dd402ae0291010e80fcc07f2060701158403c194a09b5012582fe423da076f01338095404a60259012f81e2c1656007b053082efc00ca008b03cd81cb400c60cf90398818740c0200210461839a4058e06168303c05cc0eea01e7015780fe421a600c5089581d5c000e11db074981bd411560401030381bdc18f604d90371832a411860699010a804dc04be0f550595830d400f6024b0623807d40cda006508328212418d1060783ba8079c055e10d3037a810041156078503ab803140ba20239034c82ddc049a07b901338095404be0b2b003d804b4025608c300f881cb4022e06e3033682c4c19b20d66810ec055c010a02af00b981d5c03ce00c509218001c0eea021d0115806e4207e100f06528092c17f211ed01b580c7404ce0255012f81e2c0c8606070595801ec177e008b03cd81cb4059d021d81488055c010a00c5092180abc2256017303c281d5c03ce000703ba8476c043a036b034c844940dea040102e881bdc18f604d90371825c411c30ca9037741746055e00d1011d803a40426025d05958093403de05b987448159e139a06e2810ec476c0c361243004280abc227e0a6d01488055c018a112b00b98079c000e02fb01e081bd411560401010e81bdc18f604d903718247412e20f05074481bbc23360cb6810ec0a4423b6124300428055c055e113f017d80f040dea0401045580be40c360a6d0062844ac02e601e703ba808740ace04d9048e825c41e0a0e8908cd83fea043b11db09218021402ae02af089f80bec078206f5010e80be414da02910062844ac02e601e702dc82cac03de01f102c781b8c0cda113702dec1fd4124105b981488476c2486008500ab80abc227e02fb01e081bd4080208ab010e80be402e6078503ab8079c018a000703ba8083404260215092b801ec01d207cb059681f7c22ca0919034c848640dc5058f8200822ac23b606af032881e140eae000700f9807bc03e206e303368272407a2094d090583ab4103a0e5b089980b242262069881e0c0abc02e6075700f3803140eea1125080980b460d3202ed074440a4602ae00850157805cc0eae01e700628490c000e0775014880fcc07f202d107a7808ac200a100f030a818cc0db2024b05fc800d41af2025f041383dd205a303f90157805cc0f0a075700f380314000e077508ed81ab40c9e0619036b83a4c17ee073b03dc83e4c041a02670522831e416ee0c71003d82ff40106079f008a80194059f0cf9003140a4602ae0085015781d5c03ce1243000380a441e9e022b00dc840fc23da036b034a40a4602ae008500628490c055e112b00b981e140eae01e7000381dd423b606d705fb81cec0f72020d01338291418f2007b03af8020c00ca066d04248087406d60699089282ff401a210f9006981bd40dde06f7019d8103409b202cf04a680b442039021d83ba81d5c010a00c500f38001c24860bf70106801ec0f7211db030c8186c055e113f0536805cc0f0a02f9017d8495c0e3e02dd016b843d4243a0699068480bb416760e890396831c202af008500628490c055e112b089f805cc0f0a075700f38001c0eea03f701b78154c14da02f9017d844dc0ac6004f00ab81744043a022b00dc8498424c6009f03e682cb405ae07df026f822ac0802021100548096401ea1267048e80eec1656007b0128803a4103a086903cd81d4400ca008b005780a340b4e080f03a382d52043b0085092180abc227e03f7053680dbc05f2056300ab8174405f605530062844ac02e6078503ab8079c0eea11db030d8186424b6071f041382cb405ae121d068482cec146e125d0805848840dea03d101e08137c1156119d080e4055e010a02af00b981e140eae01e700628490c000e077500ab83d3c045601b9030a8027c201e1267084c4055e010a055301b780fdc248602af089f805cc0f0a075700f380314000e077508ed81ab40c9e0619036b82fdc0e7607b9087a8082c041a0211092b80084148a0c79003d8402c0146071f03bc81c9c043a058f08ea40216248600850344818bc0cfa0641030281a2c07ee036f00ab81704088a029101ec816e4061605bd02e580aac054a0c37034681a3c091e040105cd8312417a105bd82dc80c2c0612030f00ab8490c010a029102dd80f640d16044502a48170406de03f70344805cc03ca06050320819f40c5e000703ba8496421da0c9d0347816f40d1a04df04558128c09420497023d829dc2276095a82dec18bc16c20d090344805cc03ca0605030181dd40f6e0d1304818198c0e6e0849018882844104e0c5082dcc490c010a0157014881a2c088a054902e0815ec06de03f70344805cc03ca062f08ed81a140eea0c39017d81a340ad6078903db80aac133a02830492816e409b60c9d0782845cc21da112082dcc1dd40d1201e500b980aac133a0213010581edc0f12036f017d80be40c0a0641033e818bc0c7e067b000381a3c1ce60a0704ef80ddc18f20e55087680144009e09b701e7c0b8c0fba0a19016b8417206ef068f0302819040cfa062f006882b940cf208490188826dc12aa0c508148c1a2c088a054901b780fdc0d12017300f2818140c82067d03178476c0d0a000703ba81a040e7600f903dc80a44061e030901858469c1a8e0cc5062f8082c029a05cb0152830dc0d1a01cb01028052c0942068f02478170c0b7208d305e882dec12010291834081a2c088a054902e0815ec06de03f70344805cc03ca06050320819f40c5e11db03428001c0eea02fb0148843440b9602ab0152830dc0d1a068f02488123c18fe0aa7034381a0c0b7a01b1072b8055416a10291834081ee401f2073b00b981a2c04160215010b8008419a20e5700a581a34039604df05bc810bc0946068301f68056411c2068680abc02140d16036f01fb818bc16c20d09092181a2402e601e50302819040cfa060308ed81a14000e077500ab80a4406ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21d80428055c0b9203f500628490c055e112b00b981e140eae01e703ba8476c043a06d7014880dac0d321125037a825ac080204d902e881bda0523015708ed8490c010a021d036b80f640a9211370157844fc07ea0a6d02e4803142256017300f38001c05f202fb01e081bd412d6120b026c8495c0dee058f0595408760a9202af00b981e140eae) (ReplayFast.packedGroup 0 0x5230b6908f680dac064e032f03dc818240c8a0691091e82c5423e9))))
def a2 : List (Nat × Nat) := [(66,0x3841800b405482641100780248104052011), (171,0x1c20c806002d01520a004c82200e204902080d4052011), (270,0x1c20c005a02a414009904401c40a804902080d4052011), (328,0x3e01e00e106483001720b4054826412408804001e40e807103401600aa050024810406a0290120044010004), (359,0x14c06602100d805c027011002800c004), (360,0x6a026412e07902c8150092036), (443,0xfe07c83a01b00b4054828013208802080fc068018), (487,0x5d206102dc14409904b825412408a043008803c01c), (691,0x1c20dc06b835019a0a004c81800a804e), (732,0x7083701a80cd05002640f206002c815009c049), (734,0x19e0cd0578280122088), (744,0x1f00f007083701a80cd060028013207f03c81c40d006002a014009204101e00e006e030), (771,0x3e01e00e106c83341900c0054828013208803c81c40a804902080d4052011), (1136,0x1f00d606a032010007903401500a004f02480e006e008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55009b804ec035e077303d981ef41db2007b004f802841822088f0393842f41bb20cfd015c813340342049906b58017c06e7009b0680406861c4e117d00878092403aa0141817780682015b0d83007c805ac1fce023501fb8138c09460785006081d5c1e4e000703ba806c4036e01bb071383464164a0f69024c8126c1b5e0dd906b580a8401b60d6f0453802b40282007b002b8383c1d9e037308e780144009e0543004f842f407da02e5021781014097608cb0499834fa0a87016b039d84854037601b700d8803e4017a00a700a7800841352097b00e5807040312042f08f880fb419ee0ced083840dce01f2016b039d803b401ea015304d48027c0312097a80a0c03e402d600a909448334a015b073b03c2803040eae0775009b804f4027e013b009a8055400f611cf004f8028416fa002100288013c031200ad04bd8050420e101fd82718128c1fce075706b38079402e605e100fe80aac054a0d6f06d782c941c4e01b108078057c07b61149020080a4e0996043280afc3f9c0f0a00c103ab8359c1e4e000703ba8360c1d92073b0658842c400a2004f009b804ec02aa0a4d003d802841e76077d08374020e010a02bb015e83f9c23b60d67069c80fdc231e0235019680cc409c604a303c28426c0582032906f380afc063e07750041826841b06073b00b5803e4217608a706088376402be006d014980c3c228a11a68149c3f9c0f0a00c103ab83c9c000e077501498389c03620f310087804fc0276013500d782e4401d2009f005082df400420051002781ddc238a10bd00068340c05de017b00e8c07440349029387f381e140932049b08e2835ac01d200f7007a8061e0166009f0178842f202bf04e306b383f9c0f0a0d8300b581cec217608a70608837641db200f901fb8128c0182075707938001c0eea121500af8389c0362092b07648403c21620137009f804ec19f20cfb0008801ec01d2009f005081ddc015611c5003181e5419d2030f01ae842f202bf0b25024c8126c1b5e11c5057a803a4053600ed009f80a4c0042015f05df4020e010a02bb015e83f9c23b60d67069c80fdc231e0235027181e1401820757019680b0406620329015f80c7c000e077500f2805cc0106030f05c882744042600ed01048469c22b1008382f0805cc03ca04e303ba8020c1b0603db0709810ac1ade05db03db8055e18d6116e8041c178402e601e5000381dd40e7600f903dc8055c1c4e01b10495842c4042a0137009f829340a760cb3003d803a40ebe008300fb8407a02af04e3025182c941ed2049906d7837641ad601ef0068831dc19650085800381dd423b6124300428031403ce0157034481a140c5e067d03208181402e602af00dc84964227e112b00c3832d40d1a054301fa81524031e05bb020080f641316068f01b9819e4136e0a79090581f72031f062f05b083424037206890157805cc0c0a060300f380314000e0775034082fdc0e7600f903dc8082c042a02170010804cc028a09b503948063c167605cb838f8168e0eb210d482a1c055c0eea12430344805cc010a11db0342806e4018a01e701578061c196a068d08958001c24b2062f05b0834240c0a060307a781a041156040102a180fcc0d0e056f011c808fc0d1e0679063d81a0c11860215012f83d5416560c3501258311c03ea06630116821241502083502c7c0c440675056f80dc83d04049a0eb7059d4150e02ae11db0342802142486068901578001c1e9e068103ba805cc037200c500f38061c196a068d0895844fc24b2056f034780dcc0a86067901b580bea0adf11db034281a24000e0f4f0340810040c5e0b610684806e402e6060503018079c09b2091b04c5825c40d0603dd034384304021e09b706388283c0ede121482a1c18bc16c20d0900dc81a24055e0605030180dcc0cf209b701768283c0d0e0239008a83ad404990373834480abc196a068d020083a2c01a2068307a9827240d0d018780ab818bc16c20d0900428476c0d0a01b9092181a24055e017303028180c000e077502a981724030e076903b381d6412a60c71059d8087604160faa80c3c055c23b6068500428490c0d1202af0003817241e9e068103ba8031402e601e7092c80fdc227e036f017d815bc0aa6112b00dc818fc0cf6018703478136c1236091d034181774081a068704618043c042a013700d783d5418e201a50595830d400f601a1005781dbc0f5e07b500be81e6c00ca121508974055e010a01e700628490c0eea11db03ab81e1402ae0305018780c341b260c59089b8097401ea06f105e2808ac0372070501258027c1366025101b7800d404760239055180bf202af078503ab8021403ce00c509218001c0eea11db00ab818dc0c420657030f81adc0de20d430115806e41a121253038f82cec043a03f502e0817240a92037301518172c05520705038183ac412d60d8d037381b6c0a6b000d008881cec01f2044786e28008206e701b9011581d5c03ce11ed081f80dac0d39021d89218055c0c420637032b81adc1a860d09030f81d5c010a00c503c28476c0de2022b092981c7c1676082700dc8079c000e0775010e80b1c054602a9015880acc0e0a070301e081b6c0fee0c7b03738059c215a1267009b847bc013e09b3003d81a74006a002f002c80dac1bc60a9504bf819c40c560387046980dcc12de044681e0c18840c6e0657035b8350c1a12061f03ab808ac24a6071f059d806e403ce000700b5832c424ce0137012f847bc0142007b012781a7400ca00590393836fc06d60671085880dcc0a8603668163c18840c6e0657035b8350c1a12061f03ab808ac24a6071f059d806e403ce00070125829fc04aa025f001a801ec1962072d036d80a461c7a012e810ec490c02ae0621031b8195c0d6e0d4306848187c0eae0085006281e1423b606f101158494c0e3e0b3b00dc8079c000e03f701b78178c1fde100b009d832c4215a06db03738398c1b1e126880abc1d5c010a01e709218001c02e602af089f8055c07ea05c9053680874045601b9081f8422c0521) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf290259802ec09da052d085c813ec09d102b9805e8029c01660021039280bc40e960ced085e847c419ed0187809e804ec030d00ad86c183f9c1ace023501fb8001c0eea00ad01878469c01da049d08e7839641ad500ad86c1805ac07ee04e30251822b41fce0d67011a81e140182075707938001c0eea00ad0807838241d920cb108588057c1ade) (ReplayFast.packedGroup 1 0x1770d6b029480a8401b609b10544814bc1ade0503076c82bd40a4602b9004f800d4217a018900c0813c407da02f101728146c0a26051d0217813cc0166))))
def a3 : List (Nat × Nat) := [(65,0x7883841800b405482641000780248104052011), (66,0x1c20c005a02a41320880248104052011), (86,0x7c83d41e20e807083501980c806002e01680b00530290132090043021010207803801a0092041014808802200a), (93,0x4001fe0fc07d03e01e80f007603ac1d40e807383981c80e307103801b80db06d034c1a00cc064031010007b83d41e20e807083601ae0ce05c02d81680b0050026412008604202040fe07603a01c00c005902b01540a004f026812408404101e00e006a03001300900440180088030014008), (160,0x2ac0d605b826412e07602f01600ae046), (171,0x3f01f20e106682a410007d03a01c40d806802e0140078030), (175,0x1a80cc06402d012008604201d00d806802c01240820290110044014004), (195,0x2920d806b82e016c0b405002640ec07402a80f807803801b80d404c024), (199,0x7c03c01980b404801e40aa04902080d0052011), (208,0x2ac0fe07b83c81cc0d604c825c10c08403f816009e049), (232,0x15606b016c0b0057029013c08c016), (254,0x7c83c41d00e106c03501900b805a02c0152090043021010207803a01c4092041014808802200a), (270,0x171048014008e0300088030010007), (328,0x148066832014809404402140d005802a812408c008), (329,0x10007f83dc1de0e106e03601a0060), (348,0x9a83601ae0b805b028013209004201d80ac055028012408403e01c00dc06a03001300900440180088030014008), (355,0xf807803201680a404402000f207002a812407803801a80c0052011), (441,0x1a80cc06402100dc06a033011002800c004), (480,0x1fe0f807803201680a904c81e40e0055026812407803801a80c0052011), (547,0x4801a00b005002481180880300088038018008), (666,0x4801a00b0055028013c09a0490180044010007), (695,0x2aa03e019008a04001e40ec06802b81540a004901c0044014008), (711,0x7702f816e0b005782a815202e), (721,0xb8821009a0490148050010005), (741,0x5c409a0490148050010005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7d044e820bc1142047306cd80f54083e042503a480fec0baa03e70592847f4171e107d065981a52010b008301b682094000e077508ed8186c0ca206af0379818d4123e03f700d080214031206f102a48111402e60c97037a81e24133a07b701058084c04b2066d05d282f4c06220d67034c80b6c19060c72812cc1bc40c6a06f30357819440c36077500fe81a641cee0c9d072282fc203fb00bf07b8406860de606af032881394034206f1015580a940dea06f7064b811f4199e043d0637406860de604e5035781944109a0441064b81bd4055602a1066081bda031311db037980fdc0c360635032881abc123e008301b68001c0eea00850378805cc227e0187016d82b5c1906030d092c8351c1f2a00bf036b81a640fee0c0b05e781bbc0712092a80c3c476c0de2113f00b980fdc0c360635032881abc123e0619004180db4000e0d6700c380c3411b602f9017d81bbc05b202df017081f8c21120faf073481d640e6e1069068483d840dad018788ed81bc4227e017301fb8186c0c6a065103578247c0106036d000381dd401be06d707288057c133a020b00c3802fc0d3209b7073b80c2416b6108880c3c476c0de207b703ba805cc133a0789089f80fdc0c360635032881abc123e008300038259c24b20e770725844cc0d3202e103f1842240eb207370651829141eee00d3006781d7c21e1015f860a81bd201bf06f100b9818d40d5e0651030d832141a8e021501878392c19060c33017080b640dde0f0108444021623b606f301fb8186c0c6a065103578247c0106036d04128001c109a122b02208138c231e00650251811dc09020897044082bf4010a0cc104d0811c41822046b037b81b5c15ea044b04e780f9407c6073b08fc819b2010b11db037980fdc0106036d02208325c0dea078902718128c104a061b031a819440d5e091f0915801940b0a05eb03db802141ace02db05cc82b5c1906081702b6845cc06c206f7034c82e3c015700bf006882a62010b055102c282134000e077508ed844cc062e030f034c8452c18e50083800381dd423b60085018f80afc1bce02bb015e80b0421360f2706b383f9c0eae00c100418079c045601b90055834dc02e602af08078037c049609b508f68099c04aa025303b782cac00f6002107f0804f60f36008d01674037e010a02bd015d802ac1a6e0173004180abc0eea11db06b38079c057e0de701608426c03720fe70115804f41b6e00c108958001c24b20dcf07a781e140646032d019880ca4063e03f7068c8037c0b4e013b06d78136c1e0a091b04b8837641c4e08c3008780854027e0c71061a8445c0ee61195041b83c82027705a7069b80abc23b60d6700dc8079c0bf200d500888454c22be0e2706e0808e41186025f0128402ae010a02bb08ed80af41ace008300dc8079c213602c1019880ca41bce02bf0003802ac027604e7015183874117a0daf05798360c2396096101f281cec19620dd90707804d42171013b86b3806e41fce022b00f381e140182075707938001c0eea013b01ed822a4247e0af3055f8313c0496108b06b7836bc00a2004f012c8097404be028504e38028401d20777006a8340c1c1e10ad07e48376202770d6700dc83f9c045601e703c2803040eae0f27000381dd41b06016b0658842c4201e0137012f804ec02be007b0128802840f6607bd039381e7c015b07c50680402ae010a02bb08ed80af41ace008300dc83f9c045601e703c2803040eae109b019680b041bce02bf018f8001c0eea017302f0817b4055e013d08298313c2166024b05fc829fc23da03db045480c3c04aa0259012e8097c050a05ad007e806341ad6007b0050803a4177e0e0d062381cb40b1a07a10509848b406d204e1070c4020e010a02bb015e83f9c0f0a00c103ab8476c1ace109b019680b0406620de7015f8001c0eea0d3901fb8020c1a6e01e500b9802b4056e0c37015580a94056a04a106b7836bc046a0c9d0248835ac1c4e01b10807804f408020f05078383764021e0bbf009b804fc0276007b004f8028400ba0035005583d64142608c1081e8438c1e99013d87f38359c03ca017303ab8403c1b0607b900af402b6010a02bd015d8020c1a6e017300f2834e407ee0fe703c2803040eae11db06b380cb405820331019480afc063e000703ba84964227e112b068c802b401be013d06d78136c193a091b07828128c123a0d6b06ec83ca4099604cf00678060611d60e0e809ec0aec057a0d67069c804941c4e01b1069b80fdc1fce02c1006c8034401aa115f06b58327422a6091f009e808c4046a0d6f026f83012027b0d3700b983f9c0f0a0d67009e8137c1ade099d092f83604042a015180c6804aa027b087d043a834dc180a048705f48100422c211508092c0fdc02220daf026d823ba022300d9006882bec1ad500df869b805cc18f20ca3007481dbc1ade02130076804fc17d20b2b001082efc0177016106ec402b61a6e01e509238360a01070085069c80fdc057602bd07f3803040eae11db06b380c7c09f20323084d80cb40582033101948379c057e000703ba81454231e02350041807f413420d830056801b403ba01e1005d80c3c234e0cc50076835bc239e08c106d782c34238900bb86c1803e402d6073b028680fdc09c604a3045683f9c046a0785028583c9c0a0a00bb006f82c940932049b06d7835ac054202a7006d8061c1ade0f6900988376402220f3100928027c01420b7d085e8026c07da02f10680810bc016607b3020380544134d012583c2803d41dfe02b8806fc03e402d603f702718128c1fce07850713804941b5e0b0d024a8472c1ad60dd90798804f402760135004f82f34217a00df0023802ca024b0e2707f381e1405420d6f045383b641822088f0266837641e62013b00d78027c034210bc805dc13dc01f2050700b5814440e76052507f3808d40a4e03f702718128c0a660519029581e140a0205210793813bc09fa04eb0092806c4036e01bb02848145c1c4e051f027a82c941ed20499024d814c41b5e050f06ec813fc0175) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7db089980c5c0fce07eb049182204031203db02e7845241606089b08be822e40bae03fd020d8274c0baa03f080c4c020c07ee118f01b681614104a122b03f380bf406961133018580c3c0882084d055e811dc09c604a3044b81f6c15fa0481044080c5c17a607cb03ea82b24192e055100b980214000e077508ed841541266020b007680534108e) (ReplayFast.packedGroup 1 0x18981b68110407ee04e30251820942456089702c282b24109a0abd08c78120408ee05c500428476c0f96))))
def a4 : List (Nat × Nat) := [(65,0xe106002d01520990248104052011), (66,0x3841800a904c81e00d00540248104052011), (85,0x14105b01fc0ec04101b80a404c016), (86,0xee06a0330190084033011002800c004), (93,0x19c08604201bc08e00f), (111,0xf007083601a80c805c02d4132090044021c10006802a01340920410180060022008), (136,0x1f20d705c029813208604201fc08203f), (146,0x7c83a01c20d705c029813208604201e008203f), (157,0x7c83c01c20dc06402e01600a9053026412408604201fc0f2074028013009204101f80e0052008), (158,0x14c06f02100d804e022007802800c004), (168,0x2900c803401740b0055028012402a008), (175,0x3e41c20d406682d40f8054), (192,0x3b817c0a6047021810802e), (195,0x3e41e00e1064030015209904202000d00540248104052011), (196,0xf907883841800b5054826411008704001e00e20680248104052011), (208,0x1c20d806a02e016a0a904081e00a8041), (254,0xa0030010004101e00dc05e029)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7110387827ac13d209ff032d819640eea007b0060803740122009707e081d741aa6046d0505830bc108204e101a0805ec0e0e0351011980652059306e901fc80c1407ea0625031c81aec0cb60c4506848188c0e420b3b007f81d640f960775005f80b2405ce0d77051682874025e007b01cb8015c09d70b13033940b26017e06e90728822a407b603f3037d80fe4060a03f50312818e40d76065b0622834240c460721059d803fc0eea02c9016f835dc006202e103f181fa405d611af075d83d14183e070908d2822c41b42117e8164c02fc0c4a0639035d8196c188a0d09031181c841676075903e581dd4145a0a1d0097801ec072e00570773819cc1dba02c908d2413a60df60625031c81aec0cb60c4506848188c0e420b3b007f81d640eea012b061e804dc035e0d77017380b840fc602eb034f802fc00f60057033983b740e1211a5012383b840dd104cd8312818e40d76065b0622834240c460721059d803fc0e6e0759069c8213406da0825000381dd40dba0e0900b5832c420a207070807839b4026e0d77043080b9c0fce07e301a980d3c0d3e0333045881214017e0b37003d8015c0ce604cb84798318a05ef008500c480e740c4a0639035d8196c188a0d09031181c84167600ff039b81d640f960d3904268020c06da0825000381dd423b6041f01998110c0572016703748132c061e04cd00dd800a405ee0a2d0517804bc1aae0c948266c132c061a030f004280624073a11db03ba8001c0106036d069c818940c7206bb032d831141a120623039082cec0eb20825042681cdc01fe041f01998110c05720167037481f2c099a069f056e80b7c145a0a2f00118355c1ab20f57072681bea099b04cb018480c3c010a018901ce8476c0eea0007004180db41a720625031c81aec0cb60c4506848188c0e420b3b03ac82094109a0737007f8107c06660443015c805ac0dba016703e5802fc099a0add02ab82874144e007b00588250a099b00bf0374818940c7206bb032d831141a120623039082cec0e6e075903e581dd4099a0ba7050e828bc00f60d57002b846941dba06728266c02fc0dd20625031c81aec0cb60c4506848188c0e420b3b03ac81dd40fc607e907a281c24234a0be305c74132e010a018901ce8476c0eea0007004180db41a720625031c81aec0cb60c4506848188c0e420b3b03ac82094109a0737007f8107c06660443015c805ac0dba01670374805c40f960fcb064482e14145a0a1d0513828bc0e1204cb0029806ec00460b8f0097835640d3d04cb8312818e40d76065b0622834240c460721059d81d641a72084d03ba8255c1eda02e103f181a7c234a04bb805f801ea05730625031c81aec0cb60c4506848188c0e420b3b039b81f2c0936030f018680ae41fe9049b807f818940c7206bb032d83f2c187a1069053182412083f0625031c81aec0cb60c4506848188c0e420b3b03ac81f2c1a720775003281f9c1c3e0ba701fdc02fc07e30a1d003d40e760106036d01fb8110409c6118f04d08325c09460483023b81204073a03cd01adc0af405b607d304d08138c088203f7042680db4104a11db091582af400ca0897057e811c408d608f301ef80c6c1d96036101ad82a541732084102ba80d4a079b0d6f06c181e240e76016b085d40e76010603f708c7811dc06da0441064b8268409c6084d04128001c0eea07d903eb81f540fb602bb08f283304163a0e4b018b80c6415fa046b01f18470401da014d08fe82e3c06730695066281a8203130085004180db4104a077502e2816140bc2059b00c48188c0cb606bb0622818e40c4a0d39068480c8c07e605d9018281bec06720db1050780b6c1bfe0115002280f3407b608a907288173c0fee0bcf008080fc4086a0465023380e741bf603fb034f8106e173a10ae81fdc394406da0585069c836c41bfe06fb035d8196c188a06390684818940c460a0f002281c7c0b8a000702d0801741f220b8d0750820141d3d03f1845481aec0cb60c45031c834240c4a0623050780fcc0df605d902e282134000e0b1d0032835941bfa0ea1029d8002c0dd2067302298330c083a0b2e81e6c189402e605c506d8840ac02aa0135010a81bec0d76065b0622818e41a1206230507804540aa2084d000381b741c12073b007c81ee4196610b100a58300c0e0e121500fb814ec0b9a067302708229c0dd203d501e68330c111a039c819cc1aec0cb60c45031c834241a72062503118166c0b8a0173042680db4104a000703ba81c8416760759039b803fc187a09bb07f6839b4026e02e703f381f8c0d3e0333005f8119400f60057033980ce4105a0835059b80cb606a608b101a740c8e0d76065b0622818e41a120d3903128188c0b36055102f0816140b8a0173042680db4104a000703ba80c8c1b620a0f016d82e6405f20c83040b80c2c1e2e06e901ea80cb4115205cf03fb82d341b92035301f3c211c10ae0d9a8196c001c02e606bb032d831140c720d0903128188c141e0f17037480f541b6206dd007c81ee4234e0cc5062f804d40e0e01cb081581384197d0323835d8196c188a06390684834e40c4a062302a8816140b8a017301b681dd40e4207cb059d81d6401fe02b908f083fd4061e1132815cc18940d76065b0622818e41a120623039082cec0f9602df05d38320c05d210150153c06c40df5018982a8817840b8a017300428020c06da000703ba8476c07ee044102718463c192e0483024080624057602bd0799835bc07b608a903c481edc22de020b010b80a0c1d32027304918100c2052042b012cc1cf41c550189804180fdc231e0481023b80db4088204e302518325c0b0a05c500b982134010a0825000381dd423b6122b055e82b2400ca089700c4809640f9a07d3016d82e6415ae0afd06418205c0ada117301b080c2c06360cc30479845241d960a95039e838ac01da013500a682efc23fa0b8f08134096607ee036d02208325c231e055102e2805cc000e077508ed83ccc1ade03db02e781e240f6e116f06b680a0c0bb60b0e80c4c06240105) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd39032c8213406da0825000381dd423b60333021a810ec09d2016700b581ba4170a02c9034f80b9c1aee0a2d051282874144e0a2b0517804bc072e0d59077382c4c00460051002784174143209df04f18025c00d20195026e8346c15550195834f81bec0e120d170568803a40492077103c281e24093e097503834025e0ce606b9035d8275c17de) (ReplayFast.packedGroup 0 0x9781f981bec0c4a0639035d8196c188a0d09031181c84167600ff039b81d640f96))))
def a5 : List (Nat × Nat) := [(75,0x1f00f107603841b20d006683201800b5054829814009c04c821c10007803801a00b00550248104052011), (196,0xf1070830015209904001e00e20680248104052011), (300,0x110070828413208d02800c0022008), (339,0x1f00d603c01640aa049), (348,0x7c03841b00d406402e016a099044021c0f006802a81400920410180090022008), (379,0x1e20e106c030015209904382000f00680248104052011), (401,0x3e01e20e106c02d415209903c01c40d00550248104052011), (406,0x3cc1780b805a8290128034), (412,0x3f01980b604801540920360180080022008), (429,0x1f20f707903c41c80e105a82a413208604281c0092029), (462,0x1f20f1070830015209904001e00e00550248104052011), (486,0x1f80cc043021010007402a8124082011), (499,0x7603841b40bc05982c01480a104c824811808a), (504,0x4201a008803801800a404c02400a0030010005), (509,0x84034011008203701800a404c02400a0030010005), (525,0x1c20da05c02dc16a0a404e02641280920450220068018), (527,0x3e01b00b8054829c13208703c01a00aa04402080a4018008), (589,0x3e01b00d406402e016a0a004c822010807803401540a00490120030010005), (605,0x128034010406e0300148098048008), (613,0x3c81e20eb07203081600af053028811c02e), (614,0xf807883301900b5054828013208703c01a00b00550248104052011), (628,0x1f00f1070835819a0c806002e016a0b0053028013208804381e00e006802c01540a004902080a4018008), (629,0xf8067831816e099044021c0f002e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f88280c03fc0a010503807f81cdc07ee030f00298140611fe0fcb083481be2031302bb03ed81f2c0faa07d703ec80fdc012e0085004180db4000e077500b9844fc03120e51008580b1405aa030d0184849641f2a0c87005f82efc09fe099d01058084c16b6104d072a82c7c1f3a031706ac8311c210e0afb00878412a09ff07cb03eb80fdc1dea0c1507fa81a8409f702df056e40b5601060e51089f805cc057607db03e581f540fae07d901b68001c0eea02f904ab83db405be07e307348259c190e0ff5005f83e72058b054b06a34042e01060e51089f805cc057607db03e581f540fae07d901fb80db4000e07750187801541cee0e4b0641823fc05c207e3016f839a4058a010b03b781cbc0e6e0201050883e741dea02150684802fc19460bbf082580344021e127f064884a2a02170775016281f2c0faa07d703ec80b5401fe010b07ce83bd4017e0ca300688324424fd02d580b981f6c0f96072103ea81f5c0fb20007016a8187420960d09059d81d642042099d01fdc30540df902d580b981f2c0fae092b010a82664133a0769083483bd20217017303ed81f2c0faa07d703ec8001c01fe010b084383bd4133a07b70105831c40042010f039884622058b07db03e581c840faa07d703ec8001c190a0d6900d88187420960d0902d182cea03130173015d81f5407ee036d000381dd41f66111b00c4813ec190a0d6906a380fec042e01b1042580c3411b202c501eb8395c183202d500e581bf409fb08450604413ee223607d507d9805cc057607db03e581f5c0fb203f701b68001c1af207590928813cc061a111d027cc3fd409eb0861023e80b7c134904f386bc823fc1f961069036c40fee223607d507d9805cc0f720c8506b48351c04160215010b806c4061a08d9001282efc02960159037240626223607d507d9805cc057607db03e581f5c0fb203f701b68001c0eea030f07258320c11fe02e1016c80b7c03120d79036c81d6420d10189888d81f541f66017303ed81f5c0fb20c8506b48085c03620e57060c8072c0dfa04df00bdc11f42531009780428020c06da0825000381dd4109a018901ce8188c0cb606bb0622818e40c4a0d3906848025c1b620a0f016d813b407f603f301fa80fe40df601150097804dc027e0135003380f6c11520e5103fb82f3c07620427034f805ec0dd201a506f18030c0a82005304ca807560eca076b00d7c445400f501a586e4818940c72077505a68203c108e0b9d041581d5c018212390339405ee07f603f901fa8001c01060825004280624073a0d39004b836c405b604ed031c81aec0cb60c450684818940c460a0f01f981bec022a012f009a804fc06da077500b3805ec172e0e2302a081dac1bfe00e30022801a41d41017b8041802140312039d004b80fec07ea03f901f981bec00ce0e510003820941a720db1016d813b40c7206bb032d831141a12062503118283c022a012f00d7804fc13ae0bef0388819640d72084d01b681dd400a600510027837fc20ba00450750801a400ca00590199819cc05920edd03c481c2401d201d500658069402f60c2e8213c020c010a006704548001c104a0d3906d880b6c09da0639035d8196c188a0d0903128188c141e01150097804fc026e036d03ba802fc00ba0edf003d837f41d420765000581ba4240603cb85a4819ca076308a901ed8001c0e76016b02a580ec421620c03090a814e40ce606e9022982d24083a03ca8033c001c104a0d3906d880b6c09da0639035d8196c188a0d0903128188c141e01150097804d40272084d01b681dd423b606dd0704805ac1eca07070029813841bfe004502138019c00d207270907810ec24190427831c81aec0cb60c450684818940c460a0f090083a840dd103fb8041802140312039d004b836c405b60639035d8196c188a0d0903128188c141e0d39042680db4104a000703ba8320c07f6030d018480c2c09de095d01ed822a40fee042703b381dac0e76045d034f812240dd20dc905a68366c108e0b9d041580304172206730078848e209130167078b411760eea00bf002e82f8c18e50427804280624073a009706d88020c06da02db069c8320c07f6030d027781fdc115203db0312818e4109a082500038122406420af30235811bc157e070702138224c0e120789057a813cc09ea03bd034f8226c06221213027c811720913008500c480e74012e008301b6836c405b60d39064180fec061a04ef031c818940d76065b03fb82f3c070e08a901ed80c2c06120c4506848188c141e084d04128476c066602c903c4813cc09ea069f027d8059c0dd20dc905a68366c108e0b9d01a0839bc10a6023102cf848d4091104fb83fb822a412ba030d016d818e40d76065b0622834240c4a0623000381dd41c460f17007681ba4172204f986e4813de173a0d9a827ac13cc010a018901ce8025c1b62008301b680b6c1a720c8301fd80c3409de07f7045480f6c104a095d018580c240c7206bb032d831141a12062503118283c109a000703ba801741dbe0c730750803b40dd2002306e482d3400160d9b0423820ac0ce504f3804182094010a018901ce8025c1b620d3901b680b6c190603fb0186813bc12ba0625000381dd402d6057f05c483d24173201350278c1a7c05da102a8277c18e40d76065b0622834240c4a06230507836c4109a000703ba81b7402d60cc505c481c1c01320135091282efc204a072d0900413b6126a00f907ad82a5207f7008301b6802140312039d004b836c405b60d390641818e40d76065b0622834240c4a062305078001c0eea11db081680be40b0600c302a0815ec199206dd03fb82f3c0202019504ca81e2405ef0caf038340656000e00f1009f80654025e0767092540b260cb60eab03834065601da013f001181ca4025d0097804280624073a0639035d8196c188a0d09069c818940c46008301b68001c0eea072103e582cec0eb20737007f80bdc060a0097003281f9c1c3e0d7701fd4025e0106008500c480e7405ee03f5018280fe4099a0e51045480f6c012d) (ReplayFast.packedGroup 2 0x2bb03e580db40eea0fcb051382e3c01c6069d0061826da0a13073703ac80fdc0eea030f073b83f2c0d3a0a270283c02fc2259050383ea81c840c3e07d703ed81f641a860d09059d81cdc0eb202bb03e580fdc06da000703ba8140c0a0e030d02a0814020a0f07d503908187c0fae07db03ec8350c1a120b3b03e583fd41c9e0ba700d88141605d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb3b007f81cdc0eb202bb03e58001c0eea0a270517828b4117e0b8f001182f2c1716069d07ab835641c9a06f88285c1f540e42061f03eb81f6c0fb20d43068482cec0eb2) (ReplayFast.packedGroup 0 0x50f88bf8015c0ce20849048982a3a0a1b07d503908187c0fae07db03ec8350c1a12))))
def a6 : List (Nat × Nat) := [(51,0x3e01e20e1066032016a0a904c82180f007003401600ae0550248104052011), (75,0x7883841800a904c82000f00680248104052011), (133,0x1f20f007083341900c0054826410e08003881a00aa04902080a4042011), (189,0x8003f41f20dc06c03081700b5054828813c09c04902280f8078), (196,0x3e41c20c806002a413208704001e00e20680248104052011), (202,0x14106402400d005802481100700300148080022007), (210,0x4a01f00ec070834019e0cd05c02dc16a0b0052027813809404601e00d004c02080a4010007), (215,0x12808802400d003801800a40480200088030010007), (234,0x94044012006801e80e00600290100044010007), (354,0x3c019a0a904001c40d004d0148080022008), (356,0x1f00f1074838419a0b505482140f8078), (362,0x1e00e106c03341800a9050026410e08003881a00aa04902080a4040011), (379,0xf807883841b00cd05001f00f0060), (472,0x8803e01e20e106c83341900c505481e00e006802c015409a04901800a4022007), (485,0x10007c03c41d80e106781e00e002e), (509,0x3e41c20d606682d40f8056), (531,0x1f00f107083201800a904c82180f007003401600ae04902080dc052011), (558,0x30010006802080f006e0290120080010007), (580,0xaa80c804802280d005502781240600200088028010007), (630,0xf8052025011008503c0154092045), (631,0x7c03c41c20cc054824010c07803801a00aa04902080a4040011), (632,0x5201f00c804c825c11408604281e00d0055028012406c011), (633,0x7c83601980c806102e016a0a2050026412408a04402100d005502801300920440120060018008), (634,0x3f41f20b50548264068015), (635,0x7083681700b705a829014209904a0248114034), (636,0x7e83e416a0a904c824010805502801240680300120080022005), (637,0x6c02dc16a099044021c030015), (638,0x3f41f20e106e02d411a07c), (639,0x3e41c20cd05a826412008804381f00aa050026012406c0300120080030011), (640,0x7c83c01b00c806102e016a0a2050026412408a04402100e006802a814009202400c0030010005), (641,0x7c83c01c20c805a82a413208703801a00aa0500248104052011), (642,0x1e009904b821c0e0056), (643,0x14006002000fe04101e00dc060029), (644,0xf907803841840c005c02d4144099049022811008404001fc0e005502201040780290108044010005), (645,0x3c01b00c005a82a414009904382000fe07002a811008203c0148080018008), (646,0x78033c1900c0054826412008704001fc0fa07003401540920410148080028011), (647,0x1fc0f907a83c019e0c206002d816a0a9053028813c08e04001fc0e005702080f807803801b80c0052016)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3d07c98403c1cda0215009f835dc0dba113904cc82cac05ce07e7017081f8c0fd20e51038381db4137e069f082e821840ce600bf01a98212401d200d305a18215c0679010d804b802140106036d041280fdc021a01250160815ec0a92027f069b80b6c12ba0c83016a409fe07ee008301b680494088a0c9702bd80b041592054900868025c010a0825000381dd402e6027f016d8257417320ad7064183e8c22d60cc5040b815ac24b207890109845cc017e00e7034a80e9415cd027f80b980fdc0106036d009281114192e02c100868025c104a077506b781e24133a0213013f831cc1ad60c9d072180e9606220ba4813fc0fdc024a02c10222804340106036d064b835bc010a0775004b805cc133a0217084e80f64036e0e51014181e240f6e09250793815ec1592005100278392c20ba056b013f817fc100605fd078e845cc1b5d027f804281dd4012e0173008680fdc0106036d009281114192e0d6f04ce80b041906055b01228392c009e005101878085c213a03d900db80a0c0f1207b70492815ec1592054902e0820940a2207dd064e8208422a60daf05d283c3a048b0007039b8143a036f0865043380e92024b010d01fb8025c010a008301b682094000e07750092818dc0c4206b5032a8195c0c3e06b705c0834dc1a86091f038880b6c1a120c830507806dc17320ad7040b849c4061a030b05e2812240e0a06e7016a83bbc0fee03d103c482f3c02020245073080bb4199206f905a680454025e013f013f82e4401ce0b9d057c8035c01960d9b0830837240ee60b0e8122c020c1dde078901e881fdc178a0705018580c3406da03f70310818dc0cae06b7048f80b6c1906061f032a81ad4104a000703ba81a74017e0f4906398117400ba00d105a6803dc01da027d03b481d9c0eb607570059802e415f20a65001182b540f8a024507ec82c3c138e0009024cc0734241102d5800381dd40db60cc505c484514188101b7816d81adc0cae0621031b8001c0eea00c302a0815d403760ad5066481c0c0db6078903fb82654179e0163808080652024b010d01fb8025c010a008301b68001c0eea0173089f8058c063e02bf06f380af40662109b07938325c1ade078904ce81edc04160213010a8085c05060bbf084e824941ca20125048182c7c16b60e55063981ce40e52074d06b583c4403130c9d06d7404960eea017304ce8085c213a0007010a82efc0f6e0789079380fdc061e005100278346420ba012506b5832741b5e0f1f0724824ac1c4e02ed024c83a541e390125802a80c3c07ee0775005f831e401a2012506d78389c1922010f06ec4058e012e113f00b98043407ee0085004180db4000e0775056480b5402c607d103e681f4c05b60b99056b8205c061a030b092c8351c1f2a00c1005f82efc15aa018903fb82f3c0202092b00db8082c133a045f835080a76181606fc80dbc353c163e0f970394834241f020c0b08254062602e606130671845ac1a120fb080b1c0b540106036d01fb8025c227e0ac900b980434010a0825000381dd423b60189077c845bc058a078901058084c042a02830073831cc17220bbf06b58311c053a030d0184838ac16b60b1f039e81ca41b6a016304108208c11ae115280b1c433c1df207b70728805cc0fba01b7043d83c8402c60dd700878004c02c20839041f837c408be0fd0814ec35ac188e0ef903db81e241ca2036d01fb82b2402e6082504ab837d405c602ef071383ee4021e01b704108208c22a6093901b3406de1bb203d1077c81f741b8210a104a280ff417d5018981fb8360c190a0d6906a38085c053a01b100db80c34031102d5804180db407ee0097089f82b2402e6010d00428001c0eea030f002a80144009e0e4b064182b5c05b20f27082e80b541df2116f03c481edc04260215014182efc0a2a05ff040582024100605fd030683ee414320e2704ef8337405e209e306b583ea41e2600bf00fe81c441bb20c7908aa82fbc22ba032108b9827ba0a2b000700b982efc07ee0ad7077c81edc0f120f270867814441bea0e2700d880454125601130087803f41bb20be904928324413760daf06ea809b41a12051303ee821ec0c8e060b043a821f420d505138391817ec1e21051183ba835ac0a2200bf063c4144607ee0d6b049e803441b5e04db078283a6c1239050f807f8142a05ab03f7018782b5c00aa0d830642835a4042e029d00d880626213a0e2707918410a021b03f7004b802140106036d04128001c0eea07d903eb81f540e4207cb03ed80aec0312057b02c981524088a0c9705e9804340c3e0d430381819c41a120789059d81d640e6e00ff016a839440b7603d9027f8144406120bc503828035401ce00ed051382e5c179602df05d381b9c15ba11af0563815ac0fce050f037c414460faa0721030f81f5c0fb607d906a183424167607cb05b183f2c0d3a0a270639413fe0e6e075901fb80c3c1cee0fcb034e8289c03f902d5807f81cdc0c3e06db066283344061e0fcb07c5404360106036d041280aec088a0bd302a4815ec0fb607cb03ea81f5c0fb203f7000381dd402e605110728816ec07b2010d016a8321c12ce0309005f813fc133a020b05ad82c7c11f60f9d094580c5c1bb5010d804180db4104a02bb022282f4c0af607db03e581f540fae07d901fb80c3c1cee0e4b06418401c05c207e902ad80e94021a0515039b8144a0a2b07db03e581f540fae07d903ba83e741dea00bf03c481edc18f200cf084b819bc0c020d0907c84144e02e6000703ba81d640a160a2704cc826740eda06a100fe819d20a23017302a480aec0f9607d503eb8001c0eea0fb3088d8447422d60c83010b8156c0a160d79060c84a1a0a170759050d40626057607db03e581c840faa07d703ec80fdc012e0085004180db4104a000700c48187c1a860d09059d81cdc01fe050300b88059c02d60175037381b6c1cc60eef072881c140f120509028580c340612050d016f800c4174e11af093881f9c0fc602e9037c83e140a1f070503ed81f640eea069d005f803440a1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f5020f8392c1cb60fcb03f181fa40d3e0a2d01228289c017e01330868826641656010f036e81db40b8606e90074826f4155d01258042804340c7206bb032d8020c06da00970380844fc0c4a0d390187830cc0df601b10028831141a1206230508803fc0e6e075906d881ae413ae0bef038881c3c13d609e904ff805cc0cb20825000381dd41376) (ReplayFast.packedGroup 1 0x10f8086818e40d76065b0622834240c4606250508803fc0e6e075906d88025c0e02113f00b9834e40106036d000381dd4061e0c33037d806c4024a))))
def a7 : List (Nat × Nat) := [(134,0x7c83841800a904c82000f00680248104052011), (135,0x1c20c0054826410808003c01a00aa04902080a4042011), (177,0x2820c806282400d005802a81240700300148080022007), (196,0xf9074038416e09904302100fc078), (219,0x1d00d80680324186088), (290,0xb882100aa0490148050022005), (334,0xfc07c82dc13209404401f00ac018), (362,0x3e41e00cc060024010a08003801540920410148080030011), (466,0x3a01700b705782a4148088), (559,0xfc07c826412808803e015806c018), (588,0x17c07e02000fe07d03901980c805d02d015408403c01d008803c00a), (639,0xf907803841840c005c02d4144099049022811008404001c00aa04402080f005e0290108044010005), (645,0xb8821008802900a0030010005), (647,0x171042015409202900a0030010005), (649,0xa303f81f40f604200f007000c004), (650,0x17c0a403e41e00e106683201800b50500270132097049022811008604001c40d006002a812408202900f0070030011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc450684834e40c4a062301b682094000e077506d8828440eb20737007f806c407ea030501fc826ec201a0e6d0807804dc1aee0353017381f9c05c207e3034f802fc00f60057033982124150a0839041b8215c1dc901b1831c81aec0cb60c4506848188c0c4a0a11007f81cdc0eb20db103838218402e60d3901b68001c0eea11db019180ae40af6054900d880c3c0612030b071583fd411a6013500a680b7c12b60ac7036e81bec0f72052107d283ba203630639035d8196c188a0d0903118189414220c7f07e5825ac0dd210f3036e40436012e0085004180db409ca010d015e806c406b600db02bd806ea01b703f7016d8320c000e0775017c80c34178a070501508036c1dde0c410460838840db5035b83e580fdc06da044108c78128c08ee048101ad4135e05420cc5037081b6c109a04410660406ee06da03f7015e80b6c190607d3038f81f340f9e07d102728001c0eea058302a0815d415aa01bb04d08187c1a860703068480a8416760489022cc1c141cc606e680ddc1504000e077501b680af405b60c8300dd833240fa607d1036d814a4109a04410150833040dc101b180418043405b602bd03e581f3c07ee009701b6806c40af60593022280be41bfe0ad5061b80c240ad6093908a6406c6012e02b5015280aac02e6008301b680fdc021a02bd016d8320c0fa607cb03e681f3c0fa204e5004282094000e077500d8839440fee0c15060b82f3c1d520e7b03138333c1e0a0387068481164061a0489078a81baa08b307cf016d81f340fa607d103fb82f3c020207cb060a83aa4057a03f701b68001c15ae0c910746815041fb606ea80d8c020c012e010d028c80a940556017301b680fdc057a02db064181f4c0f9607cd03e781f4409ca008504128001c0eea0529017c837fc061a03090185806c4192e047d056a810dc0eae00c1078d8397c11be06a280d8c0a9405560173027280fdc229a0ea9073d8189c0dbe0ccf068481ee41992048907d8806c40dd60205037e8103c08b202f102488135c22e604a7021e82ef20a53000702a0815d403760ad50293c33240dbd0519816d80af40f9607cf01fb80db408820585064b80be41bfe114d0184815b422e5010d81fb8025c010a008301b68001c021a0527015d814620a4f0d37022082684192e0d8306b7805ac19a202a100aa836bc23960b2506ec8389c0a4301b105a84146609ca03f701b682094000e07d903eb81f540fb6051f028c815ec088a0c97025182f4c0b8e0521030f8350c0e060671068480a841422070503ac81cdc01fe0bc5064e82f741f96069d0938828840a4b00bf0291c015c15dd052181ef814720a3f04e500b88059c02d60175028e81b9c0db60e63086b83bba0a3b07db03ec80fdc104a084d02208463c2456046b023b80c6415f9051983ed81f540fae07d9027280fdc06da0825000381dd40a06084d02208463c245609a108f28325c19820477018c8392c15fa046b01f184704026a014d05df847f40f1a02a106ae81d640a39010d81fb8025c0106036d01558043405760331064b835ba021b0097015a80aac02e604e501fb8020c06da0825000381dd4021a054902228325c186e114d06b783a9c09260bd303ac81cdc0d420675005f8015c2282007b0375802041c560c7e8086c025c056a02a50155805cc09ca03f700428020c06da000703ba8043402b60d6f077c836bc10c2047d06c18129c01f207b902488389c12560f2500aa80c341cae01cb078c4056e0556017301fb80db4000e077503ec81f5c0faa07db028c8056c182a0ea703ac81cdc0a3a030d02a080e620a3b0ea7072783fd403620ba7028bc0ba40df90399807f83f2c11fe10a280adc14640faa0173000381dd41f66111b01cc8056c0a8201bb047b40e66223607d507d980a9402e603f701b680c2406160c210715804d412560bbf028b805ee05d2039904cf4056e223607d507d9814640fb607d703ec80ad405560173027280fdc06da000703ba823fc05f2095701ae80b6405c207b9028b80854026a01550102800941cae014b00e58056c16f2017b0375414660fb607d503eb81f640556017301fb80db4061e00530641823fc05be0519060a83a9c0dfa0759007f8146e0362100c828cc0fdc1c9602e101b68320c05be02d903ec81f6c0faa07d7002980c3c11fe02ab00b981394000e0fb3088d80d740a2e0155072b8072c02f60ea703ac828b202f707db03ea81f5c0fb2017a828bc1f6c0faa07d703ec80a94055601730272824ac20c606fd0667813ce11a6047d094a413c602e60215009a80554021e002081aec1f541f6607db03eb81f641af2075902794043e02e607b9072b8052c040a01cb00ad844d41801010d804b80aac02e603f700428020c06da082500038110424560c97061b845341ade0491075381f9c0dfa0759039b803fc174e1068804bc021401060825004b804340e020d39089f8043c034a035d02a48257420e9035d804180214012e010d0380844fc021e01a50412834e405b604ed0312818e40d76065b0622834240c46071f059d80db41bfe017300038476c06ba102d0903835a41f2a0e67036e8003c1cd1035d83e581c0402e60625000381dd4061a125907ca802fc09e101a58412834e405b604ed0312818e40d76065b0622834240c46071f059d80db41bfe07cb0380805cc000e077508ed80c3c19060c33081680fd40df6102b06b480454042a0137009a81b7418e20f3f0595839440fee077303b481dbc0e0e04010430809fc0d3e0de3028b8212c0a8a03dd02a78069406a60b9d01de81ba406ba03570407821a403de0b3103844145e0e020d69036e805cc0c4a063906e880084242a0673000781ba41092031105948144607a20f82813fc1dd4017e111e8087c04340c7206bb032d831141a1200970380844fc02e60d3903128188c010a0083000381dd423b60db1050881d64021e027f01fa8152412ce0ff5005f80b7c15ba069e813fc1c0402e60d3901b680ae4060a03f90727826ec1f260e67036e80496002a0e688087c043c0109) (ReplayFast.packedGroup 3 0xc8e122a0485023c83bb41bc208370102c0c54150901bb8412834e40e1201b1016d813b40e0e0861080b805cc0c4a0639035d8196c06da000703ba80c8c190601bb02bd8164c0a92095d017c8245406a606dd0184811e40b1607b905c48317c11a6020b00e5808141ed604c302e1810e4107e0333044b83e8409a901bb8412834e405b604ed0312818e40d76065b0622834240c46071f059d81c1c10c2101700b980db4000e11db00dd80c34061208d305d98256c1d9606dd054a81ee418be08450768406ee0c7206bb032d831141a120d3903128188c000e11db081680be40a820489066481ba4123606dc80d8c1c1c10c20173031c81aec0cb6))
def a8 : List (Nat × Nat) := [(75,0x3841800a904c82000f00680248104052011), (109,0x7c83c01c20c005c02d413208804282040e004902080a4030011), (134,0x3e41c20c005482640f00680248104052011), (135,0x2e014c08003c01c20d8066032014009003f01c40d006002a8134092044018004401e00c), (146,0x7083341520a0048822002200f), (173,0x3e41e00e106402d4152099044021c10808103c01c40d00550248104052011), (189,0xff07c83841b00d704c821c0ac047), (210,0xf8078038416a0a904c821410007803401540920410148084030011), (216,0x2000ff07c038416a0a904c82100f807803881a00c00550248104052011), (221,0x2000f8070836016a0a904c81f80f807803881a00c00550248104052011), (258,0x7f839c1600af05502a411c02e), (319,0x9401a00820370148090010007), (401,0x4001fe0fd06e03501980c805e02e016a0b005782a4148099047022010a07c026812406802e), (429,0x8003e41e20e105a82a413208503c01c0092029), (430,0x7c83601980c805c02d4140099044021c10806802a81400980490148060018008), (460,0x7e03e41b00c806102e016a0a2050026412408a04402100f806802a814009202400c0030010005), (556,0xf9078038419a09903f01c00c004e), (619,0x10007c83601980c205c02d41520a204802040fa07803801540920410180080022008), (632,0x14908003c01c20d8066032014009003f01c40d006002a81340920440180044018008), (633,0x10007f83f41f20e607083601840b805a828813c09c04902280f8078), (648,0x7e83b01c20cf06682e813c09c049023011404c), (651,0x1f809904b821c0f8056), (653,0x3200d005702a81400920440120050022005), (654,0x8003e41e20e106802d4152099044021c0f0070), (655,0x1f20e105a82a413208804382040f00700288124082011), (656,0x148034015c0aa0500278134092008), (657,0x13605b01d808203801b80bc052016), (658,0x9b02d80ec04101b80bc052016), (659,0xfc066032012007c03401600aa0490180080022008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8098c1c040d76065b03838138410c208a7076c82bcc112604210059c38a414d1000f801c818940c7206bb032d831141a12062303ba8001c01060067003b801b403ca0073003f8476c0de60085038f82cec009603f3037d8045407f2030501fa820941a7202db027681f2c06da0701042680ccc0f1200eb03fb822f407b608a90211811bc026200b302a08152c1cd20dff01de8003c103203c5019a80b2a026307010426822f409ba0625031c81aec0cb60c4506848188c0e3e0b3b008a81f2c1a72036d0029837fc008a02a100988059c003206e9051a83f241a2e00e88150c1c04027e0a390074800341a2e01e187e481ba203bb016b03df839c201d706dd0902805ac1305004b80418209423b600390379834e40eea00070033801dc00da01e50039801fc010a02db0276818940c7206bb032d831141a120623038f82cec0f960701042680db4190602ab00758139c117a06dd00b58331417120707004c804d4244a12010374847241fb60f31002583b7c0df60f7906ff403ae0106036d001c834e40eea00070033801dc00da01e50039801fc23b606f3004280b6c05560c830412813b40c4a0639035d8196c188a0d09031181c7c167607cb038082134066600b303838138410c208a7091282bcc117a0c1101f281b740dd20b8908ec83f6c01da004b076f82e441726069e8059c18e40d76065b0622834240e020625031181e2401c600ed00a982e5c240a06e908e583f241a2e0ebf03394021606da0825069c81c04109a0333031c81aec0cb60c450684818940c460db105088387c17a607e7039b803fc0ce600cf005980fcc07ea0305037d83fb4144a0a270518828b4010a1203045e81b74240a016b038383cc4114e00b9860881ba2010b0673004281c0201670673031c81aec0cb60c4506848188c0c4a0a11039b81c041c960ba705128289c01d6008583b081e24012a070707e083b6200730067003f807940106036d000381dd423b603f7064b800e4034204e50251802140fa207cf03e681c7c0f9607d3015e80b6c012e0c8301558187c1a860703026b83424055a02a1059d81c1409260bc5078281a7406060edf08b94021600ce007f00f28020c06da0007004280afc057602c107ee834da010b008301b680fdc00ce007f001c81394094611db00d08325c00e601e50036801dc104a000703ba802140c6e0621032b8187c0d6e0d3706a181c0c17a60d0903c480a840ce20a11038281cdc01fe049305e2812540d3a0fcb00678289c144200eb005980bac1c95008582728476c06da03f700d08325c0eea084d04d0846a4010a02ad005c80c3407c60cd50155823140a9a0123840a81022017302a10426846a413420825091580db407ee04e502518476c0342000703ba8048c061e00530725802e41b2a113301b08200c0c5a10e306b54048e198a06a9026b402e6109a11a90412848ac07ee036d000380c3c00a60d95089981f741e6603df00db4021609ca03f701b6835bc0c5206bf031d81af41aba051f08f2814741c960ba701f183fd2007303f70033801fc0106036d064b8078403ba01e50036801dc000e077508ed802140fa207cf03e681c7c0f9607d3015e80b6c190602ab004b81bc40d6a0655030f8350c0e060d0903c482cec01c600ed013e82e24172e06db0373839440fee03d1015a81c14021a0123005c80c24169a02b9093881c9417320023001c80b260ede0739069340ae60e0a00f70412828d400160671042482e941f120315018882e2c11fa069d015bc415c094900b980f28020c06da02bd01fb80b6c0556077506418001c00ee00e3007682e240db607cd030f81f3c0fa607d106a183424172e06e7015a81c1407a207f70728803dc0e3e0b3b03e5801fc00da0825056b80c0c0aea0049051a8002c0ce20ba5018882e2c0d3a117f005c81be40ae602e505a680d4a056b02bd01fb82f141cc60583056b406ee10920f89047a82e92021b07890071809f401da0d85058f827440e72000906934025e09c6035a8042c0fdc00ce007f004180db4192e007300f2801b400ee0825000381dd423b6008501ce818dc0c420657030f81adc1a6e0d4303818247c17a60d0903c4819c414220737007f813fc01c60a27016f83f2c00520ba705e282b7405d202eb038281a7422fe06f88042c0fdc06da0825030d819440d5e063503788359c123e04e309158268423ca051d05e980c5c0dae0e4b01f183ddc1da9006780418001c010a009700868188c0cb606bb0622818e40c4a0d09007081c04109a04e700dd81c7c0f960b3b015a80fcc07ea03f9037d8109c00ce069f045e80f6c11520321021d80b2408da02a1038483b74089e0a93033981ba41a360059002283a82056b0625031c81aec0cb60c4506848188c0e3e0b3b016d81f2c01c207010273821341a72036d04128001c0eea0c830155813bc117a03db045480b2408da02a1038482574089e0489037440aae061a02a582a080be20377009700868020c010a00e103808139c109a0639035d8196c188a0d09069c818940c46036d0003836c41422073700dd80fcc07ea030501fc81334117a03db045480c84086a043b0236813a41dd6016701508484203770639035d8196c188a0d09031181894142200ff039b81d641b6200e103808139c109a0d3901b68001c0eea11db020f846ec15e202b9021a810ec02ce016b00ba81ba40dba0eeb045480a8408da01b1822781c2201c30639035d8196c188a0d09069c818940c46036d000381dd423b60173015b80aac054a02b5038381c2410c201b1038f81f2c05b61017059d806ec07e603f5018280fe420560137009a8055401c2040104ad831ec095a08d30374825a4001a042d01ee82c7c0042005303b38378c04fe069e8070c0aac0e0e0861015281c24056e0173069c81aec06da06dd072b8072c01c20545056982454064708870765403860dba073b0312818e40d76065b0622834240c46071f059d81c1c10c20d3901b682094000e0775066480084180600e1000781c9c0ce6007b042481d5c0645) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x173092c82b5c030e0f4f01b68154c16a60c8302b180b641c96004f002882b240bc609ad0818808540506024506bc8042c0a29000f804180db4104a000703ba8476c00ce007700368079400e6007f001c8188c0cb606bb0622818e40c4a0d39037981c041a12084d0199802140e3e02db059d813b4009603f301fa80fe40df601150098803ac23ce) (ReplayFast.packedGroup 1 0x3985a98496415ae018707a7800e40096010b077c4012e15ae000706c18446c06b90039800780abc0b92000702f68079c0b0e03f7004181dd4018a))))
def a9 : List (Nat × Nat) := [(7,0xe106002a41320780248104052011), (28,0xf907803841b00c806002e016a0a904c824011008003c81c40d005002481040700300148060022008), (75,0x3e41e20e105a82a413208503c01c0092029), (89,0x4001fa0ef07603981b80c205e02d414407c), (92,0x10007c03c41d80e805801e00e004e), (112,0x1f00e105a82a413208103c01c40d00550248104052011), (117,0x7c033019007d03c01600aa0490230110022008), (134,0x7e030012008003f81f40cc06402a814008404101c00c00440200088028010007), (145,0x3f01ba0da06a033012a05c), (152,0x1f00e8070836416a0b005381f00f0070), (216,0x1f00f1077833c0fc078), (221,0x1ee0f2074039019a0c205e02e015e0a90520288118088), (238,0x1f80c804001f40f405802a813409204602200f0022008), (240,0xf807883a019a0b005781e00e004e), (338,0x1b00b805482801320940488220052011), (341,0x1c20d805c02a41320940488220052011), (347,0x4d81fc0f907a03a01cc0d805c02d80f003e01c00dc04c016), (356,0x5f01f808003f81f40cc06402a810807802200f004401a00a), (401,0x3d41a80cc0640314184049)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65018b8019c07c609cf07bb83b5a0543004b08ed8359c109a003900078079c018a008301b68001c0eea02b9072880f6c115202b503ac81cdc0542017100b381b8c05aa0af1021d80d1c0dde02e907ab8392c23220d5681a3c0aa40f12084d00da80d1c1756025d05fe809340d320241011c80e3e05ce0a6b037b8307c06b704dd023640d1e061e0e5b064481a6422d206f6816ac003c03ce00c500418001c0eea006503f3801ec1c960bf48150c1cdc0eb2078908ed818d40d5e0651030d800e4001e01e700628020c06da0825000381dd405420443019a80b540dde02e906198392c0a82096505e440cd6061e1191071540b560e6e03db042680b54175600ed071c82d6a05ab02a903c4801541cb60699065482ff40dc6025d0644803a4059700d1037b40ae6001e02a908ed8359c007201e700628020c06da0825000381b5c02d602b9015a80c2c05b2085f07e28320c055609c3062a40ae623b606d700b58359c2236078900258003c03ce00c5004180db4104a000703ba81d6401f602a1022180ae40dde02e9072582eac058700ed051382d6c05be02aa815cc03ec02d6000f015481e24007201e700628001c0eea11db04958460c027e0135034c82654234e09b68150c2134018a077505e980ccc00ca0317090b801ea009711db06b3818d40d5e0651030d821340072000f00f38020c06da0825000381dd402e602af02f08012c060a03f9074980a841ca208a9015a81cdc057206f502708218408020f5104ad8381c1f9a04bf037b812140bd204790691837cc04a6066d0189843dc11e60336815cc0abc109a01e7006281e2401020321023280ae2056b06ad0357827c413d209ff06b3818d40c32064f030d82844212602b5068440ae60f6e078902a881714055e017300f380314000e0775039b80ae40b4202c3064c81694170e05eb01268094c04be002100968230c1ab206e28161c1cdc0eb200f1090d801ea0573073703ac81edc0f1205510157805cc109a01e700628001c0eea069905fe8094c04ba0a470010832640ebe053b055782b841eed02a182c281714055e0173035681abc13e209e904ff8359c0c6a06190327819440c3600c501b681b5c03ca0a11068480a841aba02ad084980ad60e7e02508156c21840b36058501b6820940ffe02d9018080d3c06a602e7023c81634068d02a182cd815440b8a02af00b9818d403ce00c501b682094000e077502f880a84232210548150c1b5c0c6a0619032781ab400a2004f08cb8089c04a202d9042f80d3a04a306ad0357827c413d209ff032781944212611e908444079603ce000703ac8460c20a206990085c0b7c19b5008185e980ccc0cda0317034c83dcc17f9004b82c28476c1ace06350357819440c36084d004180db4104a0f03002581bd409c208610453802041ca2040104ad812fc1f9e048501998402414ed008188ed8012c0dea08a700418218409c205850781815440b8a000f0157805cc0c6a06af03288186c109a003900f38031406da000703ba81b5c0f72010b082a83b5404160081007681694041200e300fb81d9400f60065004582bc40cda033b0476820ac06160fde8085c3c0c0c6a06af03288186c06da030f06418396c186602d9034c81bbc230610888025c020c0b0a0f0302a8805cc001e00c503ba8476c0096010b072882eac1e7210888085c21340106036d00b98003c055e058502a881e2400960e51008582bc40876043503db817840b8a11db031a81abc0ca2061b001c8079c018a000703ba80c3c1c960e5b07e2830cc05c207e3034c81bbc21120ca9076181d640e6e06e301338094c1912112701044042e010611db03f3844cc062e0e4b018481a641e9610888025c17c40f12055102c28003c055e01730426803140106036d000381dd423b6111b036b8012c15e2046702348042c02771191000f4042e0bc2036d08ed80c3c19060f35046280b6401b705db02044012e000e11db089980c5c1e920698801cc003c03ce00c5004180db4000e077508ed80fdc0b0e05e302a9817240072031f06f380ca4057602bd01988426c1ace0f2700dc8012c1a6e0173015783d3c12ce125906c180144009e0d19077c836dc0f1209ad02fb8088c0f6e0ca3010a80a0c168e0925009d82e840ef6127f068183244216d004b88ed8359c0b3a03f701b6820940bda123f027183bec02160e1c801cc020c001e059d02e48154c0b0e03f700f38031406da077508ed82b240072004b03e881f340e3e07d3016d8320c03ca06f1030f8350c01b60c4100dc8342405aa0bab059d81fdc032a05af05e7407960106036d01fb8012c05b60c8300078167415aa071f03e6800e40b0e0ac902e48154c03ce00c504128001c0eea11db091f81104030e01b906648184c19c61099036f83424091211b3036a4061e0dae11a3037a4012e0072008301b680fdc001e05870564817240aa605e300f380314000e077508ed8012c0de20621032b8187c0d6e0d43069b806e41a12050305088059c02d600ff037381b6c1cc60eef038281e2405520223028482eac0a1a025d016f82e9c04a20add0042c0ba4209d004b801c80fdc001e008301b68209423b6084d02208138c2456004b015180aa400ce008506b7836bc10c208a7076c824c409920e5c8033c21341ace031708f94012e09c604410426800e40106000f02ce80fdc06da082500258019c010a0d6f0085c218408fa08a7076c824c4095203510591817d4113208590264823c40961008580dc8209424560441091f821340b92055302c380fdc03ce000703ba8476c0faa07db03f3844cc1f66111b072580c2c071e02c308c98332423be0af301f2836e200cf000f0025806e40106082509158138c0882123f0426800e40b92058701fb8079c018a036d000381dd40f120e09077d83dec17a611330334846ac1ee1004b804182094245604410007848fc0b0e03f7006280db4000e11db06b381b5c17a61133018b83ddc1da500398007817240aa6058701fb8079c018a008301b68001c0eea017302f680abc0071) (ReplayFast.packedGroup 3 0x276001e01e701b6820940dae016b0033810d40876009d015181bdc19960aa5055d81014156e0e7904998220423ae08470781803ee105e08ca804ec476c0106082501b68003c009602a1037a81cdc0dae016b0033803ec0eb2122504538218409c20d67031a81abc0ca2061b001c8079c018a000703ba802740dde02e90725806d401c6076d016180c340612030b08d38475c18be0fcf05178157c05f902c380f380db4000e11db07e280bec0a820d2880dac03ec02d6073703ac80db4000e02c2804ec03ec02d607370430806d42306106905fc81a6405be009d015cc31d417d900678453813841ace084d00628001c17a603330579830440cda))
def a10 : List (Nat × Nat) := [(28,0xf907083001520990248104052011), (37,0xf1070830015209904402100e20540248104052011), (51,0x7e83c41d00e106a03001700a9052022010807903801500a004902080a402200c), (64,0x3e01d00d406002e01600a9052022010e08003c81a00ae0540248104078038), (66,0x2d813209704381fc0f2077), (78,0x4001fa0f107603841b00d406603201840c005e02d41600a9051026412408a044021c10807c03801500920410148044018005), (109,0x1f80f106e83681a80cc05482700e2029), (125,0x7e83ac1c20dd055827812408a), (133,0xb805b82d4140099044021c030015), (157,0x6002400fa07902801040700300100044018008), (195,0xfc07883841a80cc060026410a07902a01240820380180080022008), (242,0x1f00d406402e016a0a004c822010e08003c81600ae05402801340920380148060022005), (296,0x15fc1a809c0438150038004), (336,0x1e20e106c030015209904402100fa0540248104052011), (342,0xfd07882d41520a20500274132092044021c0e2029), (346,0xd404e02100a8004), (348,0xfd05e02dc16a0a404a01e40ea034), (357,0x1fc0d402a010407e037), (410,0xe1060028413207d03c81400820380180044018008), (429,0x7f83c41dc0ec0708340160070), (455,0x1ec0f107603901c20d4068033c16e0b5058029813208703f01c00a8036)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb301b384a1c1af204e104308229c244a016b065882fe4026e025f00cf80554045a021b011483854049a04bf016f8101c033209a704bd81e3c0ed207b3039a801ec0ea2079f068040d9e223607d5002583ecc0fb607d900478003c0372084d004180db4104a000708ed80d9c02e6016700b5805d40daa06df027082184114e0af305a0811b408760c1f0534811e4156e0407045b838c406a1036783ac8446c0faa004b07d9809d6011e000f00dc800e403ce00c5004180db4104a000703ba8032405be019701fa80c1402560bf907a0835dc026e013f070a80b9c00f607710430803a4015e06a080cbc0b7c109a01e701b681dd4174e0c83015581f9c1b7200cf822182bc20193075904268001c143a100d004ec01ec08860cd68047c003c009601b90426800e403ce00c5004180db4000e077508ed81e240552022304d582b6c04ba025f013080c3c00aa005300288013c01d20b11004e80fcc07ea0cb10047842741ca203db045480324019e017300b38107c1bb20d6b09178311c09ba042306d7835b410420823043f82af41ab603668067c22a407b603f3071383c9c07ea00c500f380aa413560285012f8088c0372084d08ed82fe4025a08c3007e8045402260dd904ea83424142a09db04ee82784019e122f02708137408460daf06b68032c138e072302fd8340a019f0dd901ed8031403ce02a904d580a1404ce022303c481dd40f6e05f1010483a6419be027508db83d8c032d00c98007800e4018a01e7002580aa413560261004784274115203db004e80fcc1c4e025f00dc8001c07ea0cb1004180db40f120775011182b6c00a6030f05888097401d2025504268476c0eb20ba100408393400f6017300b3800741aee011700328376415e2122f026e810740846046106d782cbc1ada0e53006c8206412ed008f8007800e4018a01e7002580aa41356025f00dc8001c013a03f5065880fcc0106036d03c481dd404460adb002980c3c1622025d0074821340fb207d503ed8033c1ca203db0454810b4051204dd0047805cc02ce0abf076e811b40642043b022782a4c210e066b0170807f41a360f9c8047c1374115203db0041839440fb607d503ec81e24001e00c5015481dd4007201e704d58097401d201b9011182b6c009e0051002a80c3c04be084d000382fe40f16008f055f83b7408da0321021d8113c1526046704fd8194c0c3a066f04f482844019209ff0234c420c1a11046783ea81f641186118b084383e7405c20d1a8144c1f540fb2036d093f83a4401b20f9d05c380c5c05ce0af1058b8356a011f02a900f38031403720223000382fe4020208a901ed81c841356028501308097c04a6026703c481dd40aa207b702f88082419be0b47013a840a40ef60289039e841241f7e00210461813741382008f0678819aa085b008300078031403ce004b001c80aa4135601b903c481dd404460adb01878097401d2036d002982c4404be0007004e80fd4196200cf045480fcc04aa084d03ac82e840102007b00b98059c1aee0065017381f8c0fd2046501fc810b40d35046587a283b740cd60057034b410b607f20697035183aec1ca6042782298199207f300d105578306c156100cf83ea80954109a036d000381dd41af207590040801ec1aee0065017381f8c0d2a00cf0069803440cd206e101c7c1144066d009d804180db4001e004b00dc81e240eea003900f380aa4018a0223056d8014c061e0b1104d58097401d20055013180984109a000706418392c05b202df07a380204013a109d01ed80e3c02e60167000e8107c1bb20d6b064480b8c05da0c4706d78389c1ca60d2b0707825dc0622045303ee82504198d038f845480f6c0f1200c5015481dd403ce09ab012e803a403720223056d80c3c04be084d08ed80e3c083e0d6b01768389c07f2118d0221836bc157a01b7069581f72083f00cf00688100e1c1e0f37093f40fe611520adb01878213411860dd90644836bc1d220e53006c835ac1c1e02e301888114c17c9038f80628079c055209ab01428099c0446078903ba817140f6e05f101048337c04ea0d6d04c58065e05120660804ec031403ce02a904d580db4190602df00408088c0372026307a380b641c960053018782c44009e0051002a80a14109a000708ed81f640faa072108998396c1e0602e905788110c21320f9d01ed8031c01a20fbf026e8322413160e1308438100c02ce0ca904948065c0d620793074b40206000e0759039b8019e01fe0a228025c21340072000f00f3803140106036d04128001c23b6065103578359c0096009d01fa80fe41d260081037a8138410c202c3088d81b5c02d60067021a810ec05aa06f70151808e4049a025f05ef8230c056a06e3020280f541c5d02d584538218409c20ccb055d83f0a0103009d074980fe4060a03f501f98012c23b606ad0357827c413d209ff06b3818d40c32064f03288186c0072000f00f3803140106036d041281dd40f1202a9004082844056a0d0903ff81fec05b2085f04ec8270c1a3e0adb012e8014c01d2030105a180b9c0d31008188ed8020c104a036d00078031403ce0039042680aa40f120081021d810d40642000703ba81d640e6e02d5036b80f6c115200b1007480974068e0bfd01268059c0d320241011c80e3c0dc500b1845480f6c0d5e0651006281dd4078a02e70623802c4162e036306df81026093e04dd0555402c603ce0bfd005884742078b069907bb80344073b0f37037b40d1e04ba00ed009f82ff4025a08c3034c81b8c16da0d59001040b56055201e7006281dd402d6095f00f2804fc0543005305e440276009611db06b381c840c32064f035681abc0ca2084d001c8003c018a008301b682094000e0775015081bd409c2086101618446c0dae009d00b5833fc056a006703a180c2c05b20405021d83f1418460c83018180aac1c5e057508e080bac19d60c5c8161c229c09c20401076d822f4036b0883025f402760e6e11db015081bd4244a08a700418218409c2004b06b3818d40d5e0651030d821340139) (ReplayFast.packedGroup 2 0x36d000381dd41f960a27050e828b40102007b009780934083a0771016181bac1912070b011c808f40dfa041f81748391a083b016b00b981f6c0faa07d703ec8213406da00e304ca803a41cb60f030619802bc209e11bd055a81a8a04eb004b007f81cdc0eb2027481b3c1c840faa07d700478003c009601b9001c8079c018a0083000381dd423b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x25d0513808b405be002905d382b74235e02e908d6408f604ea016700b9805c4009600ff039b81d6406ce03db0041839440fb607d900478003c0372084d001c8079c018a) (ReplayFast.packedGroup 0 0x107615b6))))
def a11 : List (Nat × Nat) := [(37,0x7883841800a904c82201080540248104052011), (51,0x179042015409202400a0030010005), (64,0xbc82100aa0490148050022005), (71,0x7883841800a904c822010807d0248104052011), (78,0x2500f106482e01600a905202200d003801800a4048008), (88,0x7c03c41cc0e407083581a80cd05c02c014c09904382000f207002b815009204101f80a4048008), (100,0x1e20b8054829011008403401600a004902200e006002900a0044018005), (103,0x7883241700b505802a414c088), (203,0xf1070836016a0a904c822010e07902a81400920410148054022005), (218,0x8003f41d80e9072837017807c), (286,0xf107083601900c00548280132088043821010004902080a4022005), (314,0x3c41c20c0054826411008704202000a004902080a4022005), (324,0x1fc0f806b030016a0b00548270132092044021c10808003c81d00d004101f80f0060004), (336,0xa003000fa07902080c0032011), (353,0x1fa0f107083341840bc05802880f8070), (362,0xff07e83c41cc0e407083641840b505802880f8070), (419,0xa083e01a80cd06402c01520a004c822010e08003c81a00b005702a01400920380180044018008), (435,0x1e20e10660300152099044021c1080800248104052011), (455,0x7f83c417c0b0057829811c02e), (462,0x7883841a80cd05781f80e0054), (482,0xf1070835019a0b6038015008203f), (508,0x7f03c414c08e027010407e037), (513,0xf1070833410c08403f01c005c004), (516,0x3e01ee0f207883b01cc0e407083581a00c205802880ec070), (526,0x5041f00e106c034019a0c005c02d414809e04e026411008704202000f206802c015409c04c024811008203c01c00d00600240100030010005), (527,0xf607083601ae0cf04c821c0ac047), (531,0x1e20ef06782d806c02e), (562,0x7f83c41c20cd06302d816008e0380138052027), (564,0x6602aa828813809201d008803c01c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7db03ea81f5c0fb2004b001c8079c018a008301b68001c0eea07890111826ac15b60255012e8097c061e00e9065d8350c0c3e0d09050881d640102007b06bb83f2c00ca02e703f180fd40d3a0ba107488015c01a601670382803360ce200c985678115c0dcd005b83ed81f540fae07d90025800e4001e01e700628020c06da000703ba8476c0de201730157844fc22561259061983f140dde005b037a82184011e06d7072881004115602b5039b80394019a083d04248212c0cda0c8b0371831ec123206f7008183844019100e5820081bc4055e03f504b5826dc09b20699037b808fc0ba2076d05bb403360dea08ab020081bc402e602af092c80d1c019206f7063d82a040dc60c75065b403260de202af011c82ddc049a076d012f803a40ba2012d0461803540d320117037182c4c0cd9008f83eb81f6406da07db03ea830cc0dde0fc5037880abc02e60bf703dc8085404ce0b7705fe808e404820699037b80b9c136e0b87018080fd406ea02d904af8422200b706f10157805cc22720ca303db8099c16ee0bfd01208323c0d31004b801c8003c0106084d00258023c01ca0d6f027082184114e00af015780a8c05620daf002d80f6c08020e16802dc35bc109a0daf077183764019211db091280e5c104a08a70430835ec09c201b900f38031406da000703ba8360c0e7600f90658804dc04be019f009a80554234e00cd01f98389c00b6024f00c8808fc048202df06b5848a41c1e0c8b02a080f8c0a8a0b1106f1836941bdd005b86c1835bc114e086106bd813841e4e01e70115808b40436022901a8812fc15be042103238182c127e0aad03b481ecc1c1e007b002c8016c1a010191839d835bc1b5e0ee306ec8229c09c2024f00c8808fc048201cb06b5837bc245203e30913403360eea0d8309128079c037200070658804d4234e019f039d821341dc60dd908ed80e5c104a08a70430835ec09c2036d06ca8433c019a02d9016f8386c095a08d304b48252c07c60ec90858824cc21720e4b00098467c1c1e081b01908118c066d00cd800381dd423b60c83015583b22015f11db06b784894072e084d004182094114e086106bd81384001e01b9001c8079c018a000703ba80a7c015e03db0757811b404960bf901298097c01f2010106f6830fc0e7a0e2b08918384c1c0e03f301e1841ca015f008306b7821841e4e000f00dc800e403ce00c501b682094000e077508ed8360c0e760ecd007c842cc196207f9016f82fe4026e025f009f8067c02aa0e1b01168086c0452024d01a8812fc15be085902038191c0c16093f0465825ec1582019903b481db40f660745002881e4400f600e9003281e7c015e0d0506b5803341b7e02d3817180d8a053f11db06b784894072e084d004182094114e086106bd81384001e01b9001c8079c018a036d000381dd40bc2055102cd823e4219e02d301ed8100412b60f5107578173c097e09cb06f5822bc0bde0daf01258315c1ada0adf043580a7c04a60f350410825e4118e04b1001080bd410aa106d059f83f4a05a70d6f00dc8360c01f20cb103dc82fe402aa096d01168374a019311db06b784894072e084d04128229c10c20d7b0270806e403ce00c501b68001c0eea0759039b803fc01920ba1080780d9c05be0029012f804d411f202af015180ac412f20e150715836bc0fba024f07e582a741dc606b3011f809041bb20d6b09148378c173a0e0f046583b94191602d306f740e5e114e04e10426805cc02d6017506c182bcc0802043b04e58389412460dec81b3c03fc0e6e01b900f380db4104a000705fc80324032f02df070a40396011e000f0025806e4109a003900f3803140106036d000381dd423b607d903eb81f540fb600e5015780a8c0566034f00cb84a1c1f7e0861045384894085a0a9107d9835e41996012b0203804dc033e013500aa8269c0ed2007b003282bc408760aa5016a82aec1c360e79016f8320c20a9034f80b3805ac02ea02750454810b41c02046c813ac1b540dbe0ee303704065e01fe073703ac81f6c0fb201b904268079c018a036d04128001c0eea00c9016f8065c07e603f5018282e841aee0137012f81f9c05ce07e3003d82bc4086a043b011e8218405aa0e1503518474c0dfd023d837e81c2c0d420057011f819d4049e0a85041a8385201cb07db03ea81f64011e004b04268020c23b6036701ed822a401ca1287027082184244a040104ad810b4097e05e102e781214115e0deb0491821ac077e05cd044f80ebc166e0c1f02394039606ce008f0025821340072000f00f3803140106036d04128001c0eea11db03ac809d402e6042d01cb81dc40f0a034f004180d9c1ca2039703c3841740f060771038b81f6c011e084d013a805cc085a09ed05f781c440e1e09eb04f4827fc047a030500b381bac1c6e03f3037e80fd402d6071503ea81f5c0fb2000f0025806e4007201e7006280db4049a11bd07408039404720241018b80b9c170e036501a08013c0e160375060e40e5e011e027500b38020c109a036700b9810b40dd6023d018280fd407e6016b0025803fc0e6e07590007806e4007201e7006280db4000e0775020e8095404ba025f0040801ec01d2012f06bb80194072e02e703f18119407f206a0820ec1bf401fe075900dc8079c018a036d03ba80934083a0a27050e803a400f600af06c8846f2085b07db03ec821840585041d81b680b7c1aee0ec50173821842379023d813a805cc06ce08a900478003c009601b90426800e403ce008301b682094047a12250221846340666070b03f383df41c960c4c811ec09d402d6016700b981cdc0eb2036701ed81f6c0fb2008f00078012c0372084d001c8079c018a008301b682094000e077508ed808f4061e030d0627810740ee202c3037580394069f02550040801ec05be0065070a80d3c06a60af10211c220c15d900e5807f81cdc0eb201b900f380314000e0775012683b1405be0a27051782874145a00e50011801ec025e00af06ac81a82083b01b901878313c061200ff07288107401c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10304308055424fe0f4f00728394403720f0304db844cc12ae0f9d082781f8c16ee076903b6844a202ab01b900f38001c0eb200ff08068045e032e0bf88081c06e40faa01e7094381bf40eb200ff07a084034047e100106bb40396037207d503eb8079c000e0fb3088d835e419c606df030982fe40eb20d090430839b41c29005780078016c0372) (ReplayFast.packedGroup 1 0xccc03441d0d019180418003c018a0039002d805cc06da005703ba8001c009601e7092c81f5c0fb207db03ea844fc1866))))
def a12 : List (Nat × Nat) := [(37,0x3c41c20c005482641100840248104052011), (43,0xe106002a4132088043821010007d0248104052011), (45,0x708300152099044021c1080540248104052011), (71,0x7c03c01c20d405a82a4140099044021c0f206802a013409204101c00c0030011), (87,0x1e20e106002a413208604202000f80550248104052011), (100,0xff07802f815e0a604701c009c02e), (102,0x7f83c017c0a604701c009c02e), (114,0x1f00cc06402d4152099043821010007c03c81540a004c02480e0052011), (129,0x7e03e01ac0c805c02d4140099044021c10808003e01e40aa05002480e0052011), (139,0xf806402f016a0a904c82000f206802c01540a004902200e002a008), (170,0x3e01900bc05a82a413208003c81540a004901c00a4022005), (200,0x7f03841b00c806002a413208804382101000710248104052011), (203,0x5e02d415209903c81d40aa015), (204,0x3e01e00c004001fc0f207603881a00b005002080e006e030), (286,0x17807e03e01ac0b605a82c01520a604c825011c07e03e01e40d005802a80e0052027), (314,0xf1070833016007e03e01c009c04c), (361,0x7b02f81700b7053027c132036), (423,0x8003c41c20b5058021c0fc07c0380144092011), (435,0x3e01e20c805e02d4152099044021010007902a814009203801800a4022005), (459,0xfd07883841a80c8054826410c08402a8144092011), (529,0x3f01f00f50748350166074), (534,0xfd078838419a0b5058021c0f8070)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8610104815040aea0cbd06e6408260f9a0619038f81f3c10c21017090e83424167602db01b6840b40fa607d10412837fc186606ef008a804b404be024d012582ff404720c7504e181a640dee02e305334044e07ea057b017c4016e23b606f5001c8020c009602db01b6840b40fa607cd03e781f44001e01e700628001c0eea005b074980be419060bc900c3804fc0fee117702bb82f3a00b711db037a81e2400ae084d00418012c05b6003900078079c018a036d04128001c0eea005b037b8044c027e0bab04ca8320c00c60dfe8089c13740c32084d03e581f340f9e082500968230c022a06e3050780f54089e11cb0684811b4087609d9090e8211411520eed05a54018e0dee04dd03c481ab40fa609f104f4827fc0c9e02db03e681f3c0fa2025f009f8093404960bfd05d5803a40482022504e181a6400a20b9d04218217c05c61229082e8203c1efe066c802dc1bd40f120619032781ab4109a071f00f38031406da0775011c8093404aa025d012f803a4025a08c300688035402260115037181a640cda0cf9022980c4400c60af10554801ec0876075706bf4015e0096003900078079c018a008301b68001c0eea11db00b9816140bc2055102cd837fc0ada005b01878040c1d1206ef062b8015c0bd2013f048a807de0ee200e28081c1f340c32071f03e780c2c243a0d09059d80c24061e07d303e88079c018a0007017681a6400ba0ec7037b81374081a0103037a82184114e08d307a882454098606d705628232c1da6037102694040e061e00c503ba81e24066a0767022e4016e0b360585016d81f4c0f9a07cf03e88079c018a036d08ed840b4186606ef002b8085404be013f01268016c049606f502f482ae200b701e7006281bbc17fa069902f5820940eea07b701048347c193201f701138270c051a05a507378217c0dee0969026e8134200af05c508ed818640f9607cd03e78487c025a121d08554012e0072000f00f3803140106036d000381dd423b6004b002b8359c1a6e01b900b980abc227e112b065d8496416220d6f002d80fd40a920957007f8136418fe096b06ec8360c17ee073b007c808a201ff0d3701578476c1ace00c503ba836bc208a0b77012681da40eda07b9012a8097401d20d83003d8035422a60db701ec8019422aa0ddc802dc359c1a6e02af065d835bc02e6125900dc83d3c1b060db704558016c09b20c7b04b883abc2169005b86b3834dc055e0f4f065d835bc06da0173092c82c4403720daf00cc835ac1bea0e27011c82ddc049a076d012e8097c01d20fbb04618454c1bc900578025800e4001e00c500418016c00ae02af015180aa4056202b306c981c0c0e0a0dc703ea8187c0fae07db03ec8350c1a120a11007f81cdc0eb2086100f380db4000e00e501fa815ec1d62096b080383f2c0dce06db037c828b40a4100e5807f81cdc0fae07db03ec8350c1a12061f00dc81f5406da0e6d05d0840341c2a025f0014835dc049e0c33017380236178606f8802bc016c0fb607d503eb81f640096003900078079c018a008301b68001c0eea11db002b802341a86061f03818342414220759039b803fc0206017100b3805ac02ea06e7036d810041cfa0705011d80fd401ca030f075981a74062e029f817382e7c04b70ba705178355a047706db0200839f40e0a07d5030f81f5c0fb607d906a183424142200ff039b806e406da0237018280c3c061a0eb3034e80b9c174e0a2f05168008c1ab2012e811bc1b6c08020e7d0382822ac1ca207d5030f81f5c0fb607d906a183424142200ff0430806e406da082504e681be40472024d012d8288c05be003106bb80d4c13021271017380b84090a069d049180344077e00b701d382ba2020707d50025802340c3e07d703ed81f641a860d09050881d6401060057038182184001e005b00dc800e403ce00c503ba8055407ea0549007280c3c18ae019707fa403960af607d5030f81f5c0fb607d906a183424142201e701b68401c136e0fcb037c8040c0d39008d802b8003c00b601b903ed81c840faa07d703ec8012c007201e700628020c06da000703ba805cc227e112b092c830cc01ca03f502a48308c1e0609b704ab8259c05b202df03f18013c0322008d07ce806641f7e04d904b5831fc1f66111b06bc84a2c17ee022983dc8082c042a0217010dc0084033f013300acc05640295008d80b9806e403ce00c5000381dd40e2e0715038981d640e6e00ff004080914145e0a1d0516809340496095305958008400f6013303e081e74045207af0046805841c69019180f384a1c0dfa06a10081c02041d0100e583eb81dd4000e000f00628012c03ce0173092c81f640106036d03ed81f54227e0c33002b8016c0372003908ed83d3c01ca0e51008182184080208ab00cf820f41096096700278064409b20e8505408256c10de0879063a812b4095608d304918092c194a09b504b4825f405c203bb012980de40ede0307029b800820323000f00628001c03ce004b00cf8212c12ce08490041800e400b6017301b68015c0eea125903eb81f640fb607d5089f830cc0206086100aa83d3c01ca040100dc81c8424fe0191010d8099c04be0b2b0095841f407a20a5e810dc22ac0802017300dc80934049607c1011c808dc045a022903588194c0c3a066f025f83404208e00d502148233c19260f55052f8380a033f00830007803140072005b002b805cc000e004b07a78039406da077500f3849640fae07d903ed81f54227e0c330081822ac080208610728844ac0372019f026c831ec1d0a0a8104ad80c6418ea04ad046982bc404960ca504da825a405c20dbd04458222404a6037903b782a6c12760b31029e80082033f00830007803140072005b00b980db400ae077500038012c03ce125903eb81f640fb607d5089f830cc0206086100aa83d3c01ca08ab020083944037211db093f8064403320f9d018b80b9c1a820af101808356c138a0c5301b180d9401b2085101a483d54098204bf0096810a4077e086d0407812c40b6a102e80ccc08ec0331) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8301b68001c037a01bf0744837fc05e202ed008181a640eae0785022e4061e009607cd08ed818640e3e07cf0185848741a120b3b01878020c05b607d303e88003c03ce00c501b682094000e0775037a8061c066a0bab04ae81fdc0ece00f1009f82f3c00f6038909114016e0106004b016d800e4001e01e7006280db4000e11db08168044c00b6) (ReplayFast.packedGroup 1 0x2098262806f610b20d9a8081c012c0f9a11db030c81c7c0f9e005b0185848741a120b3b01878003c03ce))))
def a13 : List (Nat × Nat) := [(37,0x1c20c005482641100840248104052011), (43,0xf1070830015209904402000e20540248104052011), (45,0x1e20e106002a414009904402000a80500248104052011), (49,0xa483e01e20e106c83501800b805a82c014809904b821410007e03e81e40e006802c015c0a804902080e0060011), (70,0x1e00d605b01e40ee070), (114,0x1f00f007083201780b5054828013208804381e40e006802a81400920380120044010005), (127,0x7f03e01e00e106483001700a904c825c12408604201e40d00580280104052008), (129,0x1e20e106002a413208804001640a80500248104052011), (137,0x1c20c905c02a414009904a0220092029), (172,0x2980cc036014009e04d023811001e00c), (195,0x1f80f107083001520a104c82200a80500248104052011), (200,0x3f01f00d605b022810808003e01e40aa04901c00a4028011), (204,0x1f00f006002000fe07903881a00b005002080e006e030), (207,0x29814806601b00d0058028013c09a049022003c018008), (222,0x7d83841b40b3050826412408a), (251,0xa0030017a08002080e0060020), (260,0x10007e83d01d80e106d02f01660a104c824811407c), (269,0x14c0a4044019809003601a00b005002781340920440180044018008), (283,0x7e83e01e00e106a034019e0c805a82a4140099044021c10808003c81c00d006002a813009204101c0090018008), (301,0x1b00cf05c026412c08f044021c10805502200c00480200088030010005), (335,0x36019e0c906102e016e0a6051026412408a044021c10805502200c00480200088030010005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17585a4827e202e30d3d0430821c4090a0bb30591839bc1f790139845382184109a07d303e882a44199602d50210810ec15e5013381b680b6c022601b9042681f4c0f9607cd03e781f4403ce00c5000381c2c1d52013304218210410b6085f05e7825a402720cb1085681b7c070e1236809cc1f3c05b607cd03e981f44179e07cb075481c2c06da0113042681dd40272013500b881b7c07b60edd01c3811b40cea0fc1091b8004400b208e9091d405c60f9e02db03e681f4c0fa20bcf03e583aa406da011304128001c0eea11db07b28014c1bfe0c33037e80114027e043b077680f6c076e0dea809fc3aa4109a000701998304400ca0ea10375404ce06da02db0089806e4109a07cb00f3803140eea11db070a804cc0dbe03db0454822f408da0e3f070081d5c24750133816d838540e16036d0089806e4109a07d303e681f3c0fa201e700628001c0eea11db06588097c026a024f07b28014c19060c33037e80904047e06a1009f82f3c0266038702ca82c22027f07cb075481c2c108a07f309148300c0ce90133842680b6c0fa607cd03e781f4406da082505e783bb4110a0a7104388221c24520ac2800cc003c00ae01b904268020c009602db03e981c7c0f9a07cf03e8800e403ce00c501b68001c0eea11db000c80c3c061a030901858313c1d4a00f9027082184244a0d5f07628245419920adb062a8095404a6048503b281dac02e60edb003d816fc004500f980dc83a94189e02db03e981f340f9e07d101b6803e402ce016b00ba81bac0dbe07f705a682f3c0233038706bf403e60f9e07d103e9806e41d4a0e7b06848189c05b607cd04a883b140ee20841007182f3c01da013f008083e5c02650019802b821340106004b016d81f4c0e3e07cd03e781f440072000f00f3803140eea00f900b98059c02d60175000c8138410c208a70579811b416820ec5021d8095c04ba0061070582aec21320275036a82bd4169206690573803f600b211fe8030c10ec114e0861042681f4c0fa2036d03ba81e240b3e00e9048a811e4166e0a930479837dc15cd0019807c805d402d6016700b98020c06da004b016d8044c001e005700dc81f4c0f9607cd03e781f44007201e700628001c0eea11db000c83aa40dbe06eb072881fdc179e010101c3800740ee20b4d0030804bc022a06fd01f983ae200c3036d012f804fc132a0c3306f1846f2003b01b9016d8079c06da0e15076282c2404aa025f03ab8006e2496012e800cc03e402ea016b00b3805cc02e2008301b68012c05b6011300078015c0372084d03e981f340f9e07d1001c8079c018a000703ba81e24044609ab056d8095404be005300288013c0032001d000d837fc186600fd04208217c179e0101009781e3402c6017d003080454023200d9037281bfc169a081907a2405f60f9e02db03e681f4c0fa2084105e78040410be085b042180db41bfe0789006281dd403ce09ab012e803a4050a0263012b806e4109a07cb038f8476c2132017d084f813741dba0a9104b4811b41bf60fc106f58113c101e0cdf0335836ec059a0de303b1811940125017d838f81f340f9e1099042f821040446078907488271c01960d0309198185c05c60b4c80b1c1d3c0ea2007a807ec1e24018a077500f3826ac04ba00e9012f80954044601b9042680b6c0fa607cd03e781f4406da11db00b18018401b207f705e780404070e012f058481cb422ad00d9837081b5409ba044f07b1811b40ee60cde8030c1e24018a077500f3826ac04ba00e90111821340f9607cf07488036401aa00cb003081b940db2069b0337839440fee08a901718114c06220dc9045d40186050a022304e381c740e36071901328097c037201e700228045404720a3300978068c00c200fd00be8482202c70285012f809540f12084d016d81f4c0f96071f03e681f3c0fa2036d041281dd423b60c43084c82f3c1ca208a90080829c4070e105d009781d7c1612078d03ab801ec148e0751003281e840f6207bb0578810d402c6109f026e811b4089e0a93030b8358a02c707d3038f81f44138e00d500658340c185e0601038883e24141900f9804180db4009602db00898003c00ae01b9001c8079c018a0825000381dd402c6086106af82fe401f20101056982a540e7a0fe106214058e0106036d002580b6c0226000f002b806e40fa607cb03e681f3c0fa2003900f380314104a000703ba806541d5201bf02a08014c0aea0dcd011683854121e077105e78058c01c501bf83e781f440fa60e7b06848189c0f960ea900dc8213405b607cd01b6837fc186606fd02b7804540472023f05df81c2c0d42025f026e80b8c1d8a024b042d8217c1ae6096901ab80d0c06b208e3059b82bc2032b01b9016d81f4c0f9a07cf03e881e24044609ab069682fe415b6025f00808014c1eea0a9506198061e0fee06d8802bc21340106004b016d81f4c0e3e07cd03e781f44001e01e701b68001c0eea11db030c8015c055e02a3015480ac4056606f7037a82184114e1225077183d44202e0a91037181b5c243a0ccb00b381cec1a120b3b00068016c0042013505af806fc1d82010381848018e084a0ab4802dc21340f9a07d104128151416fe0acb073c80d4c0ebe0449049b4015e23b6061904268020c009602db03e981c7c0f9a07cf03e88003c03ce00c501b682094000e0775002b8016c02ce016b00ba81b8c0dae095d072881fdc1152121d05e7837241a120389059d8040c00c6030f01848366c17560b4d0078804fc108e1223042b801ec0eae03528081c21340fa206f5075582bca00c7003900418012c05b6036d08ed840b40f9a0619038f81f3c00b6016b036b83944243a0d09059d81f4c0fa207f705e780e24104a095d002b8003c03ce00c5000381dd400c6054100298065417910063816d80db4205a084d03e981f340f9e07d10412837fc186602f9037780454025e025f05378018a00b70083002580b6c0f9a07cf001c8003c03ce036d04128016c061e030d00c38138410c208a700818315c18ea09c301aa82c8c0411) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13906418122202e307d303e88213410c202c301b68357c202e08a7016d8044c037207cb03e681f3c03ce00c504128001c0eea11db039d805ac19620137012f804d402c6024f07b28014c00a2004f0641837fc1866105d009c8427c0dfe06c104f7808fc17de06a3038880b8c0e1e0a1904f58277c13c609e704fe805c41dda07f30601848540cee) (ReplayFast.packedGroup 1 0xb7084d016d81f4c0e3e07cd03e781f4403ce036d000381dd40226013304308229c05860171013a8426419c6061303708342400b6))))
def a14 : List (Nat × Nat) := [(12,0x3c41c20c005482641100800248104052011), (13,0x14809403200d005802481100700300148090010007), (14,0x7e03e01c80d406402f016a0a904c821410007902a812408803801800a4010007), (43,0x3c41c20c005482641100540248104052011), (45,0x8003e01e20e105a82a414009904402140fc07c03c81c00c00550248104052011), (48,0x2800fd07883bc1d20e1068030016a0a904c821410007d0260104070029), (49,0x7f83f41e20e106e830816a0b0051028413c09c04902280f8070), (108,0xfc07c03c41c20d006602c013208003f01f40f207003401800aa04e0260124082038), (124,0x3f01f00e106a030016a0a904f027013209004282000f206802a81240820380180080022008), (126,0x12e05701b807c03001780a4022007), (129,0x7f83f41e20e106e830816a0b0051028413809904902280f8070), (140,0xfc07c035019a0c505e02e016a0a904c82140f2034), (156,0x4001fe0fd07883841b20b505482140f8070), (159,0x4001f80f107603a01900b8054829011008603e01c00d005502480a402c011), (177,0x4a00d003801800a4046008), (186,0x6b234484001e20ec07082bc0e004e), (195,0xd604682140ac04c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf5013e8027c04e6056105e7807240fee06c48095c3fbc15fe01cf00e4846c4085500a983c2803040eae07750054803c40203009f091882e4200af02bb086640076000e00190426800740c46065b035d831140c7206250367836c41a1203f50864845c4088607eb03f282cf4142211cd03ac81cdc02120bb70345803040f0a0031002b828a4238e009f011881c1a00af016902a8818940c460639035d8196c188a0d09050881cdc0eb20b3d06d8821340eea00c103c2800c41e7a0a2f007482e44217205a5072d819cc066e069f022884602003b084d000380fdc06de044102718463c235204a304568007400ae10c908b880f7c2376088700808242a00af001d04d080fdc231e036f02208138c094608ad0003834ec109a11a9000c839040d8a11e5002b83304129e0c9702418392c0da60de9036882e3c0f12011583df801ae0392099a802bc2684000e0e41088d81b1407ee0441069d82134235204e303ba8476c0cfe10c7006081e1400ae08a7076c82bcc08f60c110549823cc07ca03e3036381b4c0cce0fc100088035401d200f300768024400d60020802bc19fc046a036f01fb81b44090e07bf00e4820a415fe122b07f7800ac06160ff0800ec0dbc07ee044102718128c109a11a908c78001c23b6058502a8802ec0c1e0e41000e8015c1e06082504a78325c00ee007900ff82f4c1d060de9089981b440cce030b03c483dc4211a00ed0848402ee0bd208ad0220834ec09c6084d0864845c4112a088702d682bf41102038d04b182264113600bb02438253c020307eb0842402ee0b9e05f102008256c01070841048b4015e0b0a044101b780fdc000e0775072080074104a094f07818325c17a6006506f4844cc0da20667005f80c2c0f120f71084a803c4007307590001801ea003b0e41030880dbc07ee058505648006423b6067f08898308c05f61133080d80b8405d20801040a84772003311db030d819440de606c9031a8359c1a1a03f701b78303c09c607e903f58253c237605850007c0bec05fa0309018584062000f077508ed8001c001e01e7001c80064057e0329015d80af4066202c106b383f8c003a02af015180aa405660d3706d7835bc117a0ee304b08360c1bb20e0f0008842c2003b0019015e80aec23b60039016083f8c1ace109b019480afc063e000f00f3803140106036d04128001c0eea001d069b805cc22560cbb07a7835bc1b0608610455805541af60057002581fe4207a08f9070a8284c1fd600af83b783f8200af0d37065d835bc10c20f4f06c1805cc24b2036d04128208c118e005705df8367404960ca501338094c22a60b2b0010831ec0175005786b7822ac1a6e036d012f83d5404961153026c83aba009702bd015d8433c1b0608ab0200834dc058202bf048f837941ada087b079080f440e7a083706e18383c169e01f5059582f9c04160013001040076003202bd015d8476c007202c107f183c9c1ace109b019880ca41bce02bf00078079c018a000703ba802bc0f12022304d583a9404ba025f013080a1400a2004f00748427407b608a9000e82afc15e60daf04e38035401960e0f07e48376402ce10ad05d08340a003b08a900f38001c018a09ab012f832c4050a022303c481dd402e605f103db82fe417420cdf049282d1c0202077b01dc8340c0e7a0fe0800cc00e4001e01e700628020c06da000703ba8476c009607d103e781f340e3e07d3016d80064003a02af015180aa4056202b306c98350c0de2061f038281c0c205a01130684821841676101706af8015c0802095b063d825c4095a08d3037381be412d210ad06f58097c07ba024f0244808fc00a60de3034e4015e06da06f10381821841abe07cd030f81c7c0f9e07d303e88350c1a120b3b016d840b40db6073b00b5832c404be013501278015c19920d75042581fcc001a0c3b007cc0f5c0dcd0057836d805ac0e76070304308405c0f9a061f038f81f3c0fa607d106a18342416760705016d80db4104a00530641837fc186606f90120808fc0d3a02e3046982ecc1dda084503f98130c16d6041905d6819c2003b001900418012c05b607d3038f81f340f9e07d1001c8003c03ce00c501b68001c0eea11db002b806e4003a030f018680c2406160967007c8350c0c3e086106848357c1d8a0b3b002dc2b6c04aa025300ea40076001e005700dc800640106004b016d81f4c0e3e07cd03e781f44007201e7006280db4000e0113000e821841d8a025f06588016c1a86061f036d834240fee0401059d82f3c215a010103738319c025e09cd0045c04540df1005b804180db4009602db00898003c03ce005700dc8001c007200c5000e821841d8a025f06588357c003207d303e681f3c0fa2082500b9844fc17f20c33008083dd4030e0a94800ec1dd4000e008300078031403ce003900258006400ae036d016d8044c00b601b903e981f2c0f9a07cf03e88476c0e060ea9073d8189c02e6113f07a783424186606df037e81fdc022a056f05e782efc18e20239011f80404070e0215009b83d540ed2070b0350800741656007b0623820d41076008b0032823540ce9005b80dc80b6c0fa6071f03e681f3c0fa2036d04d5832ec20220ea5012f8350c0c3e07f7002983424179e0c33059d804041ae206f8802bc00640106004b016d81f4c0e3e07cd03e781f440072000f00f38031406da000703ba8476c0c3206f100b9844fc24b20c33017c840b4022606ef002b81bd410c21017090e83424167601150638804b40f72025f036b8092c0c0e0cbc802bc0b6c0fa607cd03e781f4406da0825089c83584042a0841009582f3c07160389076540066009607d3038f81f340f9e07d1001c8003c03ce0083000381dd4109a005700dc80064055e02a3015480ac40566005b018780c3402660861091280b0c19920275084c8338c0c260d090244404ce0372084d03e981f2c0f9a07cf03e88079c000e070b0754839ec1a12017d0862804ca02fb06270664812240dbe11bf0700805c61152046c8099c0db423b6059308c6822941afd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1fb00ef8076c0f320007033f81e140182075708ed81b240d4a060f0324817ac0bc20585044b8019400ae0775017d83fbc1c26056d01b08027c0d8a0693018d802f401ea073b07b8820b4016a0a4b0097c1df40137009b052c404b60cfe0785006081d5c23b606c902f4817840fa607cd03e781f4400ae077503688121c0f6e0887009580c3c1722) (ReplayFast.packedGroup 1 0xb58307815440fa2089703e982bf400ca07cb03e681f3c0eea007b00ff802d4061e0309018582e441faa00ed06848309c211e11b1073a8199a016b))))
def a15 : List (Nat × Nat) := [(3,0x7083001520990248104052011), (7,0xe106c03501700b4051026412c09204402100a8018), (12,0xf107082a413208403c0150090029), (14,0x7883841800a904c822010808003c0104052011), (28,0x9401a00700300148098022005), (37,0x3f41e00e106a02c01520a6051026412408a04482000d005002600c0022008), (43,0x548264112048), (45,0x17907c030012008003c81d00d005802080e00600290100044010007), (53,0x14107e02000fa074036015409a03c), (65,0x3b01b80cd065032417a04c), (69,0x1e00d6038012408e007), (77,0xaa03501980c804201d00dc06a03301700ac04400a), (84,0x2520e106c03001700b404c822010007402a810406a029), (87,0x7c032012008003c81d00da06802c01400920380180044010007), (90,0x25010007e83dc1e40f107583a01c80e106c03201800b805a02a414e09904282000e807102401040700350148090022008), (93,0x3e41ee0f507883841b00d406482a414408804201c4090029), (124,0x1e00e106882440e004e), (128,0x5002680e106c03001700b404c822010007402a810407803801a80c0052024), (138,0xa083f010007d03a015409a03c), (149,0x10007e03c41c20d805c02d014009904402000fa07403601800aa04801e00e006a024), (150,0x4001f80f507903c41c20d806403001700b4054826410a0800388120082029), (151,0x5501a80cc06402100dc06a03301700ac04400a), (184,0x4001e20ee0680334160070), (190,0x55408003f01e20e106402c012008a03f01f00e006802c01540920300100044010007)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7370014834240046001f051382fec02f2010700c281b1c1e1a004d036981d2c02ce0cee80cac1b141ca2027d00768084c0f6e078907208476c0d9206a50307819240c62061101fb8015c0eea0f03084a842340e6e00030684829240f0207ab00ca80c341c56002305fd805e40d8e0f0d0369809a402ce11b903cb8077c020e0a5480b3c076c02cd019583db81dd40f1206c507288390407ee00570781842540e6e0a4903af818c4211a0d090001809f401da029b08ed81b240c1e064b03538184406de08ff04c480bec22660fcb036581a4c0fc60a27073480424003e0bfb00bc81b1c1e1a043103698104c125e10e1057b4061e029e0007036881edc0f120e4108ed81b240d4a060f0324818c40c2203f7002b81dd40eae00c102a2815d40b32023100b582e441e0601c900e180734042600ed007a809f40d8a0925072884254211a07370001800c41e7a0d0905248008c003e00a5008382fec0f0207ab00bc81f1c0d8e11b907868076c0da6016780f68081a029f0007036881edc0f120e4108ed81b240d4a06a70500819240c96036f01fb8015c0eea005300288013c1d060e5b07258320c1e06069303f180b6405be00bf084a841740eb2073700018286413be09e304f38281413d209eb038781c4402ca00f1013e82924144e014f049281eac020e021f05938076c00bf005f003d40596017e0789035281a9c14020649032581dd4193201fd006882d0c0cce114303694053e04fa0a49049282d1c0f020efc801ec001c1c8211db03648192c0d4e0631030880dbc07ee000903ba819fc0182078500b28137c007a014f05c88084c01da00f500b380c340612030b084a8000c16fa0c27023f81b1402e70401094c4059e09be0e410863819fc23b606c9032581a9c0c62061101b780fdc00ae0fef004f811fc0942007f0195810dc087a116d04558100423c60b5904ac80c0c10c6118680a7c137c000e067f03c2803041c8210c708ed81b240c9606a703188184406de03f7002b81dd4061e005500298396c190602fb0852844cc0d26101b017081f8c05d20801040a8204c0d960b5905bc810bc046a06c7004f8075c01ea04170074807f4154e00d303338051e08aa08ea801ec0594000e067f03c2803041c8210c708ed81b240c1e064b03188184406de03f7002b81dd40b120231001e82e4401ea0b7d00a3400f602ca0007001e81b14080211db0364819fc0462058902f281edc09be0785006083904218e064b01b780fdc00ae077501878396c1e6a02fb0852844cc17d2069300bc81f8c013e125f03638084400da007f086f8080a007b016502aa8001c0cfe0775001e82e440293021300768321400f20c26801ec001c23b606c900e4805b402ca05d3039d819fc0462058903db81e1401820e41086381c840d4a060f03248192c06de03f7002b81dd4061e0e5b001e842940d260741004f803d4029e0a4b00fe834540292075f03d6833d202cb0007033f81e1401820e4108638476c0d92060f0325818c40c22036f01fb8015c0eea06d103db808c4003a01c3001e82e4401ea0b7d052e8051e013e013785088429401570d09018480c2c2119003d8364819fc04620785072081a940c92064b0353818c40c22036f01fb8015c061e005300278396c190602fb085281a4c203602e1004f820040ffe105b007a827cc13ba0c9904f582784018e0a9e800ec08c40f0a00c100b58495415fd000980038015c0eea11db0426800740fa207cf03e681c7c0f9607d3005581ae40c460c45036781bcc1a1203f50864845c407be044301bf82cf4167607e101c281b74026e11c7038381e240f7e01c900b380db4176e0c8301558019418be01650374829cc23960395037d81c2400120dff05b980114061209090188819cc1a2e000b051a8039a001301c903df81e240e7600c300d982654007a00ef00a9809f4146a004d00a3824940012002702be809b404de07a90690405ae0f12077501188266c17210167836e81c1c039207bf03c481cec0eea068b03ab8030404620aff0139800ac04fa028105c8803a415c6030f002a81ba414f20c8908c081a7a026f00ab00038015c003a06cf01fa845c406fe06dd039d80e140fc207cd031181c7c0f9e07d303e8831141a120b3b059e8110c07be10c908ed81bcc0f96084d03ba816140aa205b303dc805b4026e068b01b682edc1bfe0b730641801940ada0e2b062f828ec0392000d000581c1c0dd2067302708229c1985013780558001c00ae001d036780fd422e2037f036e805b4219205b302a8817840b0a073b01c281f840c4607cd03e781f4c0fa20c45068482cf4088603df08ed81bcc0f96084d03c2804b406d6069f079680c3c05fe013502708229c1296096301e380fac1122039a809ac1b740f720d350383404b607ea077505b98320c228d00ab80038015c003a082703e981f44109a077508ed80fdc06de044102718463c245604a300328225c115a0afd0055811ac1822047101ef846c40d8e06c9009683304192e0481074181b4c0da208f303c4838b40ccd012d83e881f4c115a0afd060881b1c08e20775033f803040f0a0235005a811ec12020b070479811340da606670008802f601aa0a7a805ac19fc0f0a00c103ab81dd40da207bf00e482bfc04e602dd013e8320c172100ab80038015c003a07d101b780fdc088204e302518209c2456089703e98463c115a0afd003281614015610c908b880f7c0fc20383073a80bf406c20c608055c0dbc07ee044102718128c0bd6058500038015c003a0827091580194231e07cb03e781dd4016a0c97074182b5c1bfe06d10184815b406c20789049c81a4c18e600ab0369402d6000e11db03648183c0bd2058504568209c00ae122b044b8019409c6044101b780fdc0fa607cd03e781f44109a067f03ab80304025a047b0480802d4167a0d09005e804ce0612030b07ea402f60cfe0785044b81f2c0fa202fb017c83fbc06c202d7004f81a4c06360fd5007a83dc40896082d0702402d6000e005708ed81b240cfe00a9006081d5c0169) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b703c48390423b606c903248192c07ee07750071809f404e6092505a38071c039201cf00e681b141ca2105d050b8277413c20107084a81d64032a054100144041e0d4a06a701fb8201c100a09f304f5827a4140a0a09013781b4c09b60f048014c0014039206c500e68071c04fa00ed00778084c0f6e0e4103528183c0c920631030884254211a) (ReplayFast.packedGroup 1 0x107836881edc0f1211db036481dd40426027d069283d7404e6092505a38073c0329002980a78001c0da2))))
def a16 : List (Nat × Nat) := [(4,0x1e20e106002a413208003c0104052011), (14,0xfc06c03001700b404c822010007d03601700aa04101a80a4048011), (20,0xfc07c83c01c20c806002d415209904202000e807102080e0052011), (30,0x1f20e106403001680a904c82101000780388104052011), (47,0x128034019c07003701800a4048008), (85,0x2aa83841900a104c824810e048), (90,0xfc06c03201800b805a026411008504001d00aa04d0240104052011), (94,0x6002b810007f037010407803801800bc04c00e), (131,0x14107e03e41e00e106402d415209c04c821010007403881a009804802080a404802000c005002200c), (150,0x7403841a00c906002e01320940440214100050024010406a02900c0044018008), (153,0x15fc1c20c8050826410a048), (154,0x7e03e019808003c01c40aa05002200f006a00c), (155,0x1c20d806a03201700b4051026412408a044021c10804800c0054014004), (163,0x3fc1ce0be057829811c02e), (164,0x5041e00a904802000e204d01800a4040011), (167,0x3f01f20e1064030016a0a904c821010007102080a4042011), (178,0x169c2800c806002a414c09e04702000fa071024010406e029), (179,0x17007802000fe071036019c060029), (181,0x3f018008003e81b00b805502080d4052020), (185,0x10007e83e41e80e106c03341840b8054828813c09c04902280f8078), (195,0x7e03e41e00e1064030016a0a904c821010007102080d4052011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a7031881844042201f903628482c1156040105f48247402f203bb094c81b1c04020869023a811ec1d1e007f04078199c0946085d00dd407e6042206a50353828040c96073b0642832841496007f03af81de4010e04a102518282c0cce0475042e82124174a084700e1c225c177100f1801780024007a00cb026f8001c0cfe0785006081d5c23b606c9032581a9c06de03f7002b81dd4042600ed007a8070c042e077303dc81b140fee0401007880c241fde009f023f8129c09420959003f810dc087a08b304408227c077603bd0596805e407ba000505a9403c60012003d00658001c0eea067f006081e14005e02130076803d40386021703dc81b14080200f1026f81d5c0c9606a703188184406de03f700fc8027c08fe0b59043184a6203f3076f006081d5c0e3e000708ed81b240c1e0631030880dbc07ee005703ba80b741fde02ab018583f541a120b3d059d82744004601f909204085e09be067f03ab8192c0d4e0631030880dbc07ee0217004f811fc0942007f021b810f4190a02010362805dc02f201690200810cc0d8e042b04ac8104406160a76810bc137c104e07cb038f8476c0d92060f032581a9c0c62061101b780fdc00ae02dd001583fbc055602fd018480c2c1faa0d09059e82cec184e06c503fb822ac08020bcf094c80e1c08ea021700bb805e402d2043301de81b1c081603a9036582ce41102004502518125c05e50217830781844167a0c270362822ac09be064b0353818c40402108f05a2801fc0cce06c70251806ec07a201ed842e83e0a038700f501098137c0cfe0785006081d5c23b606c9032581a9c0c62061101b780fdc00ae077501878015400a60c83017d83fbc05ae009f023f8128400fe0c85036281004123a081d094c400be0012003d00658137c000e067f03c2803040eae082703e58476c0d9206a50307819240c9606a703188184406de03f7002b81dd40aaa07b702f281624046201ed05c88084c053600ed007a809f4013e02dd001783fbc05fa03090185815c41faa105f082e8342413ba0b3d04f08309c13ca06c5050181fdc1156040104c982f3c0e1a038702d88068c042a06d300b38085c02f201690219837ec0d8e041305f98102c0e8e06cb010481b4c0f6e027700e182a5c13ea0295014b81c4403d301e9010fc090c164d021782aa8183c0c220b3d061381b14080207b7026f8192c0d4e020101018423c168a007f02f38199c0d8e0ba502508128c07a20897025a83554120102158318845cc1e0e007f065c81b1a041301b900ffc09b403f7071100ca407b6000e11db0364819fc04620009001e8032c0b1205e503db8137c0f0a00c103ab8209c0f96063101b780fdc00ae0775018780144009e0c83017d83fbc165a02d703ef8027c20ba0211007a809ec193205a900f6809dc080e01c900e182f6c1e6a042f036281b1c02f210cb040e822ac1d1e0203054b80eec0cce05e70369821a41e5501ed82d4815c40bca07b7026f81a940d4e0a0103248192c06de03f7013881dec17060bd90502827a413d609f3013681b4c03ce081d07828134c1b5606c480f3c1b4c0c62093908b98135400fe0ef68065c001c0cfe0785006081d5c23b606c90307819240c9606a703188184406de03f7002b81dd40da207b7011880074016a01c700e78070c039a06c503fb8032c172202130076803d404fa009f00508249405ba0fef00c681dfc05560bcf018480c2c070e0fd5082f8342413ba0b3d04f0806540e2201a300dc807560da60f0700dfc44140d8d01b983db8059c18f901a380ef82952032b06a703528279414060993038681c3c13ea09eb040682a7a021b077503db8059c040201df00864032e0cfe06d1011881edc0f0a06a50353828040c92064b01878013c19060fef016b8027c20ba00f5013d83264124a077b07d6400f6000e11db03648192c0d4e0631030880dbc07ee0009002b81dd41c82003d00658137c192e0861023e8129c00fe032b021b810f4032a0ef3077882d640e7607b900b683214080a021707d28425405c20f030725815040337000506a34065608fa0861026f8209406de03f702aa8167c0b12098101a883c0c05b20a75045a82ee4098e04010465824cc030f085704234032e007a000707208476c0d9206a50307819240c62061101b780fdc0012005703ba81b440f1207b700a7800a4045e019b010f8061c01c60c7300738030c00de069306f48311c1e060989017382b7406d20b87018580b7c06820493084a8366c0da6073703a482a5c019600d5082e8290c147e0a5304928059c0ebe0bfe80c3c001c23b606c9036880024007a0029010f8066c045e048300c38053c0f6e0789072080fdc00ae07750109803b404fa092500d18065401860075003b802fc1e060c8504ce8081c0d260de90362805a413120e51036380c34212a073705248355c0046075f00448443c0cce06d3042482a0a034707b7039081a940c1e064901fb81d6400e60c8504ce83d74040e06c500b481e8c1ca206c706858425403da030907854065601da021303db81c840d4a060f032480dbc07ee005700d18160c0a82000508748309c02d206c5036383944032a0745017080c2406060c91016f81b4c02ce026b0680833bc0e6e0a4080d1c0dbc07ee00570781806540616099680cac03b423b606c9002b842540e6e0003008381b14032a084b01868419c07ba0e3880cac476c0d921095008381b140f6e07370524818c4211a0d090001803b401e20213041281a940c1e0649030880dbc07ee0023000f82fec02f206c706ab846bc05be0d2500c281b4c18ca0321003f8444400f5018583d581e040f6e026d00b3846e2020f0003039b8054c01da016d06138152c1a29002980a78001c0da207b703c48390423b606c903188184406de03f7002b81dd4005200c3003a801bc00ee00bf078181a4c1bd20989017382b74061a030b016f8351c212a073700838039c188e036905c380d0409260d9b036981d24152e105d00e68290c04e5010781fb8015c1c820f03084a81cdc020d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x667050a83424167a10f5003f8128409460475023d812dc0966048f04408080612220bd480fcc137c0cfe0785006081d5c0d4a06a705008183c0c92064b0318818440eea0a1907ea8277c1a1209e3059e807e4013e00a3023f81ddc094e04a1094c8282c00fe0437021e8100410ba0a770362825cc21ea0bb9024681a4a03f307df026f8209c0c96) (ReplayFast.packedGroup 1 0x18f06a50353828040c1e06490325818c40c22081d01718206c123a042f034981b14018e00d100fe841040da6))))
def a17 : List (Nat × Nat) := [(20,0x7e03e41e00e1064030016a0a904c82101000740388104052011), (23,0x1f20e106403001680a904c82000fa0780388104052011), (30,0xf907083201800a904c82101000780388104052011), (99,0xa004001fa0f907803841b00c806002e01680a9050027c13809904b82000f0071030012008203f01e00d405202400f0070028011), (101,0x3f01f20f007083201800b4054826410a0800388104052011), (120,0x2820f907083201800b405482641000780388104052011), (131,0x2820a903e81c40aa04d0148080022005), (134,0x17007e03c018009004001fc0fa07102a814008404101c00a40440200088028010007), (194,0x17007802000fe07d03d81c80e206402100c0056029011007002200f), (195,0x3b01780bb05982c014808c), (202,0xddc635064016809003a), (205,0x1e009004001c40d004d0148080032011), (209,0x14107201d00e206c0328110052024), (220,0x1c0c2e00f004001fc0fa07b0388190060029), (223,0x554088033819009004501c40900300100044014008), (225,0x3f41ee0f2076830814e0a2), (234,0x15502200f907083701b00cd064024011407e03881800900300100044014008), (243,0x5c02000fa07c83c01c20d806402f81700a904f025c10c08003f01e00e206c02400c0052016), (244,0x38181fc0ee07103781980c8057), (246,0x7e83b01a00cf06682f413c09c049023011404c), (252,0x169c1fa0f907803841b00c806203001700b4054828013c09c04a822010a08003e01e00e206c030012008203f0148078028011), (253,0xe04635064016809003a), (255,0x38118d419007f03e81ec09003a), (256,0x10007f83e81d80eb06f02f815e07e), (260,0xc6a170078032010007f03e81ec0e206402400e8060029), (266,0xb803fc1f20f007083701b00cd06402e015209e04b821810007d03c01c40c004801800a402c011), (271,0x1c0c0fe07703501980c8057)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d83db8015c07ee036f06ca811141a7611db01098054c04fa005d0492807341e4e020902ff8200c0bfa0f1d06d78085e21c60c9d06b5408260f6e005701fb80dbc1b2a08250222834ec1fd20adf0410817ec157a0ba507cd820fc1076083d031e8342406a20e8f058783764039201cf01e98338c122e103901d0407360f6e005701fb811141a7607d903ea81fa4020e0ce501d181cec02da0c80802ec0ad40eb2005c8052c1e240026036f01fb8001c00ae0c83016f80b64061e0d9507258013c00a208250013811141a76000903ba80304069a0c65005283264039a0daf08a98034401aa07dd00eac35ac1c1e031108aa407361cb6018d85e982aca014b075703db8417400ae03f70222834ec23b60213007a809f400ba02310492809cc014a01c903aa8041c1e4e0d8306d780f641e3a016701cf821dc0bf60cef02c88068a020f0825002b80fdc088a0d3b01b781f640faa0c0705e9833940daa0e8f0334401761a76061b03288359c056a0ce503f481cdc00060a2707c381b5a00270027022280fdc000e005703ba8476c00ba0013034681bd41ade0b910753803b40e6e000304a383cf4003f010901cf4004e00ba0007002b80fdc004e0445069d800240eea07890009818bc0c0a0aeb08c2843fc180e07370341805a4003e00e30061801dc21da099d071982622003f016908c281cdc0c5e10ff08ed81a140f6e021300768041c181a001f04a3838ac0d0206630050c1fd416c9001383db81e2400ba0007002b80fdc004e0445069d80dbc0012077508ed81d5c01820b910109803d404fa00130118805ac14ba0925004f8028414c20b7d05a380724039e01cd00c682b24006a0fef03bf80bf40616105d001783a8c07b207e901cf83c9c06fa01a300ea81f74236a0ddf03888228c03720daf026d807e6154204a280eac1dd4103e0821043f817ec174a0487031e8319419e6066106cf801b41b59002f830a835e2002700ed010981d5c0f6e044501b780fdc00ae11db06b3800bc180e02ab0371805a4181a099d0101819b400f201ef042480c4c17a60b1f037b820cc00260a84802ec001c00ae03f70013811141a76036f000481dd423b6030f002980144009e02fb002e81a340dea0d6f035e819740c4e0757006081e141fde0c0707538396c0fd206eb039b8000c1f8e06a101d183a8c02d20a2901c684084204606df08b58027c20f2079703dc8076c018f022107a14017607ee0007002b80dbc061e0053017d83654190600270222834ec001211db03db80174018e068503208181415d6118508528406c180e10c703f181fa41f8e081103418365c1d460169086d4031e0f6e078901fb8001c00ae036f01878014c05f60d95064180154088a077508ed81d5c01820c9900638232404620fef000e81ff4102a009f00e48062c1fd20d8300d3c339c22a5018b83f483a8c22360d7900018060e1f8e0a288063c0fdc000e005701b780c3c00a602fb02228476c1ace0c07072d844cc0fc606e3034c83ddc02d20f6f0069801c6109209b905e94017607ee030f002980bec1b2a0d3b002e81a1421fe0641030282bac230a10a5086381fa40e6e0fc705134017601ea07b703c480fdc1906030f03ba81d5c0182002f0026c08c4007b0fef004f400be01ea021301fb8359c23d60c07004f81b8c23ee016906328080c03de06f68013c0dbc07ee000900038015c0eea003d001780b6c19060027064b82b540b3e007f05c8839ac1de5002781b78001c00ae03f7001e800bc05b602ab06418209c0f96071f08ed81b240d4a06a705008183c0c92064b0318818440eea06d103c481edc004e0b9100718039c18e600c3003a81a4c1bfe0ad701768378c173a02ef062380c2c1b3606cb059081d241a120b3b00268082c04320283049280174152e02870145841740e7201cd051f8008c04e6018b03948060c034d005d832581a9c0c62061103698136c12d20939046e40136007a000703ba81b440f12036f01fb8015c005e02db06418009c01c60077000480aac00ea0d47036281fdc0c62082705c8831cc0d260b9d03088030c15ae0d9b01fe80c2c1bfe02ef06f18039c0f6e07cb032581a9c133a0f5d01038085402f20169036981b1c1a2601f305a68372c1b92066705c9820e4198d0027800381b440f6e078901b78015c07ee003d001780b6c05560c8308ed81b240c92064b031881844001207750109803bc01ee00ed013e82494018e002700df81d9c0eb6007300388007c1eba0c8500bc805a40d8a06c703fb83944169a105f0532827741e1a09e1007881b4a004f078901b78001c00ae03f7016d80aac1906071f08ed81b240d4a060f032481d1406120d51056b80c0c0d2605830061800140092081d017283cb40d9606c500d982474009a04db001381b4c01a20f11002e82d5a037f00ed036880dbc00ae03f7016d80aac23b606c9035281a9c1402060f03248192c0c62061100ea8120c14ca090f04218216c10be080f059083424167a0c27036283724037d01d5836881edc23b606c9013e8249401da021301b78015c07ee02db01558183c0c92064b0353818c40c22027300e380724039e06c503fb83944179e0fd5082f80e1c07120d0904ee8068c167a09e100ea803c604de02088063c001c0da2078903db8476c0d92027d04928084c06de03f7002b800f4005e02db064181f2c0c92064b0353818c40c22000903ba81d5c0aea059900b5808c41bfe0ad702cb807240ad20309018581b14042a105f03fb81b4c13ba0bcf0137827840b22038700d180822005f003d038f8001c23b606c903078192c0d4e0631030880dbc07ee0009002b81dd40cfe0757006081e14019604df0017803c4172200e904ca80c3c00aa005100278320c165a0fef016b84174018e0fd500fc834240ede07b9059e82cec0d8a120b020082fa402f203dd094c81b1c046a000d08538027a018f003d01b780fdc000e0057033f81dd401e20b91064180b5c23b606c9018783fbc0182078504ca80bec009e0051002a803a4001200cb026f81d5c018d) (ReplayFast.packedGroup 2 0xf2f01af82e9406f501d583c48326401a200d500ea408860f6e0d83039d805b404060c81068a807bc20ee128a810bc0fdc042d021981b780fdc00ae0c83016c8392c00a6030f022281f641cb60f03080381fa42102086f04398120418ca117d025240826000e005701fb80dbc061e0d950412834ec23b6061b03288359c1cee0bd3034c807f40cd9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1106798376420420109083b403760f6e0789079380fdc06de030f06ca81dd40fba07ef04048200c0fe205fd010b836bc1e3a092501418075400ee00bf006e8081c1ad6) (ReplayFast.packedGroup 0 0x447))))
def a18 : List (Nat × Nat) := [(9,0x1f80f907083001680a904c82101000780388104052011), (15,0xe806c034019208802a812008a005), (19,0x7c83841900c005482641000780388104052011), (23,0xcc0490210098004), (30,0x13406c02e01680a004c82200e805501e00e006a024), (38,0x13406c02e01680a004c82200fa05501e00e006a024), (46,0xb4e14107e03e41e00e106482d41520a004e026412e08404001f40f007103001200780340148078028011), (56,0x1d00be05c02bc1520a6047022010e02e), (80,0x34019a0af0500244110087), (82,0x7e03e41c20c0054826410808003e81e00e204101a80a4042011), (99,0x53019807503601980c8055028013c09a04402100e806a02200f007001800a), (110,0xb4e14007e03e41e00e807083081800a90520288132097044021810808003e81e00e205502080a404201e), (120,0x6350b803c019008003f81f40f60710320120060029), (131,0x17007c83c01c20c905a82a4132097049021c1000710360130090011), (193,0x13507403601920c604402100aa02400a0030010005), (197,0x4d41d00e106c0324132097049022811008704201540980480148090028011), (198,0x1fc0e805c02d81520a4044021c08203f), (211,0x7803841b80d806683241700a90518280132086038818008203f), (223,0x14107e03e41e00e106402d415209e04c821410007102400f00680300148090040011), (230,0x2e014c07c83c01c20c905a82a4132097049021c10007d0388154090011), (234,0x14006002a411608604202000fe07d0388104070030), (252,0x4001fe0f907503a01c80d806102e0144078), (260,0xa003e41d00e106002d415209904202000a804101e00a4042011), (267,0x7f83e41d00e105c02781320970490218108078), (268,0x1f20e106a032416a0a904c821c1080780240104042011), (272,0xb805301e00e806c033019209e04e022010c08404001fc0fa07102a8120060011), (273,0x171074036019208804302100b4055024010807402f0120088038014008803c014008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x669084c81b5c1d1e0059000581b541a9200a50573403be002e0789001380fdc000e0445002b8004c1856036f000481dd423b60089004a8084c01ea002d01e982dcc0186054100028442c01330fef0582400b60122002c804ac1e240eea0b91007382b94193a10d88048c05b41b11008983db81e240eea0685033681b5c0eae0b91039d805b4042600ed05248267404060089003c80092002f07b703c48009c07ee000702228015c00260c2b041380dbc0012077508ed80c3c00a60c83017d82dcc15ae0b2d016b80b7402f203d301f080e8c002e009105d280194062210ed064c8025404220283004982c140d02037700e482c2c18c9009383e681f3c0c32121d08758024a012b11db00038015c001203f701b78004c004e0445061580c3c00a60ad7064180b5c05ba0b7300bc80f4c07c20091041382e9406220065059680e8c05f6005503db81e240f96071f03e681f3c0eea099d0101801e400e60093004a807bc0132001d05b08180c0d1e0679068483194141e0233002180034023e0a3d01394026607ee01c900e7842640d2a06e100218136c1ecd0095834181b540392001c8049c1f2c0f9a07cf030c848740dc606d7034c834240e760a0f0021844020123078903e781dd4005a020b0108801a4130e006f887f81a040d0610bf0331401a60f9a07cf030c84874139e06d7068481cec167a00208016c1edc0eea099d01018024400e60a5b00e4800740d060e8f03314005e000e005700138111407ee0013018780dbc00a60b2d01d182dcc07c203d300bc8320c05ba0ad70027801440f6e078906158209c0f960d3b000481dd423b60213007a8054c04fa099d0101801dc00f2007300ed8077c002e0ba5018a80c44005a003f00f78011c09b60c650251808cc0922009f002ec239c0d0d00478347840cc0d45003f8341840cc0d2d002d83db8263c0c9e0619034281b8c0d3206d70051841e4013e01eb039d833840f860d04800bc1dd40f6e02130101803b40f120091052d81cec03920a49001080074011206628009c009c088a036f01fb80024000e005703ba8004c104a005d000b835bc180e0ea705e981bac0e6e000307da819d402d2001100128082c01320e8f061a81d8c00da0092800bc0174000e005701fb8009c088a0d3b01b7800240eea078900348005c01c600e706398030c1ad60ac9064e836bc22a600d503ee8383c10920d2a800bc476c00d20d6703db81e2400ba001304128001c00ae03f70013811141a76036f000481dd4042600ed00a9809f4124a0017018680c240616002d042482e94062a11a9003280c441ad600bf003780f4c14e61077001d8389c1b5e022108bf80e04008e003f002080bf4159202df03ee843bc01ba0f588037c1edc0f120007002b80fdc004e0445069d80dbc0012077506ec805a4133a0203003c807bc1e5a0b1f06d78360c02c204db0751823bc0735002d813e8084c0f6e0789022281dd41c1e0e8f06ec80f4c00760daf0016801dc1a25003b863282c3c038e01cf04d1400b61c1e00f3010983c9c0f6e077506d78059c04d2026b00f8803541a26006d00ef83e7c1b5a0095000581d4c030a0d010016801ba002f00f700778084c23b60d6703db81e24104a0007002b80fdc004e0445069d80dbc0012077506ca8005c10920ba508d480194062207dd06b581fbc0fda10ef005f8365c1e5a0d83075180f640412039f04ab80c0c07020579016f803741eb2003b07fc828d40366000d0713832b41bb102098401835ac1f6e0217065680bc41b5e0dd90784805a404050017813e803cc04260f2708ed8359c0f6e078900138111406de03f7000481dd41c1e0e8f06ec802941b5e01670134809ac01aa0d130722807c400ee006d00ef805b41b5a009507cf8360c002e000b03a9806141ca20d25001683402014b04db064d8319200df00f3010981edc0f1207750134803541a260e4500f8801b403be0dad004a8005c1a4a01848034c1e2400ba001304128001c00ae03f70013811141a76036f000481dd40fb207d703ea8301c17a600690071831cc018600750037801dc1e0600a5018680c2c1a8e0d9901ec83394073e02fd01c080b7c0412020b08108083a041307b701038267420fa01690610832740d2d01078371834bc0cd900a584128111406de005705e980fdc180e07d503eb81f641a7602fb04c4844cc19ca0697033282bc40d2a016904258316a00d3001304128009c088a036f00038015c17a603f7060381f540fae07d903db81e2400ba0d3b000481dd423b602130076809f400d2009104928041c061a030901858029405be0ba7017e84a2c000a02088052c004c00ba078903db809f423b60009001381114000e005701fb8301c104a036f05e98084c01220925008380c2c0612030d03ba801a401da072103ea81f5c0fb20d3b00528308409b60c65025183e3c09020b0f025784204038e01c900e781fac1b320af101ec820c4073e043301c0825a4099e01cd017e8001401ba020f89458082602d208fa80e6c0d2c069208d08052c084c0f6e0775083e832840406020706cc805e400ee007901cf80e040149010788ed81dd4000e00090013801a404fa00ed04128111406de005705e980fdc180e072103db81e24060602fb05b380b7c0b06054100028443407b2039f01c08029401ba0fbf06328262c0b020b0e806ec1d640e6e0a268052c084c0f6e0775083e8059c04d2026b01018081c02d2006d00398077c0d5606170326819ac1b5a0d01000b8289a012306e30747819b200d3044501b78015c0fce0069042582bc200d3015300768084c104a044501b78015c17a603f7060381f5c0f6e010700e68273c1a65005d80098009c000e11db010c835bc23b6000700138004c04320f27002880dbc07ee0057064180b6420ba02df07258013c00aa030f0412811141a76000903ba81e240f6e00a5002e8082401ba0821041181c8c0bf60abd05d2820ec0c7a035100fe808cc1ad60c9d06d78454c03e20c99003a801a400de007701038083c05060b6f00488271c0445) (ReplayFast.packedGroup 2 0xc27030980244168a06d48079c1e2407ee000702228015c1856036f03ba8476c21da00e30109803b401ea002500b68321400f200148012c1a04013206d6800ac1cec184e0025000a8369a01df001703db81e24004e03f700038111400ae0013061581c7c0f9a07cf01b7800240eea11db007780b6c15ae02ab00618001401c602130076809f4184e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x903ba8476c01de0ba5003280c4401e602db056b80aac060600c300028012401c600ed013e8309c19c606d7034a83424030a03d30539802940db201b388bf81b82030b) (ReplayFast.packedGroup 0 0x160f6e0789001380fdc000e0445002b8004c1856082703e681f3c06de))))
def a19 : List (Nat × Nat) := [(2,0x3f01f20e106002a414009904001f40f007102080a4040011), (9,0xfc07c83841800a904c82101000780388104052011), (10,0x2200e106482a413208804281c40a004d0180080022008), (11,0x1f80f9070830015209904001f40f007102080a4042011), (18,0x2680d806a03301700b4050026411007d02600f0070029), (22,0xb803f01e00d806a03381980c005c02d015c0a904c822010007d0388104052011), (29,0xbe03fc1f20e807083601a00cf05c02d410007d03c01b00aa03c), (31,0x13406702d816807d02a8138048014), (35,0x13407f02d816807e03e8154048014), (46,0xe606b033818e0c205a021809e034), (52,0x11006a03381980ae04e024010a05402800c0052011), (55,0x44019c0cc05a02b812409002800d0052011), (68,0x3c01a80cc06002d015c0a904001f40e205402080a4040011), (72,0xce06601c40a2011), (73,0x35019c0cc06382d813809704802140a805001800a404c011), (74,0x2800f907403841800b4057026410007d03c0104052020), (76,0x13406c02e01680a004c82200fa05501e00e006a029), (110,0xa0821008802900a0044010005), (131,0xf006a033815c09004001c40d80540180098040011), (194,0x15502200ce06602401140710180080022008), (217,0x1fc0cc06002d8100057026010407803801b80c004c016), (230,0x3e81ea0be05d82d4154095)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54101f082dca000300ed0048805241a9e0ce3036a842641a12000105a2401ce07ee000702228015c185607cb038f81f4408fe0d3b01b780c3c00a60c8305b982cb405f602dd00bc80f4c07c203a301f7822540736090103cc801cc00ba0785003c81b5411ce06d8802ec01740d05007983dc81cec0f1a077503ab80304013e00e901088029c14960c85065081d7c0e660753004381de400f20fab067a401ce01ea0073034081d5c014b00c105d4401ce01ea00ed010981dd40e760c850650801dc00f2007300108058417520682801ac004c000a03f701b78009c088a04df0250811d408fe04a3064b8001c00ae0d3b000481dd423b6006d005280f4c180e0a7301d08359c1fce0e2701c881d5c0182078505c880a6c01ea009f05be800d400560fef015582b2405fa0309018580524005e02170455810041b5e117d06ef8092406c207dd040f82af422a60ba5041d8383c12b6011f80f8803ce124e02988052c11ec000e005701fb811141a76036f08ed802941d460049007980c2c023a057f017e815742151011d8024803cc06160309044a81004115603d9026f80dbc07ee11db06ef8046c0b06043301f4843940fb207d7089e829dc1729011b856480bf42036010d8466841fc1acd00f3826f80dbc07ee096b02c180bea014b0007002b80fdc088a0d3b01b781dd423b60017004880224172206850317818141fce068108c2831b4218e07b9008281fa4174e10da8044c03b402920d83030a81c84221a0003003ac18cc2131006d81fb80dbc088a04df02508015c1a7611db01878015400a60c8304b580bec00ca0c07083b8359c15160d828032c137c07ee096b002b80dbc1b2a04450250811ec09460c97069d8476c009203a301c6815642152080103fd81ff4102a042f01f6816ac082e092d010b81f64154d0049844a81fa407de004181cd83764023a0e26800bc015c23b60b5d02a380e320027000501fb80dbc004e0445026f8128408ea04a3064b8001c00ae055502f281624097a0013041380104061e001701e9829cc20ee09a301d081f840b6e0391017e8022422fa036105d24005e000e0027000280dbc07ee0445026f8128c094204bd000980104061e005706158209c0aaa0789000481dd4002e004905d280c4400e9004183e5816240bca04df002b80fdc088a0d3b01b782cb416f202fb01d180fbc0b6e089501cd4004e06de03f700038015c000a058905648009c088a04df0251817cc094204b9025e8179408ea0c97000481dd423b60013002080f4c180e0a7304d182de40742043306b383f9c1c4e030b02db80e4408260b910464845f4035a02fd0177823920083058902f28155409be0007002b80fdc088a0d3b01b78476c00820ea301ec8174c18720ddf044a810cc0612030b01f4843940fb207e9083f80bf20083078903ba80104172200e307f3801dc220d004180488084c01da099d003c84434184e0d82800bc02440f6e000502aa80fdc004e044501b78325c00120775004a8084c01da099d0101801e4184e0a5a8009c0dbc07ee005702c482b24088a04df0250812f40bca047b02518325c1a7611db01878320c12d60b79017d810bc0aca10a902b88177c103a03ed04008105c22e607e901d1816c40719000580038015c07ee00270222834ec0012077508ed8004c0fa207cb0615800140dea0ea9035e8189c0dbe0001039d81ee402da0017000a8082c01da014d06428328417220077003681a3401c6094303b881e0c0f0e0af9002080f4c20ee03a101c28368c0722014b00e28072c038208fd03d280574134603ad00a181c2c01ae0d068020c1f2c1d52082701b780fdc0dd60fb50006807bc174a070b01888136c0d4204a3076f812441476002d808d81bf2002f03f702228015c185606df00b681ee40e7607cb075480004104e0d3b01b781dd4061e005305b982cb405f603d301f080e8c0dd60f8d00068047c0cea002105d280c5400ca11c301cd40016004e03f700038111400ae001306158209c0e3e07cd03e780dbc0012077508ed81e240f6e0017000280c340612030b001680294174a00650188801d404fa004901e9829cc01e6016d084c81b5c0d2a06d9001d802fc008201b28079c009c0eea0007002b80024002603f70222830ac002e0005018681e240612030b00168029406de082705d280c4400ea004901e9809f402a600ed010981edc0e3e07cd03e78476c133a0d4f04c7801dc00f2001506a6842640dae010d001d81b8200eb07750071831cc00ea007706a381a520093009103e681f3c009100a583c48009c07ee000702228015c1856071f03e681f3c1a76036f000481dd401e603d3053980e84072a00a500b6819a4213206d900008016401de00e7063982b9c193a06948077c002c0f960d4b051a801141bfd00a583c481c7c0f9a07cf00038015c0eea00ef01058084c01c600750052403ce0f1207cd03e781f44000e005703ba8024401de020b01098038c00ea08fb000a81b5201df078900038015c0eea099d0077801dc2211002d800280c24061a001703c48009c07ee000702228015c00260c2b041381f2c0e3e07cd03e780dbc0012077508ed800b407a60a73083b80e840fc20395004482e94062210ed0071803d401e6016d0340842640dae06d9034a81d5c14ba00410486403ce0eea078908768038c01ea00ed010980fdc000e0445002b830ac0f96071f03e681f3c06de11db04ce801e400e6110b000a82c7c213206d703928297412190089801380fdc000e0445002b830ac0f96071f03e681f3c06de000903ba8476c011200950109803b401ea00ef00b681a040cd21099036c81d5c01820a5d000080164001602fd0022828d201df071f03e681f3c133a00790052c0054163e0669000584262005b000501868005c0f12002701fb8001c088a00570009830ac104e07cd03e780dbc001207750048800b4174a031108768038c0093021300768267400f200150873400b6002e002701fb8001c088a00570009830ac06de000908ed802540426002c8002c005c0009) (ReplayFast.packedGroup 2 0x6d903ab803040f0a009f001583fbc05fa0309002280bcc22e60361037082e9415ce066900f88002c02a70059056c4052e104e071f03e681f3c0fa2047b023a8137c0eea0091000082e4421fe068103418351c184e0c5b003b8082c0cc600e3065082e940ee201ef00fa8225c0d1e090105d78050e105a0df88043c111406de03f7002b80c3400f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f702228002406de0d3b00028325c09be04a102518004c1856007300438052c20ee07e101e9829cc104e07cb038f81f340f9e047f03ba8476c01ea0149034081b5c2132) (ReplayFast.packedGroup 0 0x116038a040703b8810cc16ea0bb10208829da0057003500138001c00ae))))
def a20 : List (Nat × Nat) := [(0,0x5041e00ce06602a412409004502000e20300148080022004), (2,0x7e03e41c20c005482641000780388104052011), (9,0x7c83841800a904c82000fa0780388104052011), (11,0xe807203841980c906102a41320910420120052011), (21,0xa083e41c20c005482641000780388104052011), (22,0x1f80d603e013c08e007), (26,0x7c83841800a904c82101000780388104052011), (32,0x3981ac0ce063830810c084), (34,0x8003f41d80e607203841b00d00678308144099049022810a05d02a813408203d), (36,0x1ee0ce063830812e084), (46,0x73035819c0c706102d010c034), (50,0x7e83e41c20ce06482a414009904b825410807c03c0180090029), (54,0x1fa0f9070832415209904201f00f004802080a4042011), (57,0x1fa0f907b83d41e00e106483001680a904c821410007102080a4042011), (58,0xcc045013000c004), (60,0x1d00e106c03241700a905002641220880428120052011), (67,0x1f20e106482a41320910428120052011), (68,0x14107803381980a9048021010007101800a4040011), (82,0x9a02d00e804101a80a4048014), (119,0x5041c20b805a82a4132088042815c08c02f0130044010007), (121,0x17e07f03f41f609e04e024811408003f81d80dc03e), (134,0x35016809e04e0254108054), (141,0x6c03501700b404f02701320960450220108018), (142,0x1fa0f907b83901c20ce066832418e0c205a02a413208804201f0098029), (143,0x2fc0fe07e83ec13c09c049022810007f03b01c407c02f), (161,0x4001fe0fd07903b81d80eb07303901c20ce06602f015e0a204281f009e04d), (165,0x7e83e41ee0f507803a01c20ce06603081800b805a02a412008804282000f807102080a4040011), (169,0xc005702000dc04101f00e006002f014808001c007)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3d05c84013e000e000503678015c001211db037981c040c460625031c81aec0cb60c45068482cf41422002b0008800c40dba03d9021c80cac00fe000b039b81dd402d2004f03458030c1c56020b0595844e403de0e8503844030e000a0007002b800240d9e11db037981c040c460625031c81aec0cb60c45068482cf41422002b0008800c40dba032b003f80cbc0fba03f503ba8014416a6054105eb802260fc602fa8028c030c017e014a8027c1dd401820b9105a98496401da0e388018c01fc065e075901fa805bc1a8e0033015540046005600050312818e40d76065b0622834240c460a11039b82cf4000e06cf01fa8476c0de6005703ba8004406da068b001882e4401da00dd000bc251c003d00118004800140e020639035d8196c0c4a07dd00038015c0d9e03f5060381ba402d2002b0622834240c460a11039b81d64167a11db037981dd400220ea301ec81fa40fca039f05d380424145e0bfb0715839a200230005031c81aec0cb6062503ee8001c00ae06cf01fa8301c00560623062283424167a0009038081dd40dba07b90008820a4104a00170345802241721002b8005800140c4a0639035d8196c188a0d090311828440e6e075903ee82cf4000e06cf01fa800240e0211db03798015c061e0055002980144009e0e5b089981a7c02c2032f01958320c200e02fb001981bec05c207e903f1805bc0dba03d904a58252402120a1f0015831ec1d3a070904df8034403e600c78547819ca005706f303808188c0c4a0639035d8196c188a0d09059e828440eb2003300b781b7407b2094b037d810e4065600bf039b81dd40dd2002b006383a140e12017980eb8416202df01050810830c2018f06e9037d81bcc0c4a063900638406c07b2040104008252c13160c2480b0c0014000e06cf01fa818e40d76065b031281f741cb6069f00278014400a6005501878002c188a0d090311828440eb20b3d000481c0423b606f3002b8301c0dd2016900ae80db4018e0ea301ec8100416e207e904a58262c0df602ff00eb82644203500c78312818e40d76065b0622834240c460a110345800c40f0a070100b4802fc0e6e0759059e819640d7206dd03dc8041421ea0a2905188076c03be0b7d083c8031a02bb0639035d8196c0c4a07dd002b81b3c07ea0c0703748014c061e0c4506848188c1422073703798320c05f6003303f480e8407460ea307e380f84071a0a2f085c820a400470bd303394002e000a0625031c81aec0cb60c4506848188c1422073703ac81f74167a0007036780fd40012070108ed81bcc00ae0775038381e240f6e000b00118209406da00110190801fc0656043f00ae81ba407a6039304a480424071a0161063980a7c0d3d016183808084c01da0a4901038355c0ebe09bf0881819ca02bb077500038015c00120005036780fd40c460625031c81aec0cb60c45068482cf40e02070703db8002c23b606f305088008c104a036d000881e240e6e07dd00b4830b40416021305fd838ac18e6054100a5c26dc0d3d00118312818e40d76065b0622834240c460a11039b81f740e0206cf060381ba402d20bd3033983a3c00220d448011c1e240eea068b0060808c418960b7c8005c0024000a0701038381edc0f120625031c81aec0cb60c4506848188c1422073703ac81f74167a0007036780fd423b606f3002b81dd4061e005500298396c2266069f005f8002c065e0325003f80cac087e0c83017d800cc05c207e903f18008c05b2002b037480f4c131a0949008480e3414a203b701d980ed40ebe004585a68211a0057070103db81e2402d20f6f0616843e40ce500238379818940c7206bb032d831141a1206230508800cc0e0e070103458406c24be0815087d4002e0e0207b703c481cdc0d9e03f5002b8301c0dd2016907b7819cc10920bb70345808c416fa0211007a8029c149602030074843dc0ebe01f5006980cfa000b000900038015c0eea11db01fb80dbc000a063703108195c0d6e0d4303788187c0d9a0d09022282cf40056071f0413830ac010e0b3b036d81cec008a04df064b82b34094204a303ab803040f0a126f023a8466401ce0b9100768251c1b0a002305da8361c00160391053983ac40ce203a508be4039e0f0a06cd061581b6c0e760637035b8195c1a860d09030f818840e3e0b3b01878014c1fde0b73004f805bc07a600a70039c3e640dcd0045800280024000e06cd01fb8111400ae002b061581b6c0c6e06b7032b8350c1a12061f031081c7c1676036f0413818ac010e0b3d08ed81bc40eea070303c4826bc03920045016d8320c02d6007301e9829cc176a039101ca8052c01ce0c73034e832740e0a00d585c58035403a5014b837c80b6c0e060637035b8195c1a860d09030f818840e3e0b3b01b780fdc04fa00ef058782c6400760671025282edc1a6201458188845f200e709af036d818dc0d6e065706a1834240c3e0621038f82cec0dce0d8705dd8317c04f20385058782f02008b0703034481d5c0039002b800380024000a06cd0222818dc0d6e065706a1834240c3e11db03788188406de03f703ba828440eb2002b0381801b409be0c97025081a2408fe0035806081e1417220031059a400ae000a0009000381b34088a005701fb834dc180e06e70310818dc0d6e065706a1834240c3e0a11039b81d64167a11db037880dbc0eea078900098009c1d4603d903f480e7c174e0109006e828bc01c60bfb018682d9a004f0621031b81adc0cae0d4306848187c1422073703ac82cf423b606f1036d826bc1b0e01c900828317c028a02ab029f828c2002707890310818dc0d6e065706a1834240c3e0a11039b81d641a6e0b3d03668111423b606f101b780fdc00ae030f0029808641cb610a5017d81a2421da0b0503f48060a000b036f01fb80024000e005703ba8476c004e0445069d8001409be0c9702508128c08ea047b0009800d40fa207cf03e6830ac00e6008700a580f4c20ee03a101c280e44175e002b05c881a1421fe068106a381ee402da0077062f8011401c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75903ee82cf40e020775092c838ac017e0a2f034f80b9c174d00c380028476c0de606230312818e40d76065b062283424167a0a11039b800ac000e005703ee81b3c07ea0009038080044006206dd002781ba41826010900d681a2c0016040101ec80c84065e075903ba83f2c01860a2f006e805dc1aae098b05cf81c24171e069e80d6c1dd402c3) (ReplayFast.packedGroup 1 0x71e188a0d090311828440e6e075903ee82cf40eea0a2f006e8355c171e0b9f034f406ce0c4a0639035d8196c188a0d090311828440e6e))))
def a21 : List (Nat × Nat) := [(2,0x1f20e106002a413208003c0104052011), (5,0x3f01c20c0054826410808003c0104052011), (8,0x3a01c20c0054826410808003c0104052011), (9,0x1f20f007082a413208403e81e00e004802080a4042011), (11,0x4401d00e106c032411005502401140600200088030010005), (17,0xf807402e01520a4044021c0f002e), (19,0x7803841b00ce06602e015209904402100fa07001800a4040011), (21,0x3841800a904c821010007802080a4042011), (24,0xf007483841920a904c8220108080038815409a0290100044010005), (26,0x6002d010007402a810406a0300148090040005), (34,0x3b01c20d0067833416a0b0055029013c09c049023011404c), (39,0x3841800a904c82101000780278104052011), (40,0x3e01b00a9050026411008703c0104072029), (57,0x4401e00ce04801c00a00300088030010007), (68,0x6c02e0140099047822010e018), (97,0x3841800a9050026410808003c0104052011), (99,0x7f03e01dc0c005b02c014c09e04701e007c02e), (106,0x1e00e805c02a414808803f81c008203f), (115,0x1e00e807083601700b404c824011008503a01c00aa04802080e006a0300120084022008), (162,0x7f03dc1e40e606b02bc1520a7), (165,0x1f00d8054828013208804381e006c018), (174,0x7c03a01c20d405c02a413208403c01400900410120084022008), (176,0xc004202000aa04402080d40600290100030010005), (183,0xe906482a4108080038815409a02400a0044010005), (188,0x2fc0fe06f82000fe07102b813c082037), (214,0x600210100055022010406a0290100030010005), (217,0x3e01e00e106c03001700a104c822010808003c01a00aa0500220104052011), (227,0x7c033c1920c20600298144099049022810808003f81e00880410148080028011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6dd00b68209c0d76065b0374841ec03ea01ef05d281c24062a04d905d78050c1101000d8002818e40d76065b0622834240c460625000581c7c16760007036780fd40012070108ed81bcc00ae030f002a8014c0056032f064182cb405b602dd034581d5c01820785000680f4c12920043036e8482c2076070700e781edc1601004381e981a2c0f0a00c103ab80cac00fe03210311818940c7206bb032d831141a120b3d038081dd40e7607b90618843d40066020d0109829140d3e094b003d803a40ebe0c47020780f2400b20037819e8345a001b000500058001c0d9e03f5002b800ac065e0c83016d81a2c0f0a00c103ab80b7400fe000903808476c0de607750374805a424be0707000681b74004303d9090540036000a0639035d8196c188a0d090311818940016071f059d81ba4001a00090380805a4000e06cf01fa8015c0056032f064180b6c0d160785006081d5c05ba030f002982cb40872007f03e582cf40eea073b0618843d40416020d034f8008400f60a8d01f081cb4073609488015c014c00aa030f0002818e40d76065b0622834240c460625000581c7c167607cb000381b3c07ea000903808476c0de60057061581b740e76016d001581ba407a60a73083b82dcc0fc2038501b580db405fe069f03458010c0f0a01350179820741295002b80028001c0d9e03f500058015c185606dd002980154061e0639035d8196c188a0d090311818940e3e0b3b03e582cf40012070108ed81bcc0eea000d001580dac06da007d018e80c9c0d3e068b03ab81e14009e02dd001b80bfc0086009f00518369c07c2081901d082614129500a38380805b40f72073b07c6800840ce6020b00768293c194200e903af807d401a6033a804fc1b3c07ea0c2b036e805b40f72073b0383804d403920385013982d741fc9004f80028001c00ae00090005800ac06da068b03c281d5c06d6069f003e818e40d76065b0622834240c460625038f82cec001a0701036780fd4185606dd03dc8014c00aa030f059e8476c0de60659035c81dd421ea01db00ef800cc00220b5d06d380f840fc203a104a580bfc07d611788008c05b40f72073b07c680084041600a70527832840146009f083c81d7c00210033834581c1c006301c90580400ae0c7206bb032d831141a120623031281c7c1676000d038081b3c07ea0c2b036e805b40f72073b002980c3c167a0659035c81dd419060b73016d80b7407c2068b07c6800840eae00c103c28082c014e0a4f0642832840146009f03af81df403b601df0008c1e9c0f860a588005c00140c460625031c81aec0cb60c45068482cf4000e06cf01fa800240e0211db03798015c0fba0a11039b8002c00560011019780c84064a007f001881b7407b20401002781ba407260c13077380424035a068b043083944018601b300bb839f40e1201c705d3800cc05d202eb017381f8c235e0353037d81a7c08f200bf05c780344048e0d0f007b802dc0752034506d94071e0c4a0639035d8196c038d) (ReplayFast.packedGroup 3 0xc8d080540016000e005703ba8476c00120005032d81aec0c720625036781bcc0e02000b0006800ac00a6068b006081e1417220213007a830c40dba03d906148482c05ba0b0503834014e065e0639035d8196c188a0d090311818940e3e0b3b041380fd40e0202db04ae80aac1ffa06dc8027c084c01da00438732830b20057000d0005800140c460625031c81aec0cb60c45068482cf413ae0bef03888001c0d9e03f5000481c0423b606f3032c81ae400ae0775061581b740e7607b900b680054041600ed00a68321419420b91003b81a2c01c6094301b680b6c0ee2078303c381e24055609150383811e4090a1017082e800ac07a61077048380714080e01c1073e830bc01ae07088015c1c1c0e02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe41017481b2c136e0693011f80b8423b606c9081a8320c0ac6077502f68078c0012014f016c817dc212a0ef303ac8000c020a1021064240026018a067f086381e140456) (ReplayFast.packedGroup 0 0x382c380c3c05f6))))
def a22 : List (Nat × Nat) := [(1,0x1f20e106c03201800b8054826411008404001e40e204802080a4042011), (2,0xe106002a413208003c0104052011), (4,0xc805a021c10007903b01a00b00550240104052014), (8,0x1e00b404802000e2066032013c09a04201e00e006e03501800900440140088038014008), (16,0x3f41c20cd064825410a04c), (24,0x7e02d010007d036015409a03c01c00d4048014), (25,0x7e03e016808003c01b00aa04d01e00e0048014), (27,0x3f81f00be05802a814c08e03c010407e02e), (33,0x17008803a41920a904001c40a0030010004401c008), (39,0xa083a41920a904001c40a0030010004401c008)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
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
  exact h23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2383 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2383 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2383 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2383 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2383 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 22, outRef (320+i.val) < 2383 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 342) : outRef (i) < 2383 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_3 : i < 192
  · by_cases hp0_1 : i < 64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hp1_2 : i < 128
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hp3_4 : i < 256
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 342 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 342 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 342 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 342 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 342 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 342 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 342 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 342 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 342 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 342 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 342 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 342 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 342 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 342 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 342 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 342 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 342 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 342 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 342 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 342 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 342 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 342 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 342 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 342 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 342 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 342 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 342 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 342 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 342 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 342 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 342 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 342 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 342 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 342 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 342 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 342 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 342 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 15, newAt (2368+i.val) < 342 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2383) : newAt (i) < 342 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := newPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_28 : i < 1792
    · by_cases hp19_23 : i < 1472
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases hp26_27 : i < 1728
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
    · by_cases hp28_33 : i < 2112
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
      · by_cases hp33_35 : i < 2240
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases hp35_36 : i < 2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f h i hi
  by_cases he : i < 7247
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7247 < 342 := by omega
    have rr := routeEq (i-7247) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 7247+(i-7247) by omega]
    change Replay.Sat f (wantedMask (i-7247))
    rw [ne]
    exact good _
