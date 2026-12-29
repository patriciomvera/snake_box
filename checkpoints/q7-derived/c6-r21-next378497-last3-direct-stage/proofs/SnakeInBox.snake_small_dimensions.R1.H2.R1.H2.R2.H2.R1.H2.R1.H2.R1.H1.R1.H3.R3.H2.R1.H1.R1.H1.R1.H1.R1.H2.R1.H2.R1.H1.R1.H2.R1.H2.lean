import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4b442ac0ac10bd0ad02c60dd51520db036b0da915f455d1470475162452d14a450d14245050351ebc7a71e98d27347c7601d7c75eb83c253095025a294425c37203610d70d23347835707081c40730412078c34915cc5b115bc56a15a037300100060dd035f0d683590d203450cf033b else 0x3cd503665019e364d9a4d69154cd533187a61d54b0352cdc637152cd3528d8d4a7129b3515753363129a4ae0d476174dad4add72d36252965cb2e93b9e6e6cb916e1361ed85a2d58b6f2d60b59460117fb9aee44b848a5f2988a972999757b8444f5444c50f16b8593458c592b90ae10) else (if page < 3 then 0x7675d9c229dfd32299fd221cddad7f3c5457fc85e817345cc72a85ca726eedcbaf6ea1b9bee16119849411f1e3e78daebcba56e6eb91ee156fd82ec0c303010e0437eb7d5ca7724812572a5c94724dc8e7231c8b7101c537109c3070a5c27ba7ee94b9eae6db91ae143c8cf255554f50 else 0x7c74e05390e22038fce047768e318481dc53808e3a874ddd238bddc48456f0abb7eec0ba92e99b9cae4b8740b7d2dfcb902e00b8272ddcb58746ef1bb7aebfba8ee98b9c6e4ab860aab2b00aae7151c51848e11d81a205c22da05a22d087776f887676ec87576e88947c448937c4086d)) else (if page < 6 then (if page < 5 then 0x540643454960058ea551e8fdee65b82edf9475131577d93134d9ddf34d86f10bc2eef3bb06ea5ba6ae73b932e1a8db4fd580d0fd93fe8fed3f98fe0414504e8a35050413e21d8a1aed78b18ebd8781fe07f7e2c87fc1fee87761dc7f7a28f3a01f3e84cdf1f7c7a28c7cf1f3884ba12c else 0xbc36ec3ba9ee9cb9d6e4eb87191b645190e8f6a51b8f62f2d85958a262ea1f462858b9628255662da1f25a117d05e9613a5f321465e917bb94a17ca85157c85e8d7c785057c68502f28bc46f0cbbeeef4bb86ec2ba9ae9bba06e74b936e1b562d5a956455a2566e06090da432549e007) else (if page < 7 then 0xa4d855a17ea81ba06681817f85fda4d2816a056814a19039ca021b798d6db6d6dca3536e5db756e1635697adb8e8d79b776e1e3598d81b958da64e1bccef14bb15a22687da1b696da5c698e2cb6975a6a90def37bccaf0ebbdaec4ba76e1d67699d16732533985a3fc940ef31bca6f12 else 0x403100a417905da849059a56a959a81aa05a55905ca826a08a55cec3a124cc33310cff3320cde3340e7139c2a113998e6c39ace6aa68e9a239b6870a6769fa2e66826a7a2822a0869e4a78e8202b2a7b79ed29a79ece7b2a6869a09ec69631bc46f21bd86fc23d48f4a5848ef23c6937))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa86aa20ae9ea1dac9d81e60c582060ad8c1a7ce9f9ac6e9f2a7dab18a7c29f5ac5e9f4a6516e15c556fc5b896ed5f697e3a6e57df57995e8ae5eb94ae4d451520d455519d45ba51eb10a506852489522748bab0eac2913346bd1aea0c91adac5283046b11b1ac3682e46c2b09a0b6b08 else 0x7852c88b0f6c39b1b2c6873428387326836a0d6c69b0d1c127039c667195c6b9f26c467191c699f1ec3b71a2c36b0d6a696c05aea6b8db9ea9d1ba46e89b9da9e9a3269eaa56adb1a80a962b6f69f2a55adaebf3af2592f6599962a872a22a86d96f658ea1faca6a19aea6a1ea886b2c) else (if page < 11 then 0x881a9fc87eaa00a7ee20584060ef83e69c9b13a082820ecfeb3f6044811e04581b697781a697081c296fb226973a5cacbb81ba96db212c83a5da975b35e96eb21ac85a5c6cb8b2dec82b355fb97e89faa7e92954a546950b2e5ed57b05ecab29ac917569d5b7579d6a7591e16785688b else 0x8e86389a9be3468ce232f8cb2376aa063798dce37b8dd2a7fb3aa3778dd6a808de2ce98ae22e48b7ad2e8b9ea60a96ecdeb4becdab516cdcb4b62768aa2a488aaecbf8abaa4ca91ecc2b45acbeb302d14883220f883a23588e6a27a8b6a2aa892c8da8a6a25a8a2d2c869a1b287f6201)) else (if page < 14 then (if page < 13 then 0x94e653daed6bb794e253caed2bb6b462542aeeed1caee6bb8b46adb1ae0a4c792ee4c293a64f093aa4ed93cecef93ba4f1b3b64ef93da4f290ae44cadd6b77ade6b749156b7ab392d7fade2ce28fb6d878efe3bc8ed63e2acd2b33ace6c96acdac93acd6c92b5ceb38b256b37b252d7c else 0xb086d6bb6bad6cb6bedc59cd272e9cae72a9ca6727b582c15b58eda99d02bff9b066bc9ae66bbb74e6069896626afe6bfdb686db5af625e6977a5dd97625db976a5f897de5feb4fa5fcb4f6d8ab622dc2952a547958a568af4ebd59586565af42bd295aebd6b4d6d82af52d33b6ce535) else (if page < 15 then 0xb78add5b74a5e8b70654e9466dac90bed838f12d668d26d5e8b0ad4c8a0ed37b4a2d0d822604eb352cb6763ac677226c30b061b06b032bd9af118475c9d5f25242b21ac1ea714048d072e84ad1a556933a15ef52bd567489d1ec199d4a756b06ac1db59ec1bb5a2c20b5aadadb072d69 else (if page < 16 then 0x394ce513940e4e3934e49391ce343830e0337dcdf137c0de93790de13748db936acda8369cda53690da1367cd9b3650d903628d60357cd5e3574d5b3564d533544d4f3534d4634f8d3c34d88df23548d0232889a21a484f1f887df1f747bb1e0c76b1d985b716805860e543930deade3 else 0x322fb560e0a452904a3328aca18282a0db28049fa27dc9ea293c9e127649bf26d899825e0a4e258c91b18ca90029283f38d7e35c84d9f4b77fddfe778db766dd1b736d7d7ba5ee57b85edd7a05de57745dbd76e5d993774d7d35d4d493464c613004be12ed4ab51554540e5b3968e57))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x9e8279e9d8a7bd9de64fb7d45f5090223958fd11a673063ab8e91107716e5078ffe3995d859e55d7c80a56ec8084a1c7c34a1549f1fa949d499641367e95cc13459f2130d10812f9101571d5b743e13d54f3d0f54f5910943c90ee28509d024e093727f89b4242090513484b2292c183 else 0xaeb6b5aad5ebf4ae7e96cae2296bac9a969ac96b65a5aab64ac8a912a4b6c06a496b05a486b01ae3a924ae1aafcad7e922ad6eafbad5ab59ad56b009efe7beabe293fa4fa9eea4ee93ca7b2a40a47a9b0a31ebf8a95ea4ba47291a9ea6833a09e825a07281aa05e80aa00e7c09ee27aa) else (if page < 20 then 0x362ca99a362b443f4d595a3bc49256784e81e708af51e60dc0b4d839ae86d0cae8ed0bb6d2db0b31ed78b31ada3b676b5cb2d6d9fb2ceb1fb202d80ac76c7eb5f6c54ac0ec52b5d2ad3b682d81b5fad79b5d6cb2b426cafb51acb1b422d44b2c2d07b50aa45aebea41b006a43aebabf2 else 0x97302fea3b12b64c22415560d9bb2d3685b8c665a75c325943d601ce7dd15eb01360fe9e09ec400b4fcf939d6bc3e716c4a1684d51bb96d13f8447d81e28592a4841faab55d244603105acc41330f54601c1d70a61c0cf85bf685871b8b4f9bbe8d64f6558ea17257633d0cb99104d15)) else (if page < 23 then (if page < 22 then 0x5c756c69af923975c8cbd8c26a0fa38822ea10071e91d649092685ab9f992113bb111b443c7019e4285d9ac0b6c48510c19b3cf390a51223336956b091685548d9237760cf2b07b4f7ca99aa652fcd5089f7c04f1bfdae75d88b9a96f8f3f526e9964ee46ef35263bb1f4a6949fa1afc else 0x9d302441c4251ca42410f1f1a5203398ca12af955e123df0a26dd56c4859dab21c486f0b8202f07edd2e367974c1be96f59765d7c0138a586b49462513923c9234efd1bf9d73375c6fd20116db491476d4318ca635d52581074aaf92a96f3972cd19974d90b925e4fa6bca3d035da693) else (if page < 24 then 0x33ac6ed33cead662ce4797372ad8ab0680e4e00ec17ceaada922e7f89f95f284874b579ae8b5e29b4717a282ac052f4ccc640689c1a4e4256922676831e6b5aab226d75a664899325a8421108242010d95516208884d3bc8abe3c2403a4043a1e382be32f8bbe02f7cbddef72bd804a5 else 0x6070646aaea8a975486919a868be84b64a93f28c8d1c54c8c5b0647dab927891984cd41b2264d8fc0ce2992a3663e04fb692fe7d69ebd23b9e0cc9e99c8f487c255bf92f26383ee266e3e8e18964322773dd98778a3855192d64963f21f089fd27f6645a7e9a3358527480fc23ea8689))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x324203d8df5d425e74f879ad87aa0814fe21f161071470eed9ff8f5352219d296e96ac606248812284ad41a46949f34cbc18ddd3f1ad2adf93216bf621464733b80000b8471c8a2946133b57f97458a8c7188ce09e297139f618f7948938961e0a4663e1915327043e2afe7933c467a7 else 0x6b2c7ac57564ad34023a05ef4c6731a1ac48f15d7d578e8e96b24e786b19b7a963e5909a6a8e683ec6e919246eb6bcdb421aed7b09b252ce3f35f4e95c2788ae0023540258b73eadd980a887149c8d56149287b079da47b33dd20980124ba00a6a9aaa648b07f12728524d7ad7e9d588) else (if page < 28 then 0x7b2e7ff9e9658b99ec23f08f0f1f3c78d12298d2024804f050c212449bba8a39e32b52ab866929c30f4aa13946d51b885e99e8ef53bf1470629219150fc6573da500048ea3be490c23a48ce78e6041432a0420d78350d299a266819a1c83a07d14347fd9215b009247a42e321557d565 else 0x765e63197282c50a6031f346207c74a65839a8938319454fc57a5d6732aa65c3c6a6cd98da8283d086dd3c526aa97101d461296fa4dbd56a08a42736a88f4508c63256028f163d856e68c5dd4510f25e112b86e196102bd99b5d66977e1aa19b252e3bee5b12e52690a114f4033766a9)) else (if page < 31 then (if page < 30 then 0x253061a252461d18649e0288c6214db49f628449fc284060726fa670692c98a2528a342768b502911d46248ca372544712292496856089640498cd84a742827b307c7077c24b0a6c2470a742a323608d75e7e5b35b14cac1fdd4f932e8ea656967a30918cb396963b850ce0599fde632 else 0x289ca052689dd126b89ada1289763c609de277ca2828eca0627449dd24d8f6c2520b7026ae59b28b8962264c7cf252c95e27b49e2257c4214af4a0d28109ec257095d25d0617284a52d18609cc262182826489192718a250ce496f0cd893d25f860f183942daec4a0018989c449a557b) else (if page < 32 then 0x1cc024e260c97d28f8311457492d00acac11825adf0934a1e25409f028809f328e0736109ca96255493a1cd44b83ccc971276c928247894f26c8a2a28c4a321cd0426291c9ba9a2896d3c7494e28309a91ceca07268cd880790a482dd89072838a2d26442431cf096027709581ce093c else (if page < 33 then 0x18ac9a5269098f2750941254ca1626f09c926ec909244890d243cb752b0c9a12728a2426cc9a02864a152678995286927e1cdca656b9497524b091d247c63109302a018b49262496785287479b1060a0f28bc9c0269892e24c09ef272c99a3d5034b25489d7272055b280ca3d278c9c7 else 0xc16098026249b0260667125fc9a7287d89f255c98e24307332760985259c9182658a261cc891a28709d6282c9826b009ce))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2a3c9e9210c9a45b0ca3e260c9892698a3732d09841d8ca2966409e64a2476428689e00b827fc289076c0b7c978072c9770c7c7682726a6013390fe26482ea2ae986d2c148da29a0aa087a8aa22c18a5309489dd2c8c982295457a2988cb0271898b2c803602628b2d29b87fa2c10aec else 0xc7e49e8202cbb329871f91d969e7c7e4abb27df1f95cf47922a08a332c0505f25589595154aae2ebf1f92784aa738dcbb22550acda8c0bd32934ab22a6f1f90d34ab529dd0492c0b1f9c7e4a15b1391fc00009a52994b3d2866a461dc0b2c29485444948b46265cfe2279e72b2b64a39) else (if page < 3 then 0xabe585fc7e498148011fdc7e583c2c54561278c64210d71f91c116952b1430f2a29863c7e71f927356f66198a842b849c328731f91d871f9a8c82e929531f976e0b2f2c20a9a28609f291f4a042b4f1f9c7e5f18129ca2c27609dc9aaf1f92859971497b1f92a1b1f9c7e71f965a4c89 else 0x27ab1f938d0ad04918979192462527431f9c7e6c45277a4779dd64752ce8a942f455e655fca3ac7e4aa85654a5b2a98abe2c9094740d4a402c79b2429f0ad4c7e4a0528e27052c30ae728acac2c7e4988c7e71f925247475b3e6f132071f927d07674aa71f92c771f947f8a9127131f9)) else (if page < 6 then (if page < 5 then 0x892f1f9c7e71f9c7e49ffc7e68c069728ae56f0ad8210b1f92af0766523b1f96668b033901c0e13bf1f96578e3f32a50c4868f1f910e8ae9343b1f963b866c70ed8ed4044a1b19e09d4c7e464b2c68aa40c88b1829a59b32716476326113d3e79260a8cca3b93f15802bb5253295ca5d else 0x26e0a2527951ff2c84a7e1851297573d34b29fcada84150c948a0a7ac7e71f9c7e5356320ca641d88b0946689b728771f92a2e330c7e49c293f71f928a2620c7e4b4cc7e5037407943ac7e71f9a0956a11dc71f9285c5012baf1f9281844ec7e71f92bab1f9c7e499ac7e652f69c4a0d) else (if page < 7 then 0x6cdf1f96cbf1f9c7e71f92999196c7e569461e06461f4b1f90952846c7e71f9086252dc7e71f9c7e71f9c7e71f94d0496dc7e71f9209f1f96c60a13c7e71f9c7e71f96d9f1f92c38a1465a097125308b0c7e4a902e50a6d8aa71f9291a7cda6449eec7e4a34c7e71f9c7e543b2805c28 else 0x44f31f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e4999c7e71f9c7e71f9c7e71f98fee6982d727222bca75fc7e497d2d771f9792b1f92af5974c7e71f9c7e71f9c7e71f92d40b9389bb1f95ac31f929cf1f92b471f99d84af427c64032d6b1f929688092a0ec35))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xc7e464ec7e71f9c7e71f92a85c38c7e71f9c7e71f9c7e5c85c7e71f92590e2008831f9c7e71f9c7e4b41c7e71f9c7e71f9aa131f963bf1f9c7e71f9c7e71f9c7e71f9c7e71f9a01c99c27c31f9c7e71f9c7e71f9c7e71f92674b5b2c4035fc7e71f929f4a4313131f927f0a45c7e71f9 else 0xc7e4b0b2c671f9c7e71f9c7e71f9c7e71f9c7e71f92f5dff9c7e71f9c7e71f94e231f9c7e71f9c7e71f9c7e71f9c7e71f9c7e49bdc7e71f9c7e4e132ab31f9c7e71f9c7e688ec7e71f9c7e71f99f04b32a88f1f929318a8c7e4622c7e71f925871f92d271f9c7e71f9c7e4d6529c49fa) else (if page < 11 then 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f927471f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f97feb1f9c7e71f9a09f1f9c7e6756c7e71f9c7e71f94210acec7e71f9 else 0xc7e49932cc71f9c7e71f9c7e4641c7e473737a586541431f9c7e4b3b93931f9c7e71f9c7e71f9c7e5251c7e71f9c7e71f9382f1f9c7e4a9ec7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f926471f907e31f9261f1f9c7e71f9c7e63fa2aa457bc7e4974c7e71f9c7e71f9)) else (if page < 14 then (if page < 13 then 0xc7e71f9c7e71f9c7e4976c7e71f97174adbc7e71f9c7e71f9c7e4960c7e6729c7e71f9c7e71f91d771f9c7e5722c7e71f9c7e71f9c7e71f9c7e71f9c7e496ac7e71f9282f1f9c7e71f9c7e71f9c7e71f92bbf1f9c7e71f9c7e71f9c7e71f9c7e71f9c7e4a09c7e56dac7e71f99eea40f else 0xc7e71f9c7e49f6c7e71f9c7e71f926fb1f9a2df1f9c7e71f9c7e672ec7e4ad6c7e71f9c7e71f9a8a71f928431f9c7e71f9c7e46480a871f9c7e71f9c7e71f9c7e4ab3c7e71f927d71f99c7b1f9c7e71f9c7e71f9c7e71f9c7e5805c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e5736) else (if page < 15 then 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e596fc7e71f9c7e71f9c7e71f936031f9c7e71f940f4ac3 else (if page < 16 then 0x3a689ecc7e496e252b1f9c7e4a4a26c71f927f4644c7e71f918b71f9c7e4ac426531f9a774b45c7e46517a6f1f9267f1f92ae71f9c7e4f9f1c3c314c7e71f9c7e51bc267b1f9c7e499bc7e71f92b889d2c7e4aa3c7e505ec7e71f936b71f927e49a2c7e71f9c7e71f92bfcbbc2d571f9 else 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f95af02d12015ffbc7e71f9c7e498cc7e4650c7e4a671d282e11da5240094f1f9c7e71f9c7e71f9210024dc7e4a41c7e71f9c7e47ca601b1f91f331f9c7e71f9))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0xc7e71f9c7e71f9c7e6711c7e71f9c7e71f998389cec7e5237c7e71f9c7e71f9c7e46de0bc31f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f925b31f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e6763c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9 else 0xc7e71f9c7e71f927e31f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f926fec63c7e71f9191e4e7c7e71f9c7e71f9259f1f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e507fc7e4bc2c7e71f9c7e71f9c7e71f9c7e71f9c7e56b3) else (if page < 20 then 0xc7e71f9c7e71f9c7e4a96c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e494519531f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e4af0c7e71f9 else 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f99c931f9c7e71f9c7e71f92a5f1f9c7e71f9c7e71f9c7e71f9c7e4256c7e71f9c7e71f9c7e672ac7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f92d131f9c7e71f9)) else (if page < 23 then (if page < 22 then 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e49cfc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e42eec7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f91c471f928f31f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9 else 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f928ff1f92aaf1f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e4d6bc7e71f9c7e71f9c7e71f9) else (if page < 24 then 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9 else 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9))) else (if page < 29 then (if page < 27 then (if page < 26 then 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e4b5ec7e71f9c7e4a12c7e71f90bb31f9c7e71f9c7e71f9c7e71f9c7e4a8cc7e71f9c7e71f9695f1f9c7e71f9c7e71f9c7e71f9 else 0xc7e4b5fc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e42ebc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9) else (if page < 28 then 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e497ec7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9 else 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9)) else (if page < 31 then (if page < 30 then 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9 else 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9) else (if page < 32 then 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9 else (if page < 33 then 0xc7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9 else 0xc7e4ae0c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9c7e71f9))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x3c81a40720299401a007003001480980480089402a007003001480980480089402a00d003801800a404c0249402a00d003001480980480089402a00d003801800a4048008a903480a401352069014809ea4052027004e9014809c013c80a404e009fc06e02f013d4829c052027e406e029013c9814c06601700a004e0220035380dc05e027a701b80a404f9c06e029013d380bc052027ce02f014809f701780a404f420610208086840c2021008d08104042011c20410108046840c202100ce102080840334202100c8047080840320118202100c8046321118c016007002000c80580280088c026007002000c80580280088c02600b002000c80580280088c02600b0038010006402c0148c02600b003800c80580280089902c80e40333205900c802664072019004cc81640420199901c80840333202100c802620050018008002200e006002220090018008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c00400110060022440a2011004c8823c02200f8f02780bc01f1e04f008803e3c05e011007cf017804401fa4092029004c2011002800c004001200600242011004801400400120060024481240520098902480640131202900c8026480a403200989024804401324052011004c900c804401348064022009,0xf4a0f1c0eb80e540df00d8c0d280cf90cca0c9b0c6d0c400c130be40bb70b530b240af50ac70a980a6a0a3d0a0e09df09b009820953092508f608c8089a0884082007bc075806f4069006610632060305d405a50576051204ae044a03e603820353032402f502c602970269023b01d701730144011500e600b80089005b002d0000) else (0x2800c00400104078038018008304102041010e082040820398102080fc07b0407e03d01ce082fc08203fbf03f810407f7e04101f80bff810407e02fbf02080fc06ffc08203f01bc101f80dc05fe407202900cdc8104072019f204101c8067c8104072029820390148067c80e406a019b901c80d4053e4072035014f20350148067c81040720358203901a8066080e406a029f203901b80a7901b80a4033e408203901bc101c80dc03304072037014f901c80dc06bc80dc06a019e406e035014c101c80dc06b3709acdc25f37094cdc23337088ff03b80fc06f0407e03901bcd816c03e01c00dc06402600b4d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00dc06402600b5b80fc06e027ee03f01b809e6a1299a84666a1119a01d007803801a80c80480149a02d007803801a80c80480149a02d00e803c01c00d40640149a02d00e803c01a80c8048014b503a80e406b2f088cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01f00c005e0260076f01f80bc01fbc05e027007ef01f80bc04ff80bc04e00f94846652111,0xd060ca20c730c440c150be70bb80b890b5a0b2c0afd0acf0aa10a730a440a1609e809ba098c095d092f090208d408a60878084a081d07ef07c1079307650738070b06dd06c706b1069b0685066f0641061305af054b04e7048304540426041003fa03e40380031c02b802540225020f01ab014700e300b500870059002c00160000)) else (if page < 3 then (0x1c40a204d024e10288134093c40a204f008e881840a204fc20510278047881840a204fa204f02480470814409e049c205f028813e9c0ce03701780a004f023003b3c0de05f027ef02f813c01fbc09e047007df027811c01fbc0be04f023cf025811c01f7c09e04b023d342934d0a0d3426f4d094d342234c06601b00a004d02501100194c06601b00b805002681280194c06601b00b805002681100199606b026812f2c09e04d025d242834909ad242534908cd242234806401a00b005002481180894806401600a004902301100114806401a00b005002481180114806401a00b00500248110011a4092045004c9023811401347084df02b813c08f640ae049023d1818c06602b013808e04200363815c09e047c702b812408f9c0ae049023e3813c092047ce04f024811eb813c092047ba0550268117140ca055022e2815409a045c502a812408b8a04d0248116a8134092045a084de82135a084be82129a0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020,0xcb10c830c550c270bf80bca0b9c0b6e0b400b120aae0a7f0a510a2309f509c70999096b0955093f0929091308fd0899083507d107a20773075d07470731071b070506a1063d05d9057505470519050304d504a70443041403e503b70388035a032c02fe02cf02a002710242021401fe01e801d201bc01a60190012c00c800640000) else (0xc205d02a8137c8164092019d90308164033b20790308167c81840b2019c20590248067c81840b2049c205902a8067c81840b2055c205902a8126c815c092019c205902b8067c81840b2057c205902b8126c815c0aa019b205702a8127081640ae055ab8556ae149ab8506ae137ab84d6ae129ab84670817c0b2057ab01d80bc05802b814808c016ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05802b814808c016ab03580ec05e02b814808c016ee05f02b811fb81640ae047ee05f02c815eaa14daa8526aa141aa84deaa135aa84a6aa119aa8446a80d402e01600aa0520220052a80d403a01700b00550290052a80d403a01600aa0520220053540ea055022f502e815408baa07502c8157a81740b2055f106881c40a3c20d10308147440e2051008e881c40c2051e20610288047440a2049008e881c40a2049e20510248047440c2051024e10288124023c40c2051024f10288134023a206102881370814409a011e2061028813688134092011,0xbd40ba60b780b490b1a0aec0abe0a900a620a340a0609d809aa097c094e092008f208c408ae08980882086c08560840082a07fc0798073406d0066c060805da05ac057e05680552053c0526051004fa04e404ce046a040603a203730345031602e802b9028a025b022c01fe01cf01a001720143011500e700b9008a005c002e0000))) else (if page < 6 then (if page < 5 then (0xe206f02780bfbc0fe071037ff03881bc05ffc0e206f027ff03881bc0cfc40de06b017ff03881bc0d769093da421f69084da01d007803481980c8048014790348124053d20710348127881a4092029f207103480a7c81c40d2049e206903280a6c2157b08556c214db08506c2137b084d6c2129b08466c2111808384102061b002000c205e02e01600a0020b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020e10408184043c206102e80878410206102ef081840be02181030817c043c206102f8167840c205f02ed7c28f0207f030817ebc0de03f017c0b4056027007b7c0fe05f02bef817c0ae04ffe05f02b813f7c0fe06102fef81840be04ffe06102f813f7c0c205f02bff030817c0af840be057027f083740c205dae03700f805d02d015009801cdd03e817409bba07d02e8157740ba055026fd02e815409bba07d0308177740c205d026fd030817409bba06102e8157e81840ba055,0xc7c0c4e0c1f0bf10bc30b950b670b390b230b0d0af70a930a650a360a0809da09ac097e09680952093c0926091008fa08e408ce08b80888082407c0075c06f80694063005cc059d056e053f051004e104b20483046d043e03da03ab037c034e031f02f002c2029302650237020801a401750146011700e900ba008b005d002e0000) else (0x1790aade42837909bde426b79094de423379088de01f008003c81d80e805801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7c81e40ea069f903c81dc0ebe40ee075034ddc2d37607b01f80f007703901980adee07702b80dfdc0fe07701bfb81fc0ee057fe07702b80dfdc0f207701bf903b815c06fee07f03c81dff81e40ee037fe07903b815ee80f403e01d40e406402a00d3d40fa07501afd03a815406bf40ea06502afa81e40ea035f503c81d40abe40ea05501af903a819406bea07d03c81d7e81e40ea035fa07903a8157d40ea07301af5039815406bf40ea07301afd03a81cc0abe40ea07301af903a81cc0ab710b0dc42af710aadc429f710a6dc4293710a0dc426f7109adc425f71094dc423371088dc010007103701b00d00500185c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500187881c40d2051f107781c40df0207f03881bfbc0e206f017f781c40de04f,0xbb50b9f0b890b730b5d0b470b310b1b0ab70a5309ef09c009910963094d08e908ba088b085c082e07ff07d107a20774074606e206b306850657062805f905cb059d056e0540051204e304b504870459042b03fd03e703d103bb03a5038f03790363034d03370321030b02f502df027b021701b3014f00eb00bc008d005e002f0000)) else (if page < 7 then (0x58828412208fce057027811e08a043003abc11e087007e782bc11e087cf04f823c10f5e09f047821f3c12208f007d7824411e00faf04f824411f9e091047821ebc12208f043cf824411e087a104c8244113320890438026a4132089043c04102061020c04102071030c081c40c20418103c81840830207903881860208103e8106040fa061020c081f40e20418103e81c40c30104081f40f30207d03c8106040fa079030c081fc0c20418103f81c40830207f0388186040fe079030c081fc0fa0418103f81f40c30207f03e81c6fe171bf855efe141bf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe06f02f80fff81dc0be03ffe07703780fff81dc0de05ffe07b02f80fff81ec0ee03ffe07b03b81befa179be85c6fa155be8536fa141be84d6fa111be03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfd04081f40ebf607f03e81eff81f40f606bfe07d03d81cef2171bc8586f2157,0xbdb0bac0b560b270af80ac90a9a0a6b0a3c0a0d09de09af09800951092208f308c3089308640835080607d607a707780749071906ea06bb068c065d062e05ff05d005a10572055c0546053004cc0468040403d603a8037a034c031e02f002c202ac02960280026a0254023e022801c4016000fc00cd009e00700042002c00160000) else (0xe0060028413c09c04c0083801800a104f0270120020e10508264043820a104c8087841820a104cd08264122021e10508264123820a104c82478414209d04ce0828413a099a104e82641234209f04c80878414209f04ce0828413e099a104f8264123bc0be050027c12c08e00f6c02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031b20a104c8066e414209900cec82e4142099a104c8224033b209904a8066e413209500cd0826412a019d9050826412b720a104c82568413209700cd0826412e089a104c825c12bee0d705b825f5816c09e04b824810c016d705b825c10fae0b704c825f5c132097043db826412e087d704f826412f6e09f04c825e7c132097043ea02701300950490210029aa0b504a8216d413a095042ea82d4132095d504c825410b6a09904a82175413a09904ada82741320959d04c825410bc20d10508246c01400910470230110010d0050024411c08c0440043401600910470230110010d0058028012208c044004344142091008d88284122011d105882841234209104680468412208f008e8828412208f,0xe300dda0d840d550d260cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500b210acb0a750a1f09c90973091d08c708710842081307e407b507860757072806f906ca069b066c063d060e05b80589055a052b04fc04cd049e046f041903ea03bb038c035d032e02ff02d002a10272021c01c60170011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x2e416e0a904ce082e416e099f905c82dc16b720b705a8266e416e0b5054df02e016e0b2053025806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b82dc12e037f705b829c12fee0bf05b825fdc17e0b7053df82dc14e097f705b82cc12fee0b7059829edc1660a704bdf82dc166097bf05b82cc14f720b7059825fd01780b805a82c8148094bc05c02d41640a404a00d3d01780b805a82c8148034f405e02e016a0b204a00d3d01780b50590290128034f405e02e016a0a404a00d3d416a09501afa82f416a035f505a82cc12b7a0b505980d7c81740b40598288124032f205d02d81660a204900cbcc1760b5059f982dc16a0b3bb05b82d41677c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177782bc15608fef05782ac14f5e0ab053823fa01700b00548298148088b805802a414c0a404400a3a01600a90530290110028e805c02c01520a404400a3a41720a9053dc82c41520a7e605b02a014e0a2043009b9c14e087013db829c10e027e705b829c10f5e0a7043809f9c16e0af053db82bc14e087a9053821c04f6e0a9053809f9c16e0a9053db82a414e087af054829c04fce0af054829ebc1520a7043db82bc1520a7,0xf1a0eeb0ebc0e8d0e5e0e2f0dd90d830d2d0cd70ca80c790c4a0c1b0bec0bbd0b8e0b5f0b300b010ad20a7c0a2609d0097a092408ce089f08700841081207bc07660737070806d90683062d05d70581052b04fc04cd049e044803f2039c0346031702e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xd90688324093d20d90688327a41b20c9062f483441920c5e9068832418fa20cf064831f5c19e0c7023eb833c18e087c9063821c08fae0c9063821f3c1920c7043eb833c1920c7d1066832418bc80d4066032018a0c20227203501900c50610210089aa0c504281173418a085022ea833418a045d5066831410bca0d506683172418a085022ea832418a045d5064831410bca0d50648317341920c5022f283341920c5d5066832418b0006082f81780b80580282000c105f02f01700b00204001820be05e02c01400408003041780b805802800810106082840830106082c41430106082e4083820bd05c81070417e0a1020c041820bf050ff030017e0ba05b027807dfe0bf05780fffc17e0b704fff82fc16e0afff06082fc07ffe0c105f827ffc1820bf057e082fc16e03fc105f82dc13f820bf05b82bffc1820bf05de082fc1760b7f806002e416c0b405400e3e417209901cdc82a4132039f905c82a4133f20c105c8267041720a904cfc82e416a039b905a8264073f20b905a8267e41720b5054dc82d4152099f906082e416b820b905a8267e41720b704cfc82e416e0a9,0xd000cd10ca20c730c440c150be60bb70b880b590b2a0afb0acc0a9d0a4709f109c2099309640935090608d708a80879084a081b07ec07bd0766070f06b806610631060105d105a20573054304ed04be048f04600431040203d303a403750346031702e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0xf706f835c0afbe0d7063825f5c1a609702bfb835c1a6097d7069831c12fee0d906b815fd01b80d806a8348128054f406c03541a40c404a0153d01b80d806a8310128054dd06c835412bba0d906a8317c81b40d40698308124052f206d03581a60c2049014bcc1ae0d5069ed835c1aa0d3f006883381980c80480143c01c00d10670330120050f007003441980c80480143c41a2091028f883841a2091d106482440a3e20d10648247841a20c9028f08344192091f10708344193e20d10668247841a20cd048f883841a20cdd106683240a3a20cd0648247c41a20cd064f0834419a0c9f1068833c123c20d10678247c41c20d1067e8833c192091f1068833c193c20d106783274419e0cd048f8834419e0cde1068833c19ba20cf0668327841be0d1067f703781a00cf065031809dbc0d0067832818c08e0277703781a00cf063023809ddc0de067832818c08e02777837c19e08fef067832c11fbe0cf065823f841ba0d1066f603701a00cd0650230099d80dc066832818808c0267603701a00cd0620230099d60cf066832fe41d20d9064ec03401920c60620220091d00d006483181880880247403601920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90648127a41a20c9024f48344192089,0xecc0e9d0e6e0e3f0e100de10db20d5c0d060cb00c810c520bfc0ba60b770b480af20a9c0a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af0559050304ad0457042803f903ca039b034502ef0299026a023b01e5018f013900e3008d005e002f0000) else (0xf607703a01ce0c6053019bd01d80e807283101480648003841bc0dc06c03401410007083781b80d80680182000e106f03701b00a00304001c20de06c03401400608003841b80d806802800c10107083440c30107083441430107083640c3c20d90688186020e106e8187841ba0d1030f083741a20a18083841ba0d1e106e83640c3c20df0688187841be0d1050f0837c1b2061e106f83741a3fc0df06d035819c09e02f7f837c1ae05fdf06b833c0bffe0df06d835ffc1c20df02fff83841be09fe106f833c13ffe0e106f833ffc1c20df06bf0837c1ae0cfff070837c1b7c20df06d833f841be0db06bfe03741b40d406602700b9fa0dd0668177f41ba0cd04efe83741aa05dfd06e835419bfa0e106e8177f41c20dd04ef0837419a09dfd070837419bfa0e106e8357841ba0d5066f083741b60cde106e836c1abc00d906b035019009802c7c03801b20d606402600b1f00e006c835019009802c7c8364132059f906c83240b3f20d90648267e41c20d904cfc83641aa099d906a8324133f20d906a8327841b20d504cec835c192099d906b8354133f20f706c835fd81b00d7069031812c056f606f03601ae0c604b015bdc1ae09702bfb835c18e057,0xdec0d960d400ce90c920c3b0be40b8d0b5d0b2d0afd0ace0a9e0a6f0a400a1009e109b209830954092508cf08a008710842081307e407b507860757072806f906ca069b0645061605e705b80589055a052b04fc04cd049e046f0440041103bb0365030f02e002b102820253022401f501c6019701680139010a00b4005e002f0000))) else (if page < 14 then (if page < 13 then (0x7e83d416a075fd07a83540ebfa0f506a82d7f41ea0e505afc83d416a075f907a83540ebf20f506a82d7e41ea0e505afc83d41ca0d5fd07c83d40ebfa0f907a82d7f41f20f506afe83d41e60b5f907a83cc16bf20f50798357f41f20f5079c001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee0760340160070f106882c40e30107883440e3e20e905881c7c41d20d1038c041e20e9038c041e20e9068f883b41a2071f107683a40e3e20ed0748347c41de0d1038c041e20ef038f883bc1d2071fe07803bc1d40e606701bbfc1de0af037ff83bc19e0afff077839c15ffe0ef07582bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833ffc1e20ef073f883bc1d60aff107783ac19ff40ee07603ac1940aa0354041f20f1074fc03c01d20e607203200d1f00f007483981c80a80347803a41cc0e406402a00d1f20e905481a7e41d20c9054f883a41920a9f907883a4153f20f10748327e41d20e5054fc83a41ca0c9f10748394153e20e90728327e41e20e9072fc83a41ce0a9f9074839c193e20e907382a7c41d20e7064fc83c41d20e7,0xd270cf80cc90c9a0c6b0c3c0c0d0bde0baf0b800b510b220af30ac40a950a660a3709e00989093308dc08ad087d084e081f07ef07bf079007610732070306d306a4064e061f05f005c1059205630534050504d604a70478044903f303c3036d031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fbfc1ee0ef06fff83ec1ee0bfff07d83dc1bffe0fb07b83be020ff06f81fe000fd07d03d01d80dc05e4001fa0fa07a03b017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807c8083fc1fa0fbfe07d83c81d40da05d01ebfc1f60db03dfe83ec1d607bfd07d83ac177fe0fd07d82effc1fa0fb075ff83f41f60f38003e41ec0f407403601710007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907483640f30107c82e40f30107c83a40f30107c83a41b3f20f507481e7e41ee0e906cc041f20f7074fc83dc1ea0e98083fc1f20f7fe07c03dc1e40e605b01dbf81ee0f2073035816c076ff07b82dc0effe0f707381dffc1ee0e705bff83dc1e60b7f907b82dc0eff20f706b81dfe41ee0d705bfc83dc1ce0b7ff07c83dc0effe0f907b82dffc1f20f706bff83e41ee0e7f907b83cc16ff20f7079835ffc1f20f7079fa835416a075,0xf0f0edf0eaf0e7f0e4f0e1f0def0d980d410cea0c930c3c0be60bb70b880b590b2a0afa0aa30a4c09f5099f0948091808c2089308640835080607d707a8075106fa06a3064c05f6059f0548051904e904b90489045a042b03fb03cc039c034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 15 then (0xff83fbfa0fcfd83ebf2078fb83dbee076fa81d3e20f0f781bbd20e8f481a3c20e0f08183be0deef817bba0dcee8173b20d8eb835baa0d4e9814ba2050e7833b9a0cce481238e0c6e3811b8a0c4e0830382040df82fb720b8db82db6e036da80d366032d780bb520a8d3829b420a0d0808332018cb805b2a014c882431e08ec48222000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b20d706a034c1a00cc06583281900c70622020fe07e03c01c00c00404041fc0f807803801800808083c41c20c18083e41820818083e41c20818083e41c20c18083e41e20c18083e41e20e18083f41c20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083fc1c20c18083fc1e20e1,0xb180b020aec0ad60ac00aaa0a940a7e0a680a520a3c0a260a1009fa09e409ce09b809a2098c09760960094a0934091e090808f208dc08c608b0089a0884086e08580842082c0816080007ea07d407be07a80792077c07660750073a0724070e0516031e02c702700240021001e001b001800150012000f000c00090006000300000) else (if page < 16 then (0x7e838413207d0308067e41c209903c8184033ee0e104c81dc0c2019f107082640e206100cf7838413206f0308067c41be099038817c033e20dd04c81c40ba019e106a82640c205500cf8832413207102480675c19209902b8124033c20c704c818408e019e106282640c204500ceb83141320570228067dc18209903b8104033c20c104c8184082019d706082640ae04100cfc82fc13207901f80678416e09903080dc0330105a826410203500cfd82d413207b01a8067e416a09903c80d4033ea0b504c81d406a019f105a82640e203500cf082d413206101a80677416a09902e80d4033ae0b504c815c06a019c905a826409203500ce082d413204101a8066dc16a09901b80d4033f20a904c81e4052019f705482640ee02900cfa82a41320750148067c415209903880a4033c20a904c8184052019dd05482640ba02900ce682a413204d01480672415209902480a40338a0a904c8114052019bf054826407e02900cda82a41320350148067e414e09903c809c033c20a704c818404e019b5053826406a02700cfc83c41220790388047f41c209103e8184023e20e104881c40c2011f106f82440e205f008f083341220610268047c418e091038811c023c20c10488184082011f905482440f2029008f882a412207101480478415209103080a4023c20a7048818404e011e104c82440c2019008da826412203500c8046a41320910148064023820b5047810406a00ff1054823c0e2029007f0826411e06100c803fe41e208903c81c4013f20e104481e40c2009e105a82240c2035004c02100,0x120f11c6117d113410eb10a2105910100fc70f7e0f350eec0ea30e5a0e110dc80d7f0d360ced0ca30c5a0c110bc80b7f0b360aed0aa40a5b0a1209c90980093708ee08a5085c081307ca0781073806ef06a6065d061405cb0582053904f004a7045e041503cc0383033a02f102a8025f021601cd0184013b00f200a9006000170000) else (0x13002f02377db028c06dfc07e009fe01f0027f0078009f801c0027c0060009eb0158027a809302a6a01500279c04e009e6013002790048009e1804e1804f00080013b601b004ed0068013ae017004ea0050013a3009c60139800c004e40026010a3045c5804e600bfd07c83840fa079030fe83dc1c207d03b8187e41c20d503c81840abfa0e106681f40c204df907883240f2071024fb83c41920770388127c41be0c9038817c093fa0e106081f40c2041fb07083040f6061020fc83841820790308107c41b20c10388164083fa0e105a81f40c2035f907082d40f206101afa838416a07503080d7c41c20b5038818406bc20d505a81840aa035e106282d40c204501afb830416a07702080d77c1820b502f810406bba0c105a8174082035c706082d408e04101afc83c415207903880a7f41c20a903e8184053f20e105481e40c2029f106e82a40e205d014f0835415206102a80a7c41920a90388124053e20c705481c408e029f106282a40e2045014f0830415206102080a78416a0a903080d4053f20a905381e4052027e1054829c0c2029013fc83c41320790388067dc1e209903b81c4033e20ef04c81c40de019,0xd810d6f0d570d350d130cf10ccf0cad0c8b0c690c470c250c030be10bbf0baa0b960b740b520b300b0e0aec0ad70ac40aa20a800a6b0a560a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x314112085a504482170814409204502181094608587042f703a81cfe81b409bc40da04dfa071036f10368197881b40d7dc0ce027ee067023f7037819f781a40cfd40ca025ea065022f981cfac0d7ca065fa03d01afd02080f6080f406bc4062011e2041018c10188047880c4053880a402304062029e2031017e202f008c101880bf101780a7b40db7a03db1018ed006ed01efa00dda0259401be8097680c7d018e2025da02bf405758096ac0574a025ca029012ea029012db009f6013f804fa013a6013cc0277009d40271a00d9a011006c9804e6007,0x6b20690066e0625061005fb05da05b90598057705560535051404f304d204b10490046f045a04450430040f03ee03cd03ac038b036a03490329030802e702c702a602860271025c02470233021f020c01f801e501d201be01ab019801840171015e01490134011300f300df00cc00ba00a800940081006f005d0048002700120000) else (0xbd05d82d7ec1760abbb05982afec17e0bbbf05d82cfc4162091f106082c704162091f105882a6c4152091c105882a7c41620afb10578247041620afb105782a7b01780b00550290119da08ded05ede8237b414b4a08dbd052f682c6c411b7a0b1b1052f682aeac11b7a0abab052d882afac1760abeb05782af9416a0a5b50528216a414a085b505482977c13e08fbf04f823efc13e0979f04b823e8413e08fa104f825f7414209da104e82368413a095da05d02781380920456d82eeec13fb609dcd04882367412208d9104682171c14e087c704b821e9c12e087c7047821e9c11e08797047821e9c1120878f044821f1414a085c504a82165411a085,0x7e407c207a0077e075c073a071806f606d406b20690066e064c062a060805e6059d05880573055e05490534051f050a04f504e004cb04b604a1048c047704620440041e03fc03da03b80396037403520330030e02ec02ca02a802860264021b020601f101dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 20 then (0x2f00f804001e40d005501c00d40333405a01d00700350190053fc1fa0fb04f027012408afa05f02f01760b20555801c008003081780aa0500104a41e008003881b00d00500187e83841ba0ba04f02481154c06601b00aa05002681280191107802000e206e0360140061ac0ce03b01b80bc05802b814009e04600b003a20090027813405e020008e7027812008f045021809e011ee06d02f81600af05302781380920177a03701b00d50498152500a803400e00520260046b82f81700b705180dbcc1a60b3fb079834fdc1e60b3f7079834fec1ee0f3f707a83cff41da0cdfd0768397c41da0cdfd07883b7f41da0ebeb06582afec1d60cbfb07783afb41d60cbf7073829fdc1ce0c7f7077839fa41ce0a7e9073831fdc1d20e7f50728317a41ca0a5e90728317d41d20e5f207503981c80c20517983afcc1cfd60e7f3072f58397ec1b60cbfb06d834f6c1a60cbfb06f836f7c1b60cbdf06d834fec1ba0dbdd06d832f741b60d3df06e836ff417a09dfd05e82d6f416a09dfd06082f70417a09dc105e82d7f417a0bb,0xc4a0bd90b820b2c0ae30a7f0a1b09c5096108fd0866080f07ac072f06e6068f06460624060205e005be059c057a05580536051404f204d004ae048c046a04480426040403e203c0039e037c035a0338031602f402ab02960281026c02570242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x8003fc1f20e706c0324170078a403200d00570280124088008e106e835417409e049022bf01c80dc0537004001fc0fa071028013c092029fe07b83c01de0e606b033816c07603778038010007d03881b80c205e02c01540a0030be03f010007d03d01b00aa03ce106c03341840b805b02d415e0a204c824812208a00c005b081520a204c82481140898003fc1c20d806783341400608003e41d00d806a82e016a078f906a82e016a0b204c80d2000f907b03a81cc0d806102e016a0a203c78038010007f03881b00c2058028013c060020b882400a00300088038018008ff077034019e0c6047017c09df60b60598288124032d5066829012808c0440214009e80dc06c035419a0c904a0153341920b50520264118088042f6037019e0cd0620230099a807d030817407401e0030012c00e004001f40c205702a8140041ef03f81c7d01780b805a826410a034b0038010007d03081540a00490107a03541780b805a8214069920c2051024812208a044dc415c090037014006002f013008002200ed006783081600a2050024812208a0440043d01700b504a02340697107002000c205c02c01400415506601b00b80500268110019e80f206e83601ac0d5062030812809202a014b081520a20490244114089f006a02000e206c03401700b0055029014009a0490180053c012008003881b00a0049014808002200cf907a83a81cc0c205a828bd01e40b805b02d415e0ab0510248068032f207883981c80c205f02d815e0a805100b804d4806401a00c205502801340920088003f41ee0f407982e016a07c01a44012006902800e40600290088038019dc0d806102f81700b50578288140099049022811002e00c7702f815e0a604700bb401400910470220021f20d505e02e016a0a404c80d2000c105e02e014004001f80dffc1f60f907903a41cc0d806483081700b505102801380990490228031e80b805a82c8128034c205102641240910450226900c8034015c0aa050026812408db00d605c02d816a0a004e826412401800b4001fe0eb06f02f815e09e04e024811407eff07d83ac13c09c049022a000c105f02e013206002000d005d1107801c40dc06c0340140061920c2051026412408a044c001fe0f907b03781b00c205f02e016a0a203f01e3601ae0c205c02d41440a004c824812208a00c6c035c1840b805a82881400990490228110018ff07c83d81e20de05f01f80df6007002000c20550280134040019,0x1bfc1b981b341ade1ab11a4019c3192c18c8180a17b4175016ec1696160b1574151014ad14641401139e133b12e51282121111ee1198112710d1107b0ff00f660f1d0eb90e550dbe0d680caa0c200bca0b400aa90a3809c70949088b084207f907960732064d060405ae053d04b3042803d2036102fd02a70202016b00d400710000))) else (if page < 23 then (if page < 22 then (0x3f41e60bc05b82d4152034fd06a82f01700b504280d3f41f40f4076038417807ce805c02a414c0880147883a01b00d50668324110048d806b83541840b8051028013209204502200310007f83841b80d705002640c1fe0f906082f81780b00500267fc1c20df05d027012408af0060024010007103401240820380148080022008f107082c01400910470230111840af05482941440a004c824812208a0087883b01d00cf05802bc122070f107603a019e0c905802bc0e1fe0fd07883a01600af0387f833c17c0af05300b801f8c0b7053026411c088043f403081700af054828812408a04400a3c01800ae04001c40dc05002080f806002f0130083c015c08003881b80a003e01e80c005e026f005702000e206e02800f807a03001780a804da00cf057824411808800866832416a0a404c822010b920c2054828812408a044c001fa0fa070833417807cf005b01fc0e206802b814009e04101c00dc06403000b7403081700b705802a414409204502200517105401a007003001480980490007e83e81e80dc03e5c418008002080f00700300104a015006801a80c00520190047402d41600a904c8220051b00b5050026412c08800c5c01e007903881b00a004902080c2f20c004802000a004101c0080022008f907882d41520a60446082d41520a604400a3e41920b50548298110028d8068032418c0c405481238018008003081700b005002080f00700300104401c20d106480c00400110060022800c0040010407c0380107e83e41820be05e02e01600a0f1070830417c0bc05c02c01412e08a04200dc02f9c0ae04b823c11408602780bf1814c096047022010fca0d504c82301100850027883841400910460220021fa0f906082e01600a00204001820b8058028007a035ff07c83dc13c097049021802dfe0f907a03c41d00b805b81e3801980c004001c40c205c02c013408804101c00c0041e00e004001fc0e206c03081700b005702800c005fe80c105c02d41640a404a7502cc15c0ab0510228055e20cf06102c01440a004902441140880085e01f008003c81d00920380148067c01d60e906402a00d1980c803881840aa04d02480a40230007e83e81f20ec05e02d40f9ae0c9053026411c088043c001fe0c105e02e015e040,0x19d2197c192618d018871824178d172916c6167015cc156914df147c141913c3136d1317129a11f6116c10d5107f10290fd30f7c0ecb0e410ddd0d930d2f0ccb0c750c1f0bae0b300ae70a9e0a4809f2095b08ea0893083007cd0791072e06e5068f063905e3058c052904c604150371031b02c5023b01ca0181011100ad00570000) else (0x9d610004060024010006d028010407002000880233c1920af05002441100108003e41d00e106a82e00f0075dc05a828013a09904643819e0af037813803c00f005001a500a803401240700350148046f01700b505202500fa07903af083541700a004e8264110018d805b82a4140099044021c0315406a01f40e805802a8134092014f807802000f207403881b00d005802800e00614c06601f40d8055028013409200ce5813c09b3405a01d007803801a804ee00f003e81e40e20500248104061d00b80548234110028e4066032018a0c204201340934c06601f40d805502681240234c06601b00b805502681240232805402940d003801800a40116007002000fe06102e01600ae0509402a00d003801800a401a008e806b83541920c4044021c0917807c02000fa079034016006a019bc03e010007d03c81a00b003801ae8833c1600a00488230110010f907a02f016a0a904a00d2020ff07c83d01d00d805c01e3e41d00cf06683241840a204c8248114048d506682a412808c04402140095406a01840b80550290110032014f907083041780a90500103b81da0af053023805ddc0b0057829814a08e0177c832416a0b00548220051f20f10708334152070a0030010004101e00e0052020f1066828012208c0440043e41e20d50668324110048b0038010006102e014009204100cf8832414009104602200217007802000e206c0340124060011f405e02d415209904a00d3a01840b705802a4144099049022805140060020008203c01c00640232805401bc0d003f01c00c005e0290127c836016e0a004c822010e018a0030010004101f00f0060019e805c02dc15e0a905200a22009904801640a004100c80440197906a01d00b005502901100290007c83c419a0c905801c3d01780b805a82a41280348003e41ce0d806b8324170078b0038010007d03081540a002000cff83e41e80e806c035c170078aa83e010007903a01a00b0038ff07883b01d00e105802bc0e1d0c1e4072f907883041780b80500102e01520a604401e40e2069a00300100079030810407c03000cff83f41f40f907602f016a07c,0x1848182317a6175016ec16a3163215ce156b150814a51434139d132c130912b2124111f81195113110cd10690ff80f940f310ec00e4f0dec0d960d320ca80c450bd40b7e0b350adf0a890a4009dc0986093008bf086907f807a2072506c1064305e0057c052604b5045103fa03a4034002cf026c020801a50180012a00d400630000)) else (if page < 24 then (0xd806a82e016a0a004c82200319e0c906102c01440a004902441140880086c03541840a2050027c132092048823c114018ff07e83ec1cc0e4061028a000f907a03a01b007f03c01dc06f0007883b01d00c904881c3d41d00d806a03301920c2051025c12408a04402100aa04d0247f83e41ee0ea0720308145f20f207503a41920c20517f83f41f609c049024411e08a043fc03d41d20e606402a00f2029de05f028013e099047021c03dfa0f406c0354188094030817409bfe0f207883bc1c80c20514001fe0f1076039c1600a90386302dc15e099048822010fce0c9057825811c088043fa83501980c506102100aa04db705802bc1520a404c82200514105b00f8070037019009802dfe0fd07a03b01b80bc03e7c02d810007903b01d00b003e01c00dc04c016f805a02000f2074034016007803801a8090029da0d00500244110010fd07d83c41d20c9061028813c09c049022bc81e20ea07483241840a2f806002000fe07903401840ae04101e00e005fb00b7050026412808800c5e01f008003f81e40d006102b80e3f41f60e607203081660a204f027012408a990448120021fc0f0077833815c06e8003041780b8058028008203f8003f41de0ec07303901b80c205e02880f9fa0f506a01e40ea0548003f41f40ec06a82f00f9fa0f507503981c80c205a828a000fd07a03b01c00d406602f013807c02e7403541a00c90630220091fe0fd078835417809e04e024811407cff07e83d01e20bc04f027012408a03e4001f20e807083541700b503c5d40e406a0330190084022b481c80d406603201080455d03901a80cc064021008a820e403a01b00d006502200938e1b182c816003201845a21783701b005c02c45821783600b1b10ce415402a93045907403780d005e93045b07401a33818782800413089320ec0365a62be8270039d08e060e607201980c95f0aab3a89870b880f0187bfef0edfb61c7e1c2d3b4811800c,0x161815b5152b1494143e13cd137612ab125511ff118f112c10c9105910030f9f0f490ef30e900e2d0dc90d730cdc0c450bfc0b720b1c0a850a2f09be0934090508bc085807cd0784072d06ca063f05e9056c04ef048b043403dd0386032202d7028b0259022801dc01aa01790147011500c900b10099008100690052003b00240000) else (0x3a81d20e406102f81700b705a829814409601b6c034016a0a004c824411008700c0043c81d40e6066832418a0c20517f83b01d60cf06682a813c09c049022ba01aa0d0066832413208802474036019a0c906102c014409204882281100480087f83f41f40f907602d40f9f60cb05d02781380920457e83b01a00cd06202300c205d02afe83e41e20cd06482c00e16007002000c205c02c013c041f20d805a828013208804280634017a0a00488220021b00c105a82801320880428063f41f20b504c8214069fe0fd078833c122070f907903c41d40e9061028b1016a099048822010be20d006782f815e09104400b8021ae0d505c02dc132094044006340160091047022010a0108003fc1fa0f406a82f413c09c04902280f9fe0fa07603ac1940af0357c83601aa0b504c8258110018ff07e83e41e80ec05e027813809204501f2000fd07a03b01c00dd06a033017809c03e0187801980c003c81840aa05002681100820380105801c008003f81e40c20570268083f41f20f10740340160070ec06102f016a0b00550288124091045021bb01780b505802a8122085e805c02d41600a904400a3541920a404c8230110085d706482e0132094044021c031fe0fd07a83c41de0c205a82880f94006002000da04101c00c0041d40ce066032c18408a0278136980cc02e014009a044018ff83c41d80e806802c00e1fa0f407603981c80dc06102f01660a204f027012408a03e5801c008003081780b004d0107f83f41e20ef07303901840b505101f2c00e0030815c0aa04f0268083d81bc0d7064826410e056b083e010007903a01a00b0038e006f83741a80cc04e01738018008003081780b805802080f8070020fe077029811c04101f80df741a80cc03081769c0ce03b81b80bc05902b814009e00eff07e83c41a00cf05801c3fc1fa0f106802c015e070b0038010007f03081700a004f0106d03381980cb061022809e04dcf064829812c091044021f1816e0af04b0244110087bc03f41f00f505a82000f206802c00e31816e0a904c8238110087fd06b83541a60bd04f027012408abc03e010007903401840ae03801bf4036019e0c9048822010e048b00380100079030815c0a004f0105801c008003c81840aa0500268083a01b00d006482c012208c044021c090010,0x1a2e1997191a18b7183a17d7173316dd1687161715c1155d14fa14b1144e140513bc1366131d12ad124a11f41169111310b010260f8e0ef70e860e300da60d500cfa0ca40c410bd10b6d0b0a0ab30a5d099f093b08be085a080407a0074a06c0066a062e05b0055a05040493043003da0384030602b0024001cf016c00fb008a0000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0x6c03141700a004c82140317007802000e206e03401438181c80d40660326a83341920c604c8244110048bc03e017208003c81a00b005501af0033018007903081540a004d02481040700208003f41e80ec06d82f00f90006082f01700b004c81840420118802400a002000880380116007001f40c205e02c01400412805401a009203701a80a4023f20dc06a831016a09902a4b817e0ae03700dc06002f014803ad810007602080f807803801b80c806002601067831816e0af04c822010f7f060020008203e01e00c0041dc0ed05f02c015e0a60175f01f20f505a82000fa06c02e00f3fc1f20f107403601700b703c4001f20d806a82e016e0b504c825c0f0034f607a82e016e0b5053025812a0368003fc1f20f707903c41d00e406102c0144070b083a01b00c906302200d805c02a814009a0480065aa04e024010804d0080036d5830814404201d008ba01b00cd06483081440a00490244114048008714192085f906c03541840b705102801320920450220031800a104e02440e004801c0060021d00d5067832414409904902441140880247c83c41d00e105002441100700087903c41da0e6061028a000fd07883b81d00b00387c83d01780b504c82140697e07f02000fe06e02f015c082037f906c03401840b5051028013209204882281100180087c83601aa0b50500264110018d806803081700b0051028013209204882280300109402a00d003d01c00a4011e20e106102881320920488230114010f106a833419208c03e81840bbfe0f105f02bc14c08e0176c03541820b50500264110018be05c02dc14c09603c81dc0ae036e806c03541a00c9061028812408a04402180913405a01f40f203801a80a4029aa0a404c8230110085022ec035416a0a904c8258110018d506482d4122088042ea82f01700b50590290069aa0c2051026412a092045021a820f804001f40f20680308154071700b505902500fa07903af302d815c0a80538288053fe0ee05802bc1540a602080fc06f8408a04302100277807c02000fa07903401840aa038bc03e01780b805a829012808003e81e40d005801c6c02dc16a09904a022010e018e006602000d806102e016009e04d02200800193506a01d00b805802a81480299a0c905a8264110085fe077830010007f03b01780820380178083f41d80b505802a8118085,0x1ab31a5d1a0619c7196418f3185c18051794173d16d91675161f15ae151714c1145d14071396133312a8123811a010fb10a210560fbf0f9c0f050e950e0b0d9b0d520cfb0ca50c340b830b200a7c0a2509a8094508ef088c081c0785072106cb0668061f05c9056604f5049f044903d9039d032c02870224018d012900e000560000) else (0x8003fc1820bc0578264081fa0f106082e01320610108047fc1fa0f4076030416a0a2050026412408a03e01000650007883b81d80c905801c35c1aa0b805b828013209400c70303e81c80da066e0607d03a81a80cc035f406e03601aa0c205c028814009904a024811405400c7c83701aa0c205c02d41440a004c824811405400c7f830416a0b00500264081c0c0f207203881a80d3d00d706803341920c2051026412408a0244001fa0ec05d02d816a0b305102480f8032fd06e833417409e049022a000ff06082dc14009902054016807402800f0073f41f20c10580280132040e1066830414009104401840830007c83a81b00c906102e016e0b505101e2000f907983a81cc0d806102e016e0b505101e2000fd07603841aa0b503e4001c20de06b83541a00ba050027812408af907a03841b80d506202500a99e0c20580288140092048823c1140880086c03401840b705a8288140099049024411401800868030815e0a2050024812208a0440042000c105f02e0140040f807802e410007903a01c40d806802c01400830007e83d01b80a0048823811007c0085f01f808003e81e40d805c01afe83e41e80ec06e03040f9b00a004c825811004101c80a6c008003f81840b805702a8140041c0c0e406d0330136000fd07c83d01b80d806102f01700a905101f00f1aa0c40548264122088042c001fe0fd07883a01a00cf05878030012008003881a00a004101c00c00400110047003001420980480082000ff077037817c07903b80dec00e003e81e40c205802801340414806401a00ae055028013c09a049a004a01800a804001a008203801800a4040008e106682c01400910440042000ff07b03b81b60be03f7c03c010007903a01c40dc06c0340160070030f9064830817a0b8054828812408a0144001820be05c02c00c2021008f083441980710288132000f907883b01920910386c03081700a705102801320960490228031700b0054829011e0870147f03c01de0ea06381b809f0007883b01ce0d005801c2aa02280140060027c83c81d40e906102a4145e40f107503a41840a905168827811e0860278046c00e004001f40c205702a814009ffe0fd07b03b81bc0be03f500180079030810407803701800bef00f804001e40ec06802c00d7b81bc0cf066831811c04eb803c00fa07103401840a0030,0x1ab01a5919f6194518ee188b184c1800174f16ab16551609157f14f4149e144713fe13a8134512ba122211cb114010dd10530faf0f320ee80e510dd30d6f0d190cb60c450c060b610b0b0aa70a0309ba095608e5087407dc0786072f0698061b05b7056e0517048d043703e1038a034b02f5029f025601e5018f011e00ba00640000)) else (if page < 28 then (0x7e83701a00cd0620230099d00b805782a4148088043e683241840b5051026412408a042c001fa0f907b035417009903c4001fe0fd07c83981b80c205e02880f910048018409a030010004401110048013c09a03001000440114003f81f408203801b80c00414004001fc08203c01c00dc060020a003000fa07902080c0040019a082d007803801a80c8048014b805782a414808804380a2e01600a9052025c11008701450018004101b80d406002f01052019006802a81400920460047c83241840af054828813209204500a2000ff07b03d41dc0e607203781840a204f027012408a03f7f83ec1ea0e6072030814409e04e0248115aa0cd0548250110085ff07d03b01d60db06782abf41e40ed0730308145fa0fa07283841780b503e4001fe0fa07b037815e07ea003000fa07902080e0060020e805c02bc1520a60520223fc1dc0bb05802bc11c02eee05f02f415e08e0175301e00cc03e818409a044008c001fa0fa07c83981b80c205e02880f940060020008203501800a40414006002000fe04101b80a4041dc0ed05f02bc11c02ed605b025c12408f02b80dfd81bc0d706a832418a0c2051026412408a02b7703541880c205f02bc14c0a204c824812208f045022005dd00c205c02a41440a004902441140880140042800c004001fc08203801b8083801aa0cd06002a414209e04402140416e0b505782a4110028f807803a41cc0c806281a3a01840a90530290144092048822805110048013409203001000440116e0b505802a414c0880146a83241620940440217d817c0b805b82a413208701b7702f81600af054824410e02ecf06683081520a2050024812208a043fa03701b00d506682d410a054f406e03601aa0c905a82140a92805401a009203801800a4048019fd07d03d01b80b103e7e83e81e80dc05281f3fc1fa0f406e02f016207ca0030010006102080f80780118802400c204902080c002200c0047702f816e0b0057824410e02eb803c010007f03881a00c204fe806102f416e0a905102481140880147d03b81d60ca05ef883241840b8054829014409204500a3841b80d505e027413208c8003841b80d806782800c1f00f004001e40ec07103601a00b005001c00c3f81e008003f81d80e206c030813c07c030,0x19cf1979192318b3184f17d1176d170916a5163415d0156c151614b3144f13eb136e12af122511dc1186113d10e71090102c0fd60f800f370ed30e550df10d8d0d440cee0c570b990b020a9e0a2109d80982090508a1084b0802079f073c06bf065c05f90588053f04f604a0043c03cb036803040287024b01ce01780121008a0000) else (0x1d80e906e033419208c0260126000fd07a03b015e0ab04f027010e07c8003e41e80f106a83241700788c82a00d003801800a4048008c005401f40e204902080e00520240100023e41b20d50540240112008b003800fa07103081540a002000cfb03c81b00d706a031818409604901580a5b00cf06683241880880438122000f907403841aa0b504c81e2000fd07d03e41d80b503e7c83a01aa0b805a82c0152099044021c053d00d806803241600a9048822010e0480140042e00f004001c40d805002780bfdc1740b60598288124032e806c03341920c60440123a01b00d505c02d41600a904c822010e018fd07a03b01b80bc05982b81560a204501f2800c003c81c40820350180082000fd07d03e41c20d503e7e83e81f20ec073037017808703e7e83ec1f20e90548278138087b804641e00c004001c40d005002080e0060020d006782c012208c044021c02140060020008203701a80c00410007e83d01aa0cd05e01f2000f907a03a01b00b703c44012003f01800bc04e02000880300117807c02000f206802b8124070037f405b82d416209401a6a83401920c604401e40d2029b803c00f20710268124082030c0054024010006802801040700300148080022008c004c02000f206102080f006001900a0022000f907a03601820b805b82cc14007802050018007d03081040700300105c0280110078030010007102801040700300178080022008fd07c83841aa0d00500182f81700b7059023c10e036a003000e206102080e006a0300105001620a1038818408203801a8083d01780b705a8290128034fd07c83841b00cf06682800c1b00d5066832418c0910440123c01980c004001f40c205002681100820380180080019fe0fd07c83a01b00d706a81e2bc140099048821c02000daf050026412208c0438042000f907a03601ae0b704c81e2500a803400dc0600290120023fc1fa0f907603981c80c205a82880f9b00d506783341920c60440123e41ec0f40740360182078f607983601ae0d506302580ade80d005c02d41280910470220068010ff07e83b01b80d505a81f00eb4006001fc0c204101b80a40410007c83d81b00d506082d40f16c09804b824811e08600b7e83e41d80e106e02f016a07ce106682c014009104702238018007d03081600aa05002080e0060020d505c02801320960440063f41f40f406a833417807c,0x1b151ab21a3419d0196c18e2188c181b1791172e16ca167315e9155214ee1498144213b8132e12ca1273120311a0110810a510410fea0f930f150ea40e5b0df80d940cf00c660bdb0b770ab80a620a0c099b092a08d40871080e075d06fa06a4064e05ea0586050904a6045003ed0370030d02a9024501ef018c013600ac00560000))) else (if page < 31 then (if page < 30 then (0x5001fa0f907483241800b7048821c10004101c00d0060020009d002000f907003241800b7050026011008704001040700290098042800fd07c83a41920c005b820008203801a00c005e020009e482f816e0a004380b80260109b034019e08e04401fc0e206f02080e00520130087c832412208103081040279c0ae03881bc0277007c83601a00a0044021c100048018004c021f20f607a03601920b803881a4053a20c904881300275607c83dc16e06102c004f24160091046022010e07103081440275407c83d416a06102c004e800f9064830016e099043820008203801b00a40400190098043fc1f20d806482f81700b705a82580f8036009ff83f41f20f207303901840b505101f2fc16e04101fcd016804101c00a40274007c83b01cc0e406002d410004101c00c005e020009fc83b01cc0e406102d414407e03e004fa01b00c00588284132091044021c0aa048020804f801ac08003081780b0057029014008c02000b4041f20c103f004fe41aa0cd06483181220880247c83801b20ce064826009a03801000640270007c83b017e0bc05a827813807c009ff03e41e80f007003601920c105a821c0f0071027813406e030010004f341920b00500244110010e406a033018a084009f802d00fa07103401840a003801a80c0048013b803c00fe071036018409e030b605a02b80dc03e01c00c004c024009c68214098006f907083041320940440062800c0030810407c035014c6012a06102c015408203800c8058011fa0e1068033418808c0264a0150068024810406a029008c401a00b00500230110050018008002200c00444012006102681040600110046002a010006802080e006a0300148080011c20c005402440e206803081040700290088023c01800a804001c40d005002080e00600290100022e20c005402000d004101c00c00520200044001c20c105c02d4122061008f082dc16a0a9048822010e061008df01f807d03881840aa035fd07c83a01b00c105a81e3e41aa0bc05c02d410a034d506482dc16a099044021c0317007802000e206802780bc0237007802000e2068028013c05fc20d706102e016a0a2050026412408a044006377169c1840a202d010807402200f5c01d20c905482000e206c02800c3341920c2054828812809204502162009003881340400110046c02e014009904a021c031f20f607403601aa0b705a81e3dc1e00e90720320150068be05b82c015e0aa048821c05d920b0048823811808803881840a3ce0c90578258122088043fe83d01cc0e406682dc16a0b304f027010e07c,0x1d471c7b1ba21ae31a8019db1985194918b11841180517ae173116da160e157714fa14cb148113cf135212ae121711da117710ed106f0f8a0f340eeb0e540df00d730d440cee0c970c190bc30b5f0ac70a6309d90942089e081307af073f06e80692063c05d905750511047a04070396032602cf0279021601c0015d00ed00970000) else (0x2000e80708334160070009c001d80dc03c81d40aa0138003e41d20dc06a034015209e04e026410a0610280130092041018004fa41a80c80628308108055024dc01f80f003401840a0030009dc01e007d03401840a0030009fc83a01600a90530290132088e80580298148088014004fe018008003c81a00b005502080d4060020fc06a01e40e2061020804fb41a80cd03c81840820138003b01d00d005801c00270007a03b01b80cb04f02700f80138003e41d00d804c81f40ea055009fe035010007403601700b003c009fe03500f206c0308104027f20f706b830015008002d00e804001e00e004fe018008003f81e40d005802080dc041f20f706b8300100029010004e820b603b00f8070037019005ae00f004001a00c204d018004e000f907a03601920b505481e2000f9076037017807c03a804e300f905c82a40b0020009cd01f20b904c8104052013a403200d00580280124088029008d542000e806c030017008003c01840b00300178080027e20b105401e40c2049010004ec40c2051024804f701a00b102a812408a013b805002200b105481e40c2049010004e20090037814007e030017808002200cbc03e010007903a0160092037014d501b80d406802c40e806102c004e000ec06e02f00f207502a804fa41b80d406802c410804c024804e3009803c8160082020009f0035010006102c0134092020009db82d416008804380a0027f00e006802dc16a08804381c00d004802080e00520130085b82d411008703c81840b20138003f41f40ec05e02d40f8075ff07c034016e0b5044021c0e006802401040700290098042f00ff07c03dc16e0800340184070013a083d817c0b705a82a012208f04381a0082038014804fd817c0b705a829812c036b8034419209103c8104052013e1064830417009604400600273405c02d01600a90530220082038009c001d80e806482440e0013f90420120026010004cd81d00b6052024411008702080e00500139b04041f20e006002d810e04802080e005201300800268010107c830010006102080e006e029010004e6c0b602080e005e029009d002000f9070030016c088042012008203801480800260108003e41c00c005f02f016c0a104402100fc07c024010407003401700a40400130087f839c17c0af047021c05dfa0f407403941aa0c905afc83d416a054009c001fa0e106c035014008804381800900130084601f20d90648184082038009d002500c005402000d004101c00dc05e029b803c0100071034018409a030,0x1cc21c6b1c141b2e1acb1a671a0319a0194a18c0186a181417bd174c16db166b1615157e1501149e143a13d61372130e12b7126011ef113d10da109e10480fca0f4c0edb0e6a0e060d960d3f0ccf0c790bbb0b580af40a3609b8090608b0084c07e9076b071406cb0640058e04f6049f03e002d3027d022701eb015300ef00640000)) else (if page < 32 then (0x26012006102c013405202000c8058028013008dc02200f004801e40c2029010004c0113608003041780b805b02c414004001c00dc052013ab04d81f20f7030816008203801780a40270007a038419a0b503e004e900c803401840aa04d0248022e00f004001c40d806801f80c005e0278083841a80c103080a4032013f806a02000fa07903401840b005502900e807001e00a00180097906a01d00b805802a81480291907c038416a06102000a40320130084001f20c105a82c0140040c004c01f40c20300148080026008e105081840277107c83001700a904c821c10006102480f006c030010004eac0f907b82dc0c2049009f481a40270007a037016a07c026004e000f907903ac1cc0d505a827813807c009ca015006801a80c0032013008cc02400c204901c00c002600c9a02d00da03c01c00d4064014f907483241800b403080e0060020009e002d00e206102080e006a030014808002718030812407002000c804c0233405a00e002600d8c830010004101e00e0060020b803e41d20b505802200f204d02080a00277007801e409a049020804e000d806a82c011004101c80a00320138802400c204d0148080032013a003000f206101a80c00400139a02d0070031009fe83e41d00d005801c00270007403841aa0b505481e00270007403841aa0b805a81e00271802c012407002000c804c0231004801840920410148044019840a704b82281080138003701aa0d004f02700f207502600d40270007e83d01b80b103e5f01d00d504c82000c204d02080d0050013a0030010007902080d4060020a004001c20dc06a830013208003c80e0068030010004f981ac0ce063830810c057009dc01e00680308134082030009dc01f20e9054818409a049020804c023f20f503a81540277007801e409a04902080c0027e80bc05a82a414209901a00663209002800c00400110060023a41a80c806282100273605f82d80fe07601c00dc064016ab03580ec05e02c014802c013ab04001f20f406c02e016e07803081600270006e033416a07c03a804ef00f807481d00c205802080a4027f00c004802000f207403401600a004101c0080022008b405401a00920410098046c00fe04001840b805702a8140040013f907a835016a07403881840b0041009e002a01200800340140092035010004eaa0f005a02000e807103401240780300098046000f907403601800b805a81e00c205801800a4040013,0x1bc61b2f1ab11a0c1981192a18c6184817e4171916b5163715e0157015411482142b140913b2132712c3126011fc117f10f5109110540ff00f650f0e0e900e2c0dc80d8b0d350cd10c6d0c090ba50b5c0ad10a8709fc099808e60883081f07a107650701069e063a05f10580051c0491043a03c9031802c2024401c7014a00b20000) else (if page < 33 then (0x6803081600a2050024812208a0440138026010b803c00f206c0308124082030009dc01e00790360140092041018004f5012006102c0134092041014804ff80ee05f01f804fe01b00d406803301920c004401d00c20580280134090029010004fd41aa0c005a82000c205c02680e0060020009e482d413209104281840ba0138003b01c20d505e01e40ea035009ea02d00f205c02c00e0027560aa04001fe0f907403841b00d405c01e00c2035009c001f20d8064828013207801400600270007c83601920a004c81e008203900c004fe41b00a004c822008203901480600273607c836016a0a004c82200fe04101c00600273605b01fc0ec04101c00dc064016aa03500fa07902e01600aa05200a5001a00c004402000fe07d03080e0060013bc03e01bc0c904c821c10007f03401840b0038009ff02b80e206f009f08280082031009c041e20e106603001100610248110070030009dc01e00ce04001fc0e2068030804f300fa06102e804ff80e206f017804fe01c20c105e82000d806803080a4027c20c105c02c0102071030804ee00f003c81c40d806102800c0053700808384182061014804c023a80b403e81700b005502900f006a0320120053f41c20c105c02c0140040e805c02c012e088014004fe41d80e106082fc17807c01c80a4032013a804801a00b005001c00c005202000c804ee00f004801e40c20290100064027c20cd05802801100130087883a41920c0054018408202000c804c0111906002a010006802080e00600290100023c41c2099042804c021800a804802000d00500208080032013b803c01a00c0054028011008704001a00a00410100064027aa0c90548264118088042f082600c2013f004802000e2050027813405e020008d302200e106883240de06c02e0140060020009804401956064831c10e06102c004fdc1ae07903b804eb808203f01b804ee00f907482a40d80610248104060013ab04001f20f406c02e00c205802080e40320138c84001f20f005a02c014008003601a00a004000c804fc015209804482000d80680308124027f00b404001e40e806802c00e0027f80f907482a410006102a812406a02f009d0018007d030810407c0300107c82e016e0b505780a0032013004c641f80c00308104070030010004fe41c20bc05482800800139a030417a05501c004f3817e0a7047822810c00ef907a038416a06102e8154027f20f4070833416a07c009f603841b80b005482440c204c022804e680b403c8154070013,0x1c831bec1b7b1b0a1a9a1a5e198618ef188c181b17c517131695160a158d14f514841413138812e312a7126b11d31162112610ea106d100a0f990f350e9e0e480df20d680cde0c6d0c170b8d0b020ab90a3c097d092708f8087b07c90772073606fa067c05e4053204b5044503bb035702e70276022001d60180011d00c7004a0000) else (0x2900f907083601ac0c806102e016a0b005102801320920488228110068028012403001300878038416a0b103080e006a029009cd816c0ae02080e0052013b803e41e00e105a82c410006803080c0027c20b504081e00c2035014804ffc1fa0f907883a41840b505101f38416a07903080e006a029009dc01c20d106602440f204902080c0027c20c9030804e000f907a036017007803b815c06f4006002e415209903880c00400139a03e41c20d805c02c014009904401000520139b04d01f20d805c028013208802080bc052018009c600b00410148080032013008c001f20b705802bc140040009cd02000b805a02c0140037014804e6810005c02d01600a001c00a40480138003fc1fa0e606c02e016a0a004c82200f807800c004ffc1fa0b005781e40d2029009ff83f41d00b005781c00271803c81840700290100064026011d805c02dc16a0a004c8220030013e105a82c0102079030804e000b50580280132040009db01e40ee057009cd01c20b005481e40c2035014804ff41c20c105802a41400990204d816c0a905381d8070013,0xc920b6b0afb0aa40a1909b6094608e30865083607c5075406bc061705b3054f04de046003ae034b02f50284021401be0167012b00ba00570000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2140 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<12376 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x10000000000000000000200000201400104012100050206050000000100000102000000000001090000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<12377 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<12377 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<12377 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<12377 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<12377 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<12377 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<12377 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<12377 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<12377 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<12377 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<12377 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<12377 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<12377 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<12377 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<12377 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<12377 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12377 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12377 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12377 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12377 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12377 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12377 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12377 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12377 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12377 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12377 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12377 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12377 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12377 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12377 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12377 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12377 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12377 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 28, refAt (2112+i.val)<12377 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2140) : refAt i<12377 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<12377, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2140) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<12377, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2140
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x107a8367c1b3c10b907f183c2806dc10ea035b081580e840b1e10a70432809a40f060fe500028003c19560abf01e982f240912085d00ce821640d9f0f13005c83c0a033b085d0427821d406b60fe5082b840ac074210a70432807cc10c6084b04418223410aa096706a6834a40bce05df00ce817c40ab2086707d4821cc11e20f01011c835241b06031f034080b6405ae02d30437821e4075a03b106e9823ec14ba093b048b8113c16ee08bb04c5825fc10ee0923036780c420f0b01b7043a80d6c1fca1057081580e840b1e10a70432809a410c6084b0441821540542011303c280014001e084f05e483c4c10b2096706a6834a40ab20f57043341e16214e086500db821d403e6035b013480bf405da06810177805240226010d015083f9420ae102b01d08163c0f06086304258220c10aa0785055f80f4c17920489042e83c4c00ea0c09016c80b4c10b208b1044e821bc10f203ad01d8823ec0fe20701083e4211e03160abc83f8c21e40b8e102b01d08429c10ca0fe504258220c111a085506e982974089e095b04bf8328c1aaa019d009c41e160212010d07f28415c214e086508158218c10960883042a829b4143200750427822bc1f6901b783c18429c10ca102b07f28218c10960883042a8165c091a078500db821ac07420673018681fc4190e105704238042c02120d9d065b835bc1432000f02d48213c1d62086686cec22241116004b06bec07d4197300090020432c60ce603a102468218c10960a4d051082c541922089d06ce83a321087102b07f28218c109608428643c123410be108904c182534144108478339840ac0742048d02cb83f9410c6084b040a8210e130607e3052683a341921081588158165c1fca086304258220c10aa082b071c8213c00960a19065b41fc610d6102b02cb8429c10ca0fe504318212c110608550125817a40e26070f06b88217c10e607bd00258002420ae018b075540c361fbe02690186406de0f0a102b02468165c0f0610a7043283f9410c6084b044182154036e081501d081fc410860673074680f4c11f60a190007832f4109e098304648063410be03550027838fc1fbe030d8132839b40e1e087280dbc1e14040210a70432807b42056048d02cb83f94111e088901868211c1fbe02690132821cc0e1e0b53035c83d9406aa08d500d583d8c036e01dd047983bac10ce0f1307bf82d5e12d208588423c1e14040210a70432807b42056048d02cb83f94111e088900de82324031a0005042383dd40e1e0b5301aa82354009e0b57071c8044c0222014900dc83fd403560867064382df41eca101f071f4321e2056048d02cb83f9410c6088b04258220c10aa0793050c8427c211a0a6f85378216216af004f04648260c1d4e09730264803d4020e010d00848211216a7085f04b984222108f102b02cb81e14037a08c901008429c10ca01ed024683f94111e0889014a80a64053e02a1015480aac1dce01ab015d820ac13060713075381af41dd6085d042283fec211108458002823241b26080d05a9420ae10be081b8027838e2037b020108538219403da102b07f28218c111e088904258220c10aa084f050c806f4054202a900d680464022a0c5d0433832441a52054b045c825c418fa085f03ffc012c1c7101bd84318220c10aa102b04258213c143210a7043283f940dba0d29042780804214e086500f6840ac10c6088f04448212c110608550433805f411e6011500d6806f4029e0c350443832c41ee906dd845c83d1c12ea0f748186c1e14040210a70432807b42056048d02cb81e0c1fca086304478222410960883044682154108e081b04c581ffc0cd60c63038381af40d6e09b707ef83e64105601ad00d580454061a086704e9816b40dba0841022982974211a068d070f83bac10f2086f015580974108a09b3850c8213a108b0201085382194205608c900c6834fc1eea004f06be8217a1083095704d9814540a92061e8415c19ac205605970383812340f0a0847035b83f7c0d7a084504258218c0f060c63064881ffc1316081b08538219403da088b04418223410aa01b300db806f403ba0eeb042e802ac00ae085904158219c13a605ad053781b74109e0a5d046480014105b0b570229420ae040210a70432840ac1fca084100be823cc022a0b5900a78388c109d078583c18429c10ca102b04478222410ee0a0703358219c02fa080b0435807b4200e011503c2806b4105308b10457828f21017070704c5812341442095906ab41e161096086303c1840ac10ee0c6306488281c10ce066b02468165c214e086507f28223c111201ed0803804540f0a01ad01d081fc41d19078585038219c214e0865008a821dc0cd6100700be8212c10c6078308158318c1922070702cb83f94036601bb00de830d4101607fd040c809a400ea0785000282afc109e090b063e8179c1a8d080b885382194140e086700be821dc0e0e066b04c5840ac091a059707f28218c10960883042a81af40d6e09b7051583f7c1bae0a2d036a80024000a000f02f3832e4109d07838853821942056086304478222410aa080b044c842ac10ea0597024681e0c0e1e082b06438219c1052087704c5819ac139a0e6b036a81af40d6e0d5704eb8179c042a086b062f807b4022a09c500d68196403660975042783f7c16e508298815821d4091a059703e883f9410c6088f04258220c10aa082d041481af410d603a1065b835bc1d1a03d902d2823ec11fe057104ec815e40acd0c878815812340fa20fe504318212c110608550503820a410d605a906b7420a611ae10a704328223c1112088d041480b2c03da0201064380272105b08d7085382194111e087f044982204112a08890446819cc105a086b05298027403da0c868503c281c10ed07838855842bc10ea10a70432821cc1196026500c581e0c1a020f01085ac21dc10ce0a078335840120f0710b508538219410e6018b01328232c205610ab043a812340b2e07d1044c8202c1fca086304258220c10aa0299015182dcc00ea084f03c18281c216d) (ReplayFast.packedGroup 3 0x84384278286412e203df0261817c41a9a0a23052182164121607f18552821a20f7b10a7043280024205607bd00db821d404d201f304448222c00820feb00c681e4c2079019d885382194036e08750134840ac1fca105701ad806740f7a004b03f180024206a0d9c80cec06dc10ea035b07f28415c205603a102c78429c10ca026900f981e0c10c6084b0441821540fe2019d053682864109e018d0027838fc090a0843034081e1605da02f7017982112033b07f103c2806dc10ea035b07f28415c205603a102c78429c10ca026900f981e0c19560abf01e982f240912085d036782164033a018d04158013c10ee0ea9007f83d740b5608b5043c83ea40dee))
def a0 : List (Nat × Nat) := [(206,0x70835416a06102080e0052013), (219,0x3e41c20b503080e0052013), (222,0x3841b00d405a81f40d006102a80e0026010), (390,0xf9070835416a0990348124052013), (871,0x5001800b605402000d004101c00bc052013), (878,0xb802c412207d0340184092013), (961,0x38416a06101c00d4052013), (962,0x3e01c20c104802000f207403401840b004902080e0052011), (990,0x1c20b503081000700300148080032013), (1016,0x6702b812e08f045021805e013), (1023,0xa003000fa06102080e0060019), (1029,0x7e83e41c20d505a82640f8034), (1034,0xa003e41c20d506002d40fa06102080e0060013), (1037,0xa003000fa06102080e0060011), (1044,0x55419805c0280134088025), (1045,0xa003000fa06101c00c0026011), (1046,0x12807a02f01700b505902a00d003801a00c0052008), (1056,0x7603a41cc0e106e03341900c405402940d004c), (1057,0x7083601840c105e02e01440a004c825012408a0308100026010), (1059,0x17007801e40e206c0308124082030), (1241,0x6102881320920450224026010), (1283,0x1f20e106682d40f8013), (1335,0x70836019a0c205c02d816a0a204c824812208a017006002c013), (1449,0x4001e20b50500264080013), (1451,0x7882c405c013), (1603,0x10007c835416a0a004c8100068013), (1624,0x4a01f20d806a82f016a0a004c81a009203801a00c0052013), (1628,0x11802c0124070029010006402c014), (1726,0x1180308124070029010006402c014), (1742,0x8c018409204101c00a4032013), (2138,0x1f20e105a81f0098013)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x881043f821241a260b8f04298218411260897044a8224401c2097305838410c15360985043b82e4c12460e95043e80164019e00a300a38075400ee005b07f0811c40766086f00f2804ec0242086902e0814ec0bf50059845f840ac10ea0597003f8216c113210a704328218c1112088d042a81adc0d7a0e1f0305818040d0e086f04d68079411b60eeb00e98075400ee0097002c835ca01c310a704328218c1106085508158212c00fe085b006b83f9410ea059700608217419920a1904278063401a2085f06b1821e41a9604a3042c8129c1132087301a2809ec19fa029d015580cec019e06bd034b83bac046203308067c216c1112088d0334819d410ee08d7004b4033610be0d4b024f821d41106088d042a8110c0cc60e3a803fc429c10ca102b07f28218c10960883042a80674091e01bd006682864109e08c900c68038410be007f0381842241a960b5304a6821cc04ca00cf043a8145c07420673064383834152207d104ed81e0c07b10517843a83f9420560b53043984224129a048f042f8352c130610a704328223c10fe08930440822541112088304468215410d601ed05168219c140e0d01052980aa403560ee7004a8114c0d7a0e3b0073c25dc1cc500cf8853821941fca102b007081c0c16a6087301328217c21120965042c8253412a2095300ce8123c1a960983003f8218c110608550425803341432084f00c6806f401ce01f3006c8033c06b2085d06b18127c094a0879013d833f4054602a9009c82c3410d60a2d00d78046410ce087702d682b3c16ee0c71028b42c3607420c9d022ec117407b1070380708217c10c60883042a840ac109600cd050c8213c033a048f0853821941fca088f044581c4c0e1a07030823821d410ee0879015480aac01ce01f3006782174035e03a106bb80c9e10de02190125c0b44039101af8447821fc11260881044a8222410d60a53082f40386214e086504318220c10aa102b0425803341432084f00c682324033a048f043f8224c1102089500708031c01be004f043a82174035e024b02f481c4c0e0e06fd0387821dc10f20873046a809941a0208ef015080ab4063e10130586821ac14a601ed053880926064e02488586c40ac1fca086304258220c10aa03a10339835dc1ade10070576c34fc10dd01af88158067401c2087502cb8031c10ba00df00688123c1fca01af0242c0e8419b203d880d7c40ac033a00e1043a8165c018e085d04318220c10aa084b006682864109e004f085382194031a048f043f8224c110208950435807b420f20867050380d5411aa0a530242819ac0cee0ee707b1806bc108708b707da4121610ea06bd070f83bac0d1a086f012e83e22019b019d081583f94019a02bb806f806da019b102b00ce8123c214e086507f28217c1306007f015d807d401ce00cd043a821740e260b0708448352c10e608b904a983d1c207e026507ba80aa405560ee707c9401fe037a019d08538219420560fe502c78165c0bda08750844801fc1e8e0842815dc429c10ca086304258220c10aa102b00ce8123c1fca0e9704378079410be0983044582234157e03d30846831940732085d064880194019e0a7901d4821d40e260b0708448352c10e608b904a983d1c04ca0ecd07ba80a7c055200a9077384292037b102b00ce8123c214e086507f28218c10960883042a80024000a000f0427806dc10be098304b88130c0be205ed065a406de01c2087502cb84192033b10a70432840ac1fca086304258220c10aa01b7043a807cc04d2019d043580aec06b60c99043b806f4090a084f050c82fac15da0009063e8219c1fee054b0694816b4058a0b0d079e431f610c60883042a840ac1096084f050c8429c10ca087500f980d6c1932087704c583f9420ae086b04478222403fe011500d680aa405fe0f9f01768273420660559079d832440bc20c7c85f5c218c1106085508158212c109e0a190853821941fca0f4700be834a410cd0aed84318220c10aa102b042581214109e0a1900de806dc214e0865043a807cc04d2019d015d80d6c19320fe5082b821ac145a086707fb834a4058a097504b68352410e50a2d843582194111e08890516807fc15d9048580de806dc214e0865043a807cc04d2019d015d80d6c1932087704c5821ac111e088900c680014009e048503cb81e741d5a087304e683d240ab20f69068a82fac1fee06d5043380854145a0aed808a81e16037601ac8242c0aec009e10a7043280014031a01bd00db821d403e6026900ce80d6c1932086b083c8219c1fee02c503c283e32037b01b708538219410ea01f30134806740576035b064c821dc10d601bd00028013c090a070d038582bb410e50c998435821d4111e087f044982204112a088907f741216214e08650002817c410ea035b07f28415c04d2102b04318212c11060855050c81e5c0f3a0ead043981c040e160879043b8326420b901bd82f6817c4036e0875015d80d6c033a086b08538219404d2102b07f28218c10960883042a8213c037a0a1906a6821dc10b206f90385821e410e6027b00c5833f4052e029f06ce8353c1e2502bb80ce840ac1fca086304258220c10aa085f02428260c0576084f04b88130c0be205ed07f8832d20577085f00ce821ac214e086500db821d404d202bb012581c34208e08770647c0c14191d02bb885382194000a018d04648217c033a086b00db821d404d201f3081583f9421120b5304b5821cc06b20d49015d80b141fee0a8704334352616d20cab817682af611620845817b801d21087086b08538219403e6102b07f28223c111205eb02f0817b42112095307a283df4035207bd80dd804e20f0708830446821540d030977022e81102033b10a70432806dc10ea026900f981e0c20560fe504318212c1106085502c780e84033a085f02428260c108608c900c681ef41d1a08fb052482bf40d02087701a580bb4060a104705a983dd20f7b102b02c780e84033a085f02428260c108608c9002381ef21087085f081583f9410c6084b0441821541085) (ReplayFast.packedGroup 2 0x84f0819828640ab20c9106648288c121a03af06ce8033408e1000f8815821d40b2e007f042d82264214e0865006082174001e0fdf002cc1adc0d7200cf00ea83f82001f0fe5003f840ac10ea0597042d803440182085d00668429c10ca0863044182154109600d7066482864109e018d042f8352c09460859045f81294093e0a7b0007829b41132))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x84f050c8332201c30873006bc232c00ef018b06804016e2056087502cb8429c10ca01d507f081ae41fbe00a300508003c00fe085b07f28218c10960883042a8185c16e6) (ReplayFast.packedGroup 0 0x5b87f28218c10960883042a83f840d720df907ef821dc01c20617002d82dcc0fba))))
def a1 : List (Nat × Nat) := [(7,0x100070835417007803080e4052013), (44,0x10007c83a01b00d505c02dc1680780308124048013), (45,0x5c02ac13509404001f20e106c03541700b704c81e00c204901c00d4052013), (59,0xb803c00fa0710340184092030), (63,0xe105a8184052013), (102,0x4001b00d505c02dc1680b305001e0080013), (103,0x4d01f20f506a82d0048013), (107,0xb803c00fa0710340184092029), (112,0xb803c00fa0680308124052013), (115,0x3dc17e0b60598288124032), (215,0x5501a807d03c81840b0013), (219,0xe1050026411004101c80a4030013), (292,0x2c008003f81ec0c205c02c014007e020), (293,0x15606b01fc0f205e02c015c0a4016), (349,0x70828013208802080e4052013), (403,0x15606b01fc0f206102c014802c013), (558,0xd805f82e016e0b30500264128018), (578,0x8003e41b00d505c02dc16a0a004c81e0068018), (832,0x3c817e0b3051025c124032), (961,0xf205f82cc12e013), (962,0xa483500b805802a8148088014), (990,0xaa83200d00580280124088008), (1057,0x8802400da0610248104052011), (1058,0xbc82a00d003801800a4048008), (1302,0xd406401a00c20580280134026008), (1374,0xbc82a00da06801c00c0052008), (1398,0x2c00d604001fc0c205c02a8140040013), (1414,0x6c035417e0bc05c02dc16a0a40500264068018), (1525,0xe10308144026010), (1607,0x17107c02000fa07903401840aa038), (1612,0xf806a02000fa0680308160070013), (1621,0x7c02a010007903a01b40d005801c00c0052008), (1700,0x1f00f005402000f207403881a00b005001c00c0052008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6d07f28222c0926096b03868261c0992104303f183c7c1c060af50488801ae12620015823280eda001f10a70432840ac1fca08890446801fc10b608990007807cc04d200d9000a8217c00d6084f05f5825c4046e009b04fe83efc194a1001045d822d410ee086b03868410c1abe106f02628273410e6104901ac80c1408f9023784318220c10aa102b0425801ac109e0a1907f28005410be097106948219c00fe085b000780364214e08650134807cc05f20317024181c34130e104306af81314093a047d01ac80d0c046e0873043c841b4153e04ab0253c24641761047d823e82174130e070d04258220c19ee02ed0177821ac058e02d302d5841bc158e087904af812ac09470d8704fd4127606960b4c8241c21dc0887034b011dc0814046b08f306a2401ae002a085f003f8216c001e00d908538219404d2102b07f282324031a00050035808d4053a00a300888027c208e0b73040c83d0c0926079708218130c00460877045b80d2c20990235885382194031a08c9000a8217c00fe085b00078036404d20899044482234013609fd065284004117608b50163821dc10d605ab038683ebc0daa108504e682dcc10e602990824401ae214e086500c682324002a085f003f8216c001e00d90134807cc113208890446808ec0472106d00358026c13fa0ca5045d822d4058e087702d581c341f5e06d508428273416e609f50439401ae2056000f08538219403e6007f042d803640472106d02c78011c04760015042f809a41fca00a3017c808c416e6081902498036a002b007f042d8003c01b20fe5082b83b740222001507e08013c0469001587f2840ac214e08650007809a400fe085b006c80d6c1dba02f90050836740146023100358163c002a00db04698226403e6088905e980af410ee04bb025e81704073709cd0837408d6109e0fe508158429c10ca000f0134801fc10b600d901ad83b7405f200a106ce8028c0462006b02c78005401b60111005e80a7420ae086304258220c10aa0ebb011a812741e26096d042c834a421520d4c811ac213c1fca102b085382194001e0269003f8216c01b2035b076e80be401420d9d0051808c400d6058f000a8036c11a6089900f98222417a602bd043b816ac058e029d04318212c08fe0bc901cd80e7c19220235043c803bc10b20967028b408d6109e087704258220c0df20ac705f68351a01b7086304258220c10aa03d501e982bd4073e086f06488391c075e085c800ac40ac00d6058f08538219400fe085b00078036404d20edd0051808c401420d9d00ea804441fca105700f98226410c6088f04458212c11060855041a8005410320cc907e083aec15ea0079042e808d4014a0f948035c01fc10b6000f006c83b740222035b07f28415c214e08650134807cc10d6106d0161808e4202e083506e24003e00fe085b044c8429c10ca102b07f28223c1112087502cb8005401b6000f0435807b400d60fdf013281adc0d720fa102218415c01a20edd046980444036a01d500d5841ac1dd60237011c821e41bde085c8221c21cc10d6085b04448223410be0b0704b9822ec130e0f7f004b821dc10ce00c180da82daa00d710a70432821d4002a00db0007821ac03da007f042d822641fca088f043f8224c1102089504448223400d600c1042f82c1c11760987043b8294c208900c180358429c10ca0875000a8036c001e086b00f6840ac0b2e007f042d83f9420ae00d1076e8028c022201b500ea808c4028e06b908358110c1dd6087905b98013c10ba034904068393a00d710a70432821d4002a00db0007821ac03da102b02cb801fc10b6089907f28223c1112088d04398232c0316048300688030410be0d4b042e8358c094e04a3043c82164068a027b067e80a54053a02a9015583f840d7a0fa100d58025c047208b3054d82b6412e2006b00118213a090710a70432821cc031608cb043a8005401b6000f0435807b400fe085b044c83f941112088d0762821dc0906098702e08130c201a095304b88213c000a0b7305168028c10ce09fd02fdc16b41ea505c184398232c00fe085b08538219420560fe5076e8203406ba029d005183e2c1e02023104278357410cd048384398429c10ca018b003f8216c119608990762821dc10d601ed04478222410be0edd046980d74053a011100da803fc1e02023900278219c035a084f02a58246c02320eb6806dc01fc10b608990853821941fca0713038381c3c10be087704398415c01a2026500c583b12002b007f042d82264214e0865081583f94092a00db024b8120c10be085d082b83d3c053a00a3005e804441e260ebb042c803b401d60879002d8145c1fbe0265000a821cc00f60b0b03188017c19bd051787f28415c00fe085b0853821942056086304258220c10aa023107c58213c1a520d4d0433815641f49005b84b48259c10e6084f0132833aa001f0875003f8216c11320fe5044482234001e005b004d827f4212e08bb046b8254c094b0f530247c16ac10ed005b8007840ac10ea0597003f8216c214e0865008880c5c00b60fdf013282de40d6e06b90439819a40cc6066f043b8235c091e08b904ba825cc093f082b04274123e10ee08730431821541efe0cd50433821e4067f02050479806f6067e030e802dc016c10ba0111005180a74001e102b043a8165c00fe085b044c8429c10ca0fe500de81adc0cd208770070808c4088608c90002833ac1056007d04b582034100e0f730238c25540985044388158165c1fca086304258220c10aa084f06618156412ea07f9065a408c610c6084b04418215414da0a1905b98213a037b005b042e804440146029d0007821d400fe085b08538219420560fe504318212c1106085500a3821cc01c208cb043b816ac1cb2066906fc8275c1f5e09b706eb8350c10be035d072783c04009e086704278067614320d2880a3c165c10c6084b0441821540c2e0b730427828640ab2097506a6832d410b20009045f82b0a00b701d5005180a74001e102b043a8165c00fe085b08538016c10c9) (ReplayFast.packedGroup 2 0xfe5021183c7c05d2004b007f80a8402160fcf042782fac20f6070b054f8256c046d02e984358218c10960883042a835c41c06039f07d9408de13760fdf02d5840ac0b1e08630441821541096000f042b829b4214e086507f2839340daa086704e6827441f3e0623014f81ff401b30cc901748420200ff102b02c78218c1106085504258003c10ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xff03f480a8402160fcf042782fac1a52107b082a82734153e095b0837408de2002086b003f8217c0b56102b02c783efc10c60883042a8212c001e085705368429c10ca) (ReplayFast.packedGroup 0 0x34385368429c10ca0fe501e38012c0ade))))
def a2 : List (Nat × Nat) := [(7,0x708184052013), (10,0x6b02fc14e09e04b824810c016), (45,0x12805882bc15004901b80d4052013), (53,0x35817e0a704b824810c016), (63,0x13407e83841aa0c105a0184070013), (96,0x13506a01f40e805802a8134092014), (108,0x26c0f906c03541840a90538288140099049022811007903a80e0030013), (109,0x5e01f00d806a82e014009904402000f206802480e0030013), (163,0x2500f907883a41c20b805002640d004901c00d4052013), (206,0x38419a0c205802881400990490244114010), (222,0x17c07e01fc0fa07403601840b803c), (280,0x12804c82240d004901c00d4052013), (282,0xbe03f010007d03c817009a035), (283,0x13407e83d01c20b805a02c014808003e01e40ea06c03080f0070013), (285,0xbe03f010007d03c818409a035), (372,0x3d01b80d805c029c1400990440150030013), (415,0xbe03f00fe07d03a018409a03c), (417,0x7e83d01c20dc06c03541840c005c82c01520a204c824811408003c81d40d806102a010407803801a80c0032013), (461,0x2000fd07883841aa0bc03c81d406a013), (545,0x5f01f807d03c818409a035), (568,0x4001820b80580294140040), (577,0x5f01f8079030813406a013), (583,0xe106e83540f8013), (590,0x17807c01f40f20680308160070035), (591,0xa0030012007d03080e0060013), (593,0x7f83f41f60e106e035417809e04c824811808a), (594,0x10007c83b01c20d505e01f00ea013), (595,0x3fc1fa0f106a82f013c092048823411407c), (765,0x2000fd07c83b01c20cd05e01f00ea013)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x877006a8013c0f3a035d03818407c1e0208bd0433816b40a96091b028a81c2e19fe0f788381c01fc10ea000f042b8185c10e6035d046981c1c2056049708538219410c6084b044182154054202a907278031410ba0fe3043380eac11f605ad02a580e5c1ef5066988538219410d601ed046b80d440f4e04c5847780c76059605c08174c40ac001e0857003f821d4092e059704318220c10aa084b05368429c10ca0fe50427840e41b720867030b821cc05d2087702628126410d600c5018e83a8a098b007f043a8003c10ae085504258220c10c60fe50815829b4092e084f06dc8185c10e602e9043b80d4411ae0fdf081c8219c17d604c50213819a410be100d04ad8319c0726053d03c4834642012066f83898352a0cd30873081583f9420ae00d3002581f8c0bcf0ac5078041316205607d10439801fc10ea000f042b83f9412aa089d08068415c01a60ec4824cc213c10c60883042a8212c10ae0a6d01ea80f4c0926039f01c9832440697095706f340ba61fca08630441840ac10aa084b00078215c14da10390433801fc10ea04970427836e40c2e0873047882fac0b2e10a7043281c1c01aa1057080f80d74053a02a1015280aa40556034b0062819a41bf20fe1042e816ac017e0e4f024c820541e3e0fcd002582d9c05d1049988538219400fe087500078215c1fca102b024b8035410c60883042a8212c14da103904338213c1b7206170439823c420ae101f015581c1c055200c506fc83f840cd2029f02cb834ec1a8e095502498109c01a607fb08404124e10c6084b01ea80f4c073e090b06484031610d601ed006240d2e001e085707f2840ac092e00d508538219410c60883042a8212c14da103904338213c1b7206170439823c420ae101f019d80d740e0e060902cb8261c1556083903f1803d4196a05e7029e837dc1b8e0869043c820dc043a0333813c80cca01ab1043042f40316111e0889043580454012f01ff00d6401fe10c608830815821541096000f042b829b4214e086507f28223c111201f3003f806d401aa009702c7821ac035e02c3043b806a4018a0115081c8219a01ab000f042b825ac12da00d504274025e012e007f008880a7410c608830815821541096000f042b829b4214e086507f280314109e1039043380d2c10be1057046983f041f3e004b08198156419220d4d05b6821641a0e085c81a5c3f9410c608830815821541096000f042b829b42072086704278429c10ca049308218415c0fc60f9f011cc1564196900c581ac83f942056000f042b8131400fe011100628035409260987082182a6c09920cf1082b8037601ea0106806ac01fc02220fe5042f8415c009e0fc08062c01fc02220fe5038681c2c10be0873082b8013c1cb50097803f80c5c036a0111017c8429c10ca01f304318220c2056085504258003c10ae0a6d07f2821dc0906034b046b80af4035e0867004b80314061e08ab045e823bc10e60b3704b781524093a103907ef820ac0e320f688062c3f942056000f042b801fc036a10a70432807cc10ee01af004b80c5c0906086700ea8027c022200a1014e8218c110608550425829b4045e023907a1840e41f9e00c502498217c20ae0fc08062c218c111e088b04258220c10aa03d501e982bd4073e086f064880724075e1086804bc218c110608550425829b4093200dd006280f5407a6085d01d78326a00ff10a70432807cc10c608830815821541096000f042b829b41fca08890446801fc10ee034b046b80af40cde0499006e80354018a085f042e825ac0e060097045882274084e0409047d817040b1e079781cf80f4a0b830877043f8224c1102089502e041c0e001e0857042f825ac10c6088308158215410960a6d07f2842240bda108c8337c21dc11ae08630441840ac10aa084b00078215c14da0fe5043f8224c11020895044482234013a0b630458812240fa205c702e0c294c1ec5007f80078215c20560fe5044482234098a0359003f820c4057a09fc81acc003c10ae102b07f280d6406b60873042f80c0612de1082803fc3f942056000f042b81314214e086500f98218c110608550425829b4111e088104448222c00fe048903e8820bc1d2e086f02e082b041fbe05c7043580b0c05da02ff0180806ac0352022f010a807fc104e01c900e58219c05ae012104e98217410d20f33052a83afc11f505c782c782ffa0b83086304258220c10aa102b00078215c14da048907f281f441d2e086f041781314214e086500f9822e412a6096b04b7825b412c6085f04398213c10b208d301308013c17960f6f043c821ac0a2f06f906ab41316093200d5025dc217c046f096b0821401fe001e08570853821941112088d04fe83efc200202c70435816ac00fe085f04698026c1162023704a98253c1e8e096f04b68258c17ae107b04278216410f202a101a1c03bc1b2902378444822342002086b003f8217c11a6009b045082274116209fd016383efc1f9a10a70432807cc001e08570815808dc092e047f042e80d0c097606f90385821e410e602d301308062c1b0504bb842e8217c0b56102b02c780b1c214e086500f98218c1106085504258003c10ae0a6d07f282b1c09760e4d036a8219c12be09cd00be83e7c1b0e08730150809841b060fc101698013c10f2084f06a3812f617f609fa825dc2dfc171a02c705638217410be08d308538219403e608630441840ac10aa084b00078215c14da0fe504ae8251c12b6098d05ca82e04170604bb04398098403160d83014580b4c0542087907e08341c13f6004f042c8213c06de0d46825dc2154111a0883052e8217410be10a70432807cc10c6102b04258003c10ae0a6d07f2811f4009e00ff05cb8044c173a0ba305c282e1c17120b8b025d83f7c0c1e060507ae82fe410f104bb88538219403e60b9f042e8218c1106102b042a8212c001e0857053683dc4210202e7016b80b4c1732086f043c82e840b8e022f05cd411f6153e084e81a1c217c11a6086b02d5840ac0b1e02c704318220c10aa084b000780d0c10ad) (ReplayFast.packedGroup 2 0x85704318220c205608550425829b4092e0fe502cb80f542082061704398234407a610a70432819a409260cc901cf8381c10ba0c91043382444084e095508068013c0f3a035d07d181c0e05420e4e8334c0ba400fe087500078215c10c6088308158215410960a6d024b83f940b2e03d508208185c10e608d107ef80f4c214e086500c6821ac0cd2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8730468818241fbe03d3085382194031a0b6f02e383324073e085d064880ea41222042704ac82554113a100d005f83b1410ee05ab072a8395a0cd302e9003f821d4001e) (ReplayFast.packedGroup 0 0x386c003c10ae08630441840ac10aa084b05368125c1fca059701ea841040c2e))))
def a3 : List (Nat × Nat) := [(63,0xe103c818406a013), (75,0x15406a01840b00550290134088014), (98,0x2a80d40308134092013), (106,0x3f41c20b80580280080013), (110,0x14006082fc10004101e00e0060020), (283,0x3f41c20c105c02a4140040), (284,0x1e20e106c03081700b005102801320920488228030010), (372,0x1c20b003080d4026010), (384,0x7e83c41c20c10548280132040), (398,0x3f01a808003e81b00c205802a80f006a013), (409,0x17e07f02000fe07a038817809e03e), (417,0x14006002000fe06102080f005e011), (421,0x5c02c0152097046822010e028), (428,0x1fa0e104081e40c2013), (574,0x3c41c20a00460220026010), (585,0xd806a82e01400990478220030013), (588,0x1b00d505c02c01400990140060026010), (605,0x3f41c20b80548280080013), (606,0x3fc1fa0fb06c03541840a20500270132092048823c114018), (610,0x3f01a808003e81c40c205802a80f006a013), (651,0x3fc1fa0ec070835416a07c), (736,0xfc06a02000e806c0308160078013), (739,0x7083541700b50500264110018), (755,0x780300100071034018409a04101e00e0060020), (820,0x38416009103080d4030013), (823,0x3e41c20c105f02e0140040), (897,0xb8830010004101b80d4060020), (901,0x7483601a80c806283081700a004c8154092018), (902,0xf9070835416006101a8060026011), (971,0x6c03541700a004c822010a018)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93708158122410c60883042a8212c14da10a7043283f94055200c3009a803140b1e03a101ef808bc109e096d06dc8109c1fbe09bb0488823ec2066035986d883172045f0fe508158218c1106085504258003c10ae0a6d003f8216c091210a7043280aa4026a00c502e38030c10ea0297014a81f740f26004700018217c0f120e8f038c821ca026b00c3043a80c14055602a9014b80a540cd2102b00078215c00fe085b02448218c110608550425829b4214e086507f28223c1112088b04338131410ee035902d68274c0bd2086b025d8415c0fa2018d002781f741d2e086f03fb817ac0bda0f9100d4806ac1e7a01190117831bc200601cb0443804d4004507f7843a8215c0912086304418215410960a6d01ea80f4c211a039d042e8324405ae00cb048880bbc0fd70fdf057c41f76009e00e307e741f46109e096d081c41c3610ea0889044580104026e02ec82f4c262c0742067b05944131601860875015480a840cd2102b00078215c00fe085b02448218c110608550425829b41fca01af02c78171c074203df06ed83244122203af055b821740e1a085e8061c0aa405420669003f8216c10c608830815821541096000f042b829b4214e08650447822240b2e04c503d3821ac018a100704338030c035601ad050382b041eca05f102f483d120f4f102b02cb8003c10ae007f042d824dc0912086304418215410960a6d07f2828840b8e03a105338253c1316098301ef8109c10ee085f022f81c3410b900c380078215c0c2e08730150801fc10b608630441840ac10aa084b05368429c10ca0fe504338281c06a200c302f8817a40e2606fd042f821e420ae08d503d381c34163e07ad842e803bc1b66085883d3c165c10ae093702448218c110608550425829b407aa05c70634832441e720de68061c40ac0b2e02a100078215c00fe085b049b8122410c60883042a8212c14da0fe50061821740f1208d5038680f5418d20c910488837a4084e0ab7042c825b401d20d95042741e2610be096b084441c3620560fe5082b8012c0fc600c9071c419a62056000f042b801fc10b6048904318220c10aa084b05368429c10ca0fe500f6807d40cc305c704354131600fe085b0853821940ce60ee701cbc07b410d500c388158165c055602a900078215c00fe085b02448218c110608550425829b4214e086507f2842341fc201f503fe83b9c0d79007f84318220c2056085504258003c10ae0a6d0853821941fca007f043a8165c092e00c3045c8253c12a2096b04b7825b412c6100d04398213c10b208d3002780d74042a03d501e981314017e085d05b683324075608fb0435833fc072e0661015080aa405560101006283f8401e200ef0433821e40dfa06b9035e8184c0c12101506ee83adc0bbf05df0377419861fca000f042b801fc10ea00c304a784034098a00bf042e825bc10e6035d04b68213c009e08d304b18216412d608b908158125c0b2e10a70432819a4020200ef043c81bf40d1a06b907d1819820cd310a704328218c1106102b042a8212c001e085705368030c1172096b07f2801fc10ea094f0806825b4109e096f043980d74042a05970262802fc10ba0cc90435807b4092e01b900ec803141fc20661035c81aec0be205e907d083cf20cc3086708158003c10ae007f043a8125c214e08650061822e412d60fe504a78403412da084f04b7821cc06ba021502cb8215410c608830425829b4098a00bf042e82db411f60cff0664821ac12c6085904a883f7c202a0e9b075b814bc10d104c5881583f9410c60883042a8212c001e08570536801fc10ea049702cb8429c10ca00c3045c825ac129e100d04b68213c12de087301ae8085407aa004f0469803fc054204c506488244415f20fdf085881f72098b0fe500078215c00fe087500618253c201a08d304b68213c009e096b045c825bc10e6035d007f806e4022202a108158165c092e086304418215410960a6d085382194042a03d304b1821641e8e095104a982224111a039d067f80e7c01360b63043580314116202cb04338399410ee05ad0174c295410d1021580278234c01a606608061c40ac001e0857003f821d4092e086304418215410960a6d07f280ba4042a07d10262821cc0c2e070f021182b7415f20acb04ac82554113a085903d6821740cba100d0461803a4018607f707604131605d2021500238429c10ca102b04688131411a6035d006981f8c0cc30fcb07e74131605d208d1010a840ac0ff210a704328000c008e079303e8807d4031a000f042b801fc10ea049702cb8218c110608550425829b41fca088904458217c201a00d503898412c12aa08770211823bc1fbe0b2b080d80a54053a02a3018f801041bea0cef0011804ec02720ea300618219c0f1208af03f581fa410d6085d02d483034019e0c9b02b7408562056000f042b801fc10ea049702cb8218c110608550425829b4214e086507f280f5420820617043981c3410d601ed010a8217c201a00d50825822ec098a0876810ac429c10ca070d0435807b40cd202e9003f821d4001e085704318220c205608550425829b4092e0fe502cb80f54208206170439823440c120fdf01e980634111e088904698013c06ba07a7047d80e7412720cff04808109c0ff600bf042e811ac17b6040d042c840540e0e06bd0336819841f060dd70062806ac10ce0215052a821a4101b0e9b013f8201e002e0a4483fdc40ac00fe087502cb8003c10ae049704318220c10aa084b053683f9407a607a7047d80e7407aa1041030b821cc06ba02e900278234c0e1a086b046883f7c214e086500c681f7401fe01070389803d4099209870805821dc053a0d0083eec234c00fe087500078215c214e08650444822340542011107ea8407a0f4f007f043a8003c10ae08630441840ac10aa084b05368125c1fca059701ea841040c2e087301ae80ba4009e08d3046883f7c214e086500c682db41222085d0213802fc12aa089d049b83c7c1d8a0111043b81e7601fe0107007a82aaa0e1b02e9003f81c3410e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8670439823c400fe085b049b81224109e096d0213836e4018610a704328100c1a3208590511823140be2101f03c4404d61fca000f042b8218c1106102b042a8212c14da07d10433821cc11e2007f042d81224109e0db9049b825b4084e09bb07ef82fac018610a7043a8188c211609b1014583174118a0c910201821620187000f042b801fc10b6) (ReplayFast.packedGroup 1 0x262c31a418ba087703f4808141eea0c3502728056c0f4d022f809a83f94001e085704318220c205608550425829b40fa2))))
def a4 : List (Nat × Nat) := [(63,0x70818406a013), (97,0xb883840c2013), (154,0x1f00f00708184026010), (266,0x18008003081240820350180064026011), (279,0x1e00e10438184026010), (372,0x76037019a0c40460138098013), (428,0x3e01e00e9073032016a099048822010a068), (459,0xd40308164092013), (610,0x17007e03e41e00e407083601980c806102d4140099048822010a068030814009a013), (751,0x10007f83e81ec0e106882f80fc061), (756,0x1fa0d505a82a4132034), (816,0xe105c02d41400990440150030013), (820,0x7081840b2013), (902,0xbc04601f008003a016009204501c0080032013), (964,0x40016a0a90500264080013), (974,0x14007e83e41780b8058028010004101e00e0060020), (982,0xb505482200fe04101f80d8050013), (1000,0x38419a0a90500220026010), (1006,0x8c01e40c20490208064026011), (1013,0x2e01520a604401a4050013), (1027,0x5c415c090037014009e0300178098040011), (1030,0xf00570240100071034014009e0300178098040011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf4104274138e10ee01f7043980d74119e093702448218c110608550425829b40096000f011e828040406086704e982b4c17ae0c91033f837a416d208590582803a40812085c8262c21dc10e6035d04678003c0316107b013083cd4055a0d8305b48219c047e023d033f8274c065a05bb02f041196126e048904318220c10aa084b05368012c1b12096f043282b04084e061703028183c10ea035b00718032c1b660f33042c823ec1182039d023282ab41c7200ff076f803bc10ee08bb043c82fe40dee04550616811840de1046581ad807d412de086304418215410960a6d00258003c04ae010b03ee8213c122e038d05998063c10ce0f3506978087e0bd208768065c218c110608550425829b412de0ac1030b821d401c6035b0307818141fbe0489049b8362410ca01f502138012c001e085d07ae821e400fe02d9016b821bc019602ed017d80f7401da021f00c6823340fba024f0085808fc105605d5043b830b41a1103dd842e8222c111a0bd9055640bee080e0061803082162043f084f043c8217410c60883042a8212c14da096f05608185c10ea060f0302824dc0912088d0076803a410b20de906a6818c411f6064d01ce81bc417f20a5d009ac325c10ed00cb807180d6c03ea004b00078218c10960883042a80c0c05ea02fd03ee82ab4109e00ed0074821641a9a063100c7819340a7e0d31011f8087c10d1007f817d821d2001f0fe508158003c10ae007f042d8030c0b1e00cb03f1804d201970fe508158003c10ae007f042d8030c0b1e096f04318220c10aa084b053682b040c2e0875084583f7c126e04890213819a41d2e03dd04378217405ae00cb017dc0bbc05f61080809ac3f942056000f042b801fc10b600c302c78415c12de086304418215410960a6d05608185c10ea108b0262804d4214e086503ee8000c01c6004300858116e1b26040b845982c9207bb102b003f8216c10aa086304418212c001e085705368030c12de0f33047d80e7408160879038082b040c1e0605049b81224084e0fe5084680f740bb6045f01d5811ac08ca0a1b022a81bbc13120ddc8205c04d41fca102b00078215c00fe085b00618163c009e105704b78218c110608550425829b415820617043a8422c1fbe093702448109c0cd210a704328102c10ee045b042c803bc09c60f33047d80e740bda10130085806e40fba05c700d7417b6130607e30554817ae08ca03dc82c7c217c0e320788822dc030c001e085708158218c110608550425829b400fe085b04b782b040c2e087506d98217405a6093702448109c080e040b043b8422c026a0fe504468415c009e08d50065803ac19c9040b80078215c0186096f003f8216c2056086304418215410960a6d05608185c10ea108b07ef824dc09120427033483f941116088d025d8116c10b20db3020382174019602d300758102a08b70fe500078215c2056007f042d812240976105704c58030c12de086304418215410960a6d05608185c10ea108b07ef824dc084e013503348429c10ca00ef027183ccc11f6039d022a8117c08b603dd055481f7402160b028271c03bc10ea088b04468217400c200cb01698102e015e0283817d80bba018710a70432804d4031a00c3003f8216c001e08570439823440b1e095304a7825ac12c6085f042c80d7409c60867020580a0c10ea026105b0833f410ee027b02d6819e40bc30bd7043c40a0e09c6040b043380a0c10e6000f042b8163c12d6085f01ae8258c10b2013504688429c10ca018d0061840ac00fe085b02448165c21620a0703388098411de06b7014681bf4209d04e38141804d4001e085702c7825ac10be004f043980d7412c6085904a782344214e086500c68030c0cd2007f042d824dc20560489047883904051a0875013d8165c14420879006281bf41e95040b80078218c1106102b042a8212c10ae0a6d003f8216c09120283057c804d40b1e096b042f8013c10e6035d04b18216411a210a70432806340186066904338102c10ea05970503823bc051a027b043c81bf40d6e0f4b07734102e10ce0963042c825ac10be095104a78254c10e608d1042d824dc0912086504318220c111a0855013082d841d360cfd043b821a404f605e902d6814bc10f2086b052a83d140df20bd7027181b640cce039d05fc81b2408aa040b022040a0e10e6000f042b8163c12d6085f01ae8258c10b2095104a78254c026a08d1085382194031a00c3003f8216c126e102b024483f94109608830446821541fbe0d01074d833f41e0210b1043b821a404f602830433817a40a5e087902d683adc1e7206f905eb8172416ee09b501ce81b640c46045504fd826dc14ba04b18258834220b1f0135043982344214e086500c68030c001e0857003f8216c126e102b02448218c110608550425829b41fca088d05608109c1fbe09bb0680821dc131604bb01ae83c0410ce0a070311826bc1baa0a4d0229832441e660a5c8262c429c10ca013500c68030c001e0857003f8216c126e102b02448218c110608550425829b41fca096d05608109c1fbe09bb0262821cc11a20d01043b812ec06ba0f0104338281c0a3f054b048d813960c4609b1075b413161fca102b04318220c10aa084b00078215c14da007f042d81224026a079302e3821ac12da0ac1074b8429c10ca088b02ac81e940c1e04c5047d80e7418ba091701e980f7402320aeb02f0817b409ca001f049781e84139e03b7032c814641b66051f01be41316001e085704b6801fc10b6102b04318220c10aa084b053682b040c2e08750845804d4126e0489021381e541fca079302e3821ac1d2e086f03348222c12220403068c83a941a3608590575821740bc205ed04af8256c05ae0789079d803a401960bd4809ac003c10ae007f042d824dc2056048904318220c10aa084b053683f94109e096d009a840cc0ab20c910117c346414450135842a8212c1106086307f2840ac001e08570536801fc10b604890427836e41fbe07d1043382fac018610a7009a8165c0c26022f047d8318c0989) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87904398012c098a086503118138a0e03087702f4821cc06ba08cf049b8122410c60883042a8212c14da0add06f483f7c11f60c630526813140cfe0865031182da20df300eb03d64188e032e018302f8c213c10ce05ed84b683b2209c7087301ae8233c0912086304418215410960a6d00258138c055a024d014683a4c15820add04b68176e10b2) (ReplayFast.packedGroup 1 0x380c0d74119e04890025838e401fe0877045d822d4116605e903808216401d200f1042e81c6418c6068d06d3832420e33086b00fb8218c110608550425829b40df2))))
def a5 : List (Nat × Nat) := [(7,0x3840c2013), (48,0xae05380dc04e013), (63,0x1f00b6054829c1000760340160070013), (97,0x7803840c2013), (101,0x78830016c0b5054828013206102080a0032013), (154,0x7e02e016a0b204a01e40ea013), (271,0x35416a0a904c81f0068013), (279,0x3401700b00548290140091044021c050010), (321,0x9b83e010007903b01a00b0038), (381,0xa905380dc04e013), (494,0xc005b020008203e01c0098040013), (517,0xa0030010004101c006402200d), (557,0x140088030012008003081240820380180064022008), (562,0x78830016a0a905002640c204101a00a0032013), (600,0x7f83f41ec0ee06f02dc13e07e), (610,0x7c03c01a80bc05a81f00f206c030816009204101f80e0040013), (625,0xff07c03c01920bc05a82a413207c03c81b00c2055028010407e038014006402600c), (626,0x7e83e01e00e907303841a00cd06402300d004c), (655,0x3f41f00f007483981c20cd06402440d004c), (711,0x78838416a0a90500264080013), (749,0x2200ae04801bc0a003f018008002600c), (752,0x7e83d01d80dc05e01f80f8013), (757,0xbf05c02dc14e0a004c8250110018), (758,0x3341920a90500244110010), (760,0x3241520a00440130026010), (785,0x6482a414008803881840a2013), (892,0x5a82a411007f02080fc050013), (896,0x14007f83c01840c005a82a414009904501e40e206102c010407e03801a00a0032013)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cf03d983f7c1d260d0507b7833f41e020d01017681f0611da08eb0109c23d4042607b5847282e9a0f67048904318220c10aa084b05368003c16be0af90204823ec190a102d02b5c219c1806086a822fc24dc0912086304418215410960a6d000782ad40c36040905af823ec14ae102d04338280410d500cb8038800dc01a604890025807d408be08750065815ac109e021507db80d74069201b10439821e41dce0617054b415ae006e07b104318220c10aa084b05368032c1b660859022f821d400e200d304698012c12da0791056083ccc1fbe0617047d821cc122e035d00c580e4c01fe0d51015083a6410d100cb822f821d400e2003700698234c0f62093702448218c110608550425829b40096085d0065821cc06ba00ff010a80a8402160113042781f7c12da0db9045e823bc084e06130304821dc0f561081070d80f74016700b3043c4117e03ea0071001b8034c0f62093702448218c110608550425829b40096088d01ad81f5c1f820215015080bf4109e096d06dc8109c1fbe09bb024e83dbc05da0877043580b1c131603a1022b8117c01960a5d07cf8380410cd045f849b8122410ee098b01d08115c10c60883042a8212c14da096d0213836cc0812045f021e823ec07be0dd7062e815ac1cba0c428038c00dc0f62086304418215410960a6d04678230410e6085906d98032a006f048900258218c10960037006f8231c00e2087501ad807dc0f6a000906ce809a40106010b017a80bb405de0aad007f81f040f8607b3045d822b4149a007d0648802941b4e085c83dac01c410ea0037006f824dc0912086304418215410960a6d002582194106e0c9103da8219c106a108f03c780a5c016e103b04b78186408520dfd0204842ca106b05ed042741ed60f6a020500ff820c20f6b084b043182194106e0c910038821d403ee035b001b8231c01be048904418215414da004b041a838e401fe0877045d822d4116605e9003981f04162a03c903da80614211e078f03dcc00041f3507b583dc8219403ee035b04318220c10aa084b05368012c001e084f04b682ff410d20c89063581ed4055a025d079184094156500738435821d4111e08890445801ca106f0071043a80d6c006e08c7006f8122410c60883042a8212c14da004b01ce8321410ce083702f4840b410ee0a410102841ca106f086304418215410960a6d06428219c00e2087500fb80d6c006e08c7006f812240096088f04448222c10d601ff041a838e401fe0877045d829340cfe007380d5806c405fe0041003980bb2106b01f700078218c10960883042a8095c0216010906358423c1f86086903dfc25b417f90071801b8231c01be086304418215410960a6d00258003c00e2039d0631821dc1c720355012b8042c02120d9d043283a4410ce0fc3064f825b40f1e091701c6821ac049b05570588401c6006e00df049b8122410c60883042a8212c14da004b000783244049a00710439825bc0c2e0ab90734837f400ce040904358216410ba01f10789803a4016e011301ee83674213a03610788409360f8a08c7006f824dc0912086304418215410960a6d002580a5c053e02a10155836741c720865043b8186c0b3205e90335837f410d606bb042c807c41ff1007181ae800dc0f7e07c50463824dc0912086304418215410960a6d00258119410ca061b0311816641bfa0859040a801cc00e2024d04348399404fe08ef056d821dc01de066b043c81bd41ea9024d8432816640c36035d03df8231c01be086304418215410960a6d00258003c168a0c0702758219c109e050b06fa822140f6a024d0713828041063087702f4821aa102b086504318212c110608550780833f410ce027f0380c2d1410d1046581ae8231c01be004b00c58367404ca0e52801bc122410c60883042a8212c14da004b0232821cc119e035d03808038c006e00c90019821d410ba0db3042c8205419220409079982ad415f2095304b6821941fbe061303048062c104e0f750417c33f410ee0e1b08274209e109e029507f18206611660d92840ac0d74119e093702448218c110608550425829b4001e087f044982204112a039d0631821dc11de07fd07ef8186c10ca018b080f80a8c055202ad009c83b9c165e0a4106518294a0ffb093702448218c110608550425829b415820d8d0722828840fd3067707c341c0608ca087301ae8233c126e048904318220c10aa084b05368012c001e0701055680a8404ae010b008980bf4037207e9043a807dc0f5a0c9106f48103c10b2042705828254c129e096d078080bb4109e086700cb83404047a0cfd043b816ec04f607fb833f817820fd3093702448218c110608550425829b4009607e9043b8318c1922040f021382ad412da086503fcc3f3c109d040f8445822340812040f03fbc02bc10b907e98467824dc0912086304418215410960a6d00258003c11de07df04328188c1a460e730510821aa0fbf004b04318212c1106085503f441c0608ca08730467824dc0912086304418215410960a6d002581be410f20701043a81e4c11f6039d0631821dc11de0e3901508095c021607df043281fa6203e0fcf03f1c36e4109d07df800782ce40c460da90739821aa0fbb086304418215410960a6d056e837840f2907a18078812cc10b1079384318220c10aa084b0536837a40f2600f1042c41c0610c60883042a8212c14da06f9043c8119410e6035d049b81224009601f7038080a8404ae02fd00dc81e840f5a0c9106f48216401d200f1042e8369c08120b05079441eb6126e048904318220c10aa084b05368223c1112039d03d2821dc131605e90526821ac0cfe02ed00d583f7c04c201ff05af821940f4f0a57043341e96001e01af06ed8219c03060d2e83d0c07dc10c60883042a8212c14da06f9043c8233c126e048903ef83b9c0f2608fb0631832f410ee094f0691823bc15820795880f821920f27086304418215410960a6d06f48216401d2085d038cc1a341b4d070180fb8218c110608550425829b40df20879023281c0410e5) (ReplayFast.packedGroup 3 0x1f3e10ce08730780823c41fbe0eef076181adc0d4a08788065c231c01be004b04318212c1106085507e080a840216011306ce8423c1e260865042782f0c10b20071879183532006f004b00078218c10960883042a829b409120937001b81ec411a600d300388032c10ca0d89043980d740c4607c3042e81eac0c36087500fb82ac40f9e07d683d5c217401a607b102448218c110608550425829b415ba0af9042c81eac106f00e901ee41f5e10ea08d3043980d7401fe02fd015083f7c1d260f6f07ae8340405da08bd0435821e41c22087683e1c012c01a608d303d881224126e0863042a8212c11060d89043980d7401fe02fd012b80a84001e085304308225c1122045f043a807dc1562))
def a6 : List (Nat × Nat) := [(27,0xc005a82a41400990308104032013), (56,0x5c01920c20578288140092048822811007902080a4026010), (57,0x7c035015208003a01700b00380148080032013), (89,0xfe03b80fc06e013), (101,0x30016c0a004c81e40c204101a80a4032013), (265,0x1b807c03b81d40de06a03201740b4054026010804401c), (294,0x5801c00d1064824410007d0308154040019), (519,0x4d81520a704380f8070013), (559,0x2c00f906482dc16a0a904c82000c20500140080032013), (562,0x2e00f006001c40c204902080a4032013), (693,0x2c00e006a03301000790308140040013), (896,0x7c83a019a0c906102881320920450138090013), (908,0xff07c82f81700b7054826410e036), (969,0x3fc1f20b8054829013208702080fc050013), (970,0x2e00f9074832015206c0308104060013), (976,0xff05f810407e013), (978,0x1600aa02a412808804281f40f20710308160040013), (979,0xc905a829013208c0440214098013), (981,0x74030016c0b5054826410004101a8080032013), (982,0x2f01600aa03e016a0a904c821410007903881840b003801a00a0040013), (985,0x2c00e806482dc16a0a904c82000f206102800a0040013), (986,0xae81dc0e406f0350190084022), (988,0x1190480140060029010006402200c), (991,0x33c1920c205482881400920488228110010), (992,0x1b807c03b81d40e206f03681740b4054026010804401c), (993,0xc906002dc16a0a904c81840a004101a80c0032013), (999,0x5c01f20f407803601980c905c02000f006102780c0052013), (1006,0xb803e41700af05482640d806102080c0050013), (1007,0xb804601f20b8054828011006c030812408203801800a0032013), (1009,0x7403081700a9051028012408a04400a0026010), (1012,0xf907a835016a0710308160082013), (1019,0x9b02d807c038019009802c013), (1020,0x8c02400c204901c0080032013), (1021,0xfd07603701780b503f01f00ea013), (1022,0x1f20e805b82d415209904a01c40c205802080d0050013), (1034,0x2e00f907803a013208003881a00c205002400c005e013), (1036,0x110048018409204101e80c0022008), (1043,0x17107c83001700a904c824010e08003081240820360180080026008), (1047,0xb803e41e00ec07303901840b505102000f8071034014005e013), (1048,0x2d415209903e0150068013), (1050,0x3341920a90500220026010), (1051,0x1800b604001040700370178098040013)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c90435821bc010a086700ff80e44109e04fb01568096c1e4601ab0162839141482038c827dc003c18060c2b00c1821a418c2087281c8c003c211e01850065c093c14010085820b80f240096089104498225c112a003706b08037c118e0071023c81f1c1c72087706e281b0c0fde01f70556803bc10f200ff0459822b4116a086304418212c10aa0a0b06fd8274c192200cb01c88423c0002065300218020c04c6007b0439802140dee0bf5001440e46109e0ec902a28246c07220975072280db410e6067f04348098c04fe0d248065c212c10c608550441837ec1922004b04488224c112e0895001b83584118e00df071c821dc13a6041702c9821ac00e2047903e3837140d8607ef00fb82ab401de0879006583b7c01fe0a0b000783f7c09fa04fb03018194c1e56084f02838246c07220515071980da4088f043b06b24105e0096089104498225c112a003706b08037c118e0071023c81f1c1c72087706e281b0c0fde0aad0077821e401960edf007f822d410c608830425821541416041707ef817f41bf60c9101d780f7c073206530427815141236039104868243c1c66036907928143c088e09b704d883a020ca7089104498225c112a08e506b04180e10960863042a8220c1bf60c9107ef8282c00e2089104498225c112a003706b08037c0096103702a1800041e56084f032983b220bfb0fdf00258224411260897044a800dc1ac200df0463801c408f207c7071c821dc1b8a06c303f7807dc155a00ef043c83b7c01fe08b504c58218c1106084b042a8282c001e086702fe82404206e09cd03018183400020bf906168213c165a06d9037682ee412320955860f830921203004b04488224c112e0895001b8358401be08c70038811e40f8e0e3906e2803fc116a0aad0077821e410ee07ef00fb81b0c0bfa098b04318220c1096085505058003c10e6018307808141c207a0eab05b480ab410d60001033f808f407420afd010380f7c192208d984858351a0bfb087704c58003c0dee06d3046c821ca082f01f7043b8262c08f2000f020b81bdc0da608730131817f410ce08d980c183c040a0e0b690156821ac0cfe023d01d08081c0d330d990226417f610c6084b044182154107202ab00e8840ec211e0ccc8283c07fc03060a3f07804105e10ee098b04318220c109608550505811e4001e050705268105c19220699034d80ebc1bae03df036d82f5c0742039905fc821ac11b2093d02fe8080c099a0bb48283c07dc10c608830425821541416067f033d824040a0e09550433841d4030a0183042782f441e39095584358223c1112083902678245603ba01a88480c07dc11da0867041c8150c0a8a02ab081d423b610d6000f044782224030e01ff05008139e04b601aa820bc21dc1316086304418212c10aa0a0b023c8003c149a0c9101d780f7c1e4a047301d080e64122a0417021e8142c0a120dd702738313417ad06c38556803bc10f2047902cc819ac0dea068d077d81b0a0fdf0aad0077821e410ea0599037a81a341df606b883e3c0d6c06ba0349043a821cc10f20599030a8336a01970479006f8012c0f8e00e9055680d6c10ea059903c8401c611220893044b82254006e0d61006f8012c10ba00710789803a4016e011305568367406b600cb0432401c610ba089104498225c112a003706b08231c01be004b042c801c410ca000906ce8020c021607ef01ae809941a5507ef842c8224411260897044a8358410ca017900258037c1b3a010b0707821e40c6208c7071c821dc12d201b100a18020c001201f504318212c11060855060c82b8c031e0fdf009c840f4196609e3050c81534020a005f0433803b4086200c5008b836ea00e3085d04488224c112e0895001b83584118e00df0025801c400120d9d0085838e41c1e0877043c805e412d207ef081b82b8a02f300df06ce80a5c08ca08728038c218c1106084b042a8282c10ba089104498225c112a003706b08231c01be004b000782224111600cb01ad807dc00e20b0306f68383c01fe0877043c822d4115a08eb014b80a64055a108f00208213c16f60d4d04b3821a40aaa01790849831ac10e600790838802941e360d828475c224411260897044a8358401be004b04758213c2076108f0000825a4010610930659423ae11220893044b822541ac200df00258218c10960883042a83c8c12ce0d4d084982396211e0001046bc020c19650071806f8012c10c6084b0441821540542010b0847801c4109d00cb84318220c1096085505058032c10ba089104498225c112a003706b08231c01be004b04478222410ea048d02cc81e44054202570084806e403b207d7041c8219c1f860ef5045f823ec11870c9f08388317410d604d705a0422fe10ea000f03ed8301c0a12086902aa8061c10e60a010478821ac1d860673043c82286168e06b6841cc218c1106084b042a8282c1bf60c91073081f6e204a04ed00f4821ba0faf059904318220c1096085505058224411260897044a800dc1ac208c7002583f7c0c2a087301ae83c0410ce0dfb064881f5c20620545081741f5e032e0547077841f5610c60855043b8274c1c350791843a8231c10c60855071c8383c10ee0879033581bd414fe06b7035e8184414560ee08065c217411220893044b82254006e0d61006f8012c10c6084b044182154019607cb042c81f5410ca0a0b03c841f5611220893044b822541ac2089904638037c0096000906ce8020c0216005b003a838e41c1e0fdf0132821dc2122087883e5c2174118e0de5008983c4a0f23087504488224c112e0895001b835840f9602a103c841f2e118e00df0025837141c720e0f03ed80d7410ee08790439818c412d20615065f41e460f96089104498225c112a0d61044c8234c118e00df00258218c1112084b04418223410aa010b0086804240222009d03ea81e44109e0fc3084e83f6410ce01f100f483f7c1bf6086b0437832440f9f04cb05a841e4610ea059902468231c10c6084b0441821541dea079104b38353416f60ec902aa81f3c10d1) (ReplayFast.packedGroup 3 0x7230edf0463803fc1b8a0e39043b8218c1106084b042a8282c001e0867020b806140722087502cc8318c0f220c9101d78104407be0f2501d0821ac03e20a01012e83baa0723089104498225c112a0d6100008218c1106084b042a8282c118e00df00258003c03ee108f032980e44052e024f002183f7c10d608eb061783ac4198a0879027dc087410d1041784338216410c608830425821541416000f042783be41a9a08fb00c38318c193e0c5d026b821d41896086a8042c012c11220893044b82254006e0d61006f801c408f207c705568231c1b8a0e39043b8218c1106084b042a8282c111e08890077821e40fde01f7020b8164c0b1a))
def a7 : List (Nat × Nat) := [(56,0xc005b02d41400990308104032013), (66,0xa003241800b505002640c204802080bc032013), (101,0x11907002000c20550280134040019), (188,0x7803000c204902080a4032013), (456,0x2800cc06483001700b705a82bc1500a004c82000c204802080fc07002e0148080032013), (547,0xfd06e833416e0b5059827812408a), (627,0xb083500e805c02c01540a4014), (637,0xce03f81840be013), (643,0x3c01c008003881a00c205802a8134060020), (809,0x150079034018407a0380100064026011), (844,0x1fa0fa07a03701780b805a82500f8034), (968,0x5001b00c906002e016a078030810407003701a00a4040013), (995,0x6482e016e0990408184082013), (997,0xc005b010407003501780a4040013), (999,0x74035c1aa0cd064822010e048), (1002,0x7f83e41cc0e406682d40f8013), (1003,0x17007c83a41920c005a82801320610240104032013), (1005,0x5581920c70438184032013), (1015,0xa003f41920c005c02dc13208003c010407003401800bc040013), (1052,0x5581d00d8066832416a0990308120032013), (1104,0x3fc1f20f40740360170078), (1119,0xb805802ac0e806c03241700b5048822010e08003c018409a0480180080032013), (1121,0xaa032416a099048822010a0610290064028013), (1131,0x46415006801e80e0052008), (1132,0x4001fa0f406e028012e091044021c0f8010), (1142,0x1a80d104001d00c20580268080032013), (1162,0xab83500e805802a8148088014), (1194,0x3801be0dd06a0330138061)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x609080f821cc0dde08bd00c5820ba0fd3087501ae80d2410e608790355c185c19b500f781c68034c014e0071042b824dc10ea01f500258218c1112088b04258220c10aa00f7008081aac10e6018b035783f7c0c260609035a81bbc10ee098b057f8375c1c360879037c828e4001a10190427800f4116e0f9a8377c21cc0316085700fa8012c001e0863043f8224c1102089504448222c10960d01047780a5c055a1019001e82cbc1496000301028294c0412084f0433825b41b420f33064841ad60ce607e88357c215c126e06ab0439821d4163a08590077821e40d1a06bb074581fa20d570857043a8185c19b60b1d02d0c21e408e700ef042c403de014e0071042b821d411aa08770335803dc0c2e0393838281ada01ef0875046a821dc0cd6038d007b822d4014e0071042b824dc03ea004b04448222c10e6018b01c980a5c0556003d080e8003400061011037a8213c10b2087904b6809ec084e040d056d40e4e10e6018b042b821d4203e028d035b82c740dea105881c6c029c00e20857043a807d4009608890445800ec052e010b00d8807441dce0eeb035d81af40c2e036104398233c01fe08b5080f40696005200a700fa8012c10c6084b0441821541e6e035b007180a5c0086010b00d88069410ae0f4301c98003400060db307998213c10b208fb048b82304071a00ff02398063c116a00c5083d82ccc10cd039380148029c034a0857049b80e4c03ea004b079b8042c008600e301ad8218c10960883042a816841472084f04668116a0b430f3700858010c052e085707a180d6c155a01b104318220410960883042a836cc1e660859047d823041c7200ff0239822ec116a08b300628407c1fae0867075f813140a0a059f82a683acc166501a58014807d400960f37017a8050c0216008301278038c06b600a700078218c10a6086104258220c10aa08c70004805e404d20dc5071c803fc1186096f043b822ec115a08b3049b82bfc00fa0fd70033828e415720429054580bbc0c320d0f033f823d411d208db028282cbc027201a5046f80b3e175602ce8282c218c10960883042a8156c031a0171083f4029e03ea004b04498225c112a089104448222c08f604770072821d41ac2003b00048020c021608c2800ec07d40052004b00078218c10960883042a800741e6e035b00718020c021602f5055683b7c0d5608c70004805e404d20dc5071c803fc1186096f043b822ec115a08b3049b801f41fae00670053828e4157204290177814140b3e05a1057e8408c192203b581da83c920d5701f5002583cdc02160043014b8038c001e086304258220c10aa0857049b83d0c07260505035a8167c08e608cd04608213c10b204db851c836ca08e7085701ad8218c10960883042a838e401fe0fc1043b822ec11660afd07eb8324414720f3281c9c012c03ea0f3700858010c052e085707a18038c06b6086304448212c11060855058e8108c10b20a390006823041fae08b3071e4007603ea002900258218c1112088b04258220c10aa087500388215c126e04db001d800f40192000d000184044109e085904b6836e411820f3302138185c0d5606af047d8103410e6091701ae8062c07260d51043482a94003a027f080480df415b60473049a803bc087a0879068881bae0dd609c503774136e00520071042b824dc10ea01f504318212c11060855014b8093c0086010b00d883b9c11d60877046a80d5409b6096f030b8108c152e0b1d051c821e410b2034304274136e06aa002900388215c126e087500258003c10c6087f044982204112a084b04418215410e608cf00c5823bc1c72101305978407c051a00d301028294c04120b1d0433821641cca008b04348255c11f60ebf074f8136c12ba0a5484abc215c10c6084b04418215408120da3057c8213c001a0cee8475c07d410ea01d10775806c41dce010b012780a5c10ae093700258003c131603c904398233c06ba018b0597823ac0d5e06f5058e821e410b200ef013d8246602020901845a80a3211d7087501e4821cc0316035d046781afc1fbe101f068083c04117a08670300c16ec0da903c9830b81c140d7d0071843a807d400960863042a8037c118e000906ce805e41fce00830085806c403a20877077383bac131609cd038281afc0db60fdf030b818040c160cb305fc803fc006f0349043c400a600960893044b822541122003706b08037c118e0071023c800a410ca01f500048367402f200830085806c403a20e39043b8262c11860875027e83b9c1dd6070501e481afc1fbe0ac3003a82396113a044c8461c231c06b606c38134834aa09fb0875077383bac0e0a06bc8014c01c408f2089104498225c112a003706b08231c01be004b03e3800a403ea000906ce805e40106010b081b838e401fe08770659809a410ea0599038283e020053086304418212c10aa0a0b0038811e4005201b9027e8213c0bfa0c9101d781b0c10d607d781d08164c07bd06c38014807641096086300dc813f4109e05fd064881f6c021602570150801c408f207c70441821541416089104498225c112a003706b08037c0096000f04448222c03e20041078d821d41e460c6705e88288c06da086906358080c040201ff043b8219c1d920cf904ba83cf4058a0f910301c2f5c0e3505fd84318220c1096085505058223c111208c2827ec00a4021602a100388224411260897044a800dc1ac200df00258423c213a087502ce807c403d207d701c8c21ac10de0085834983a2a00530071023c81f1c10c608830425821541416089104498225c112a003706b08231c01be004b007f82ab411660edf00428216407220dfb064880ebc1df204110000813f4211e004300e881f6c18220ce30551800a40b1b001b0434413f600e2004b04488224c112e0895001b8358401be047903e382ab41dbe08c706e28218c1106084b042a8282c1116087502cc81e4407be0f2501d0821ac03e20eb9020bc07441dd5039180428216400e2004b04488224c112e0895001b8358401be047903e380e441559) (ReplayFast.packedGroup 2 0xa5d027f8162408ae056d02d1403de10c6084b044182154118e08cd0211828e4109d001d80148218c10960883042a8029c003a01a5043a801c410ae00f704668233c109e0873051c8185c1b7100f78053801c410ae07e901c6821d403ea004b04318222411160855007b80a84021601b900ec800f41dce0eeb0808840740d760859031283f7c0c26))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8c7070783c4c1c720879042c821dc12d210ad05714069610e6087500078220c111a0855049b8122c12de0617007b838e410ee098b04e680f240e0a06db062381b540d6e) (ReplayFast.packedGroup 0 0x1c6c16ec183d01a5843a8217410c60893044b82254112208550439806941ac2))))
def a8 : List (Nat × Nat) := [(14,0xc005b82d41400610248104032013), (20,0x6002d41400990308104032013), (27,0xfe0408184082013), (56,0x6002e016e0b504c01e00c204902080a4032013), (66,0x7c83a01b00d706a82dc16a078), (83,0x1800b905b82d41300610248104032013), (123,0x7402e01600a90520104062013), (210,0xa004d81e80c005b02d413007803801840b004902080e0040013), (359,0x3d00f807503901a80cc06402a0108068022), (454,0xfd06e83500c205d), (456,0xf9074036016e0b503c01580a8013), (457,0x7e83e41e80f10740360170078), (474,0x7b035c17c0b705a829810e036), (484,0x7e83e41ec0f407882e0152078), (523,0x4641f20f705b81840b0013), (569,0xae03f810407e013), (621,0x1840b705a82bc1520a20490244114028), (638,0xab05501fa0f106c02e016e0b503c01840b0013), (642,0xf105802801220880308144092013), (710,0xce047804c02200f), (719,0x11007883341600a004882301100500180080018008), (720,0xfe057010407e013), (766,0x15406482d41320910428184032013), (768,0x8003f41e80ec06682f00f805d), (769,0x8083f41f00f407803b01c00dc06002f010007c), (853,0x7f83e41e20d805c02dc152078), (855,0x7403601700b705a81e00c205802080fc050013), (858,0x7c83d416a0710308160082013), (865,0x140094030015008003c812408203801800a4040008), (885,0x4001fe0f6075837817c07e), (1003,0x6a83241700b5050026412c088), (1121,0xa004a01800a803c818409204101c00a4040008), (1138,0x3d01780b805a8250068025), (1152,0xb803c0100071037014007a030), (1164,0xb805001e00c004001c40dc05002080f8060020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86e8316c220c10960865042a8218c10ae0ad1049b821dc06aa08d500258003c10a6086100728038c01a600c903168362410ea085d045c8253c12c60873030d82ad40812085904778188c11f60e9f0435807c41ce605c1015680acc0592028b01468238c04ea037185d4809aa0513001d0432800a40096086304258220c10aa098b0144821cc119e035d01b88215c126e0ad103118176c01ca00e30069803240c5a0875042e8258c0cd6061b055a8103410b20453023081afc0dea0879007782a5e04f60ada82edc220c1096085504318215c15a2087301ae8233c0096000f04448222c148a0aad007f838e412ee08b50459821e41522003b014b8093c008600b7074980a34047a023f01c682a5c10ea0a9b04b68258c0bb50a9b843c81e8410ae093702118109408ee085d0840803a405ae02d9042c821bc0c7a05d5068442a5e1316066b06cb81832152301f700fd807c403d208750435821bc1497061b0712429161106084b042a8218c10ae0ad104448222c02160113001d807dc03f601e9043a821bc0cd6048b030d82ad40d760a3f8349827d60d2a108081b8c00740052004b04448222c01be03710085826d6007e000b04a540dc601be0289043980d74119e098b000e821940052004b04418223410aa0aad007f838e41b8a08b50456822cc0c5609b5043c81e841296029700218020c147e087504fa819ac0dea019700008008c14420e370146800ac10ba0859031e80dc412ce0dcd0512810cc1b820d67002f8251408a6048b003d428fe10e60263082480a440c460985003c8021e010e085884fac213c00960029000e8037c10ca028904398233c06ba00ff0459818ac129600b7012782ab41b8a08b504da821e4001e0875033581bd413ea0c9f0435828841e26085904c28259c14020ec90433428860d1a047b0288c1afc0a2206bc84fac219410c6084b064883bf41e21094b8432822241116003b001f807dc03e2000104a5821d2136b00df043980d74119e098b04328012c1112088b0077803ac10b2085d04c28237c0076003f00fb807c400020875043583c6c08f60afc84c2c218c10960883042a80664032e0d4d04274237e049e029704398003c0516028d082480cbc10ea023f0335811ec03f601e9077781e1e0d26086e8315c218c1112088b04258220c10aa000b0523800fc109e004300cb8008a0513001d0432800a40096000f0431822241116084b0441821540c5608cf01ae816240c5a059b00fb800ec049e0083008580bd4155a00ff071c81e1c051206f7043c825dc04c602ef0196830bc047e086700cb8237a12ef086304258220c10aa0857056881be20513035d04e68262c001e086304258220c10aa095f07ef8098c05120857011e824dc15a2038d06c481be41ee206d5036c811dc10f20679042e82fe401d20405042c4257e139a098b00078218c10aa02ed0177819fc0db606d501c6831ac0486023d043480cb403320879069b825760d8a06c705e641e1e03ee09cd04c58003c10c6084b0441821540cd60705030681b54103a026301c6832cc0ca60c6b03c38255e109e07e985fe821a20b37086503168273400960875033581c140c2a060d03f4821e412ae047b072581afc0b36041707824255e10ea088b0446821741c1e00eb00858044c015a0f0505fb41fa610ca08750306818540dc207e88306c218c10960883042a818320fd30865030a818b400960889044581fa40076003f00f8800040016094b84358213c193e0f1a83f4c012c008600b70789821640c62065f02aa8150c0c730fc30433418ae139a001d0432800a40096000f04498225c112a089104448222c0c56036101ad80d54069208750735821e40cd60615068e8213c0c72096f04b48358410b200df0000800fc016e0f130370c11ec152d0639843a818540c5a0d79058b81b840c5e0867076781b020c57001d0432800a400960893044b82254112208890445816240c5a062b0127800ec03ee01fb00f4821d410de066b0382818541eaa0f5f0360418ae0096001d0432800a40b12062d031c82ab4139a0893044b82254112205b7042c823ac10f200eb042e818ac0e0a087500fb823a410d20ae5030c835840fd20b348474c087411d1062b8431821541af206350315821a4043a08e900fb807ec10ea08f5823d8356a11d709cd037b818c41af108e980078218c10960883042a830bc047e086700bb8237e109e082f852383b220fd3089104498225c112a0d61002582b941fbe103703298002c16f6084e8377c21d4001e0c6b0121821a4065a0ae507ef80bba030f09cd04c58003c0cd60705030a82c5c188e06d5057282b8c10ce018701c6821a4182e0878831cc273411260897044a822441112088b008580424007601f700fd821d40cd60705058b83d541a3a086707e1835820c5b086304258220c10aa00e3006f821d40c1b0857056882ce20b6f08c104e68262c0096000f043182154155a0e390077821e40dee0d79061d818bc0c5a0bd70434830b4071a060d0785831ac0b4701f104354162611260897044a822441112088b045c825bc12ea096906b08213c10b200df0000800fc008600830085803fc155a08ad04598392400f5001d80148012c1112088b00fa8007410ba00c9001d80a5c049e0043008580bd4034a035b0556803a401d60859043c8162410ee056d0335819fc05da0f3f07ef8098410ae087307a182b8a0b13035b00fa8012c001e086304258220c10aa08d506f682c94117208c704678213c10ae0873051c814141a9a0d2f02a68219a0adb035b00fa8012c001e098b027f815b4165e038d05eb823541bda0d2f0592822e4119e08670427821cc0a9a0c1882b6c062c1e8e018f060c821ca09ff08bd04e6821cc08cb08cf042340696009601f504448222c10ba00c9001d806c4021600b7012780a5c001e0863042a821d41dce01a5046780d7403160e390556803fc165e08770076803a401d608bb04598216410f20fd7037a8259c071a06d506fb8252c139a0639021b81194080a085681c6c16dc0719) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x29881082172003b085b00698234c0096086304448222c10960883042a8231c1dba00a100888027c1b3a00ff07e08219406ba087507e9821cc1dea084f07e180004213a0867001f807c40a860a0b063b821aa0017004b0014800740512087703168037c118e0fe7071c8002c0216094a8316c0a2410ee0355046a8007410ca002900258218c1112088b04258220c10aa08570568818b4153601f7001d8042c01fe0b25046782304109e0873042c82a7e0aaa0d4c854dc00740512062d04418212c10ca085504318215c15a2087701aa800a40096000f04448222c10ea060d02458186c1172096f04b1838e410e6085901508095c021608ef031180a341622003b0782809ec10d601e9043c819cc161e) (ReplayFast.packedGroup 0 0x144c21cc092e061704b782b2c15ba))))
def a9 : List (Nat × Nat) := [(5,0x30016a0a00308104032013), (14,0x30016806102080a4032013), (20,0xb6057010407e013), (67,0xae03780fc04e013), (195,0x2c00fd07c83c41920b505802bc10007c0380184040013), (210,0x1800b605a82600f00610248104032013), (324,0xf906102a4144099049022811007002080fc050013), (440,0x3a00f007203501a40cc0640240108050022), (454,0x7e83740c205d), (562,0xb803c00f20710360184092041), (639,0xb803f41da0790308124082013), (648,0x4001f20f607a0324170078), (694,0xb805802800ff07e83d01800b505781e40c204902080e0032013), (708,0xf106002c41300800208080032013), (717,0x7e83c41800b505802600f00610240104032013), (721,0xd40308164032013), (731,0xb005001fa0f1064830016a0b004001c00c204101c00bc032013), (749,0xfd07803241800b504c01840a004101c00a0032013), (774,0x1f20c905a82c0050013), (789,0x64826011207103080e0060029010006402600c), (796,0x8803301200610148080032013), (880,0x7f83e41e80f107402dc16a078), (887,0x2f016007c03c41d80c905802bc10007f03801840b805801f80e0040013), (963,0xf907b82dc0ac013), (1012,0x6483081600a2050024812208a0440138026010), (1047,0x19a0c906102c01440a00490244114010), (1135,0x11907e83c01920b705a82000fe06c030814007e0300148080032013), (1140,0x5801920b005002000fe06102c013c040013), (1141,0x3fc1fa0f106482c015e070), (1146,0x2000f907503601920c205b82d4144078), (1189,0x46016a09804401840900380148080032013), (1195,0x3241840b0051028012408a0440138026010), (1198,0x7f83f41f60f107483241840a2), (1199,0xbc05802000fd07c03c41920b505802000f807903881a00c205801f80e0040013), (1211,0x32416a07f02080fc050013), (1218,0x2bc14008803881840a2013), (1242,0x8c02d413006102400e005202000c8058028013), (1274,0x13607c83dc1ae0b6054829c070013), (1296,0x8003fc1f20f406482dc16a078), (1311,0x9b03e41ee0d7054829c070013), (1314,0x5041fa0c905a82600c20380140080032013), (1317,0xff07e83e41b00d706a8324152078), (1352,0x7f83f41920a90308164032013), (1355,0xf006002b810007f038814008203e01800bc04c020), (1359,0x3c41920c205782881400920488228110010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a504c58376c10ee0867068080814055a0b2e8034c218c10960883042a822e4118e08cd04678230410ae084f043982164147201f100348039401c60add030b821d203e3086304418212c10ae08550427828e403ee01fb00fa807c410ea086504358185c0aaa0e670653401a610c6088304258231c10ae085504668213c1472004b04448222c00d202e3001d8042c084a035b01e382ab4090306f9043c41096118e085704318220c1096085504668213c147208c1042c836cc1172087500d28101e0c1a086481e3c233c10e608c1042c818c400960889044580b8c0076010b012780a5c118e085704318220c1096085504668213c1472006906d9821741172035b0556803b41b4a08fb048b80c94139a032905718320410ca093f02b680e060cce0d0e8192c218c1106084b04638215c10aa08cd0427828e41156000f043b83d84193e03a504328376c064308670172c05f41a5d02e384638215c10c60883042582154119a084f051c8230410b2006906d982174126e08cf0439822e4115608a900088012c001e03eb056081224078a03e307ef8185c084e0de9043a8101c11f6035b01ee801fc1eba00ed016b80b6410f2086f0318809bc05da0321015a821dc1ec2030f06da84142056b087904258220c13f60271837b81bc204df087904258220c04de087704c58273413f606f70796409be10f2084b04418223410aa0b71064b825fc14ba09230136c17440dd1006984318220c109608c7042b82154119a084f051c8230410b208cf0439822e40022004b04448222c10b60fbf005080be40222003b01f580efc079e03e3056e83f7c0c2e0875024e80d6c05de08770556827fc10d60069043c818c417620c190259809ae07020dca8034c231c10ae08cf04398218c1106084b042a82334109e0a3904608216415ba0617043a803ac05aa00f3042e8018e0802046e8008c012c10c6088904458212c1106085500058216c01a6001d042b80044117208cd0467823041f7e084f04398216404a600a1017c80444062e0a3906a68155410ca01f5001d82ba417b6085d0031821e406920db68031c233c10e608cd0427814fc10d2054d04338156c1182085900078218c10aa006307ef8185c0c0a060f0326821d406b60483060280bbc185e0f5d05fc821bc204605d506e94018e118208590467821cc117200f705718125c090608748008c002c003a0857042d8034c0096086304258220c10aa0011053682b4414720865042783f5c03ea0fb7001fc02841f99001180058007410ae085b00698234c0096087f0429821841102088904458223400d202cd01ae803fc0542010b0089804240222003b001f8026c1f9a0b6300fb807ec03ea01f100f4822c4113a08e1043a8219410d6086f07e98188c0cea0311014680a2c11c6026b0172809bc04e2026d000880c9410f20a910345821dc0d7602b5024082ea405c6085d0840802ac04ea00628192c219410920893044083b0c04f60869042c813a416ea0509029c8009206230875042b8218c1116084b04418223410aa096f06c4810940902085d084080bec0d2a00af0360803ac0c5902cd800e8215c10b600d304698012c1112088b0446821cc12de02cd00fa800ec0142010b004d803fc1c720fc1044e80d2410ee0875043c8185c15c60423042c812041bca085c8166c007410ae087304b78216c01a608d300258218c1112088b04258220c111a0855043281864078e087701aa838e402160113008880c640076009b05b1807dc03f601f100f4822c4113a02cd043a821ac10de0d89021282cc409020867042e84204040a02fb034a80c44015e06c10192818b60df6087881e3c007410ae0873030c825bc10b600d304698012c1112088b044680ca410f20349007f8042c02260111001d8026c16c601f700fd807a4113a08750437810940e0a066d0725827d40d8103298439827340c32096f04448222c152206f70475830cc00760bf5042c8150c0a6e004304278219c05a709eb0434401a60016001d042b8216c01a608d300258218c1112088b04258220c111a085501448044c0222009b05b1822740c5a02bd043b801a410e6096f0194821940c320d890212811fc10ba1081016980bec10f200af0475840820653000b000e8215c00d2087304b78216c01a608d3002580a2402220b63031680af410ee1001043580b1c03ee035b012b8003c10c6084b044182154042a084f028282cbc047e038d0194821e4043a03698546821a20653084f0439825bc10ee09cd0431821fc10960883042a82f5c0dee095b04c682b1c1a8e0be304fd82fe406d20aa1047d401a60016085b00698234c0096001d01448044416c6062d015e821dc058e01f701ad82224111a009b045880bf404ae02a100078212c11060069040282734078e021501308062c109e0293017782cbc047e0801040180ca40fe607f5043c82f5c0dee0d0904c681bcc1a8e06d38499827ea078f000b000e8215c00d2096f042d8034c11a6004b01448044416c6062d015e821dc2002086b0163807dc06b6088904468026c113a0113012b8003c10c6084b04418215410ca061906c48164c0c460425023f80f1c15ee0ab1011f821742102086703fa8200c05ae0be706de821ba00d3000b042d8034c11a6004b000e80a2402220b63031680b1c057a01f701ad82224111a009b044e822c40226010b01508215c111607df0423821940c4606d3074980a2c08fe02e7042e84204015600ad07b8801a415370963042c41b4e10ee085700078188c15620e9301c68108c1f5e0d9b036981c6a0fbf035b042b80bac092e028b03ef81f760c4608648316c002c10b600d304698012c003a0289008882d8c1112088d004d82384113a08b107e680424021602a1042b8218c10a6086104258220c10aa0875024b81f740fbe0859043283f4c0b320d890211821cc12da035d031182054109e0025015cc0a34011208e3013d809d40116026b043c80f741752068d015c81aea0513085704698218c10960883042a803fc020a0fc101ae80a2410e9) (ReplayFast.packedGroup 2 0x94f04b7825b410e60d33035a83e72019300df042b8032410ba00d3042d836cc10b209370072801a40096000f04318212c11060855030683ccc084604270432823ec1fbe0617030981824081a087301ae8062c0d6a01f5043583cd410ce01fb03ea821e40df20a9680fdc3404055a0e7280fac21cc0316035d00698216c01be085700728003c1492))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3069a4034e10c6084b04418215401c900c980088012c001e086304258220c10aa00df042b8034c019200e58536828e41a6500d380698216c01be085700088012c001e) (ReplayFast.packedGroup 0 0xfac3f7c01cb))))
def a10 : List (Nat × Nat) := [(8,0x1800a00308104032013), (31,0x11905a00e002600d), (49,0x7b02f81700b705782a412c036), (52,0x18006102080c4032013), (100,0x7c83000c205802080e4032013), (105,0x3801800a90508224040013), (114,0x1e00c004802000e206802801240820380180080032011), (248,0x7882c00c20590140064026010), (250,0x3c01d20c004802000e205002481040700300100064026011), (253,0x3c01c007d03881a00c205502800c0040019), (309,0x77034417c0bd057828412202e), (310,0x7f83e81ec0ee06d835c17c07e), (311,0x7b03c41dc0d705f02e016c0b5052027813809403f01e40ea013), (312,0x7f83f41f40f607883b817c07e), (324,0xa00300132088030810407003501800a0040013), (346,0xfd07b03c41dc0be04f02700fc013), (348,0x5c01f20f007403601800b804001e00ea07103601a40c8050024010808203801a80c005e028011008002600f), (358,0x1800b404c02200e006102080c0032013), (361,0x88033812004d0178080026011), (370,0x16007001f40f206102c0134092020), (392,0x26c0f407883a01b00d7064829011007802080e0050013), (400,0x2c00e006601f40f206102c0124040013), (402,0x5801f80b504281e40c205802080c4040013), (404,0x3fc1fa0c905482600e006101c0080032013), (436,0x7883081600a2050024812208a0440138026010), (448,0xfd07a83c41d40e906102d41520a2), (515,0x1f20b50580120050013), (576,0x7f02d415208802080fc050013), (873,0x7f83f41f60bf04e024811e08a), (1006,0x5482801100710308144090013), (1357,0x5882a405c013)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b50581819fc0cf2067b0435805bc01f2054504768219a01f3084b043183244042a091b007c80e3a042b086b04258218c1922088f04448219c1d8e01ff0287806ac03ba102480b7c0d6c12ea0967076b821cc10b20fdf07c78349405ee0b22807cc21ac10c6088f04448212c1106085501bf8243c18ea050f07c78133c16310073842582154126e0b2902f4825b408aa067f0435801cc0f7601ff04338246c0a8a09d301c78146412c2036b04e482a3a01930071007180d6c00d2001100258218c1112088b042580a8404ae010b017e806e403b20d9d001d80104213a086501e880f14077e03cb01e78213c1e4603e301f5817f419220f1b03ed814240a1e0fdf07c7803e410ee00c904c5819fc0f620b28807cc213c001e0b4f064c80afc1c2604cb01b68219c10d20d2f00b7830ba0193035b017e821940542084f0791814241fbe02ef0287826c41f1e01b9012b8223c1112084b0441821dc1316067f0064803e410f20baf043983c0410ce0e2904e98133c10d60bd701c6806b201f3087707c783f7c10ca035b000783d7420b6085d011083cc418460c2f01c68219c1f22064f036f81c6a019300c9043c803ac01de085d0608821620193087704c583f7c0226084b044181e84175e0621034e83a0c13760859055183c9c1e25007180258224c112e0895044882224111608750064808541ac2001d00388042c03720d9d001d80104213a0865078d817f4109d007184488224c112e0895010a83584003a08750064801a40022004b00078222411160e39043b819ac01f20aad0038805e410ca062b0699800ec08a200b704b38216401de0f13043c819760dea0a208315c224411260897044a808541ac2007100bc8219410e6004b043a8032400220069000e803e4155a02cd0469822d41c72087704318212c07a203bf01e78318c0f220c91042e83b941dbe0197084e83b8c11be08788228c224411260897044a808541ac2007100bc8219410e6004b043a8032400220069000e803e4155a02cd0469822cc1c72087703358262c001e08890445834cc0076062b0127802dc08a2047b042e83c4c1c1e0f150076821640cba0c9f048b821ac0cea06c780cc805d4032e06c5856a821a20ceb08770007808f41402066d81c683f720cbb0879042c821dc001e086304258215419220f0f01b58065c1e1a023d02c8c0e341bed04518025821d4019208890445800ec03a2024f014b8224411260897044a808541ac2007100bc8219410e60069000e80b341166062b00088003c1a6600f905568234c116a0e39043b819ac13160863042580d84192203c101d382904089a0ee904ac808f4047e028d01c680cbc0bc103a784448220c124a03a681e0c21940fb6004b0008801a4003a00f901668234c1c720877043a816441da207910433821741dfe08be81b0c003c1a66098b049d8327c122e044d043582494120603ff049683a14047a0a0101c68219c0a8a0dfe8038c012c00220069043a8032411220893044b82254042a0d61000e803e4059a08d3071c821dc0cd6098b01a480d840b3601a50053801c206c3004b00088224411260897044a808541ac2001d043a8032400d20e39043b8262c0cd602cd0469803e40692070504e681b5412520a8505568218c1096088304468215407a203c501e781af41f0204510226826dc1456060b062f82974128a0bc5076d827141dbe092d0219821620693094d02c480f14079e044c807cc0b3411a608a3043a838e410ee066b04c58003c10c6088304468215406c2035d01a4803e410e6087904e682c040d8a06c7062f81b8414ba063304a6825d408a6044f01e0834ca0c67085d04398273415c6065d042c818cc1e26005702e8c02ec011d02cd843a838e410ee066b04c58218c10aa00ff008280d7406920873043c82734160206c503638317c0dc2085d0074821640573096905714085610ea00c90034800440096000f04448222c01a605d1001d8042c042a085b071880b32042b004b043a8032400d208890445817440076010b071c8074403620297010a825b400220ee7031680ae401fe035d01a483bd410e6087904328185c0dc201a4815cc21dc131608750245824dc001e08b5046982c5408a6092501ff8247c0cda02b9035f419b610ee08830446821541dd6064d8515811020c5b048b049b8012c00d20e39043b8003c002200d301b081bd4155a0879037c803ac01de064d042e8216410ca0401030d810a20ba3021504b68003c009600110069821d40192006904448222c07d603d101e280f3c07c604e902e8818b415820f8103c780d840c9a086503338042c0372004102fe83c6a0ccf0e39007f821dc1176066b05944193600d2004b00bc836740e0a100e8316c3f7c0c2e061b04398219406ba06b500c582ca41176098b007f821dc0c1302a1068041746019204e9049b80044079e03c500078012c01a6006904318212c11060855046981ec40c1a0ac10144821940c2e0613030480a840372101f043983b9c117a08ef01ae8062c10ee0ab104c580e340ab70c31022b413a6002203cf00078012c01a6006904448223410b6001d046980a2405420111004d822c4113a0423015cc186c0f290215843a8032400d2001100258003c10a60861044482234109e0d3301e880f3c078e01f504b78258c10e6085901ae8065c084a085b07178234c042a02a100848044410ca009b07e682d8c1fa608b1047080094057208148212c213c019203c700fa825bc10e6019701ae8253c0022004b0007834cc078a0069035a82ca4042a0865030d81f0c0f5503c780088012c001e0d3301e28213c01920069000e842740f62010b00d8838e41dce087704c582ca203eb001100258003c1a6603cf0069801a410c6088904258220c111a085500fa8185c15ba0acb05608108c10b2085d042d822741bca08d306f5407d60022004b0007834cc079e084f0069801a41112088d043980d74032e01f5042d8234c042a02890432804441fa603a5804d80b8e113a042280fac21cc109e060d0560807d410c9) (ReplayFast.packedGroup 2 0x883042a801cc01f2044d052082564129a093d010a8384c1802090d01b583f7c10b200ef0078803a40d9e0879063f82ebc134e0620810ac21dc06b6000f0791814e40aae05550156821a4047a08730531805be071a05e0807cc012c00e2035b0071801a401920fc1071c821dc01fe08bb045180044078a03cb01e78212c10c60c91003980f44115a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x65301c5807441fbe07db0284401ce1096086306488004407d603e301e780f2c077e03c501e88012c00d20071007180d6c019200ff0451822d411760e39043b82c0c1f82) (ReplayFast.packedGroup 0 0x1ce0096006900388038c06b600c9007f8218c10960c91003981e3c211e))))
def a11 : List (Nat × Nat) := [(56,0x3000f006102c0104032013), (57,0xf806c03241800b5050826412208804201840b004802080a4032013), (100,0x14106002d40c205802080a4032013), (183,0xfd07a03b017807e03e01840ba013), (250,0x3e41800b005482400c204101c00a0032013), (348,0x1fe0fd07883a015e070), (358,0x5001800b503c018408203c01c00c0040013), (369,0x3a01700b00548220050025), (420,0xf407883001780b5058828410004101a0080032013), (432,0xb003f41e80c906002e016a0b0050826011008504001c40c205801a0080032013), (466,0x13407402e01680b0054822007803801a80c8050014), (467,0x1a80a104c0254108013), (480,0x2e01600ab05001aa0c005c024411008703c018409004101c00a4032013), (483,0x1f20c005482400c205802080a4032013), (530,0x1f20c005a82a412006102c0104032013), (628,0x3e41800b405802a413206102080e0032013), (685,0x1fa0f407603981c80dc06102f01700b5052028813c09c04a024811407c), (712,0x4001fe0fd07c83981840bc05101f00c205d), (744,0x9b82b80dc03e01800bc054026), (772,0xa083c00fa07103401840a0030), (790,0xa004041f20c005a82c015206102080e0032013), (793,0x2000ff07e83a016c0b0038010407c03801800a8052013), (806,0x2000fd07b83d01740b805b02d41660a204901f0068032), (814,0x7f83f41f20f406482dc16a078), (819,0x5001f20c005a82a4132094040018408203801a00c0040013), (822,0x10007e83d016a07c0308174098013), (826,0x16008003d016a08003e01840b00550280080032013), (866,0x6802bc12208c0440138026010), (867,0x57824411808803881840a2013)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b042e83c64160600e900758324410b2087901b9c310c080a056d049f8029e0cf20bb6803ec01cc10ae084f04b68217c10ee04ff04c5801ec126e000f00258004401a601f7003480d6c1fbe007d00b8805f4031e018b04348219c10e60c61048d821e412c2038f056a81be41eba089f01b9821641606085d0087836ac0123040d0048401f61fbe085f043b813fc1316007b00398215c126e000f00258004401a600e300fb801a406b6086304478222410aa007d030781814014e0b03037c821e417f206f705dc81b6c0db2086b00c3c19fc01f3038d0064c3fb405d900a7843b8262c01c601f7002580d6c001e086304258220c10aa0257008580bf4047a0f37017680e34078a03e301f580f3c0cfe055a803ec217c10ee04ff04c5801ec01c601f70025801a406b6000f07cf841ec10ce08b5007f82ac405fa038d017683e440cfe0602803dc01cc10ae093700078217c009600110069807dc00d204250245825b41672042304328185c10e6018b003e82d8400f5007d80398215c10be00e300fb800440096006901ad80a5c05420f3707e080f140ccd007b843b8262c00e6085700078217c009600110069807dc084a096d059c821940916093702118185c10e6018b035881ab401c6006901ad83f24203e04ff0433822d40daa05bb0558401ce10be00e300fb800440096006901ad8003c1112088b000e8032400e600ff06e883f04117608770335801ec01a607c501e382d240076079b04b682494052e03ff0496801f400120865020a83c8c18ad007d842f800440096000f00fb8007400e6007b03e2801a401c6035b0064803fc11760dd1043b819ac1f820b49049280ffc123e03c704b6818b41112088b001d8020c052e093702458114c01a608ad04418223410aa00a70432805e404d204ff055c801f4081a0d668053c217c009601f70071822241116001d0039801ec0f8a003b00418093c078e096d0245824dc001e00110069801a406b600c9007f822b401f2061b003e820240851007b842f8012c00d200e301ad807dc003a00c9007f822ec1f820dd1003980044001e08890445801ec014e092d01d1810540082008300c340e8e10ee066b04418223410aa0c63049d80ffc074609290227811341c5a0a5d035982b1a030f085f00fb80074019200a70432801cc00d2004b00718374410ee066b01ad803fc115a08bb07e0800441112088b0020801d4049e0263043980d240b6e0187042c410660ece000f03b440f2e0eda0fdf03b540efe1102087f04248212c1a250097844a8218410a60863042a8333a00f7007100648029c10ca004b0071801a41c7208770039819ac06b600ff0456822ec1f8200110431822241116084b004b80efc07960cbd0648810540082008300e8801ec0fb607af05514105600020f1a8053c038c1b3a008300534090e109e07b908474029e01c6004b00534025e0096006900388038c06b600ff0456822d41c720877058180044001e08890445834cc0076029700418046c012e0f2304328029e001208c2804bc22241116003b0041822b4014e0cb3032980024012d00a787ef8098c1f7900738025801a400e200e301ad8032401fe08ad045a838e410ee0b0300088003c1112088b0039834cc0076029701278020c014e086507918090c02360415004b8194c1fbe02630439827340b6e0c33032d8216410f2063504348087402ee023e820ac01a400e2035b0071803241606004b007f822d4115a00110007801cc1a6608890445800ec052e008301218046c014e0865079180bd4049e08bb071c821dc1f82086304258220c10aa092d01ff824a4124a041507ef8098c10e609cd02db8196c10b2042f01b583112082b087704318212c05de02ed003c819fc014a085d076f810541c5a0959049d82f5c19220879048680b541e49041584318212c110608550485823ec1276044d022c8113a012f000f06998220c10960863042a82194148e08890445800ec03a201b1004180e3c124e0215004b4046e12ea096704398216404c60ff3003c4025e1106084b04318215410ca0a47044782224122e091b06488219c0fb60aa30178801e41fbe0e430286821ac023600968178c106c08320415064a4090e0096007100718222411160073001d80a5c0022000f06998029c10ca0f2304418212c10c60855052380bd403a200b700418093c00d2035b0064803fc115a08bb071c821dc16060fc104b6803e405da067f01218000405e20451023b82c54124a03ff049680e3c122e0c9103ed8102415450451802580044001e0d3304b683c8c1106084b043182154148e0069007180d6c01fe08b5045d838e410ee0b03042e83c4c1c1e00ed042c821e40652045101ff824b4071e0949048b810e408060c908228c21dc124e0929056a82f5c10d209cd00ba80a2a05e30d3304b68222c1106092b01ff8249c124a038f058a8242c08ee0e0a8121c0d6c05de000f003e8029410ba0477076f82c5400ce0925010ac24ac07fd00f9802580044001e0d3304b6824dc1106084b043182154148e00e30034838e410ee035b058183f7c04c608730194816dc10f2085900758217408ee00f18200810a200cf007d01778019c014a00f1042e4029e0096007100718222411160073001d80bd40106006901ad8032401fe08ad045d838e410ee0b0307e080044001e0269000482a2c1966007d0177819fc00ce00a5042e8029c1dbe0b15049280ffc125600f1879283ca405aa08788039c012c00d20071007180d6c019200ff045d838e410ee0fc1000880f1400e60865000483674010602f5046182a2c0cfe0b288039c012c00d20071007180d6c019200ff0456801cc0f6e02690004839e41b390073800880f4400e200e300348012c00e6084f084780004052e004300e883ac41ffa0867041c81864206d0073800880f3c0796004b0034801c401c6035b0064803fc11760e39043b82c0c1f82000f0039832140bfa107105268219c04b602ff011e831ac0486067f00c1821a405e208730630841da00e7001101e580f4400e5) (ReplayFast.packedGroup 2 0x84b04418215412da0daf05608108c00760329023b8093c016e1081042e83c6401d202d9016b8324410b2086f048b8310c193e042d0215821ac1a120e8502ea827da00fb087704c5801cc10ae093700078217c0096001100698038c03ee006901ad8218c1112088b04258220c10aa0003027f8213c12da007d05608108c1b5e003b023b8093c016e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe3007f822cc116a0fc1043b8262c00f6084f069982b040bd2096f0435821cc032e04e2801dc215c0df2087903d08262c126e00e300fb8012c06b6000f0431822241116) (ReplayFast.packedGroup 0 0x3a380078012c00220073042b8034c00d2035b058181be410f2))))
def a12 : List (Nat × Nat) := [(29,0x1fa0ec074032416a09104401e40c204101f80a0032013), (51,0x5e02500f805f02d415209604001e40d006102c00fc0700300148090026008), (57,0x18007903080a4032013), (61,0x3e41800b503c8184032013), (62,0x2e00c005a81f00f20610248064026009), (72,0x25c0b705702a414e03e01800bc05400e), (75,0xb56013), (83,0x3f41ea0ea073030816a0a2), (100,0x7c035010007903a01a00b805802a8148070014), (120,0x7402e016e0b005782a4148088), (124,0x1fa0f806e835010007903a01a00c205802a8148070014), (141,0x2e012805882a012208003c81b007e03801800a4048013), (195,0x3f41f00f506e835016a08003c81a00c205802a8148070014), (266,0x3801800a104e026012e020), (289,0x2400f206102800e0060029010006402600c), (376,0x1500a7051021c052027), (441,0xb805802800ff07e83b01840c005e02d41600af054829c14409104281e40c204902080e0032013), (465,0xa003a01920c005a82400f80790308104032013), (479,0xaa8013), (485,0x3d2013), (522,0x3e41080480148064026009), (524,0x3c2013)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0b043740b9e10ae086304258220c10aa02e6817ac245c03de01f3043582194193e102d076e8215a0027091700dc8044404ae003b04288217c001e001300d7834bc073e00e304334004e10be003b042880444001e025701ad808f405d60865011f8004c026502eb88388216c11a602f48099c21dc071a091700dc80524022201130150800ec10a2085f0431822241096088304468215409fe0373046980bd402661001076e827f40136086b042b822741946096d009c80b9e1fbe02e70211836bc08fe10808099c00ec10a201b9042f821dc054204ff01b98245c0292035b0007831741276039d04c580d840daa0bd7043c8086410de01330161821ac1946058b009c815cc04d202eb00698215c12de071a8099c234c022202fd015082224111a009d0453822c41132107b00998215a06c3088f044480b1c06c10373843b8223c1112085b062e824ec073a037301e2c19fc06c1001380078095c06b6023d043b80e34037202fd015082144111e088900098216c18c6093b01ce841c410ca04ff01b9819fc0cf602ed0435804dc03510373843b8216c13160883044682154089e0e2d052e81b5a0027087700078095c06b6023d00dc8044410a2088f04448223411a602f504328004c058e09fd062e80d860cf6086b0190c0464035102f5848b82224111a107108008026c10d601f7844e830fa002708d300078095c06b6023d043b80e34022202fd0150821441112088d027f8004c013a09fd0453822c41132098b083d8215c0daa013384b781c140641001384698245c022208510444822340586086b01cf8038c00260c9f061f82274013500e3843f82d0c14b60857049d83b72002702c30435821dc054204ff00078095c06b6023d01c68044410a2084b04418219c0026058b04378312410f20e1104fd83efc158e06f707cf4004e10ce0851043580e7c10ee02a1027f8003c04ae035b011e80e34122e011102b7815cc09c2090500098215c1dba08c704c583e7c12ea00d28009c219c10a2039f043b80a8409fe000f012b80d6c047a038d011f8245c0222084b0441825b40026048907df83e7c01a6098104918158c133e086f0563831240dee08788069c21dc1096088304b081b5c133e009984be8248a0027096d043b821441096088301eb8004c13160c43022b81b5c12f6004184cf8248a0027086704698056c02920111017e80a8410fe0861044082224111a0fcd07df83b7401360f9f00098108c1162013307ef8185c02a60d05009f8057c038608e70096815dc10dd003b842f80d6c001e03bf05c78218c10fe085304308224c112e08950448822241116084b04468215400d2004b0008807dc01c60073042b8034c0076085b07d58234c0542025700858044c05fa011100a4802641e6e004108008026c057a02c7016080ac4078a03cf01e8821ac113a0877003e810ac19220ddb0433830bc016e084f04b680fac122e04e9021182e4c205a0ca3055083f7c13760e9504328341410fa017d011e804fc071a01c30473815cc10de02bf85c881594161100b780078000c030a0865011e8134c17cd007d842d8234c1112088d004d822c410ae0f1f057c825bc12da0fdf04398213c00f701970145400ee001e085f00258004400e6085700698038c03ee006901ad8218c1112088b0425824dc00f602bf003e80104052e00b7008580bd401fe0b03045a81be410f207a1001d8324406c204770244821741a6600e904b683c6410b20fdf06d2818c40c7a0291043940d8610be07a1042b8034c1bd2042b042c82be4084e00e907ef825b410ba02ef06998093e0d3e0da6801dc217c009600690071807dc11160889015f801f40082010b07e080bd40362024f043b801ec00e60857049b8003c002200d301ad800ec06c2042d0213825b41a650361801d8217c001e004b0008801cc10ae00d3003480d6c01c601f7044582224057e007d00208042c160606f9043c803fc116a02f5012780a5c10ee007b049b8218c10960883042a811dc0912085d0699803a41b5e0917042c83f7c05da067f02b682194065206c70749400ee10be000f00258004400e608570069801a406b600e300fb8222c111202bf003e8010402160b03037c821e4049e0297043b8262c10c6085501b0811dc0912041f0210821741a66003b0074813fc06e6085881b0c217c001e004b0008801cc10ae00d3003480d6c01c601f7044582224057e007d00208042c160606f9043c803fc116a0fc1017a806c4049e087704c5801ec126e0afd0435810b41a66096d021183f7c137602ed01628114410e604c501b08219208a30877043182154139a06f70307810be17f206da8216c262c10ae07ad0526821cc0cfe096f0190c0bb41fbe0ac0815fc01ec00e60857049b8003c10be004b00088034c01c601f7003480d6c10c6087f04258220c10aa0ded012b8042c022602fd00dc83cdc035e03c501e78106c10e60d8904b7821941582042707ef80bb4169e02bf0520810ac19220b430190410ae10ae0de90212c103410b1041b842b824dc06b60863042581e9419220de9042c81034084e0b0504a783232081b040902078101601d2085c803ec01ec00e60857042f8038c03ee00110025801a406b6088f0444821dc1316007d014b80a8405520305079b83f04078a05e90594821ac0cfe02ed00d483f7c0e1a003a803ec21dc00f60073042b824dc001e085f00258004401a600e3003480d6c10c6084b04418215400fa0865001d83f7c0c32087307808219c080a00ff045a80a2c032e084f04b68246c1dd20e850648824b414ae0e9101ffc249407fd040584c58215c03ee02fd052280bb4078a03d1033f82ca413fe086b01d1c16d414b1003b8432821dc001e085f00258004400e6085700698038c06b6003b012b8076406320a45056080f4412de096d041c821cc109e086700cb828040f66086b03d583eb20077087700078217c0096001100398215c01a600e3003480d6c160606f9043c80e8c12da003b05608273413a6032902ed80f1e0306086681d1c0e8c10bd) (ReplayFast.packedGroup 2 0x857043b8273410ce086500ad80524022202fd00898218410c60853042a82254112e089301df82e3c112203eb05c983a5410fa036704448223413fa009b016380b04056208b100a980b9c027e015f04348034c0846061706828070c11ce086f067d8174c09e6014d02934034e10ee02fd008580fac07c6084b044183d44079a0d0502b98070c01a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x87f04258220c10aa039f05508038c10ce0cf50442834bc040e0f9f043b804cc139a000501b98215c11a6093906518034c13160ac1033d812240dae0457030282f1201a7) (ReplayFast.packedGroup 0 0x13811e80bac10ca03e301f58004c0712038b01c182334047e091700dc80a8410c6))))
def a13 : List (Nat × Nat) := [(9,0xb005042680e006a8300142099048822010a08003c81840b005002080e0040013), (29,0xc003c8184032013), (32,0x3ec1a60ba04f027012408a), (61,0x17007802000e206c0340184060011), (62,0x17009a02e01680a604402000c204101c00c0050013), (76,0x3ec1b40ab04f027012408a), (91,0xb003f41e80d806a825010a080030816009a02000c804c022009), (113,0x2680d506682501180880428104070013), (251,0x354192099046022010a025), (295,0xff05f02e016e0a904c821c0ee036), (351,0x70307303901ae0d506981c80cc064), (371,0x9b02c014809904882200f207503480e0050013), (373,0x9a032413209104402140f206102e8104070013), (378,0x4d013209104402140f206102c8104070013), (400,0x15406a03140e805802a8148092014), (441,0xaa03b01b8099048822010a07c02c0124068013), (465,0x7e83d01b00d50668324128054), (482,0x2a80fd07a831416a0580290124028013), (483,0xcc03881840a2013), (511,0x3801800a104f026012a020), (514,0xb602080fc05e013), (518,0x9b02a414e08702080e005e013), (525,0x5e02c015409b03e01700b504a02200fa07903881840b004101c00a0040013), (530,0x9b02b81520a70438104070013), (533,0x26c0b8053829011008702080e0050013), (534,0x5e02c015407e83e01700b504c822010a08003c81840b003801a00a0040013), (535,0x4001fe0fd07a03b01cc0e406102f014407c), (552,0xff07a03c41d20e605e02a40f8013)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd05024e80b1c065a0877043c827ec0dee03cf81c682b1a064b085704318212c1106085507a880b660c2e0adc8137c230410b208c7042b80d6c10c6084b0560824dc091206f906d98185c084e0de9043c8217400fe0c9103d0818c405ae02d901ce821bc056a026f061380c9205ff010b04ba807cc10be035b0556800ec10a2000f04318212c01fe0dd107e0822ec10ee085b027f809a402b608790077803ac01e60859042e80f3405aa0303017f808fc047a021d01c6821a406e6063506c883242079b0859042d821dc12ea086304258318c0cd607050648839f41d0d02d5842d8217408f20863042580bbc05da0bc7016a819fc10de0a4d01d9832440657041107924061e021601f3042f80d6c155a000f01308233c1cb600ff06e88216c117608b5043b80a4c09fe015b043c809e404f6032f007980cac10d20859011f814fc18b6030303d480bba02b708770447822241096088305d8827ec0dee0baf0435831cc030e06d88085c217c06b6087304678062c1872107a8009c00ec10a203eb01f180d9c10be035b00078218c1112084b044680a8404ae0113017e8044400260c910085807cc02b6086700c1821cc04c208cf00c5833f41eea107b011f808f410ee08bd0458822d4071a0221043c806140713009b042d4088610e60d8f01108086404fa0869043780b9e06da04f1029981492030b087704c58212c110609fb05eb82c04181d016380078217c06b601f304398062c047a08cf013083dd410ee038d083d822f4047e0cfd04338246c109608630648800ec10a20937024480e0c1cfe038f00c2814cc10d20d8f00b1809fc05020879009d821641b4a006f0257812cc07b9018584258218c19220937042881224071e0867048d80e0c1cfe051507cc813740711018381508095c0226011100ad8219c123601f300dc8052400760851042f80d6c12ea09cf02a68060c05ce018500d780824195e0515026e80e2410ae03c5849b81224071f042b021340e2610a2026901d0807cc06b6000f01c280e3c06da036b04348216402e20c050789821bc08f20c5881c2c06341e990383849b812241bfa04250214409a604d20fdf05608215a030b085f01ad8095c03e602a100898044402b60867048d825d40a9a02e7001d82144030609cf00dc821dc1316038d028a8061403f20361838281b5205cf000f011e831ac031a0e5104344061610ee098b043381534139e0975048d806e410960883028c8145403f20baf036b8061410f101f984478222407890185817e8043410be084b0441826841246097d04bc82584113a0937042b8231c04d2007507ae80bbc000a085d016a83c9c071d018384338153412ea085f04448223410b61001076e827f4029a08d304358215c057a085d004d821dc113a05b5017383c641f620617037b83d7410f1015b80f9800ec10a2085f01ad8003c1112084b0441822341e6a0c2f00be808f41a5e0c030103821dc09fe0fc704ba8056c10b60edd04fe8053411a602c7042b821740136089d017383c640c0a061707ae821e408a206f7062a4056e10ee085100078212c110603a104c5819ec176206d7036a821e40e0a021d06248088410d2086f01b6814fc0b1603b102788322c0ae60585029282774137a10230351405361dba08570204811fc1e3d010b84258218c00260c91008980a840076085101f580d9c10be035b04458223410aa086500858079c03de01f90437821ac09da03b1067c8219c0232014d0797831441942085d042b83c8c1c860f1305d98143c10b204d101b582f7c154606210178802bc015600ed016c83854145d010b812b800ec10a203eb042f80d6c001e015b04358042c10ce011906014042e030a011100ad821ac200201b900d7821dc1316086500ec8212c10c6001306488409402160257001d8214407d603e301b38217c06b6000f0447822241ed60545048d8060c06420203063780b44099e050900d483c140cfe0603079d40c86123601af043b8262c10d6086501b38003c111e0889011e831ac035601ad0774821a40586067f0267825341cde03cd01e18113205a3085f07b5806bc10ee098b043580d6c001e088f04448080c18de04cf00d4819fc1e760bd7035881c6a0307091b04328151412ea0ee900c1406160372015b00d7821dc0222086b08008219403b2084b04318004c192210250086800ec10a203eb01f180d9c10be035b042a821cc198e055504ba827340706038500c180614004201770433821a418da0c61043c80b041fbe061907ae8215c13c6085d017882b7a058308790439825d410ca0555001d8214410be035b04318212c11060855032d835a415ce086f042c80ac6043201c381688320a030701b900d7821dc139a098b04358219404ae000f04318223c1112084b044182154047e023d06018080c10ce05150267806a40cfe0baf036b821e4179e021900afc35a410dd015b84328076410960863000983244204a02570150800ec10a203eb01f180d9c10be035b00078220c10aa0cf9043380464047a014d06978081c10ee098b033d8056c10e6055504e682ecc179e06d680adc21dc0cf6098b04288219419f2086701ad8233c11e2015b042b83c8c20920bb304e68193c0da9015b82c9825b409120e93072f4053610ca0111008980a841112088d042d83efc1dba09fd04698215c0136096d04588227405ce014d0145821ca029b0555030c82eca0233018300c28331a002701b90088800ec10a20367042f8245c05ea0013008c8219405d60133076e841b4205a08568099c223c11120c5d064f8135c035a086a808cc044405ea091700dc8223c1112017d00c58219c10e609cf00a6821ac035e01330800821dc06e60c5d01c6804640359014d81cf8038a026701b900888223c1112086b080080b0c06420c5c8009c217c0076085101b38044405ea01b9012b80a8406b6000f044782224047a02eb04328004c10d601af079a840040406087704338317409fe04df01b98034e058601a88009c217c0076085101b380444001e025701ad80bd40025) (ReplayFast.packedGroup 3 0x61e10ee01f301ad8003c01de00e9043c821740216087301308062c047a038d00c28256413a60867079a805f607420171833d838b20217087700f9825d4139a026900ad4028610be035b000982ab40076085101b38042c12ea00a100be805c4031e018d00c58219c10d2091b056a82164118200ef06e8821e4183608768050c004c0216097500f98217c06b60aad001d8214407d603e301b38003c10c6084b044182154030e02ff04558231c11820857042c802841fbe0269056e8216c1f7e047f018b8217401d600ed043c82b8c0c620f6102418369410ce0db506484028611820859046380d6c001e084b0441809bc10b60fbf01298028405f2023f011e80c94202e))
def a14 : List (Nat × Nat) := [(9,0x141060028412207903080e0040013), (80,0x2e00c005082440f206102480e0040013), (105,0x15406a01e40b0055029011006a014), (133,0x7f83c41780b504f027013209104402000f80790308124070013), (140,0x1800a104e02440c20510268120070018), (153,0x2a80c905a826412208804281700b0013), (166,0x2680b705a02c01320880438104070013), (173,0x3fc1e20ec05e02d413c09c04001f00f20680308160070013), (175,0x74034019a0c906102881320920450158090013), (177,0x5c02c014809b03c01800b505802a412208804201e40c204c02480e0040013), (184,0x7e83541780b705a8290128034), (190,0x7e83541780b705a8290132034), (193,0x2820f10600278138091044021c0f206102480e0040013), (194,0x2f00ff076037016a09e04e02000f80790340160070013), (195,0xbc05801780b504f027013209104401f00f2061024810407e03801a00bc040013), (225,0x7f03bc18008003f81e40bc05702080e005e020), (252,0xaa03f41ea0c505a8160092013), (272,0xb803c019a09104382000fe06f03401840be013), (308,0x5a82c013208803c81a4092013), (311,0xf105a82c013c09c04c82200f2068030816008203f01c00c4040013), (344,0x7f03bc18008003f81e40c205702080e005e020), (352,0x1fc0ec074033c19a0c004881e40e006102400e0040013), (360,0x5501e00e906a034019a0c906002d411807903081740b0013), (362,0x17807e83e017c0bc057826410007f03c81a00c205801c00d8068013), (364,0x3e41e20c205c02bc1520a20490228110028), (371,0x7703781ae0cf066824410e04e), (383,0x5c02800c004f027012208803c81840a004901c00c0040013), (400,0x2c015406a033416a0a104c824410e08003c81c40c205c02c0120040013), (405,0x7b02f816e0b5057825810e036), (432,0x7e83e41e80f1076037017807c), (449,0x4d81d00b505802a41320880438104070013), (450,0x14806401a00c20580248110052011), (452,0x9a02d00780380190090028013), (455,0x4d81700b0054829011008702080e0050013), (482,0x4d816a0b0054826411008702080e0050013), (486,0xf907883b017c0b704f027013209103e00d005c013), (487,0x4001fa0fa07a01f00c205d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x385040b819440c920887043380c16101e05148179c00ec10a2085f01ad8215c126e048906f48216401d20aad01508044c108e096f01c74086e10be00130427823340076085101ad811e41e5e03af017b8086c10ca0297018282ab4105600ff07e083b7c10ee08bb0456822cc00ce08570181824dc0df205e9043c81e4c0989006784278065c119a035b07da80014146a00810179801d4103a00668182c219408f202f707978213c032e08cd01508043402120149042380c0c1f6a00050457833bc00ea013b03c58204418190303842b825bc1e65029784278065c10be08cd0007822f4116a08ef047882df401fe0ab1043b8219c000a02a100dc80e34131608570799836cc12a2096f042c83a6c19fa0869013d8295410f201f905eb4086e00760851023c80bdc1e5e001304278065c10be08cd01ad807bc043608b1045a822dc01fe010d00848009400420adf000cc0dec003208588010c2154121a040900104086e10be035b00098213c032e0f2f00f7800ec10a20e9d0435811e405ee08cd00078086c052e0adf04568104401fe0ab1042c80a8404ae01ff014580a4c047e08670143809ec04fe0543043c8297c10d102f7813183f7c10ae02ed820482be2052f085f01ad8004c109e01970797807bc00760851010d8303401160856810dc217c00760851074e83db4131600130427823341e5e01970007821ac1c0a03af023c80d6c125a090d01fe824a4124e09250645830f40b32086f010d82ab4054202fd014580bb4178e09cd03fd4086e06b6000f0431821541dbe026f018280c0c05160293011f8300c180a09cd014380cbc043608670434821e41a120543028c829540a260bd704ea81a6c18f5026f8604832a405dd008b842f80d6c109e019700f78233400760851042a8046415be01870149810440102010d042c82ab401fe008b0129c22cc004901ef80078409409da04eb012e806ce10de0c0504344061e181a0175817c82b7a02330855014c80aac204a0c0d0010c2b7c05f208568009c00ec10a2085f01ad8218c1096036701f180fac00260aad005082194030e00ff06e883f04117608b50456821dc10b6002100f3809bc192201ef042e83a74075e086b008c8219c123609d302a2809d404c601b301c6831bc099a0253014b80a2c05220ee900cb805d4062e037f0434802e405ee0ef70190c061410f102978432821ac10ee09d306378133c071a085f01ad8003c111e0889014b80aa4055603050168806a4204a0185028483e441e0a071a8129c09d404c60edf043b80d6c10c6085504ba8056c10f200ef042c8364406d60bdf032182ef203670367013a8098c10ee09d3048d80ebc10ca03eb01f180d6c001e01b3018b808f4055e025d00ad8094c0b410317842a83ba402ea08690609825b405f302f1003c406ce04a201b3019040abe047a02ad0824409d610ae096d0799404660026085f001d8214407d600a100c383f0410b6086504258218c06ce002101ad82ab41ba200ff045d822d4115a01e701378324403de085d074e821ac10ee0861042982154112a0897044980efc171e089105c983a5410fa03e300078223c11120883008c807fc180602ad012d80974035602530157819fc10b200ef043c82ebc0a0e028d013a835aa04df003b04288217c06b6000f06428317420e20867026b82a5203df085f01ad8004c155a00e9042c803ac10f200a1001d8214407d6018706e883f0401fe08bb045a822b4004201e7042d821dc07c6036701378098c03de02c784e68056a04df08570851824dc1bd101ef842f80d6c00260aad00748216406d609670075821e401da0021001d8214407d600a100c383f0410b600ff045a8219406ce026300f78428c126e040306d2837f41506063d030d821bc0522021d81828302203df002101318217c06b600130556803a410b200ed0075821e406d60f0d04b3800ec10a203eb01f18212c110600a100c38374410ee09fb07e0803fc117608b504568079c10b6086501b3807bc10ce091b04e983ba418e6104906c180a64014b00a5003c407be00420263001d8214407d603e304258220c0026085f00508061c1ba2087701ad82ab401d6087904fd83f0401fe08bb045a822b403ce000f04318215402320f01014c80ab400f2023d005280e341b060f1506e34079e10b60877042f800ec10a203eb00c38219407c6036701ad8218c10960883042a8079c03de086f0435819ec0bd20c9f042b8324404c60e9d0276821740d9e0cf900758216410ce087901b580464175e0a830145805de05e20ac88010c004c10be003b042880fac0142018707e08216c1ba2087701ad803fc1176086501f180d9c10c6084b0441821cc004201ef0435817a417620c9f042b821e419220dc3074e82172004300a10432821cc0aaa0013042f800ec10a203eb00c38374410ee09cd04ba8331c1f82085b01ad82ab406ce000f04318212c00420fdf0619821e401de00eb042c8217415ce086900bb80874047e025b012e8094c1922107100994094e204a0be08010c004c10be003b042880fac0142018706e8821dc10e609cd066383f0410b6035b007f822b411760865055680f8c06ce015b043c803bc01d600f304bb8216410ba03cd016a80c0c05ee02f9012980464004201770433801d410d2061901604094e06b6000f04318212c047e023d010c8087405d6086f04348324409da0ce280c3c233c119a0cc68050c217c06b600130556800ec10a203eb01f180d9c03e600a1014c80a74055202ad01828061c117208cf07df809a404de087280c3c07cc10be035b0556800ec10a200ff06e883f04117608b50456821dc10b60187042c8259c04d2025304e68042c10f200eb007982174079a02d48129c216c030e085904b3809a410ee01f301ad8003c10c6084b04398062c047e023d01c68094c030a0373043c8324414c600eb010c821a410ba086f02788338a04a7087300c58216c03e6000f04ac8274c10ce0f3501d0819ec0bd2044d07168215c091a085d003c8063e014a0d8280c3c061c10b5) (ReplayFast.packedGroup 3 0x6ce144a086f00768065e05ae00ac803cc217c109e08cd001d8214406b6000f014a80a64054202ad078182ab401fe0dc3042c803b4115a08b3043c801e4004a005f01bd82b84150601b28037c098c10ba085f0427823341116088d049b81224032e0d350145801bc052a029f0150802ac1e2600ff016b821641166086f02018009405e7037b05414065e10ba085f04b78186408520dfd017d820dc10b1006784278065c10be08cd001d8214406b601f3013080bcc000a0d35055d838fc103a0e4707ae821bc10f203b1018b82ab401fe07a10456822cc00cd03178409825bc109e000500cb82334001e02570089804240292023d01c183ed41bea))
def a15 : List (Nat × Nat) := [(9,0x60028412207903080e0040013), (12,0x8f043804c02200f), (16,0x94031816e0a704c822010e06801c00c0048013), (51,0x1800b5048022010e07903881b00c204901c00dc040013), (55,0x1920c005b02d4152099048022010e08003c81c40d805001c00a4040013), (60,0xb883241800a8048022010e07903401840a003801b80a4040013), (69,0x1920c005b824011c08804381e40e206c03401840b00380148090040013), (80,0xc005082440f206102480e0040013), (82,0x2500a803b81a007e03801b80c0052024), (140,0x2e20c905b826411c08804381a00c205801c00c0048013), (186,0x2500c605b82a0144099047022010e06801c00c0052024), (187,0x2e20a8053828810e06801c00c0052024), (195,0x12806302dc144099047022010e06801c00c0052024), (199,0x1f00f004001e40e206c03401600a003f01c00dc060027), (203,0x13605b01e40ae03e01c00dc064016), (217,0x4d81dc0d605b02bc14c08e03c810407003701900b802c013), (243,0x14006002f014209103e01e40e206c030816409003f01c00d0048013), (247,0x1920c704382000f206102c0140040013), (269,0x6002dc16a0a1044021c0f207103080e0040013), (270,0x17107c02000f2068030815c070037), (297,0x8802400a003d018008002200e), (311,0x2f00f805f02e016e0a604b02000f206803081600ae038), (314,0x2dc16a091044021c050013), (331,0x6002dc16a090044021c10007103681a00c205802480e0040013), (343,0xf007002000f207103601840b805802800c0052020), (355,0x3fc1fa0f105e02d413c09c04001f00f20680308160070013), (374,0x3a01700b7054822010e028), (377,0x6b832415e0a604c822010e00f), (379,0x5c02dc11008703c81c40d2013), (380,0x2500a8053828810e06801c00c0052024), (385,0x3c416e0b5044021c050013), (386,0x3c41d80dc068033415208c038813008a029), (400,0x2f00ec06e02d413c09c04001f80f80790340160070013)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x553043a816740072003500f182abc045a0295037e81c54051a0241813c821e203d30921048e821740aa2084f0468814d410d2055304318220c109608550505821d4091a00390445822341d7a03d3042f817bc0d6e0f5507ef8184410ae00c70566821e40d060bf102208284414360d8b03e58115c10b201cf84a682cea012f087502ce812340072086304478212c1106085504388066403d201df00f28073c10d6086501d0819cc141603d701e9824ac045a035f019681aec0d4a0583043c80b740482050b02698132c1922086706458242c11e2085d004b815cc13b206a102b3826f4123a099d04cb80d9c06d603f1042f8233c06db00eb06c040dae10ea084f01fe823441d9503678291821a2012f0929004b409060b0608630489813d4137e0fa6804bc218c1106084b042a8219414160871004b8134c099604d50433823c4040e0241015680964029e0c350442833441d860cc5043440cb610e2035f02468218c1106084b042a821941416086b01d080f4c07ae092b033980664111e0fdf030d813e410ae0ce902b88232c1252099102bd8248c0ace097f021f8277414ce045704a2824ec13f20c91025b8322c10be03fd06e28034407160113078b83aaa045b08750435819cc0742048d04318223c110601b1035e813e40b060ce902b882644033f09d902b3400e610ea06510325819540cae019f001c81234036a032d0116821c410be0b5304c180fe407e203e501f68131c109e0ecd00d8821ac028701df00a1406c6091a059505344050e10e203510465821d4091a088f043f8224c110208950444821ac14a60a5101288096c04ba0ee700d581afc0d6e02cb07758166407860b15042e82194089a02650002804f6113a0e1c8024c21c410ea048d00f480f440d6e06730773821ac007b025b0528400e6033e0657032a8194410ea08890445821440362087102a7815640a76054904328213c10d2086700f582344000601210478800e4175a086b008a804f40286015d001e82d6c008a004900e8c035410ed00398427821441112088b02488121c0072085f0021801141be501b184288195c10ea01e90197821940362047b02438069410bd01b1843a819540cae08510026807a4065e08650328822241116000d001e806c41dce06bf035b815d403a1004d80268012c1fd2085e80e8c214403d2088f04448222c007a004300e883bac10ba02e100e48085c10d2053f029880d8e109e035b87478219a001b000900068310410ad032f8428822241116060d02aa8150c109e0867002383ffa045b019f032b819540ca2087504478222c091a01b50196821c406ba00bd035f81adc0aea059902ca8167410ca026501168213c20f2004f0433814c410d20217009083b52065b0651032b806d410ea048d00cf819540b2e054f02ac814ec0a920bad035b82194109e08690433821ac0cd602650478834b410ee032580ae82d6a062f087504458153c0ab2053b05d682194109e0869043580784002e0121014ec088c13d90263843a812340d7200b502cb821c2036b086304258220c10aa0857053682b02017b0673035a8077c10d500b5843a81ae40d7e0833035a4026e10ba00c704318222c1106088d042a81a3c0d0606890055802b400be0c93049f828cc1461006d843c8218c109608830446821541b9a04330491824fc1a4e0bf1034681a0c0ce20a308029c21d410f208cb032b819540c8a0651042d8226400da0495017e80fdc07f203f104388213c00a60869029b814c410ca086705438001410d60df502ca8027c019e06b68036c216c10ba0875043c8195c0c8a065104458223410be0edd014e8028c017a011100da802b401560f1303d08017400be08590218810dc12920945049f801b410e2054f02ac82194109e0265011883dcc1f15006d842f8216c10ea087904658067c0caa064503288218c10fe088b04258220c10aa001d01ae83714009e00550427838841432054d02aa80dbc192208670432823c4018a026501cf82a840b2a029305f880f6c140606c101db815f40cc605ff04d64014e10b6087904658195c0caa084f0029801b41fa2085e8036c19540cae087904278014c10b6089904658067c0c8a088904468125405fa03e501f6801b4016a00bd07e68026c1dba0025045d8005c03ab0a81042c401b6109e085d043c8067c0cae065503228223c111608830446802b4015604ad002b8017c10b20431021b8279c00360947069382a040d16035d076e821bc053a009f00ea8085c19de01c500368098a05fb0495042e8222c111a1099005e802b4015604ad002b8017c15e208590177c251c086d0053842e8222c111a005300278217c092a0d21084c812b405af00bd005640a5e10c6084b044182154164e08568131c213c11a2012104328150c10ce08f1044280a4c02cf016700124098600a6004f06b18217a045b086b0432815340a7e086704348031403760d2c8114c218c10960883042a8353414860ef280f9c246c16660e21067e8216404fe016984348058e06da053305114052612da08630441821540076085104258286404c2014900898095c0542085f046780d6c02c5012d84318220c10aa084b050c805a200cf0113001d8214410be086304258220c10aa0067050c804b402d3085704b680f12025b08630441821540076085104258019c1432000f042f80d6c04ae018b00f9808fc04c20149008980a84119e08f70096825b40f32016387808058a025b0005013080524021202fd008680a8410be08cf04308224c11020897003a8278c1d5608b104578017404c607a903d180a4c0056013b072383d7402d2079f009680226045a02288033c062c04c2085f0467800ec10a2035b003380d9406c60e3f042b4019e021202d700c58098403e601130150800ec10a2085f01ad8019c116e029707da8215c126e048901c7837a412de0859067e803a4011203dc816bc062c10be08cf001d82144004a0cef045b80d9400cd02638130820fc10760e470177821bc107a0c2880d9c216410ba088b044682a0c0365) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x22d02fb83d9c1fbe085701fb8082c02a6085f00a881bb4018e00ed00ac802b206d7086704318212c11060855033981a9c065b086b00f082fca03d30921048e80ebc10ba02e101d4824440762090b02a88213c11a205410433823c40a6a086902a98218c1106084b042a8282c10ea048d001c807a4077603a1043580cb40d6e0fdf03038184402a60879034182fc4143a016101b3c09fc141a09ea80b0c236c10b20b3d06294054e10ce084f04428234411e2088f04458088c04f2028f014a80a940556002500e28058413e1011f808f8054a065b085d04278123410c6084b0441821540dfa0713038a821e410be1029007582164096a0a26801ac025c0a82086702a88213c110a08d10478814d410d2) (ReplayFast.packedGroup 1 0xacc00e410c6088b04258223403d20c3704c982664029609a104d3826ac138606a1035281adc1eaa))))
def a16 : List (Nat × Nat) := [(6,0x7402e016a0b00248064026009), (26,0x68832416a09904b81e00e205902b8080032013), (28,0x3c41a20b503c01c40ae013), (30,0x15507002000fa06102b81540a0020), (36,0x2000e807002d414209904001f40f00570280080032013), (38,0x8003e416a0b00308084032013), (41,0x78834416c0b404c81f80f007603880e0052013), (51,0x14106002d410e079038818409203801b8080026011), (54,0x4001f20ee05f02e016a0b0057827813808e03f00d005c013), (68,0xa383780fc05f02d015809c01e), (75,0x1c00d105a82640f007102c815c040013), (77,0x26c0ff07c83dc1dc0b805b02d41600af02080d0052013), (90,0x8003d81e20e806082e016a0780388184082013), (94,0x7c83d416a071030815c082013), (143,0x14c06601b00ba055028013409400c), (150,0x13605a826412208702080e0050013), (158,0x9402a014a06801b80c0052008), (161,0x4001d00e006a02f016a0a104c81f40f0071030815c0aa0500148080026011), (164,0x2820f006002d415209104201e40e206102480e0040013), (169,0x1e00d606602400fe07603881a00ae055028013c040013), (172,0x3e41ee0f407703841b60d806b034419c0cc06482e016c0b504f0270132097048021c0f007603881b00c0057028013c09a037010006002600c), (176,0xff07d03b81d60ca053023805c013), (177,0x33c19a0a0048822010e010), (179,0x220090037814009e047018008002200c), (180,0x6682801220880438138026010), (207,0x3dc1b40d60698308124052), (216,0x4001f20e806a82d4132078), (217,0x26c0ee06482d814c099047022010e07902080e005c013), (218,0x1d00b50580264050013), (231,0x1dc0af053029411c02e), (232,0x3841700b005001f0080013), (234,0x8003fc1820bc05c010005c013), (249,0x1700668280132091044021c1000710340140026010), (276,0xd0058028012208803881bc026010), (278,0x4001b00d106482d413209703c015c0a8013), (288,0xfe03881bc09e013), (304,0x8003fc16e0990308084026011), (305,0x4001ec0f1074030416a09903c01c4082013), (331,0x1d00b70580264050013), (334,0x6b03380fe07603701600ae050027811802c00e), (363,0x9a82d80ec03e01c00dc064016), (375,0x3b817c0bd05802bc14c02e), (382,0x2000ff07c83b81820b605a02c014009903b00e0052013), (395,0x8003c41d00e106b03441700b503f81e00ec06e02b814005e013), (402,0xa483300fa06c02a8134092011), (406,0xf507403601a80cc0648308144097049022811008402c815c09a013), (407,0x1f20f1068832416a0b004c01840b0013), (429,0x880330120071010004c022008), (433,0x4401980900388080026008), (435,0x7802400e206c034014009e04d01800bc040011), (437,0xf907b83d41b00cc06482d412e08804201640ae013), (438,0x7f03c010007f03b01c40d8061027810406e030)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c301c58058202970869011281d8c10d601e103a78234410ce0885047881d6c0e7e075901cc81d4c0ea2086304418212c10aa0a0b0391821d40b3a048d035e81ae40cd60665033b82f7408960fdf030d81df410ee0bef03b981d240e760735010580cb4054a02a700a88052c06de031b000b809fc183a028081b7c212c1106099b05088175a065b028b014780d4c067a027f042f8283c041b087900e0c12a410b101bf804b821d40b3a001b01fd800c420d2086304418212c10aa0a0b055f831a41922091303a6832dc10d601e103a7824440aa2084f04688150410ce08f10246828140eb6108d042e836fc0e7e075901e980e640a6a086903a981c9c0ea2073102a981c8c0e5a00390106817640ebe07650046819ac0cca067701b582f7408960bf303be816f417de077303a481cec1fbe061b04ca8264c0e6a031b000b809fc0502028f00e0806fc02db02a700b640c6e0ef6077703c081ccc0e4a0b6503aa81d740e82077103bc8223c0eae088903948222c0e56088d039c810640796073700b081dfc10f20a4f013c81c84078607448046c21d420d2086304418212c10aa0a0b055f831a4192203a904888234410ce08f1024682814211a085d06df80f4c07320869065b8222c111a06b7035e83f7c0c0e0611017080a0410b2008d043c81a8404f209ab018ac0a3c0c7e029f0513801941f2d008d84348219c11e208d101408218c10960883042a81a0c17e20a1100468264c02c10281842e8222c111a027f002b80a3c053e019f8032802aa02c30859031b8058200cb085d04458223400ca0a790054402361096088305088236c10d6086701068234411e2085d04348218c1116088d042a80e2c0b7a092306eb8250418a60627042c80a04002e0057014780a6c053e008d053c802aa012f001b0018821d40b3a048d001c8218c111e084b04418215410ca01e500f0821c410d6003501fd80e840ce603d30746835c4192205a502f1823fc0d7a057102c18067a0037087502ce8123410c6084b044182154012e001b0432807ac03c2086b00f18178c0bde0d6e80f1c00e4006a08750435819cc0742086502468218c10aa01b1035e83f7c136e058300ac8171c1d7a05e501ca80fbc07ce085f0674815cc109e08cf01db826c413b2061f04d683f6c11de08d5059580a8401fe01010058821740d1a0cd9043c803440df1015987ef821ac10c6088f04258220c10aa0a6d01de8187c1ae209a504d8804ae0b4a056702b8400d610ea086b033980e8410ca048d04318212c1106085501eb80f6414da05e502f78215c19d201b1035e8099413620e88800dc025c10ea059d0246800e410c6084b0441821541416055302a0815440a6a08670427821a411e208d104428006c09ee012b03a5800d4065a036f035b8078c0cd606770790821dc10be0353046a8082c061e031f018a80c6c204e028c800dc025c0aa2084f0468814d410d2054104338154c10c608830425821541416087502ce812340072074d001a80cb402b2036f00f18078407aa03d7062881794073a0c9101dd83c840036085e81ddc1a9c17ba050a800dc213c110a08d10478821d41116088d042a81adc1eaa0fdf03038215c06ce085901db80a2c052a029f00128006c15460411017882174018e02e1005540ede10c6085501a380d4c10f2087704c5837da06df086304418212c10aa0a0b043a8123410d60fb901d0819cc09f203df02f28354a065b0541043381544109e08850468823c40a6a086902a98218c1106084b042a8282c0b3a06fd0389817bc0e2a0879042f82afc04f209ef058d4056611e20875035e81ae40cd60673033b83f7c10ee086b01058078c1e4203ba801ac025c0aa2084f0468814d410d2054104338154c10c608830425821541416087502ce81234007200350396805641922039d063483af40bba05e501f780f9c0bde0747042f81d940ec20d0d0116807840e9e032d04d38268c06de03b7035e80f0c04f20ddf043c40ede109e088b04418160c153203b7043c811a408d6034708148289410b1036f843a81234065a084f0434834340e4a022d03c08212c10c60c91049d8332c10ce0b65046881d4c0e4e075103aa8220c10aa0a0b039181cbc0eba0741001c81dc40ef2088f03ab822240e52088b0395822340e72041901e580a040ede09c503bd80f0c0b060a9903ad80edc0efe087905e081a5c08da0469023580d1c0eea036f039e81d0c0e66102900d88392c1b9e073703ac819ac0cee073503be80f360ee6071e81e1c23c410ea06bd035c819ac1fbe087701478082c06a608d501bfc0c7c19b9032d843a8218c11160883042a823d4076e0b1302c18299202b30097029a821a40a82086304418212c10aa0a0b043a81674091a0039047b8242c075e03b104888217402b2037f014080cb40c0e03c30519818fc078b06fd035e40cb610ce087504318212c11060855035d819cc065903c3829a821a40aa2084f02a08219c0aa60039043a83f7c09f20367042c818dc10f202db00a9821ac045a05e3067440dfe0aa2084f04688150410ce08f1029a821a40aa608750246800e410c6085501bf81af4045a06b90335819940cee0fdf043b82fbc06ce020b042c824fc086a096501ddc217c06a608d501cfc0a2c06f7031f018740566075e085d048880ec4121608f7001a8025c0aa2084f0468814d410d2054104338154c10c6088304258215414160669043a81674091a0039017080dac06f6015901bf81adc045a0fdf03088054c10f20bf101c580d9c10b2016103728289206cf08d1047880d9a0717086904338218c10960c1481bfc1bf40e0e0713038a821e410ee085f0111809e4184208d50670832ea06f703af042e80b84076205350434815440a820553043a812340072028104de80dbc0d6e06fd053a40dbe0502084f04688219c11e20039043a8218c10aa0fdf030881aa4051e022d014a8054c13d60879042c807a60c6e0bf080acc2474075e085d017080ea407620541043381544109e08850478814d410d20553043a8123402b1) (ReplayFast.packedGroup 2 0x883042582154012e0a0b000d800c410ea059d01fd82afc18d20c91048981d340752091102a88213c11a205410433823c4091a0a050846821741b7e03d301cc814d410d20727065b81cc40aa606690396800e41116088d0834806fc0ec205f701128052c06d602e1035b83f7c0c0e061101408216402a20bf1043c809e40629015184d580dbc0d42))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x31043a81674091a003901fd8154c0a820551029a8423410ce084f04348217411e208d100a581bf40e260715043c8217c0446027900b0c32ec02a3033b01464052e10c6) (ReplayFast.packedGroup 0 0x2970855004b8282c0036))))
def a17 : List (Nat × Nat) := [(13,0xd105a82640f007102c815c040013), (26,0xf007083601a20c805a826412c0780388150030013), (50,0x26c0b603b00e4052013), (70,0x2000f407803741b00ce066032416a0a004c81e00e20570280060026011), (75,0xd106402d413207803881640ae013), (149,0xf407903841ba0d806b03541880c204a02480a8052), (165,0x7083441840b504c824811407803881640ae013), (168,0xbf83c010007103701b00a0030), (172,0x7a03c01d20e607083601ac0c805c026412e0940448150030013), (176,0xfe07802000fe07103701b00bc057028010406e030), (182,0xb883380dc05e028013c08c00e), (207,0x13605b01d806e032014809802c013), (224,0xff06082fc05c013), (241,0x2000e106c03441900b504c81e00e205702a0080030013), (244,0x7f83e41ee0ef072030815e0a2), (262,0xc105f81f805c013), (320,0x7802d80ec07103601a00a004f01800bc052013), (406,0x5c02000f005c02640fa07103601a00c005002780d0060013), (435,0x1e009003881a00a004f02680bc040011), (445,0xb883f010007d03a01b00b803c), (447,0x17107c83d416a08003e81b00b803c), (453,0xda0670330196013), (463,0x7e03c010007d03a01c40d806802e0140078030), (475,0x10007c83981b80b504081c4082013), (477,0x1f20f707a83601a80cc0648318184088042015409a048), (482,0x7f83e41ec0f40708360170078), (486,0x8003fc1fc0fd07e03ec1f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60d906b83501a60d0066032c1940c80638310074)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf843a8223c111606bd070f80ef20127087504478222c10ee066b038381adc0d7a060703088081c0556033b0046821e4044602dd013c8072419760693042e4023610ee0863042a801520003087502cc8123410c60855038a8000410be035301a3821dc10f2066b053f807fc0d6d0001843a81c54109e08d102cc8218c1106084b042a8282c091a03f70000803f406a60347007d821dc10f20ea1053f83f7c0c361095081e8215a000303f704c1821d40e2a086704278221411a208f10434812341116088d059f8352c2112085704b28216404fe0017000080cf410f20d6302568217400ae0ce7014d802ec0126028f0514802ba00030869042780fdc21120965042c8005c04fe095304c1821d4167e085704338221411a208f102cc821dc1c120ea10335802341fbe00010025c2984051d0047843a81664091a0863042a821c40096085f002380d1406a20717043c821dc14fe0ea10335807fe0c220199835e8015617e209cb070d4011e0096085f002a821c40332001b043a81234045a01ff04348085c047e024701fc8011c109e054504b88219c153a03d080ffc21c410ea053902968213c10ce0047050083c2403fd022d80258217c00aa087100cc8006c00720875011981bfc045a0259810c821e204670875012d83b9c04ba02510156806640b32086304418212c10aa0a0b024681adc0d7a0f5507ef8140c040e0eeb042b822ac116208f1042e8387410ce0c85020a408b610ea0871012d83b9c04ba025901568260c0b32086304418212c10aa0a0b04478222c0dfe0709043c821dc11de0207070b80b740392058103e681fb4197a083902858324410ce07e7010283724029e0c3505498213c110e085901f883882040f0fdf030d80a2c119608568025c015410e20199043a816640036048d001c8223c111608cf01ae802f40096007103f0807fc055a025d0103807240fca06bd035d81c241fbe0f768103c21d4042e02190434821e40a5a06ff043381adc04070fdf0780407fe10e2087502cc81234040e023f027c808641da606b6802ac21c40332087502cc8218c1106084b042a8282c00360055065b821ac045a020301ae808cc042e0869029c814b4109e08670027807fc047902338438827dc048e004f00ff83bb4109d02038116821d4091a086304418212c10aa0a0b02cc80154211a085d065b821ac140a087100cc8006c111e087f044982204112a088b042f808cc10f2021901a280b6c048e01c905298080c03ba08770773809560e120faf054e408ce10be098301168218c1106084b042a8282c10ea0599002a82afc18d20c9101d481234211a085d065b821ac07a60399043880664007206ff06b682a0420d20d4b00df8287c14fe08b904a98250c10b204a107668015c12460d0b0434814b410ce02330338837741bb20a328119c217410ea088b044680b840d6e00a907ef80a7c1e01022d84318220c109608550505821d40b320055055f831a4192203a902468423410ba03d301cc82814196e0871000d800e4111e088b01568096c04ba0ee7012a8217c05c201c9010b8086410d20879029c814b40dfe0d6d043381adc045a08b907ef808cc1e0102e1843a80b6c05c20879037f81af204ab0875000d8096c1dce025501568218c1106084b042a8282c0b320abf00cc81234007208cf01ae80f0c20ce06b7083183f7c0c0e0611043c83c041eea014b83ea8219a00ab087100cc821d40b32001b0246800e40296085f046780d74017a005501af81adc1fbe04f9030381844040e02ad078083dd4072a01df04334081e10e2023f011e8085c10d2052d0433807fc040e0ce9043540d7e10e2014b042f8015410ea00bd01ae8233c0332059904318220c1096085505058006c091a003901af80dbc07fa092501eb80f0c047e023d010b8086410d20879029681bd410ce03d18102821da078708cf00cc821d4111e088b015680974070e0879010c80e541fbe06bb02c180ef605ba01c881cac0d74119e0f0106c78219c0a5a086881c3c21d40d4a06f5035d821dc1fbe0d0081b7c21c40296085f002a821d4017a035d0467806640b32086304418212c10aa0a0b000d812340072091f04958314410d6036f035d83f7c0c0e061102838219c0a5a0869010b827dc055a028b06c783dd4117a0ed881b7c217c10e2088f04458220c111a08550352821e40e3a0219016e8262c13ee0257012e83bac0392085d034283d6c1c9e0441042b80dae126e045281afc21c403320545029c80e1c10ce08690306823c4042e0a630617821e4055a06a5077780a2a0297087100cc8006c0072087501df82e3c10c6088f043f8214c10c2089304408225c112a089104448215407e203ed01fc80f94109e0b93046883a5410fa014b0435808b406be06ff025f81c2410f2060d043b8086411de0a7305298294404e6027701568096c051601ab012fc097c063702b3067d408b610d6084f0468821c40332087502cc8218c1106084b042a8282c0036048d001c808b410ce055f04788221403fe04f500df8141c1e6a023d07ef8334a037f087501a280d4410f20877053f83a840cd6061100df81af2045b087100cc821d40b32001b0246800e4109608830296821a4042e022d01a280d4410f20877018ac27ec054f09d30639408b610e2087504fb80ab404b60ee7035b83f7c0c0e061106c78340403bf07d5043c4052e07e2084f046880f9407f203ed04388066410ea059904318220c1096085505058006c091a003904478222c0ce60c5100a5808b4036206bd07ef8140c0c0e0611027b8160c037e0507043383864190a086906488085c075e09f7042e8097405c201c880dfc218c10960883042a80d1406a20879043b81a0c17e20a1106eb831ca029708d104388066406be06ff025f81c2410f2060d043b8086411de0ced053180ab404b208690680814b409ea0fdf01328025e10ce050b0018c13541b91001b843a8218c10960883042a8167400360031004b8282c0296087100ef821ac196e03f9002a8217a0297086304418212c0295) (ReplayFast.packedGroup 3 0xfd83898260c110a048d059f8352c2112085704b2821642052001706738009c10ba002d0846400ce0072001b00238154c0a820551029a80004109e08d10433823c410d2087502cc8218c1106084b042a8282c091a085f00498235401f606fd02f7821e404460279014680a540542033b065d82174211a00450592800cc1be500fb843a823c411aa013102cc8123401f600fd043c404c60cd60673033b821ac04160f62807ec21d4111e088b035b81af4040e068b034780aac0392013100e3403ee11aa08f1043a81664091a088b04468088c04f2028d014f80aac063e00bb035b81af41eaa00af07ef80b7410ae085d003282b3201770673066e8082c10d5))
def a18 : List (Nat × Nat) := [(0,0x3c01c20ce066032416a09904802040f007102c015c0a0013), (13,0x6882d413207803881640ae013), (24,0x2980f006a83301920c503e818409a011), (25,0xd1064830016a09903c01c40ae013), (35,0xe0068832416a09903c01c40ae013), (37,0x7802400e206e03601a00a00300088038018008), (42,0x1fe0fd07c83dc1cc0e406102d414407c), (70,0x7f83e41ee0e607202d40f8013), (73,0xf007083601920b805a82000f807803881b00b0057028013c082013), (75,0x2980f007403601aa0cc064831811007d0308120026011), (87,0x15608003d01b00b805b82640fe07802f01600ae013), (93,0x2f80f907a82d410007d0360134078013), (125,0x100078032416a09904001f40f007102c015c0a004f0268104060013), (126,0x25c11007c83c01c20d806082d41400990480220100071037014009e04d02000c0026011), (152,0x1f20f505a82000fa06c02c0134078013), (165,0x7f83e41cc0e405a81f0098013), (204,0x2000ff07e83e41e80e607203601840b805a82880f8078), (223,0x10006c03241820b805a827813808103c01c40c2013), (239,0x7c83981c80cd05a81f80f8013), (257,0x17007803a41000710308134060013), (259,0x2e00f907803a419208003881b00a0013), (298,0xfd07c83d01b80c105c02800f8040), (300,0xfe030817c0ae013), (303,0x70303e81d40e206a03481980aa029), (339,0x3fc1fa0fa07c833416a07c), (368,0xf406c030417007803b815c06e013), (394,0x1fe0fd07c833416a09e04e024811407c), (397,0x1c0c0fa07503501980c8055), (437,0x3d01780b805a82c8152034), (451,0x17008083fc1e80f006c02e00f00710308140060013), (458,0x2e00f006883240fe0710340184082013)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bd034581a2410e20a6b029e8219c109e004505ad800d410d603a100ac832da016301010058803fa046708d501a9823bc0d6a01310438814bc10cd022d81fa80144109d00ed842e8222c111a0857006383c0c015a00ab042c803b400be0209831d8075e06f20a2480a7c064c10ea048d04318224c1096088304468215410ee066b04c581adc0d7a0fdf04db81a0c0d1a008d06fb8375c127a0613073581b940dc60a5d022b8114c0732039d06278324406ee03a901f08179407d203e3043880d741f09012b8004821a410ea048d04318224c109608830446821541306012b043b819ac1d4206bd04db81a0c0d1a008d06eb824f41cd606e503718297408ae039901ce8313c192203e501bb82fa20257098300138002410d200170019821940326001b043a812340072086304478220c11de0353046a8075c040a087106c2829ac0a7a08670427804c404220885035b81af41fbe0683034580a2c054a011785ad8053c10d6011701d0804aa040b002701a9823bc002e003304328064c10ea048d001c8218c10960883042a8003c017a06b707ef80a2c055202ad01048219c0aba00c5010282864165e0cb68104c21d4091a0027005e81adc1fbe08ef0004821a40066086500c98006c0072053301048013c109d01d784778260c004e003304328064c003608750246800e407ee03f101fc821c40aba00bd010483f7c0d6d00278004821a40066086500c98006c10ea048d001c8217c1306002700e580894001e022d01f880fe40aba01d70104c0d44001e0017043a8123410c6088f043f8224c1102089504418223410aa028b015480ab41dce023d052881adc0d7a0a530104826dc0d06068b034680e840ae60ce902b3813641242061f0220824dc08ad022d80e58217c13060d7f042c821d4091a088b04468358c0f120d4b042e8215c095a026500708015c053e02a9005483b9c05c10225842f821940326084b0441821c40a5e053d029580fdc10ce084f02fb81e241a960885042b81284095602650002829ec10d60b670111c045402bb015d053e4072e10be0983043a8123410c6084b04418223410aa0877033583a840d7a09b703418375c1cd60d7b067981b24027f03ed0061c0f9412450027842f8260c10960883044682154117a08ef0478821dc10ce066b073581b541af606c901f2835920013087504258220c111a085500048009c117a08ef0478821dc10ce066b04c5839ac0daa0a0702dc821c4068a035d043c8217c13f603e506bd4009e0036003304328048400120027000b8064c0072087500e6821e40446035d04388030c0396013e8111c005c10be098306bf8216404fe028f00ebc3f7c04ca085704b5806d2039b0875014280cf4068e028f043b8217c1fbe0ea080e5c223c1112088b034581a3c0d1a068900e58075c03ba01cd01a980edc10ee0a0702d9816ac10ce086b00edc0454035901cd842e812341116088d042f8260c07ee0a1f059f82a040152085700b5c015c10b1013f800b821d4091a06bd035c819ac1fbe0877014780cf406a6032d013f821e410be044906bf821620187001b0019821940242000900138005c032608750246800e410c6085501118089410f200c3035e81ae41412066b07ef821dc051e0353013f8070410bd00c38111821e4044a0871000d800cc10ca012100048009c002e0193043a812340072088f044581a2c0d1e068900e38077403b601cd035b83f7c051e027f00b582164018605e5028d8219c0ac20a1704b3821ac211205ab01a9821da0187087101db804fa004f087502468223c111602a901558009c018602230112821e4039a0217835e81a2c0d1e01c680e6c21c4111e08890335819cc0cee08770435806ac06a6020f009fc217c07ee05f68061c21c410ea048d044782224111601cb00e681a540d7a066b0339819dc10ee086b00d580cf406a6020f043c8217c07ee0af28013c085c004d00098019821940242001700c98006c10ea048d001c8002410e200c3010b8009c0275001784688005c109d013b84318212c11060855001280a2c14da0265042b4030e10e202170013821d4111e088b045e823bc10ee066b04c581adc0d7a06d507ef80e341b1e0247043c809740d1601ca8013c21d4111e088b015480aac1dce01cb00e681a540d79002581458099403fd0017845c8233c10be03f10844400260066086500c98006c00720875000b80fcc0a9608670004822e4119e10888004c23c407e6086304418215410960a19043280484091a0025013280a2c0546013b050b80024196e086a8012c23c407e6086304418215410960a1904328048410ae01ff04b6824dc0f12029f015182b041fbe013f050b8045c10d60d3902e383f14071e0c90800bc00e4018600330432804840326001b043a8123410c6088f04458212c11060855042782344004e086705038146c11de00fb042b829b403fe0295015080a8c0556001702fb80094044a000300e5804ec0afe0fdf035c4005e10c60883042a8212c10ae0a6d043a8123407ee05dd01fd8005c10be08b3007f80404016206f9042e821e41dbe068d05044009610c6088f04458212c110608550502817dc044a01ca800bc218c1106085504258215c14da084f01fb80fec10be0025046a8005c01fe0101042c802c41b66085c80d4c21ac026f04dd06744009e109e08d100198219402420193000d821d4091a003904318212c1106085504788221401f608570536807fc054602a900138000c026e0a1704358078c07f605c6809bc21d4111e088907ef804dc1f7606b70435819dc035101ff842b8218c10960883042a80a2c1cca01fe8013c215c109e086504318212c11060855014a80a8c004e013b000b807fe1fbe00fd856e8216201f708d1013280014165600478151804ea0067001b001c821d410c6084b0441821541416059900238154c0a820551029a8219c109e08690468800040066071301fb8024c211200fd04b2809fc10b100938478821d40b32048d007d8024a01fb08f1042782344051a029b014a80fdc01f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b7035e83f7c05ba028b014a80a84054a02ab008b808b40162085d0775821c40a5e053d04338213c1b5a0b5b00018078a022f0875024681adc0d7a09b7042f8235410c6088f0441804ac10ba0687070f83bac10e20d850297814f410ce084f044280844022d012b842f821e4091a086304258220c10aa00eb058f8040c018e00bf042b829b4126e0abf063484234140a0c9103508244413b60427001ac253c08a500278004821a4002e003304328064c003608750246800e410c6084b044182154004e012b00a7823bc06a608d5011981adc0d7a0fdf034680a2c10ba02a10058808b4006a020500278253c12b6084f050c82d2a006b022d047780d4c10ca0193000b821d4091a06b707ef80a2c054a) (ReplayFast.packedGroup 0 0x38477823540466))))
def a19 : List (Nat × Nat) := [(1,0x8003f81f20f006c034419e0c806002e016a09904001fc0fa07803881600ae0500248104060013), (4,0x2000d806882d4132078038815c09e013), (11,0x2000b504c81c4062013), (18,0xb803c017008804001c40d80500278124060013), (19,0x2000ff06c034416a09903c01c40ae013), (25,0x68832416a09903c01c40ae013), (26,0x3d01700b505902c4148034), (35,0xb883200d0058028012408c008), (73,0x10007803841920b504c82000f007102c015c0a004f0268104060013), (88,0xa0030010004101e00dc060020), (97,0x6d03041740a104e026412408a), (118,0x28013609403fc19e0c005b02a010e08003b01a0082013), (125,0x3c019008003881b00b00500248118052011), (126,0x3a01840b8054828812408a04400b8050013), (149,0x14007f03e41ee0f407303601800b5050026410007601e00dc060013), (155,0x7c83701aa0cd05a82640a8045), (157,0xb803c017009904001c40d80500278124060013), (159,0x3681820ba050826412408a), (174,0xa683200d00570280124088008), (181,0xae01b80a404e013), (212,0x7c837019a0b504c815008a013), (229,0x10007f836016a09903e01e0080013), (230,0xb803c01b00b504081fc0f00710360140060013), (235,0x3b819e0be057829810e02e), (237,0x15406a01700b00550290134092014), (255,0xb803c017008804001c40d805002780c0050013), (260,0x3fc19e0be057829810e02e), (267,0x15608003fc1f20f406c02e00f005802b814808c016), (273,0x14d06401a00ae0550280134092008), (274,0x8003fc1b00d106783201700b504c81f40e206c030015c080013), (278,0xa104c8104042013)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85500c9821bc023a02dd00888040c0202032d0063808b414320a0b042e8213c10ca068703488013c032202650438817d4044e0127015580ce405160293053b80cd4198202870139809ec10d2030b042c825a40cbe0c5f049f8189c0a3a04330233810d20223087900048064c10de011d016e8217c11aa08ef01a38233c10ea048d04318223c10960883042a80a84021201d90088821ac0ce601b101d083f7c025e08650505839ec067a02910343809ec04f20859043480c4c11f60d9f0269828ea025f086f009380864044e087102fc817d40b52022d01f98219c109e000506d64049e10de088f044580724025e01c48088c0c6403b201b90088821e40012019304378047405ba085f046a823bc068e08cf043a8218c111e088904458212c1106085501658080411f60127013b8219403c201c9010c8089c10e205f9010780c3c0b5601aa813bc212c10c6085504418217c119e087901a38002411aa019304378047405ba011101658080411f603190150823bc10ea048d050580cf405520cdd035b83f7c0c2a02768093c0a8410be08d5047780d1c119e086304258220c10aa02b3016483d941fbe012704328282c0c2a033d013bc0a44038f027b013c82164062608688093c07640542086f01df82e3c10c6088f04298218411260897044a822441116085500f080724038e021901138049c10e205f902fa824a407e60b93042783a540322087d01498082e04e60cfa8100c0c6403b203370150821bc11de0879043a81234077e0b8f04318214c10c20893044b82254112208550631829c406120307010083374061e06b7052680b241fbe098905c983a5410fa0cfb013b80a4405260331030a8086410ca087100c8840ca0403086f04318223c1116084b0441821540402020f0105821c40bf208670113837ec039201e1043240b2e11aa0889044680b2c01a2031f844c80272062704eb067140aa61106085504258218c141601d9019b821bc10f2088f044580804041e020b0438817e410ce022706fd80cc4038a08fb013d809e409de08590671821a2023b019304378217c11aa08ef01a38233c10ea048d01df82e3c10c6085304308224c112e089504488212c11060855035c81af4135e0fdf0335819dc0ce600bd0435821c4053e02a100ec80c6419ba00bb01898083c10ce03090183817cc0bf203ef01f98089c1726084f074a821f4055208650505818541bf6028b0148823ec02f602770434833ec1cde011d0156c226c174902a984378223c111601e100c88072406460292814fc21c410d6085f046a8218c10960883042a80404065a022d0505817cc10ca020f00f083d8a0327085f046a80d1c119e087502468218c10960883042a802a40d7206bd07ef8064c0766029f008182c7c020200c7011680f641a360cd6814fc19cc10d608ef015080c6419ba02010107821c40bf205f301f981714109e08690133c05ec0337027901494064e0ce6086b033b819ac1fbe085f046a823bc068e08cf04458223410ba00c7008180a84022603190056833740626032301008083c052202930438817cc0c2a03f3043280644109d00a9842f8222c111a0693034a80a7c10b90009842f821e4068e08cf043a812341116088d0004821bc055a08ef046a8099c063e06b9034981a5410ba00eb00cd82194032600a9042b80a7e018e02a88054c217c10ba00eb01a38233c091a086304458212c1106088d042a829b4067a01b5056e82be412de0859017d809ec053e00a880cdc217c10ba00eb01a38233c091a086304458212c1106088d042a8282c067a0857030683784126e0af906c4825b410b202fb0427809ec0152019b014fc0a7c0519033d842e8217c1116088d006383d640659031f8339819940ce2086f042f8218c111e08830353819441fbe031f0079803ac01de085d042c80ecc1e4a040102098187c09ee0e70818fc3f7c0ca2085f046a823bc068e08cf018f814040c360857019680a84063203950145802ec10e20547068f40cb610be0103058f80404045a1064818fc3f7c0ca206a70339821ac0cca0671042f8235411de086f04678123410c6088f04258220c10aa086500c980a2c0542031f008182c7c02020cdd011680804041e0a050438817dc14da05bf042b8187c0ad200c704dc82174058b03b302c34099e10be08790004821bc055a08d5047780d1c119e0875024681adc0d7a0e1f032883f7c136e0695042e803ac04ce086500c980a2c0542012b0116802c2055b085f01a38233c10ea048d04318222c1106088d042a821dc1316066b035b81af41c3e065107ef826dc0d2a0685042e8375c01d60e6b052e8099c050a0453005f8234c055300ad0152c044c02050285849b824f40c3d0267843a8387c10ba048d035e81a540d6e0fdf042f8218c1116084b04418223410aa050107aa8215c1eb600c70116802b4140a00b900898095e005a003986598040a003708770447822241fee05ab02d98219c10d608f1051b4002610be087901a38233c10ea048d04318215400720033000d80024000608650434821dc0326098b033581adc0d7a026704db8095c050a08b5046980a2c145602a501568375c0daa029b043883fdc0a7a05ab02d98219c109e02a385ac821aa0537038d000782d5204af087701508095c051608bd047881b5410ce052f02dd82d5410e10285843c80b7410ee066b04c58064c10be034704678218c111e0889042a80a140256085d03438375c0daa028f0438838ac0a7a05ab02d98219c109e086b047880454110a0295851e806b2051f0eeb01c68003c04bb02190123c0974048d0285843b8217c10c608550116802c410ba068706eb81b540bca0871077580e3404ba023c813fc279410d9025b84f0821ea047f084d047c82a9a046708cf056d4043e114a008f80878023a042308a3046282b5a040b029b00474078e069e034d0261405660ce603a1024681132029f067301d08123414350117833e80b14177500038013821e410be03470004821a4002e003304328064c003608750246800e40005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x84b04318044410ae0a6d042f8235411de0009043c80d1c10ea048d04378064c0542031900e2821941eaa061b055a819940ce60cdd035c8270410d602dd015481a82038b0883042a8212c10c60857053680d1c119e01910427825b4036a0fdf030b8407c0522087101f9808a203230883042a8212c10c60857053681234032201c5013d8216415ba0fdf030b82caa038b0857014980a340c3a096f00da4064e10de0883042a8212c10c608570536824dc10be03470467821d4091a0b1f0080808b420d20c69084680f5410ca08fb042e824441bd202db057c82ae4084e085907ef825b404f6084f01488013c0556087100938089c0be90111842f8235411de0009043c80d1c119e087504318212c1106) (ReplayFast.packedGroup 0 0x100c220c10aa))))
def a20 : List (Nat × Nat) := [(1,0x4001b00d106002d413207d03c01c40ae013), (4,0x2000fe06c03441800b504c81e00e2013), (13,0x4001e80f0070837416a08003e01c40d00580280124060013), (28,0xa004a01800a804001a008203e01c00c0052008), (71,0xa082b80dc03e01800bc054026), (84,0x1f20f706b830010003e01e00c0052013), (135,0xa082b80dc06d01f00c005e026), (136,0x8003f81b00c005a82640fa07803880f8052013), (139,0x7e83d40f2075), (142,0x2000f606c03401800b504c81fc0fa07803880f8052013), (147,0x2ac0d603b0178092013), (151,0x55822010006c03581aa0d004c81fc0ec04902080c0052013), (167,0x1f20d505a82c8132034), (172,0x3e41aa0bc05a8290132034), (200,0x17007c82d413208003f81c40d804901800a0026011), (201,0xa004001b00d6068030016a09903f81e00e206c01f00f0050013), (205,0x17004001fc0e206c034014009e030), (226,0xb803e41a00b504c81fc0e206c0248104050013), (227,0xc905b826411008703f81c40de013), (241,0x6082f01700b005002040fa079), (256,0x8003f81b00d606002d413207d03c01c407c013), (258,0xb882b80dc03e01800bc054026), (261,0x1c0c0fe07203881bc0cc064), (264,0x1e00ae04001c40dc05001f00f405e026), (281,0x78030015c08003881b80a004101f00bc04c020), (287,0x51825c06e017), (291,0xab838010006102f01700b0050), (299,0x28012806002a0132080034010407c03801800a4042019), (301,0xd705f02e0146036), (302,0x15707002000fe06102e01600ae050), (307,0x17004001fc0e206c034013c060011), (319,0xf406e0360126054), (322,0x3c01d20e606402d414a068), (327,0x7e83e41ee0dd05b82000fe06102c015c0a0013), (330,0x6a03300d805c02c01540a4050026811002800c), (333,0x2c00fd06e82000fe06102c015c0a0013), (335,0x5002000fc07c83601a80d0060026410007d03a01b00c005701f00c0052013), (337,0x14c06a03300d805c0268124026011), (338,0x9b830010004101f00f0070030), (342,0xa083900e806c0340194088029), (354,0x7b03601ae0d206302dc132056), (357,0x4d00fa05502080d4052013), (393,0x33c1920b70578264110087), (399,0x9a01d007803801a80c8052014), (406,0xa003e41b00c004c822010003e01e00c0052013), (414,0xf906c030016c09904402000ec03e01e00c0052013)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b064b80b2c10e200c7002280426164a109d01a080d5c03d60879035e8037e0d16086e8063c12341106085504258218c14da0857044783a3407b20d6f047d829ec0b4a08ff01d580eb4125e093102b8821741e260567042c810e41352005f020e4027e1106085504258218c1432084f05058219414da0f8b02468215c11920a4d0658823ec01be0e8c8021c220c10aa084b04318282c10ca1057050c8213c000e086706d68020414da0857075a83e2c02aa088500c08165c111a002f046a82d9c10d603a103398053c02420ce902b881694008609df02208217412fe00c706584010e1106085504258218c1432084f05058219414da0f8b00408215c1d6a014f033980e84013e0f4f00848010c0b2e10570447810f40ace069306bb8427401be01fd065881af413060715007f4048613620075847f82d72005f0883042a8212c10c60a1904278282c10ca086700c08165c001e0877040581c1c1316086b05ac816cc1b0a05f307048191c0ac10023843a8165c10ca084f042d8008c10ce0dad00c0823cc02820877040581c1c0cd6086b07258387c022a0fdf053e821ba004708bd043a8165c001e03bf05c78218c10a6086104498225c112a0891042a8281c11de087302a481c3c0cb20f6902f9834541fbe060b02d3816bc0b520b93074a821f400460869031483564135900238435822dc10ca084f04318223c110601730011805041bc6012100918049410de0d7501d981a4c11ba002b82b48161a003f05970007822dc116208bd04558218c10960883042a8286407e6054b048d8089c10e60b3704ba81c3c1666065905758215c1ed20d1d02fa8007c0a420fdf0432821a4000a01730017800ac0102009f003a8126c057610a08017c165c001e03f30113821cc166e085704418215410960863050c8246c166608bd03878347410ca000502a5825d41ed20fdf02fa82bac126a065902908007c116208ab012e8028c1c3a0075042e800bc164201b7084d80df204bb0597000780fcc044e0873059b8215c1106085504258218c1432091b0599822f40e1e0d1d0432800140a96097507b483f7c116208ab04458097403ba00750246842240172004500798427c14dd025d82cb800bc093601b708504089e10e208ef0478821dc10ce02198383807960b5a01e182a5817ca03bb08b5045882224111a038880e4c125c1e9e085680ddc21dc0e120987044482234117a08b106a183d4c0cd6009d042d406e6075e03b1042e821bc05b6012680d6c363c10e5018b82a6814cc20a6087280bfc260c07e20af08094c36cc10ad00a187ef80fc407e6087107f08038401420625035e40446075e01038208811ba01e7022d00228423201d706f9042b4025610ea048d035b81af4136e0879042f800b401d6085d03438218c10aa0dd704c583f7c01de00f301a38212c11060e6b06798025411f6093b01ce8318c08ae043b023181184020603d901ef81f6414da07d3050582a240da1009584c5821d4091a06b7035e826dc10f2085f0016803ac10ba06870431821541bae0cf3036a839ac1c3e086f00778216401e6000901a38212c110603af0208811d408760103004a8282c120e086505128062c138a027d0320821c40c7e05f502e5827ca0207098b043a812340d6e06bd04db81a1c10c6085506eb833cc0daa0e6b070f821bc10b2084b0441824a4124603e70496821c4144a018b04e2823d410c90095842c81044075e085f043c8212c1106108d01ef80044073208710491817d406ea05cb056f8289410d209c5013e819041a2d002d80048217c10f203470467821d4091a086304258220c10aa0111043b8262c0cd606b7035e83f7c136e00950089804a410ba01ab006380b7c1b8600b90081808b411a60a2b052681a8411f600bf049b832cc06ca002d0502404a610ea048d0088821dc0cd606b7035e826dc1fbe098b00048217c10f2034704678218c111e08890445821540d2e0e1f0343821bc1bae0e6b036a806e4031608710503816ac0b66086704358045402fe01e100d68006c037601dd030a8317c0c820a1700e4834b4138e01290113814a410d1018b87f080e34001e018b00f28097203730111043b8262c10ea066b024681adc0d7a09b70431821540d0e0dd7036a839ac1c3e086f034b8217c119e087901a380024012a011307ef8212c1106086505058185411ea032d036581b34116a08d30526823ec03720d81010c821a4066a0313019d8080610b201d9813d80a420373084b0431821541106087704c5819ac091a0a4d047d80ebc10ca0a0b042f821c4101609f301f383504211a0f07002282ab2022708750246821dc0cd606b7035e826dc1316087904318212c11060855019b8044c021201b900ec806ac0d2e0e1f0343821bc1bae0e6b036a8080410ca08f5036581b34066a02190113821c404cb05f50107c0f9c13e50201843781a5c10ee088f044483f84025e087104358281c0b6601e100e2c076c10cd01ab84458223410ba00c70080c0b7c01590095843a8123402220877033581af40d6e098b00048217c10f208630447822241116088304468215410ae093707aa834ec10ca010101508044c037201d900e2822f411e20e6b04338275c0b6a100502dd8344410d60871036583f8403da0441042e806ac08a602df004a802b2020308750088821dc0cd6085707aa821941106085504258218c14da0937024681adc0d7a09b704c58002410be087901a38233c017e086f016e80404116a08d300e2828ac162a045301558375c0d420399021d8049c19e60fe104918089c10e2012b81f3817d20203085f043c80d1c119e048d058f80404045a108d009582172017f08750246821dc0cd606b7035e826dc1316085f04318220c111a0855070f81a1410ba0dd707358297408a608d3005f8040a02230009042f821e4068e08cf043a8123410c6084b04418215411aa0111042b829b40402020f058f80404045a0a048107c215c11aa08ef01a3821d410c6084b0441821540542031900e2821941eaa061b005d835a410cd) (ReplayFast.packedGroup 2 0xe8d01ec835bc11f605a902d2823f411fe0867022b815c411e609df02b3815e40d7a06bb031281c54165608728084c220c10aa084b0431829b410ae00d104698123414160865050c8213c008a07c900844048e111208d30441821541096086305368215c01a2088d044c80274091a0a190427823241416086504a38253c1316098304bf8111410ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d1003a404261106085504258218c1432084f05058219414da0f8b042b83ad4010600a3005c8043402460889046980344111a0899004e80a64091a08c9044780af40212) (ReplayFast.packedGroup 0 0x3ac2864109e0a0b0432829b41f160109043b8281c0e0e05ab06ab8219c0ade))))
def a21 : List (Nat × Nat) := [(15,0x3e41c20cd04c82440da013), (17,0x3841900b805b82c014009904801e00da0340180080026008), (21,0x7b03c81b40d806b835018c0c204b02480ac052), (22,0x2000fe06c030016a09903c01c407c013), (23,0x14c07c83a41c20cc05a828013208903e01b0068013), (33,0x7c83a41c20cc050026411206c0340104040013), (58,0x1f20f407083601aa0c20510280132094049022811206802a010406a013), (74,0x8003f81fa0f406c030016a09903e01e00e2013), (79,0x2500f907a03601aa0bc05002641280890340104068013), (80,0x1700ab03e41e80e906c02e016e0a104c82440fa04901c00a4040013), (95,0x28010006c035c1800b5052026410007c03c00f8060013), (99,0x4d81f20f407083601aa0ba05a82c01540a004c825011205402080e0030013), (111,0xff07c83dc0ac013), (117,0x2d411007f02080fc050013), (121,0x1b00b805b82d41320880208084026011), (128,0x13607b82d80fe03e01c00dc064016), (129,0x7b02f81700b7057825810e036), (136,0x7b02f81700b7057826410e036), (137,0x5042000fe06c034016a09904001f00f004101f00c0052013), (144,0x7483301900c5061022409a049), (145,0x14009b04d02300f907a03601aa0bd05a8280132094044810406a013), (148,0x16e0b50578220050013), (149,0x8003841bc0d8068027c132060), (191,0x7f83e41820be05a82c0132091), (197,0x170068833412208003f81a00c2013), (213,0x9b03dc16c07f02080f8052013), (214,0xb803c010007f034018409e013), (220,0xab026412e08703f8178092013), (221,0x13407c837018207c03680f0070013), (226,0x2a80d406601700b00550290124028013), (228,0x2680f905c8264082013), (236,0x17007802000fe07103601a006002f), (238,0x13405a01b4070013), (240,0x8003841b80d80668280122060), (242,0x8003f41c20d80668280122060), (256,0x2e00f005702000fe07103601a0060013), (263,0x7e83841ba0ba050826412408a), (268,0x7e83e41c20d80668280122060), (275,0x7c836014009103881b40c0013), (306,0x8003f41c20de06e83601a00ba04c8248114060)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x873035e81adc0d120683034681e840c160617062f8217417ca085700748216412d200818517824fc00bf005f064940176091a08cd02cb823540e2603f704c181af40d6e005d043c837c40682085d008383b7c01de007502644017607ee08cd046a81a340d1e085d002e821cc06a60107007a803a415e2007584b28216200bb085d07ef8222c111a097305548185c0c2a04ad02548215c10ca00ad042c80016000a0057805c8013e00ae09e28003c220c10aa084b043182864109e0a0b0432829b41f16048d042b82324000e0889044683ad411a600d1044c80a64010200a3005c8043403a6009d002780b2c057a086b073a80e8400ea005106d68219c00ba087101fb816a41d5e0e7701a080d5c10e60879035e815240d16068f02fc8020e0b9e0126802ec213c00a200d104648222c111a018d07ba820ac19de071103c6812e41c1a0fe10412821741e260df100558216410f2005f06564013e1106085504258218c14da0857050c8213c14160865075a80514021a008101288034411a60f8b04648001c00ba08710027806341d620cef04338042410ee09d304388262c10ca070903c68350c1c9a05bb0435807b41bc60245011e8207c10460165011580d7410d20d03043c818bc10e5005d843b8222411a60883042a8212c10c60a6d042b803441432084f0505821941d6a00a3044682264013a015700a2802e41f16048d000380efc171e085304308224c112e089504488222c140e070702cb8219c0246008300c0821ac073202c3015b80454172606bd009c829f41d2a01a10437821f416b20e1f034a834f410ba005d00554020e1106085504258218c1432084f05058219414da0f8b042b83ad404a2008100868048c10d608890469803440146088d044c8027405860125043b8074c028a00b90041812341192000704458050410e20a0703838219c0d7a018106d680454008a0a7d01ec821bc0772068b034a8217420c2087880a0c21dc1316048d04418215410960863050c8213c14da085704648282c10ca000704468013c1d620fcf01668219c1d1a070904e9823ec1cd606bd047e83f8414ba04568092c21dc13160883042a8212c10c60a6d042b8034411a60a19042782324141608650003801441b5a086705038274c10e2018d00f680b341a86082101f680f94048a023d0627808ac10f1012384418215410960863050c8213c14160865053683e2c10ee098b042b83ad4021a008100688234c1192000701d0801d400a20dad04338281c1c9a08710260804261f8202cc803ac222411a60883042a8212c10c60a6d042b803441432084f0505821941d6a00a3044682264013a01450003801d4034e02cb00d1821dc070a01390438806541c69007584418215410960863050c8213c14160865053683e2c10ae0eb500418028c0172010d009180204053200d104698123411920007003a821c4009e018d075883f3c10ce0d6f02da821dc06aa0f7504158041c12e6071105df401d61106085504258218c00e9) (ReplayFast.packedGroup 3 0xf04258220c10ee0e09057d816c40dc6012b06274011610be087903d08165c091a06bd0345821bc0d1a0683035b826dc001e086304258220c10aa0081043980114004e087700468262c1bae0dd5036a81b240dc602648022c21cc0b2e048d035e821e40d16086f034681a0c0d6e0fdf042f82334001e086304258220c10aa08ef00018011406a6005d015080a2c1656018900bd8219410ce086905f7829ac0b9203e701f78284a008b000f04318222c10960883042a80fec008a0a1502f9817d4131e05cd02e481b9c15de09e704348289c1b9a0909050c827a2010307a1042e8218c10aa060b030b8317c0c620081042b40176091a08cd02cb8235410c60855002e803fc020a034101a980d5c10f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2ab05928049c144e0a0b04324014610e60353047783f7c119a086304258220c10aa005101f380fbc00ba02a1014582cac0312017b04328219c10d20c7905f7402760b2e) (ReplayFast.packedGroup 0 0x28e00a205f502e7817240dce086900bd80a2c0542))))
def a22 : List (Nat × Nat) := [(2,0x13705401a009203801b80bc052011), (3,0x7c83d0132089034010406a013), (34,0x8003e41e80e106002d41600af04c81f80f003f01c00b8026011), (39,0x9402a00d003801b80bc052008), (40,0x1fe0f907a03c81e00ec074838416a0aa05082640fa07802080e0026011), (43,0x9b82a00d003801b80bc052008), (46,0x14007c83d01c20b504c81f40f004101c0080026011), (47,0x1fe0ee05802bc15404101f80dc052027), (58,0x6082c405c013), (64,0xff07c83c81e20e907302d81600af02080fc05c013), (65,0xab03fc1c20df06b01d8092013), (78,0x10007f83e41ee0f407603841a00bc05a82640f8013), (81,0x4001fe0f907b83d01e40f007603a41c20d806b03401840c005f02e016a0af055028813209204502000fa07803b01c40d8068030010407803801800b8026011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2140 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2140 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2140 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2140 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2140 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2140 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2140 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2140 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2140 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2140 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2140 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2140 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2140 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2140 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2140 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2140 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2140 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2140 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2140 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2140 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2140 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2140 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2140 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2140 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2140 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2140 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2140 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2140 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2140 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2140 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2140 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2140 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2140 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2140 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2140 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2140 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2140 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2140 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2140 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2140 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2140 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2140 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2140 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2140 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2140 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2140 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2140 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2140 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2140 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2140 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2140 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2140 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2140 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2140 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2140 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2140 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2140 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2140 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2140 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2140 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2140 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2140 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2140 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2140 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2140 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2140 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2140 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2140 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2140 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2140 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2140 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2140 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2140 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2140 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2140 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2140 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2140 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2140 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2140 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2140 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2140 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2140 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2140 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2140 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2140 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2140 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2140 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2140 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2140 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2140 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2140 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2140 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2140 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2140 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2140 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2140 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2140 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2140 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2140 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2140 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2140 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2140 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2140 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2140 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2140 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2140 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2140 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2140 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2140 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2140 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2140 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2140 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2140 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2140 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2140 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2140 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2140 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2140 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2140 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2140 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2140 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2140 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2140 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2140 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2140 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2140 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2140 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2140 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2140 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2140 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2140 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2140 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2140 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2140 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2140 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2140 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2140 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2140 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2140 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2140 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2140 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2140 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2140 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2140 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2140 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2140 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2140 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2140 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2140 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2140 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2140 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2140 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2140 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2140 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2140 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2140 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2140 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2140 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2140 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2140 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2140 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2140 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2140 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2140 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2140 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2140 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2140 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2140 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2140 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<2140 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<2140 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<2140 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<2140 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<2140 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<2140 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<2140 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<2140 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 64, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<2140 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg178 : ∀ i : Fin 64, outRef (11392+i.val)%2≠0 → outRef (11392+i.val)/2<2140 ∧ newAt (outRef (11392+i.val)/2)=(11392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg179 : ∀ i : Fin 64, outRef (11456+i.val)%2≠0 → outRef (11456+i.val)/2<2140 ∧ newAt (outRef (11456+i.val)/2)=(11456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg180 : ∀ i : Fin 64, outRef (11520+i.val)%2≠0 → outRef (11520+i.val)/2<2140 ∧ newAt (outRef (11520+i.val)/2)=(11520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg181 : ∀ i : Fin 64, outRef (11584+i.val)%2≠0 → outRef (11584+i.val)/2<2140 ∧ newAt (outRef (11584+i.val)/2)=(11584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg182 : ∀ i : Fin 64, outRef (11648+i.val)%2≠0 → outRef (11648+i.val)/2<2140 ∧ newAt (outRef (11648+i.val)/2)=(11648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg183 : ∀ i : Fin 64, outRef (11712+i.val)%2≠0 → outRef (11712+i.val)/2<2140 ∧ newAt (outRef (11712+i.val)/2)=(11712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg184 : ∀ i : Fin 64, outRef (11776+i.val)%2≠0 → outRef (11776+i.val)/2<2140 ∧ newAt (outRef (11776+i.val)/2)=(11776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg185 : ∀ i : Fin 64, outRef (11840+i.val)%2≠0 → outRef (11840+i.val)/2<2140 ∧ newAt (outRef (11840+i.val)/2)=(11840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg186 : ∀ i : Fin 64, outRef (11904+i.val)%2≠0 → outRef (11904+i.val)/2<2140 ∧ newAt (outRef (11904+i.val)/2)=(11904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg187 : ∀ i : Fin 64, outRef (11968+i.val)%2≠0 → outRef (11968+i.val)/2<2140 ∧ newAt (outRef (11968+i.val)/2)=(11968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg188 : ∀ i : Fin 64, outRef (12032+i.val)%2≠0 → outRef (12032+i.val)/2<2140 ∧ newAt (outRef (12032+i.val)/2)=(12032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg189 : ∀ i : Fin 64, outRef (12096+i.val)%2≠0 → outRef (12096+i.val)/2<2140 ∧ newAt (outRef (12096+i.val)/2)=(12096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg190 : ∀ i : Fin 64, outRef (12160+i.val)%2≠0 → outRef (12160+i.val)/2<2140 ∧ newAt (outRef (12160+i.val)/2)=(12160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg191 : ∀ i : Fin 64, outRef (12224+i.val)%2≠0 → outRef (12224+i.val)/2<2140 ∧ newAt (outRef (12224+i.val)/2)=(12224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg192 : ∀ i : Fin 64, outRef (12288+i.val)%2≠0 → outRef (12288+i.val)/2<2140 ∧ newAt (outRef (12288+i.val)/2)=(12288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg193 : ∀ i : Fin 64, outRef (12352+i.val)%2≠0 → outRef (12352+i.val)/2<2140 ∧ newAt (outRef (12352+i.val)/2)=(12352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg194 : ∀ i : Fin 64, outRef (12416+i.val)%2≠0 → outRef (12416+i.val)/2<2140 ∧ newAt (outRef (12416+i.val)/2)=(12416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg195 : ∀ i : Fin 64, outRef (12480+i.val)%2≠0 → outRef (12480+i.val)/2<2140 ∧ newAt (outRef (12480+i.val)/2)=(12480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg196 : ∀ i : Fin 64, outRef (12544+i.val)%2≠0 → outRef (12544+i.val)/2<2140 ∧ newAt (outRef (12544+i.val)/2)=(12544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg197 : ∀ i : Fin 64, outRef (12608+i.val)%2≠0 → outRef (12608+i.val)/2<2140 ∧ newAt (outRef (12608+i.val)/2)=(12608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg198 : ∀ i : Fin 64, outRef (12672+i.val)%2≠0 → outRef (12672+i.val)/2<2140 ∧ newAt (outRef (12672+i.val)/2)=(12672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg199 : ∀ i : Fin 57, outRef (12736+i.val)%2≠0 → outRef (12736+i.val)/2<2140 ∧ newAt (outRef (12736+i.val)/2)=(12736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<12793) : outRef i%2≠0 → outRef i/2<2140 ∧ newAt (outRef i/2)=i := by
  by_cases he0_100 : i<6400
  · by_cases he0_50 : i<3200
    · by_cases he0_25 : i<1600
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
            · by_cases he21_23 : i<1472
              · by_cases he21_22 : i<1408
                · have h := routePg21 ⟨i-1344,by omega⟩
                  rw [show 1344+(i-1344)=i by omega] at h
                  exact h
                · have h := routePg22 ⟨i-1408,by omega⟩
                  rw [show 1408+(i-1408)=i by omega] at h
                  exact h
              · by_cases he23_24 : i<1536
                · have h := routePg23 ⟨i-1472,by omega⟩
                  rw [show 1472+(i-1472)=i by omega] at h
                  exact h
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
      · by_cases he25_37 : i<2368
        · by_cases he25_31 : i<1984
          · by_cases he25_28 : i<1792
            · by_cases he25_26 : i<1664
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
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · by_cases he35_36 : i<2304
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
        · by_cases he37_43 : i<2752
          · by_cases he37_40 : i<2560
            · by_cases he37_38 : i<2432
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
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · by_cases he41_42 : i<2688
                · have h := routePg41 ⟨i-2624,by omega⟩
                  rw [show 2624+(i-2624)=i by omega] at h
                  exact h
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
          · by_cases he43_46 : i<2944
            · by_cases he43_44 : i<2816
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
    · by_cases he50_75 : i<4800
      · by_cases he50_62 : i<3968
        · by_cases he50_56 : i<3584
          · by_cases he50_53 : i<3392
            · by_cases he50_51 : i<3264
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
            · by_cases he53_54 : i<3456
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
          · by_cases he56_59 : i<3776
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
            · by_cases he59_60 : i<3840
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
        · by_cases he62_68 : i<4352
          · by_cases he62_65 : i<4160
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
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
          · by_cases he68_71 : i<4544
            · by_cases he68_69 : i<4416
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
            · by_cases he71_73 : i<4672
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
              · by_cases he73_74 : i<4736
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
      · by_cases he75_87 : i<5568
        · by_cases he75_81 : i<5184
          · by_cases he75_78 : i<4992
            · by_cases he75_76 : i<4864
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
          · by_cases he81_84 : i<5376
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
        · by_cases he87_93 : i<5952
          · by_cases he87_90 : i<5760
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
            · by_cases he90_91 : i<5824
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
  · by_cases he100_150 : i<9600
    · by_cases he100_125 : i<8000
      · by_cases he100_112 : i<7168
        · by_cases he100_106 : i<6784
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
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · by_cases he104_105 : i<6720
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
          · by_cases he106_109 : i<6976
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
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
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
        · by_cases he112_118 : i<7552
          · by_cases he112_115 : i<7360
            · by_cases he112_113 : i<7232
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
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · by_cases he116_117 : i<7488
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
          · by_cases he118_121 : i<7744
            · by_cases he118_119 : i<7616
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
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
      · by_cases he125_137 : i<8768
        · by_cases he125_131 : i<8384
          · by_cases he125_128 : i<8192
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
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
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
          · by_cases he131_134 : i<8576
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · by_cases he132_133 : i<8512
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · by_cases he135_136 : i<8704
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
        · by_cases he137_143 : i<9152
          · by_cases he137_140 : i<8960
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · by_cases he138_139 : i<8896
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
          · by_cases he143_146 : i<9344
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
            · by_cases he146_148 : i<9472
              · by_cases he146_147 : i<9408
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
    · by_cases he150_175 : i<11200
      · by_cases he150_162 : i<10368
        · by_cases he150_156 : i<9984
          · by_cases he150_153 : i<9792
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
          · by_cases he156_159 : i<10176
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
              · by_cases he157_158 : i<10112
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
            · by_cases he159_160 : i<10240
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
              · by_cases he160_161 : i<10304
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
        · by_cases he162_168 : i<10752
          · by_cases he162_165 : i<10560
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · by_cases he163_164 : i<10496
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
          · by_cases he168_171 : i<10944
            · by_cases he168_169 : i<10816
              · have h := routePg168 ⟨i-10752,by omega⟩
                rw [show 10752+(i-10752)=i by omega] at h
                exact h
              · by_cases he169_170 : i<10880
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
            · by_cases he171_173 : i<11072
              · by_cases he171_172 : i<11008
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h
              · by_cases he173_174 : i<11136
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h
      · by_cases he175_187 : i<11968
        · by_cases he175_181 : i<11584
          · by_cases he175_178 : i<11392
            · by_cases he175_176 : i<11264
              · have h := routePg175 ⟨i-11200,by omega⟩
                rw [show 11200+(i-11200)=i by omega] at h
                exact h
              · by_cases he176_177 : i<11328
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h
                · have h := routePg177 ⟨i-11328,by omega⟩
                  rw [show 11328+(i-11328)=i by omega] at h
                  exact h
            · by_cases he178_179 : i<11456
              · have h := routePg178 ⟨i-11392,by omega⟩
                rw [show 11392+(i-11392)=i by omega] at h
                exact h
              · by_cases he179_180 : i<11520
                · have h := routePg179 ⟨i-11456,by omega⟩
                  rw [show 11456+(i-11456)=i by omega] at h
                  exact h
                · have h := routePg180 ⟨i-11520,by omega⟩
                  rw [show 11520+(i-11520)=i by omega] at h
                  exact h
          · by_cases he181_184 : i<11776
            · by_cases he181_182 : i<11648
              · have h := routePg181 ⟨i-11584,by omega⟩
                rw [show 11584+(i-11584)=i by omega] at h
                exact h
              · by_cases he182_183 : i<11712
                · have h := routePg182 ⟨i-11648,by omega⟩
                  rw [show 11648+(i-11648)=i by omega] at h
                  exact h
                · have h := routePg183 ⟨i-11712,by omega⟩
                  rw [show 11712+(i-11712)=i by omega] at h
                  exact h
            · by_cases he184_185 : i<11840
              · have h := routePg184 ⟨i-11776,by omega⟩
                rw [show 11776+(i-11776)=i by omega] at h
                exact h
              · by_cases he185_186 : i<11904
                · have h := routePg185 ⟨i-11840,by omega⟩
                  rw [show 11840+(i-11840)=i by omega] at h
                  exact h
                · have h := routePg186 ⟨i-11904,by omega⟩
                  rw [show 11904+(i-11904)=i by omega] at h
                  exact h
        · by_cases he187_193 : i<12352
          · by_cases he187_190 : i<12160
            · by_cases he187_188 : i<12032
              · have h := routePg187 ⟨i-11968,by omega⟩
                rw [show 11968+(i-11968)=i by omega] at h
                exact h
              · by_cases he188_189 : i<12096
                · have h := routePg188 ⟨i-12032,by omega⟩
                  rw [show 12032+(i-12032)=i by omega] at h
                  exact h
                · have h := routePg189 ⟨i-12096,by omega⟩
                  rw [show 12096+(i-12096)=i by omega] at h
                  exact h
            · by_cases he190_191 : i<12224
              · have h := routePg190 ⟨i-12160,by omega⟩
                rw [show 12160+(i-12160)=i by omega] at h
                exact h
              · by_cases he191_192 : i<12288
                · have h := routePg191 ⟨i-12224,by omega⟩
                  rw [show 12224+(i-12224)=i by omega] at h
                  exact h
                · have h := routePg192 ⟨i-12288,by omega⟩
                  rw [show 12288+(i-12288)=i by omega] at h
                  exact h
          · by_cases he193_196 : i<12544
            · by_cases he193_194 : i<12416
              · have h := routePg193 ⟨i-12352,by omega⟩
                rw [show 12352+(i-12352)=i by omega] at h
                exact h
              · by_cases he194_195 : i<12480
                · have h := routePg194 ⟨i-12416,by omega⟩
                  rw [show 12416+(i-12416)=i by omega] at h
                  exact h
                · have h := routePg195 ⟨i-12480,by omega⟩
                  rw [show 12480+(i-12480)=i by omega] at h
                  exact h
            · by_cases he196_198 : i<12672
              · by_cases he196_197 : i<12608
                · have h := routePg196 ⟨i-12544,by omega⟩
                  rw [show 12544+(i-12544)=i by omega] at h
                  exact h
                · have h := routePg197 ⟨i-12608,by omega⟩
                  rw [show 12608+(i-12608)=i by omega] at h
                  exact h
              · by_cases he198_199 : i<12736
                · have h := routePg198 ⟨i-12672,by omega⟩
                  rw [show 12672+(i-12672)=i by omega] at h
                  exact h
                · have h := routePg199 ⟨i-12736,by omega⟩
                  rw [show 12736+(i-12736)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<12793 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<12793 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<12793 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<12793 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<12793 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<12793 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<12793 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<12793 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<12793 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<12793 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<12793 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<12793 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<12793 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<12793 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<12793 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<12793 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<12793 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<12793 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<12793 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<12793 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<12793 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<12793 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<12793 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<12793 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<12793 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<12793 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<12793 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<12793 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<12793 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<12793 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<12793 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<12793 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<12793 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 28, newAt (2112+i.val)<12793 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2140) : newAt i<12793 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
