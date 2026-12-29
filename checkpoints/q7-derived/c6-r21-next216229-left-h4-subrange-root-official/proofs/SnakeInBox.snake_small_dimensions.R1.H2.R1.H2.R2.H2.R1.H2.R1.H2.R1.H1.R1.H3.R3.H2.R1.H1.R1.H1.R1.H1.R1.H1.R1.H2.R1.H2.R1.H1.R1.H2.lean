import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2204d0e33f50f621ca5441cf0c731d6c74694d64cc43b070a439d0e0437e5430e38cb30e403ae0e7ccf8104c41233d8cf033b81bf0700c6a0728249339e4cb33b40f133d4ce133801403370cdb04fccda2ffcaba2ba40e903aa4c801507c302c00ae02b479f02a80d210b040c0014030 else 0x59c04475f8566f965a57a95be55595203350c783270d697e85f482b95f757d55f524dd03d40f6055567d93f805c01740bf586c0bd586a57895b655395190642cb8bfd2fb54672bb92de3f40fcf5184fe83f9caed4b612d52bc0fce4f4cfe24b1138a38cd1e6387d2bf9514cbe201880a) else (if page < 3 then 0x3040c1565b0c0c3060c1a64719096de4b006464afa645daa12bf5aa06421b126441a9c622d86f6219a1761b9a1196b88e46b99a0f682da976805a006a6565020ad68c972a59895c655757a076b1df876e1de47d41c399a166825a11444515618984e97265970f0c3d10f317e511497e4 else 0x979a5d5973a59c9602575956e54e4dad3654d7d35a6ba5aef718127c4c3dab94be53036ab5d9c4c35ab870f93096acdd5468cd2364961a3148d5d744959a3070b9a2d68b1d51630901840ed92d405d034649e4d23584ec43b1a5e4974e5cc966a573956654c2edd9562f44bca2f10bbf)) else (if page < 6 then (if page < 5 then 0x7e09f817e015635619c025599df955f5bf655a157f6fe15847001df6984e61298125ed974259e95de55d9541b6550fd43c50e54796df147a72f54886e09cb79846603979e5d6973e59d95da55c953d3f4500d3fd4fe9b49725d41a6d1de204f11b176c69b16787d3e17211d58980a5eb else 0x82120833092128849e07d2b8e12b24a092924ac93b24c612c83220c2830610884120be20c08b77e448ba841c8b47e35f8c840df8b83720c983147801e087f77cec7fa1fe60c61fd1f377cd855615645618216044817605c81043df11d5f8711cdf857e1047811de05e11da05b8168472) else (if page < 7 then 0x82d519846d5199468126183610d2455627f455115389ed15289e22778158f883e98f8c3e5104c412e06f81aa20c81a504981b60677eb0da13708da336a4eec3b98ee988161ee3348ccf3344d3e34f4d437e5cd3c35062047e54d408801f9487fcbd9308cc228218c263094c2181fe07e else 0x7d256407d2231658fdf478c4631085f14f8539d4e05379593861e18986295928af1449513549a524d49d85b149785a22588aae254528216e89661698ab62558b4e2578aa93754dcd3724ec13af84d613384e213b84d213a888a1378a2a2a64a512a44a752964a7129a844610f8452116))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x660e093824a0968d7e099824605763b58d963698e0650193f81e993c81d207781c603f60c983d60da051603980d603238760263805c2970b5c397155c4a3638c623148c4e34a8d1e3468c3a30d8c323488d0d656595d69d5a89f9d8d256a17e723458d1231557cd63d591163c7d2963b else 0x85c5b94902641f6cb9b2b6d6a3998e71b5c8fc239b8fbdb066b5dad56bda1416be5afd8501af76bee13e850e3676be213f8da61428d99a8969d1a8269d5a7b69ddabf847611c8469ac88d5d9e867d59ea67c1a3c838da3f838a32a839da41838232883999c78f6d9c48f623d7661e09a) else (if page < 11 then 0x74662718f263cb8f1e45f89ce2708f224608f2a45e729e3bb7321ccc8975cd2898e3be897e3ba91662618ef247871d9c4371b222a71c22308dc622888b236d88ba36f70ca17f6f7dbc76f35bca7029c077046194865a1976dbdb686db9b6c6e39b9585d1b8f8ed63b790223b385d9b91 else 0x8bd5ef38bea442921e2fb910e2fe9225ecb7b19ec37b09ec17b01ed18baa2ee8bbe43b7b522ed8bca43e8b71e8179f1e7979ede897a39e8c7a41e957a3de96785de1278b5e318b66424764dd927695da976b62b290322b076c62b69039d687599d808a5dd898a563f57535d22745dd1f)) else (if page < 14 then (if page < 13 then 0x72c645d713a4406f8a4386dd24266cda4116b7a4026a4e3e767fe3d5667a3bf65a23ae63ce390613237d5f4572d8d0965f8c2d5fa8bd14fd8ba14554dee2a54abe289470e275437224e3eca21887f8cd88604be0255610120e20bb1e1c5810f89fb09852616985e61998726347b89eea else 0xb502d30b442d00b3c2ce5c882cc0b6c2ca0b202c70b182c40b682c00b645750af5a04643169358bd56f55a547f51cd2f548b122140b901b4030ff83f24fc53f04ea5395ce503868de33788ddd3754d291f587d511a842092edee692e9ece92b5e8692ae49d9269d979241d6b74ba481) else (if page < 15 then 0x23e08f723d08f023bc8ee25488e323848d923588cf23249512311dbc1ca5cef1ca1bac1c9c72567707241c887215c8c7201cbd4cb1c7871c464071a3e8071836ec7171cb894f1c4c53c14e853914d453114bc528149451f15f450e14304fb13e84f113a457c13744d515ec47f0b55ce7 else 0x45ed17845cd17045ad1644589160457d15e4564f683d90f623d4cf513d40f4d3d20f463eb4f423cfcf383cccd7f35f0d7a35c8d7135c0d6b35a8d69357cd5c3558d513531ead7738c6273d4c606f5cc5c316cc5a63a4c593161724315d5d831a14ef31551b33148fa231388ff23f08fb)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x67399ca63318ca63258c162ed8b8608581e607581a6055813603d6d95b596d55b516ca5b1d6c15af16aa7b1ddf0573dd245729bd8570da8857019fa63a95b761155b25c9d5ad53154c052f94bb52d14b152b14a752994f9528d28a4a212854a0127e49dd27649d52744a9927349c9180 else 0x42a0c9c0d54f263264f2e3c74f1a32ac0b532880b3325c0b23250c4d313040e2ba884f1e8c34f2ae479e6c813e52c0d3d90b047110d9835102742cd0af02bb0470119045010f02d00af025408c319c72d05640c29a4268e9a2ddba7385cd96e7db9c6e6da5f6975a5669419d867599d1) else (if page < 19 then 0x82a60ab829e0a67cc80017cb9f9a7e49f907e21f867e0df427cf1f3a7be9f9b7e4df8a7cfdf347c4114b670914a755989e6001c8134d4d3370e163470a1d5b721dc4170bd7f56c515b056a0ac147cd40f47c53d24f410ff3c893d643f4ded3ee4dce727142142f03580d50ca442dc356 else 0x87aa1e991ea45b91621e7912e3e38e26420907a38a8f8641c8c0e2938b7a2928b4a2918a122838b46282823e08e887608c894608d80f20538b8a04c87f204987e204b89aa1f3812a24787ca242891624188fdf437d05f4087be1e387860658192061859e165818a10b801a2d585d616d)) else (if page < 22 then (if page < 21 then 0x3e4456664383d915391a87ec5ea20cb601224812d0368077b002c00d3e9d1d11d7201488e98770049d9a73f94384b760ce0a1600731ec88837360164a1870936f4f9e07451d58a162888f9a286923248a914a3a091f645091d638f8926479884e2158d6a2148d6645791561fa8cb61cf else 0xa18daf2495f1f7b115436edc8db806602415d1cea73e9d047d88d921595d077c7972079d1e9c3655e84707c93a0ce530e2d7184d85e083c407501e7d6d4cd018c55b47bcf1241a01d879a5f6380716e26c858f52ecd1834619fb3154df50159d18c15a1d2b245c33d0cf8cb986b4cb8) else (if page < 23 then 0x99ca66c99a6664998265e994e63b7b958f82c6c56c0e31f674fac3a90a1da1477e1d7298a0d1024655e569f585b0c5d525726c8dc1c6cd977d5dd131d1dd035bcd4d836193314cc171b1589d282cb11959a15bc9748cb3081015bd468e1cd60e9b6b07103060c315e1753d1964179187 else 0xbe0100042965d4c9537942850a032d8cd43231c8a0f84ad32b48ad0312cc4a31248c02ad8ab52ad047e11f47101c3c04603882ba7359d2d7055c31705dc1670d1c224f2d3ca4f24dc9371d59b56755a5568d5a76c29b0b612e68d9a3268899fe67e99f667b99ea67999e267699d2673))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x31c83c172f85204cf8fcd5b303bf0e180c6796de764d0595803203b30eec3bc462c367000987272940cb038159f9a24c534cb40133e8cc4130f4c3b30e8c3930e0c3230c429f0a7829b0a5c2930a4028a0094022007801d006401700580143c20c833200c8131f97c50c2030a0c482f3 else 0x73916b215bc0e50141ff412c44f586fcfdc234892d235d34f46b51ae8739ff00de9a6d0e99ca1239c51e32c80d15c144a1013803b03700d70359707145c27f12d052712cd7015c405084b840087d10ff214b56ae2499a60608d32a64b80e46731918676533f0110045038dc547a5c8d1) else (if page < 27 then 0x61ec4b509f9f114cd8d654db44ec6b5a1d83598fef3ce8fcb1504f6122154257db50122510feb204dcf609ec91b3f6212968191db73a134031e4763366d05a00fdc194cbce2f1d44f8d8729a764545abc247dce3002891390412b34d90dd200e1955379442e4160de400f02a11d04caf else 0x5b3cb9e5ae4b8e5b9cba66148b911460943479053613805524034d68736dcf335356e425203d402d849f12f51c5013c36c4aecbe170604ce1d404fd14ac4fc2330fdb876d322768475d4cf4e2e129cfd933061d41469cec418532e12c84cf3f48edc24c12b412c04ee3d0d6e31391458)) else (if page < 30 then (if page < 29 then 0xdc38a2d88b612e9cb6079b1cda14f448a4da4b480e8d2d7695df1a7c654c72d5cbb14a316d75198f9557fdf6c2eb5348123004c4ceda7374518cd0bfc4a27401cff61599ee013455513dc0e87da50ed4cf1f6b13d933513e04bc42a803e1220f5a2d404fe4da12b63f688c133a4b0a else 0x1368b122d9119a5b74b147a6569c2d990b00e10b815c20b6b12b80c30bf8b172c683c07388497746193b2da4b5903980ed0374b562e718c32d28b0b72a42e00a0449312918bd14e0b7c2ddde5814290af12b5a662d8c48f4a2c4901238b783e716c5762d6b75ac14352c3cb3312b0b7d) else (if page < 31 then 0x4ac906903340cc23a9ced2c90b855ab0b734b44b497c6cb7613bd2d2359d26f24d0492124449909f4b7413605067da8b272ca9c7903640d815c0b952d956d17c5c8e92e69d1b1401a675ab51b701084877c604862dc96d003696f65b997132459e5924544db141c8c26e903c813644ff else (if page < 32 then 0x23e84d403840ce3ece1bc82e57045bac4a0036c3b7122c94e5c0d7002c64dd32c756ce012cb7e1234fa152914c82d15a4b6929e500df8b6e6861d0b2de4baf12940e72dec4ca23b16dc14048eb12e856e24384b812ac54a4614cb0076df2c5ad849a696cc4723890474a608d324048d8 else 0x9cc4b467cb4b7512e404a4a4c4c84e00b1e73744c9))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x9fd14609fd130601627f46b927f46dc67f447e60072cc07566fd91c59fd04b50d4c54f46244f9242dfcb1295d358bf4fa07f0518b366cb7148a09610125d821538b6675d8f195d005060c080e5154090c3168001257c0dc12504fc43984b875b8f8d5d3c4ca78444ff12e44c912f04bb else 0x594c4bd0cbc4b723ba7f49fd07906b8a7f451742e023b4d985e042b24e0dd919fd1fd012cdda1033c4cf332005b9fd05169fd27f49fd1a759fd1f6b03367f49fd0c2850adc3423710095d21f2c239c48632a175314600dd9fd27f400267f43429e1b160919c2e7c27923ed0980d21304) else (if page < 3 then 0x53151983fe83274dd94499fd05360cd1e129fd27f49fd1c2b65d9d7e9fd0ba49fd177912ac8159fd176f1dc881d329d548595c0119fd27f41d845174ea22ae2101f5337545329fd08059fd078f9fd20b80bf49559fd12ce72a4bb514227f49fd27f45d548e49fd145e131e0bf7f0d3c4 else 0x9fd027c9fd27f42e6a7f49fd27f49fd27f448fa7f403388e902167f49fd27f49fd27f49fd08fc335e7f4437a7f49fd04aa5d344da12453980c049469fd27f4764a7f49fd093223c27f40a782739fd0ce44e827f49fd27f49fd075f32b27f49fd27f40f6a0635cea7f4784cb945dc5ae5)) else (if page < 6 then (if page < 5 then 0x9fd27f49fd1f0902e830414767f49fd27f432adefe012c0b983f4e369fd04e59fd1cab0c0e7f49fd149e2fd27f446f27f49fd11b877f11c29fd27f49fd16739fd27f49fd27f49fd27f49fd27f49fd27f4806e7f49fd02fc037e7f4806a7f49fd0b907ac27f47cae7f49fd27f49fd078d else 0x12913be6310ba24de27f49fd15359fd27f49fd27f49fd27f49fd27f49fd13779fd27f4543d3867d367f49fd27f49fd27f49fd27f447fe7f49fd1dbf70bc4b165427f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f45b193794ed14540cf27f49fd0b819fd27f49fd27f4) else (if page < 7 then 0x9fd090f67067f49fd0b871d767f40e49f4c2454b859fd0fa19fd27f49fd009a48b67f49fd18c69fd19249fd20d19fd27f49fd27f49fd0e189fd27f49fd175836867f49fd27f42fda7f44d0000f65d04a69fd13c97bf44ae9fd27f49fd27f49fd1a259fd27f49fd053e7c1a7f49fd27f4 else 0x9fd27f49fd201d54dda5754644f59fd0b8251667f49fd27f49fd27f434367f49fd27f44e9e7f4236a7f44f19f472ce9f464b3e0d5879e7f49fd15369fd27f49fd27f466ee7f42420937831892b9fd27f49fd22689fd27f49fd27f49fd07600b7a0b49fd141c9fd27f49fd139447cd943))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x9fd27f49fd12df0cc27f49fd0ba7344e7f40c003262e54ba39fd0bd49fd0b9b9fd1b129fd11fb89fcaf19fd0bf19fd20a79fd1fa69fd27f49fd27f49fd27f49fd27f49fd10969fd27f440ae7f49fd27f49fd27f432aa7f49fd27f49fd1afb9fd27f49fd27f49fd27f49fd04fd7f7e7f4 else 0x476e7f49fd19d79fd02840728b8f2cca7f401051cc9fd15b39fd27f49fd27f49fd27f49fd27f4151a7f49fd27f4240a7f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd04fe9fd27f49fd27f49fd1d9865de7f49fd27f49fd1cd69fd13089fd27f49fd00999fd27f49fd27f4) else (if page < 11 then 0x9fd139d9fd27f49fd16ae1365fa89fd0b889fd12c49fd27f43dce7f42cce7f49fd27f49fd27f49fd27f49fd27f446e4bd82e74b2d6494db674ee7f456d635f9fd0b4a9fd071e2d527f44e8a7f49fd27f49fd27f47d580e04ee91c80f3da7825614da9fd27f463367f49fd1a770d0d48a else 0x9fd00519fd27f41c7e7f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd04840c95e109fd13926bb93349fd27f49fd27f44ca5a509fd1a4f9fd1bb89fd27f49fd27f40d627f4514e7f49fd27f49fd27f44bc27f41cd67f49fd27f44070485525027f9fd27f49fd0b6d)) else (if page < 14 then (if page < 13 then 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f412827f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f44e727f49fd27f446b67f49fd27f49fd00a79fd27f4 else 0x9fd27f409de7f49fd27f49fd27f49fd27f42e4e7f412547d69fd27f49fd27f49fd27f40ca67f49fd27f49fd1c3732627f49fd10270f420d065d67f447bd48b12627f49fd27f49fd27f49fd27f49fd18809fd27f49fd27f49fd27f49fd27f49fd03b09fd27f49fd27f49fd27f49fd27f4) else (if page < 15 then 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd04af9fd27f49fd27f4 else 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4 else 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4) else (if page < 19 then 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4 else 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4)) else (if page < 22 then (if page < 21 then 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4 else 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4) else (if page < 23 then 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4 else 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4 else 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4) else (if page < 27 then 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4 else 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4)) else (if page < 30 then (if page < 29 then 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4 else 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4) else (if page < 31 then 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4 else (if page < 32 then 0x9fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f49fd27f4 else 0x12f19fd27f49fd27f401227f49fd27f49fd27f49fd27f4))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0xee03f01b805fb80fc06e027ee037019809fb80fc06e033fc06e03300bcd42533403a00f007003501900900293405a01d007803801a80c80493405a01d007803801a80c80293405a01d007803801a809002933093ccc2136a0b301a80ce640b203900e806c033011004acc076035019f301b80d4067d80dc06a0339784a65c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003abc0de02f013d780bc04e00fde02f013803f780fc05e027af01780ac04ff80bc0560279401a007003001480980480089402a007003001480980480089402a00d003801800a404c0249402a00d003801800a4048008a903480a401352069014809e4e109a905380a404f26053019806c02e013808800d4e037017809e9c06e029013e701b80a404fb80a404e007a701780a404f9c05e029013de029013801f701780a404f4206102080870810404201dc2041010807e2c09601b0078030017009001a2c09602b0078030017009001a2a1098a02500a801c00c00540240049502a80d402b2a05500a80165406a015002d501a805400b5406a01d00ad500e805400b0e047013803c010007802800d1e04f017803e780bc03e00f840220090018008002400c00484022009002800c0040012004,0xf680f3a0f0c0ede0eb00e830e6d0e090da50d410cdd0cc70cb10c820c1e0bef0bc10b940b7e0b1a0ab60a5209ee098a095b092c08fe08d008a10874081007ac074806e406b506860670064105dd05ae057f0551052404f504c7049a046d043e041003e2037e031a030402a002710242021301e501b70189012500f600c800640000) else (0x17c09e04b023d1027811c01f9e051027812e8813c096047a685069a137a684d69a12fa684a6980cc03601700a004d0250032980cc036017009a04a0220032980cc03601700a004d02200328813408a00dcf065813c0974409e04d025d2819406a02d01380960420056581ac09a04bcb0278134097ac09e04d025d1c21f46063019809c048023810800d4606301980ac048023810800d8e04f023801f3815c09e047a28456880c403201300900450210012880c4032015009004502100131409a045002e2815409a045aa04d02280172815409a045a084de82135a084be82129a0030010004101f00f0070030a0030010004101e00e0060020c102080fc0430407e031010e082fc08203ffe03f017807efc0fe03f01bdf80fc06e02ffe03f01b80befc0fe04101fdf810407e02ffe04101f80be080fc05e01fbf02080fc06ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b017c101f80ec06f7207902080e7c8104072029f204101c80d7c80e406e029f204101c80de6e1299b02d80ec03e01c00dc0640269b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016,0xd2d0cff0cd10ca20c740c5e0c480c320c1c0c060ba20b3e0ada0aac0a7d0a4f09eb09bc098d095f094908e5088108520824080e07aa0746071706e806ba068c06760660064a063405d0056c053d050f04e004b204830454042603f703c8039a036c033d030f02e102b302850257022901fa01cc019e01700142012c00c800640000)) else (if page < 3 then (0x7081840a2021e10308164043c206102c8147081640a2021e10308174043c206102f80877c0fe05f027ff02f815c09fbe07f030817ff81840be01fdf030817c09f840be04f00fff030817c09fbe06102f815f0817c0ae01ffe06102f815f0817c0ae04ffe06102f816f0817c0b604fc205f02d815f740fa05d026fd02e815409bf40c205d026fd03081740ab840ba055026e102e816c0ab590a3d601b006002c81580a804800c6c81e40c2059d903c81640abe40c205902af903081640afe40b205702ae102c815c0abe40ee05902bd581ac07602f01600ae0520235581ac07602f01600ae05200b7702f815c08f550a6d542835509ad5425f5406a01d00b805802a81480895406a01700b005502901100295406a01d00b805802a81480295406a01d00b005502901100295406a01d00b805802a8110029aa0550228056a40d203901680ac053021004b9815c0aa053b605702a814ea2145a803400e00510270130090010a803400e00600288138090010d1030814409b840a204f026d3c29b4f0a0d3819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e04600767817c09e04bbe04f025803f7817c09e04b,0xdc30d940d650d360d080cd90caa0c7b0c4d0c1e0bf00bc10b930b650b360b080ada0aac0a7e0a500a2209f309c509970969093b090d08f7089308640835080707d907ab077d074f06eb068706590643062d06170601059d053904d50471040d03de037a034c031e030802a40240021101e301cd01b7015300ef008b005c002e0000) else (0xbc8556f214fbc8536f2141bc84def2135bc84bef2129bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f20750348167c81dc0ea059f207703a81a6ec0f603f01dc0e406602b00dbdc0f207701bfb81e40ee057f207702b80dfc81dc0ce037f2077033815fdc0fe07903bff03c81dc06ffc0f207702bff03c81dc0cfe40ee07301bf903b81cc0affc0f2077039fa81f40ea055fa07502a80d7d40f207501afa81e40ea055f207502a80d7d40fa07903afd03c81d406bf40f207502afd03c81d40cbf40ea07302af903a81cc0abf40f2075039db81dc07e03801bc0d40660277781bc09e02fef03f81bc05fde07f037813ff81bc09e02ffe06f03580bff81bc0d604fb48426d00e803801a40cc06402400a3c81a40ca029f206903380a6c2155b0853ec214db08506c2135b084bec2129b002000c205e02e01600a0020b0038010006102f01700b0050b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020,0xcc80cb20c9c0c860c700c5a0c440c2e0c180bb40b500aec0a880a5a0a2c09fe099a096b093c090e08e008b208830855082707f907cb079d076f0740071206e306b406860657062905fb05cd059f0571054304df04b004810452042403f603c803b2034e032002f202dc02c602b0029a0284026e025801f40190012c00c800640000))) else (if page < 6 then (if page < 5 then (0x33c12208f043d7824411e0879f048823c10f0207903081060208103e81060208103e8186040fa061020c0410207d03cc081f40f20418103e81e40c30207f0308106040fe079020c081fc0f20618103f81f40830207f03e8186040fe07d03cdfc2fb7f0bcdfc2c37f0abdfc29b7f0a0dfc26b7f097dfc2537e07f02000fe07a03b01b80bd7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfc0ee05f01fff03b81bc0bffc0f605f01fff81fc0f606ffe07b03b80fff81ec0ee05ffe07b03b81befa179be8586fa155be853efa14dbe8506fa135be84befa129be02000fa07a03a01b00b803cbe03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfd03e81d40bbfa07d03a81b7e81ec0ea03dfa07b03a8177f41f607d03dde81f407e03d81c80d405a01d7f03d81ac0b7fc0f607302dfd03d81ac0b7f607f03e81eff81f40f603bfe07d03d81aff81f40f6073bc8586f2157,0xb9e0b6f0b400b110ae20ab20a820a530a2309f409c5099609670938090908da08ab0895087f08690853083d0827081107fb07e50781071d06b90655062705f905cb059c056e0540051204fc04e604d004ba04a4048e04780462044c03e80384032002bc028d025e0230020201d3016f0141011300e500b60088005a002c00160000) else (0x70828413e091c1050827c1234209f04c80878414209f04ce0828413e099a104f8264123bc0be050027c12c08e00f6082e4142099b8050026412c09404400636014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c02801320940440063641720a104cec82e4132095d9050826412b720a104c82576417209904bdc8284132097d904c825c12bac0b604f025c12408600b6b825c10e017d705b825c10fae09904b805f5c16e09904bcc825c10e017d704c825c10f6e09904b821f5c13e09904bcf826412e087f506a82d412bb20d504c8256e416a09904aea02701300950490210029a80b404e025412408400a6a825410a015d505a825410baa09904a8056d413209500aea82d41320959904a821402baa09904a8216d4132095042d8028012208e0460220021a00b004882381180880086802c01400910460220021a20b1050824744142091046e8828412208fb1050824411f4209104782373815c09e047822810c00ecf047821c01f9e0af047821e7c11e087007e7827c11e087af04f823c10f9e091047803ebc12208f007e782bc12208f9f048823c01f9e09f048823ebc13e091047c8823c10e00f,0xdbb0d8c0d5d0d2e0cff0cd00ca10c4b0c1c0bc60b700b1a0ac40a6e0a3f0a1009e109b209830954092508cf08a008710842081307e407b507860757072806f906ca069b064505ef05c0059105620533050404d504a60477042103cb03750346031702e802b9028a0234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0xf405e02e016a0b20520252f01700b50590290128034f405e02e016a0b205200d3d01780b50590290128034f405e02e016a0a404a00d2d416609501afa82d4166095f205d02d01660a204900caec16e0b3019f982ec16e0b3f305a82cc067760b505980cfcc1760b5059db82d4166033f305b82d4167760b705a82cfb817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eef057823c05f7e0af04780bfbc17e0af047f782bc14e08fef05f82bc14f7e0af053823ebc15608f017f782bc15608faf055829c11fd00b805802a414c0a40445c02c01520a60520220051d00b805802a414c0a40147402c01520a60520220051d00b805802a41480880147482e4152029e90548294053d20a905380a7a41720a9053f482a414e0a5e605b02b81500a7051009b9816c0a8053828810c026e605b02b814e0a2043009adc14e087013d7829c10e027b7057829c04f6e0af053821ea414e087013db82a414e027e705b82a414f6e0a9053821ebc1520a7013f382bc1520a7af054829c10f6e0af054829f801800a104f0270120020e10508244043820a10488087841820a1048f08284132021c1050826404342099048808784142099048e08284132091,0xecc0e760e200dca0d740d1e0cef0cc00c6a0c3b0c0c0bdd0bae0b7f0b500b210af20a9c0a4609f0099a0944091508e608b708880859082a07fb07cc079d074706f1069b064505ef05c0059105620533050404ae0458040203d303a403750346031702e802b9028a025b022c01fd01ce01780149011a00eb00bc008d005e002f0000) else (0x3941920c5042ea832418a045d5064831410bca0d50648317341920c5022e6832418a085e5066832418baa0cd0648316000c105f02f01700b00504001820be05e02e016004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820b9020c041820b9050c041820bd050c041820bf050e082fc17204180830417e0b9c005f82e816c0ae04f00fbf81800bf05d02d813c03eff05f82bc07f7e0af04f80fffc17e0b701fff82fc16e09fbf05b82bc07f7e0b7057827ffc17e0bb057ff82fc1760b7bf05d82dc15ffe0c105f80fffc1820bf04fff830417e0afc105f82bc13ffe0c105f82df0417e0b7057ff830417e0bbc105f82ec15f820bf05d82dfe01800b905b02d0150038f806002e416c0a804c00e3e01800b905a02a0130038f905c8264073820b904c80e7041720a904cdc82d4152099c105c82d4133f20b905b8266e416e0a904ce082e416e099c105c82dc153720b705a8267041720b705ae082fc1720b7be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbd817c0b7059029812c036bf05b829c12f6e0b3053825efc16e0b304bdf82e416e097,0xe3a0e0b0ddc0dad0d7e0d4f0d200cf10cc20c6b0c140bbd0b660b0f0adf0aaf0a7f0a4f0a2009f0099a0944091508e608b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605a0054a04f404c5049604670438040903da03ab037c034d031e02ef02c0026a021401be0168011200bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x688324122051f10688324123c20d10648247c41a20cd048f8834419a0c9f1068833c123a20cf0648247b81bc0d0067832818c08eee06f034019e0ca063013b781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067831811c04eef067823c09fbe0cf047813fbc1be0cf047e7831c11e04fef067831c11fde0cf065823f3c1960c7047f603701a00cd0650310119d80d0066832818808c0267603701a00cd0650230099d80dc068033418808c0266e833419608deb06d832c097d60cf065812f6c19e0cb025f5836c19e0cbcf066832c097d60cf066832f601a00c90630310110048e8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123a01b00d00648310110048e906c8344193d20d90648317a41a20c9062ec83441920c5e906c832418fd20d1064831f641a20c9063f4832418e0c5d9064831c18ba20c90638317641ae0c9063e8833c1920c7e6067032018e0c2043011b981ac0c8063830810c046c9063821c08fae0c9063811f5c1920c7043f3835c1920c7cf064831c08f9e0c9063821f9c19e0c9063eb833c1920c7d906a832418bc80d406603141840840226a831410a045e506a831408b9a0c504281175419a0c5042e4831410a045,0xe570e280df90dca0d9b0d6c0d3d0d0e0cb80c620c0c0bb60b600b310b020ad30aa40a750a460a1709c1096b091508bf089008610832080307d407a50776072006ca0674061e05c80599056a053b050c04dd04ae047f0450042103f203c30394033e02e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (0x1c20df067827f841be0d702fff83841be0d7ff070837c1b7f80e006e836819809c02e7e03741b40d406602700b9fa0dd0668177f41ba0d5066fe83841ba0cde106e83540bbfa0e106e8357f41ba0db066fe83741b60d5fa06f03701b60d2065016be01c00d906b0350190058f807003641ac0d404c01636419209902cfc8364192099e106c82640b3c20d90648167841b20c904cec8354132059d906a83240b3b20d50648267841b20d504cf083641aa0c9d906b82640b3b20d70648267841b20d7064ec835c1aa099d906b8354193ec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b03781ae0d206302580adae0c704b815fdc1ae0c704bef835c18e097d7069831c12fbe0d7069815fdc1b20d7063ee03601aa0d206202500a9e80dc06c03541a409402a7a03601aa0d206202500a9e80dc06c035418809402a6a831412a055f506a831412bba0d504a8157741aa0c504afa83641aa0c5f506a834c12baa0d30628157541a60c504afa83541a60c5dd06a834c12bb60d7069814fcc1b60d5069eb83541a6053f306b83541a7b60d706a834fc41a2091028f883841a2091,0xe090dda0dab0d7c0d4d0cf70ca10c720c430c140be50bb60b870b580b020aac0a560a2709f809c9099a096b093c090d08de08af08800851082207f307c40795073f06e90693063d05e7059105620533050404d504a60477042103cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x2000f107603a01a00b00384041e20e9058c041e20e9068c041e20ed068f883b41d20d18083c41da0e98083c41de0b1f107783a4163e20ef0748346020f107783a7c41de0ed068f883bc1da0e9fe07783a81cc0ce05701bbfc1de0e7067f883bc15e06ff1077833c0dfe20ef06782bffc1e20ef037ff83c41de0afff07883bc19fe20ef07382bfc41de0e7067ff83c41de0e7f107783ac15fe20ef075833ffc1e20ef075fd03b81d80eb06502a80d5f00e907303901900a80347883a4192069f10748324153f20f107481a7e41e20e9054fc83c41d20c9e90728324153e20e907282a7c41d20e5064f883a41ce0a9f1074839c193ec0ee074039c18c0a60334001c20de06e03601a00a08003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06c03401400608003841b80d806802800c10107082840c3c20d90508186020e106c8186020e106c8286020e106e8286020e106f8287f81c00df06d035819c05ee006f83681ac0ce04f017bf81c00df06d035813c05efe070037c1b40ce04f017bfc1be09f02fff837c1ae05fff06f835c13fbe0d7067817ffc1be0d7067ff837c1b60cfff06f836c1afbe0db06b833ffc1c20df04ff0837c19e05f,0xdf20d9b0d6b0d3b0d0b0cdc0cac0c7c0c4d0c1e0bee0bbf0b900b3a0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d70881082b07fc07cd079e076f0740071106e206b30684065505ff05a8055104fb04a4044d041d03ee03be038e035e032e02d80282022c01d601a701780149011a00eb00bc008d005e002f0000) else (0x4041e20e1060c041fa0f1040c041fa0f1060c041fa0f1070c041fa0f9078c041fe0f1060c041fe0f1070c041fe0fd060c041fe0fd078c001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fbfc1de0bf03fff83bc1be0bfff07b83bc17ffe0fb07782fffc1f60ef06fc041fe0bf03fc041fe0df05fc041fe0f705fc041fe0f706fc001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0dd05e81f7f41ea0dd03ec041fa0bd03ec041fa0dd03ec041fa0f503efe83ec1ba07d8083f41f607dfe07e03ec1e40ea06d01ebf81f60f2075036817407aff07d836c0f7fe0fb07981effc1f60f305dff83ec1e60dbfe07c03dc1e40e606b01dbf81f00f7079039816c076f706b82dc0effe0f705b81dffc1ee0d703bff83dc1ae0b7ff07b839c1afee0f306b82dffc1ee0f303bff83dc1e60b7ff07b83cc1aff80f807a83c81c80d403a7e03e01ea0f207202d00e9fa0f505a81d7f41ea0d505afe83e41ea075f5079835416bfa0f50798357e81ec0f407983481640728003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee0760340160070,0xf0f0edf0eaf0e7f0e4f0e1f0def0dbf0d8f0d5f0d080cb10c5a0c030bac0b560b270af80ac90a9a0a6b0a3b0a0b09db09ab095408fd08a6085007f907ca079b076b073b070b06dc06ac0656060005d105a20573054404ee04980469043a040b03dc03ad037e034f032002f1029b0245021601e701b80189015a010400ad00570000))) else (if page < 14 then (if page < 13 then (0x3de06ef483a3d2068f08383c2060ef837bbe05eee8373ba05cec8363b2058eb835bae056ea8353aa054e9834ba6052e88343a2050e7833b9e04ee683339a04ce5832b9604ae481238e0c6e3811b8a0c4e28113820c0e081037e0bedf80fb72038db82db6e036da82d36a034d982cb66032d782bb5e02ed482a34e0a6d3809b420a0d0808332018cb825b2e016ca82532a014c880431e00ec48223fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a03401980cb065032018e0c44041fc0fc07c03801800808083c4182081,0x1126111010fa10e410ce10b810a2108c10761060104a1034101e10080ff20fdc0fc60fb00f9a0f840f6e0f580f420f2c0f160f000eea0ed40ebe0ea80e920e7c0e660e500e3a0e240e0e0df80de20dcc0db60da00d8a0d740d5e0d480d320d1c0d060cf00cda0cc40cae0c980c820c6c0c560a5f0867066f0477027f008700300000) else (0xf0038002f800c000bd602b002f500a800bce027002f3009800bc804581232009000bc3005e001000176c036005da00d00175c02e005d400a00174600b9800c002e4c0172008b008480040017fa0d706a81f40ae055fd06b833c0fa057027fe838418e07d030811ff41be0c503e817c08bfa0ef06081f40de041ff07083040fe061020fe838417e07d03080fff419e0bf03e813c07ffa0d305b81f40a6037fd06782d40fa04f01afe832c16a07d02580d7f41c20af03e818405ffa0cf05781f409e02ffd06582bc0fa04b017fe830415e07d02080bff416a0af03e80d405f9e0b5057813c06a02ffd05982bc0fa033017fe834c15207d02980a7f41820a903e8104053c20c10548184082029fd05a82a40fa035014ff82bc15207f01780a7f415e0a903e80bc053be0af054817c05e029bf05782a407e02f014fe832c14e07d025809ff418a09503e811402bba0c504a817408a015fd077823c0fa06f007fe82a411e07d014803e01080402080ff83fbfe07efe83f3fa07cfd83ebf20f8fb83dbee076fa83d3ea074f881c3de0ee,0xc6c0c4a0c280c060be40bc20ba00b7e0b5c0b470b250b030ae10abf0a9d0a880a660a510a2f0a0d09c4097b093208e908a00857080e07c5077c073306ea06a10658060f05c6057d053404eb04a20459041003c7037e033502ec02a3025a021101c8017f0136011f010800f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 15 then (0xe004c0180031ac09802b00635013005400c67026009c018cc04c01300319009802400630c1300189802180630013004000c5b026006c018b404c00d00315c0980170062a013002800c5182600313002300c7c024c0f1f0078009f8024c0e1e0070009f0024c0c1c0060009eb0158027a809302a6a01500279c04e009e601300279009302464012002786013c0049810300080013b601b004ed0126034b401a004eb812602eae017004ea0126028a8014004e8c0273009300c4c0060027fc09003f0043f012007c0087c02400f0010f004801c0021c00900300043581200560086a02400a8010ce04801380219009002400430c120010900218043001200400085b024006c010b404800d00215c0900170042a0120028008518240021200230084c024003001093048004240026010f803c002fc0116070,0x9b80989095a092b08fc08cd089e087c085a082b07fc07cd079e076f074d072b070906e706c506a30681065f063d061b05f905d705b505930571055c053a051804f604d404b20490046e044c042a041503f303d103a203730344031502e602b702880259022a020801e601b701880159012a00fb00d900b700880066004400220000) else (0xf805a01e0069e00b403800d38016806001a6b02d00ac034d405a01500699c0b402700d33016804c01a6402d0090034b402180d30016804001a5b02d006c034fe05701f805df00ae03c00bbc015c0700177002b80c002ed6057015805da80ae02a00bb3815c04e0176602b809802ec8057012005d860ae01757010c05d800ae02000bad815c0360175a02b806802efe05401f8051f00a803c00a3c01500700147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028c80540120051500430146002a0080028b605400d8051680a801a00a2b815002e0147f028c0fdf00a303c7c01e0047e00a30387801c0047c00a3030700180047ac056011ea01500479c0a30276701380479804c011e4028c09190048011d1810f0c047800a3020600100047680a301a5a00d00475c0a30175400a0047fc09803f0063e013007800c7802600e0018,0xa540a2509f609c709980969093a090b08dc08ba088b085c082d07fe07cf07a007710742071306e406b5069306710642061305e405b505860557052804f904ca049b046c043d041b03ec03bd038e035f033d031b02f902d702b502930271024f022d020b01e901c701a50183016e01590137011500f300d100af008d005e002f0000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0xe006a01800a9ac0d402b0153f819c07e0277c03380f004ef006701c009dc00ce030013b5819c0560276a03380a804efe06601f8099f00cc03c0133c01980700267003300c004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700247003200c0048d60640158091a80c802a01233819004e024660320098048fe06181fbe0186078f803c010fc0186070f0038010f80186060e0030010f58186056d602b010f50186054ce061813b3809c043cc061813330098043c8061812320090043fe06001f8081f00c003c0103c01800700207003000c0040d60600158081a80c002a01033818004e020660300098040c80600120081860c002060010c081fc0b603f00dbe016c07801b7802d80e0036e005b018006dac0b602b00db5016c05401b6702d809c036cc05b013006d900b602400db0c16c036b602180db0016c04001b7f02d00fc034,0xabc0a8d0a5e0a2f0a0009d109a209730944091508e608b708880859082a07fb07cc079d076e073f071006e106b2068306540632061005ee05cc05aa0588056605440522050004de04bc049a047804560434040503d603a703780349031a02eb02bc028d026b0249021a01eb01bc018d015e012f010000d100a20080005e002f0000) else (0x7a031c404b58037d015d6025ab015eb01780afb01780ae9404b9404a005ca035012ea025002e5014809690128017501480967011ca023fc03e00fbe02100fc201f00bdd00e8057a015006fa02100ec201d00aed816eec0773e01fb603be802ea0138d006cd00e80366803400b2c017e00bd005c7004801e7004801ee009003f802400f1404a0058a015002c50048016a009002d1808e4c0270e00785002f02377eee36dec4358ff03e00fc078fe07801f80e1f00f003c01c3f81c007e0307c03800f0060f007001c00c1fc0d603f015be01ac07802b7803580e0056e006b01800adfc0d403f0153e01a807802a7803500e0054,0x79707840771075e074b07380723070206e206cd06ac068b066b064a062a060a05f705e405c405a30583056205430523050304ee04d904c404b0049e048c0477045604350421041003ff03de03be039f03810360033f031e02ff02ea02d502c002ab0293027b02630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 19 then (0x27c1276609397049ca824f3411a085cd04882364411a085c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c505282171412a085a504a821708144092045021810986087a3043c9821e8c10b2608587042fb03980cfd81cc0a7dc0e6033f6077039fd0368137d81ac097ec0de06bee067013e9033809fb81a40cfa40ca045ea069032f981cfac0d7ce067e5032fb02d812fd817c0b72c08714087f407a01dfa03d01afd02080f6080f406bf407a03b8203d01dfb01d80cfb01980afd80fc077f80ec0670406202982031017e202f014f681b6f407b62031f401b28037d012ed018e200d,0x7460731071c070706f206d006ae068c066a06480626060405e205c0059e057c055a051104fc04e704d204bd04a80493047204510430040f03ee03cd03ac038b036a03490328030702f202dd02c802b302920271025d02490228020701e601c501a40183016201420121010100e000bf009f008a00750060004d003a002700130000) else (0xf3051f5828fcc1d7e60e7eb073f2828f9c1cbf60db069ed834c197f60df06dfd83741b7ba0db065ee836c1a7be0dd06de2830ff417a0b5fd06082f70417a0b5fd05e82eef41760b5fb05d82cefc1760b3fb05e82eef41760b3f1058824704162091f105882a6c4152091f105882bec415e091ec05e02c01540a4046768237b417b7a08ded052d28236f414b6208dbd058d88296ac11b7a0abab052d882afac1760abeb05782aeec15e0abe50528216d414a085a90528216d41520a5b3051d3828f7c13e08fbf04f823e7c12e08fdf050827efc14209fa104f823e8413e097da05d02781380920456d82ef6c13f7609f,0x77c07670752073d0728071306fe06e906c706a506830661063f061d05fb05e605c405a20580055e053c051a04f804d604b404920470044e042c040a03e8039f038a03750360034b03360321030c02f702e202cd02b802a3028e026c024a0228020601e401c201a0018b017601540132011000ee00cc00aa0088003f002a00150000))) else (if page < 22 then (if page < 21 then (0x3b817c0af053023805da00a00488238110010e606b033818e0c2043015c09f4e077831c0dc05e02b814009e00eb00578280132091046021c021e80b805a82c8128034c205102641240910450226000ff07883ac1bc0be04f027012408a03f5301d00d8064831811006c02e01540a004d0240033fc1f60eb04f027012408ad806b82e0140099048821c031fe0c005f810007e037e8058028c110028bc83500e805c02c0154088014b404201b80d4066022010807802a01200500180096808403a01100780380120050018009fe0f105f02c015e0aa05300baf00f803f81e40e806803080dc06b3405a01d00700350190053fc1fa0fb04f027012408afa05f02f01760b20557203501980c506102100aa04de406a0330190084022009002800c004c105c02bc14607f03c81de000f1076038419e0b005781c2f20fe04001fc0ec06e02f00fa000c105e02bc14007f01f80df501680a304e0257901a80cc06402d010807402200f007002400afd070837417409e04e02481153405a02540e805501e00e006a024a304c825c06e0179403041720a805182640d003801800bc053b40c105f82e815e09c049022bf81f00c105c02bc14607601b5901c80d406603201080740360198088025e20c9058028c132028ee06d02f81600af05302781380920174a015006801c00a404c008bc03e010007f03c81d00d003701af9834c167f60f3059fd83cc1a7ea0f3059fd83d41e7ee0f5079fe83b41cbe20ed066fe83c41dbe20ed072f883b41d7f60eb065f783ac157f60ef075f3831c14fde0e7053f7839c18fd20e7053f4839c18fee0e9073f783a41cfd20e5052f4839418be40ea07303901840a2,0x132612dd1294123111c0115d111410be10330f8e0f380ed50e8c0e500dec0d490ccd0c6a0bf90ba20b4c0b030aa00a2409ce096a090608a2086607d0076d06fc06c0063505d2056f04e5049c041f03c803570335031302f102cf02ad028b026902470225020301e101bf019d017b01590137011500f300d100af008d006b00490000) else (0xfb03f81ec0e4066032010807402200f007002400ae805c02a414c0880146c035c1aa0c205c02881400990490228110018d506482ac132088042c001fe0fa074839c17c07ebe03f00fa07903601700aa0418003f41c20d80668324140060bc05601f00d804001e40e8068030015009003800c7f83841be0ba04e0248115d40ba05702ac14408ac205782a414a0a205002641240910450043c41d80e806782c015e0910387883b01d00cf06482c015e070ff07e83c41d00b005781c31816e0a604c8238110087e806102e015e0a9051024811408801468033c15e0910460220021fa0f107403401820b003866832416a0a404c822010bf20e8068033c19a0c906102881320920450122000fd07d038419a0bc03e4001fe0f607303901bc0c205f02bc14409e04e024811407ee806102e016e0b0054828812408a04400a2000fd07d03d01b807cfd07a03a01ca0c405201936016a0a004c8258110018a603300d806102d814009e04d0066f03601ae0d206301e40ee037a0030010004101f00e00416007002000c205b02c014009e04df1070830417c0bc05c02c01419009702b0120030017ce057025c11e08a043013c05f9c0ae04f023c11408602780bf1814c096047022010f0006082d41600a004c8103941aa099046022010a004f1070826412208c0440042f80fc06402000b80550268120078035ea05982b81560a204500aa800c8060020009003e01e00e00612805401e40d003501800a40110007e83e81f20ec05e02d40f9ae0c9053026411c088043f083741aa0ba04f0248115d00d806803341920c205102481140880430122f80fc04001f40f407402e5801c008003081700b0057028013ec00e004001f40c205702a8140041e80bc05c02d413208501a7a03541780b805a8214069920c2051024812208a044e8033c1840b005102801240910450220021840a2049024411a08a04376828012208e0440043d01700b504a0234069a00b0052824411c0880084001e20ee07403400e1b00d705c02641280880438062980d5066032418a06c02e014009a00ca603941920c503601700a004d0067903c41cc0e406102f816c0af054028805c026f207883bc1c80c2057828bb81cc0be05b02c015e0aa054028805c026,0x199818f418ab181417cb1774171016ac160715b1156814de147b141813c2136c12ef1299124311ed115610ff10400fb60f6c0f160ec00e4f0dec0d950d240cc10c780c150bb20b690b120abc0a6609e80992092108bd0859080307ad071606bf064e05dd0587053104db045103fb03b20369031302c9026601e8017700e0008a0000)) else (if page < 23 then (0x1830ba3698aff3a89872588b71688670c8817f00ee70e169ceb0800202c00e004001fc0c205c02c014009f40060010407c03701a80c00419e0c905782801220880084b81d00c8058022010e06e02400c00500250076b833c16e0a6047022010f7c04001fc0fa074036016c09a03c9702b80dc03701800bc05400efe07d03d81980c804201100780380120055f01f808003f81f40e805b02af083041780b8058028010207d03cde02e016a0a404a01f40f20758003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01cc0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c80638311900a9053812006e027d805b82a4140099044021c0314c06601f40b60500278134089fe0f607083601ae0c604b015b9604f026fe03300fa07903601540a004d02201040197c07e01f40f206c02a8134083e00cc03e81b7e01b00c005a02a014009904a02200700189a02d00e803c01c00d4027d00b80548234110028d506483141840a2049022810d0007f83c41d80d006782c00e14d05a01d007803801a80900290007f83c41d80e805802bc0e1d00d706a83241880880438122000ff06082f015e0a00207402bc1520a4044021c051f00d404001f40d006102180e36419209904001f40d006102180e3e41e20d50668324110048f1064828012208c0440042000ff07883a01a00cf0387e030010007d03a01b00b804101e00e0060020f405e02d415209904a00d3581a27fc1c20dc06c03401400608003c41d00d005e81c29a0c004001040780380180083b01b80d506803341940c904653019807d0308140087e80bc05c02d415209401a7f83dc1d40e406b8308145e20dc06a833419208c0267f83dc1c00df06d033813c05e9402a007003701800bc0520240044a40d803c01800a804800ca681b007803001500900194c06601700a004d0250113a183c80e5780b80518250069f00c004001e40ec07402c010407c03c01c00c3f41aa0bc05c02d410a034,0x16ad1695167d1665164d1635161d160615ef15ca155914f5149f140713b1134012dc125311ef117f111c0f310ee80e850e210dbe0d9b0d110cad0c7e0bf40b9d0b540af10a8d0a2909c50962090b08b5085207e2078c073606df064805f205da0584053a04d60473042903d3037d032702c4025301fc01a5014e012900ed00560000) else (0x58413805c01e008003a0140064d410c046013005801c008003de410c046013005801c008003c0a1f0831808ddc0e341780b801e00e3b81c782e0071c70d94160030e306c60b00186c83390550298054026d886720a601367030f052009261125c1dc0ec03701b2d2047003aeb16ac14409e011007aea16a414409e011007ae9169c14409e011007aea16ac144022ba45a9051008ae8169c144022b5457f04e0260038018b5458104e0072d415fc13801cb4c57d04e0072c015541240900090042bf154c1240900090042bf1554124012af8553049004aaa022810800a0025540450218014006aa408a00574107903c00e4070e860f003870307503981c806a0330193a11c5c1d40e6035019ba11c0c1d40e40350193a11c0c1cc0e40330193a01c5c1cc066e2c6ed07201933118e417403acc063705d00eb2f18d417403ac245d505400a3071744150028d1465f0640308090042cc20c80610120085a28cc20c202168832f830808598c184042ddc6c506d016b6d83680b5a2c19804cdd86c5db46b3d6468bcc463bcc0639cbc637c74613c70611c6c60fc6860dc245d7c205d5c1c5d3,0xd1b0cb70c530bef0bbd0b720b410b100adf0a940a630a3209e609c20976092a08de08ac087a084807fc07ca07980766071a06ce069c066a062b05ec05c705880563050a04be0472042603f403c20390035e032c02fa02c8027c023d020b01d901b40182015d01380120010800f000d800c000a80090007800600048003000180000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x1f00a803c81d00d005802b80e006e02f0148093501820bf05b02d015c0a803f01b80d005401c003bc41de0ce05701f80dfe20cf06403041320480087c038010007903a01a00c205c02c015c0a004f01c4001820bc058028008003f01b80bfc41d20c803c81a40910007c03a41cc0e407003201820bc05802b814c0a4050026411008003c81d00dc06803081700b0050027812007000e9704001820b505802b814009903700c005e025010803aa80d404401d00b805802a812008402200c004802000a004801a000fd07783b01cc0e406e03081780a203e4001fa0fa076035417807cf807002000f207403401840bc05c02c01400717907002000c205e02e01600a179070033015c0a804402000d806803081700b004f026812008404101c00bc05202200c004802000e006002800d79070030415c08003701840b8058028010406002f015003a9a0c005702000dc04101f00e005e00ee006002b810007f03081700b0050027810407002f0077a02f016e0b504a0234069f00e006a03301800bc05702a013c09c04c02340d80680278120070018008003a200900420110060024010005002400c004fe077835019c0cc062830815c084037015409bfc0ef072833815c06ef8070033018007903601a00c2055027813408404101c00d405e0220090030014006b4055026811408404101f80bc04401e00e0048014006cc20da0610168085b68d173405a01d007803801a808e000f806082f01680b0054028013004001c7d03c81d40d4066021008802400a0030013fc1e20c105180bade07203501980c80420115640e406a0330190084022a881c80d406603201080454b03901a80cc064021008a8e07203501980c80420115140e406a03301900840228b81c80d406603201080451503901a80cc064021008af605a01d00780380120055dc0b403a00f007002400ab4816807401e00e00480155302d00e803c01c009002a8a05a01d00780380120054cc0b403a00f007002400a84816807401e00e004801569021008802400a0030012b2042011004801400600251c084022009002800c004a28108044012005001800927021008802400a00300122e0420110048014006002454084022009002800c00484810804401200500180094107501e80dc06c03581280554d07201d00d806803281100493507201d00d806803281100494107201d00d806803281100492907201d00d806803281100497f06d01e80bc05c02d81480953503600f006002a01200328206c01e00c00540240065e40d803c01800a804800ca082700b803c010007402800c,0x1d691cd21c2e1be51b8f1aeb1a7a1a3118bc180a173e16b3165c15c5156113f9133a12bc120b11b510b6102c0f950f4c0e400d900d510d390ce20c570bce0b920b3b0ae40a8d0a3609df0988093108da0883082c07d5077e072706d00679062205cb0574051d04c6046f041803c1035d02f90295023101cd0169011200bb00640000) else (0x78035816c09704782180e1b00d406803301920c606102201080550268123b41a00a00488220021fc0d806a83381900c606002b814009904b022010007902f014009003800c003800d7906002a012008804001a009003e01c0060020004fd07d83c41d20c9061028813c09c049022bf81f00f107483801aa0d006483001780a004e026412008c04382000f807902681200700180087f03e01cc0e4061030013809904b824812008704001f00f206803080e0060010f207883a81d20c9061028be018008003f81e40d006102b8104078038017c001fc0f807b83d01e00ef074039c1cc0e507203801b80d7064031c0fe07c03981aa0c906383141800be051828013208804001fc0f206e02f010407803801800636016e0a004c8250110018bc04d81f00d806b83001500a3050026412808803f81e40d006101f00e006a018bc03e010007f03c81a00c205701c7e83541780a40518264069e80d505e02d41640a404c80d3f41f60e6072036c1840a2fd07d83981c80c2059828813c09c049022bf81f00de06c035418c0c506102b81460a004c822811008604202000fe07903701a00c203e01c00a403000ede06c035c1aa0c6062825812a056fe05702000fe079037017806e03001780a401dfc0ef073033815c08f04302100ddaa0d0064828013208f044021c0aa04800c4c8224090010fe05702000fe076037017807c03001780a804d0e067821c09c01e008003c014006e806b834019e0c904c82200910007f83f41f00f507883b81cc0e406a033c1920c005502a0138099048022010e08003c81a00b805802400e005e0180084a015009004401a009003801800900300100024a0150088034012008403801800a404802200c004802000a0024a015e0a8053822010e06802401080700300148088030012008002800d2805402200d004802100e00600290130088030012008002800d7e0aa05002500fe07c03501800a804402000fe07903b01a00bc05c02c015409a048021010407002f014808803c01c00c004802000a0036c03401920c30440123901c00d4068033c1980c906102c014009904882200f20590240042a812806a02a011007403401700b0055024010807a03801800bc05202200c004802000af807203801a80d006783301920c206002f01600a8050026412208804001fc0f206802c01200700180086a034019e0c2058028012208802a0043e01c80d4068033c1980c906103001780b0054028013209104402000fe07903401840b005502400e0030010d7068033c1920c404c8220091b00d7068033c1920c404401234019e0c206002c015c0a004882200fe03f0085f81fc08003f81e40dc05e02080de980cc03601840a004f026810807402200f007002400c0050018009d80c505e02c0154085bf03f810007f03b01b80bc041017ec832413209002b0043f81de0e806a034019c0cc06483181840ae04402100dc0550268123601400990498220031ac0c20450218108056cc045021810804cfe07c02000fe07903701a00c205802b80f8071e20ef06702b80de04ffe07c03901c00d406803381980c906303081800ae054029814009e04e026412c0920440210100079034018409003800c004001c00c0037f03801a80ce064831813c09904b01e40ee05e02a7f03580c205f027ea03081140860420153e01c008003c81d00d006102e015c0a004f01c5a804e024811408400e0048014004afc092045021002400a0027c03801ac0d4066030015c0a804402000f207403401840aa04f02681200700180080038018006f007483240f2070034ff022810c08403f7c03801a80c105a02a014009c04c825811008403c81a00c005802b80e005e018,0x29bf296928d22889277d26d8264e251b241c23c6232f212a20d41fd41f631f0d1eaa1e541dca1c701c001b691af91a6f1a4019a9193818d5175316bb15ef1509143d1287123e1166104c0eff0e820d280cc50c620bcb0b5a0a810a3809c7097e08a6085d081407d8074106f80543049f0463041a0383031002b70184013b00ff0000)) else (if page < 27 then (0xe406a03301900c5061015409bfe0fd07c03d81e20e006a03441980c806002e416e0b40540280138096044021c0e807002c01200700180087c02d015008804001e40e806802c012008403c01c00d406002f0148088030012008002b10148094046022010bf00e006a03201800b4058027013209504401fc0b80500278120071d00c8057829011008702400a3e01800b905b02d015e0a704380e3b81900b7058028013208702400b8021fe0f807b83801b20d406402dc0b1fe0f207883bc1c80c20516402e016e0b0052022010e0480145f81fc08003f81d80bc04f02080bff81dc0c005b02c015e0a604f023807c02efe06002000fe07902f013c08203c01c00dc05fa80b404e02541200840087c03c01d20e406482f81600af05502a00e002ef004c825c0e003700bdf81fc0ef04001fc0ec05e02780fb1816e0af04c8244110087bf03f81820bc05c02c014008003f81d80bc04f017eb83241700b70500264110018c105e02e01600a003f80fc05ffc0b604001fc0ec05e02780e006e02f014805be01e00e907303901920a803850016808003a01080780380180090040015b00c105b828013208804380639816c0ae054029c144037017c001fe0c105e02dc1600a004cf4c0ae055d980dc06be00ce057025c11e070f807803801ac0b604001e40e807003081700b005002780e2c20f805a02000f207402c00fc07803801b80d4049fe0f807803a81c80e006c035018c0c4054822010007403801700ac0500278120070014b705802bc1520a404c8220051f00de06d83601ae0d4063030010007903a01700b0055022010407c03c01c00dc0612805a01d00d003c01c00c005402400a00270307803a81c80700327c03c01c00c905802a413209504402140e005c02b81540a004f02080e2680f004c825410a0790380154082038014cd016807401e00e006a02900a7f82c015e0aa053023805dfa0f507503981aa0c20517f83601ae0d206302580adfe0fa05e02ec16e0aa019fdc0f2057d706482e0140099048821c031e00d405a027012a08403853819c06e03581780a004f026810807402200f007002400e0050018009ae0c905002641280880438063be0ff06bfc038010007903a01840b805802b814009e03801bd841f008003c81d80e805801c7f83e81ec0cf05f02f01700b705902b81540a8051027813809204502180fc03a01b00bc053f00d406002b812808003c81d80e805c02c015408804202080f807003001780a40440180090038014004a0838010006102f01700b0050d380bc053e009104781c005e00ff806002000f207602c015408203e01c00d4061cc0ae054029c14408601780a7e015008804001e40e806802c012008403801a80c005e02901100600240100050013e01c00cc06002d00f207403081700b0057027813408804202080e807003501800a404401e009002be016808003c81d00d005801e00e006a02400a5e41800a804001a008203e01c00c0052026,0x219c21391fdf1ec61e7d1da51d421cd21c551be51b8f1b1f1aae1a24198d193718a0185717e6179016eb16881625158e152b14a1143e13db13771354133112e8122a1185106c10090efd0e730e270d420cb70c530bfd0ba70b510afb0ad80a750a1f093908d608b3080f07ab0685053804d404b1046803d1036e02620122008b0000) else (0x1e00d806a03401980c906302201080700245801e00e00648298132096047022010e08003c81c009a020b003c01d00e006c032414c0a104c824411008703c81c009a048b00380100079030815c09e04d01074036019e0c9048822010e048b00380100079030815c0a004f0105801c008003081700b00570278136c00e004001e40c20550280134041d00d80680324160091046022010e0480086c03541700b50500264110018f907883201700b0044012008203901ae082c40e0010f106482e01600a2048022006c0280086783241840b005102801240910450220021fc0e006082f01700b005002000fe07603081780b8058027813405fe20d0064830c1100480147f83f41e20ec06803081780b5058028813c09c04902280f80708003fc1e40f107603901a00c205802880e17e07f02a010007902f015c09e04101780a3381900ae04f023c10c048d806a83081440a004f82641240910478228031c00ce04001b80c205b02c014009e04d0076a033016807402e01600aa05002680f0070035002fc03a41900b405402000e805802400f00700300178060021fa0f807003641a20cc06402f413809504781c009003800c0043e01c008003f81e40c2055028013c09a03801b80d7f41f00f107703a419c0c8057023c10c08003f01d00b004802080e006a0180080012820b405701d00dc03e01e00e006a030017805001d7807c03dc10007903a01a0070037ba457d05102781380610208088043c0c1e00e403901c00c9920890240060021f00b404001e40e806802c00f00700350148053f81f00c906383001600aa048023810e06e034018407803800864831c12008702b0042020f807883601a00c906203001600aa048023811008703f818409003c01c0043f81f00ee06c03001680b005782a8140099047022010e07f02080e005c018fe06002000fe076030813c08203c01c00bffc1fa0fb07883bc1c80c20517803801b20d406883241680b0052027013209504401e40e005c028013c08203c01c7f83e81dc0de06b82f80fc077d406602d00e805c02c01540a004d02200f007003500a7c03c01c00cc06002c013209504402140fe07002a814009e038f0060026412a08504001e40e005501f00f0070029ff07c03c01c00d806a03381980c005a02b8140095047822010c08503f01c00a004801e00e0030010e006001fc0c205c02c014009e04101e00e005fc00b604b82000f206102e015c0a004f01f00e006e026ff07e83ec1cc0e4061028ba01b00d0064828012208804381200210007883b01d00c904881c2800c0030810407c03c01c00c3c01c00a804c825410a08003c81c00c205c02c015c0aa0500278104071fc0cc06402d815c0a804402000ec05e02e014009e04801c00600210006703201820bc05b82c014009904a0120030010bf03f810007f03b017809e037017fc03d41d20e606402a00f2029d705c02801320940440063e01c008003f81e40e806102e01600a004f01c00dfe01c00d406703201800b7058028013809904a01fc0a004d02400e0030010be05b82c015e0a004c824410e02e0087f03c41c00c806002d816009904b821c0f205e02e014009002ed606402d812e08f04301232016e0b005782801320480140042d3832013c07f02d012008203f,0x2515248b23cc2300228f222c21bb214a20d9204f1fec1f6f1f401ec31e391d611d0b1c401bb51b2a1ad41a3d19b3190f1851178616e215d6153114c0144d140113c5132e1263121a111a10280f9e0f3b0e2f0dcc0d1b0c500bac0a6c09d5092408ce085107fa079606b105d9053404c30460040a0366027401f7012c00d600660000))) else (if page < 30 then (if page < 29 then (0x3e015c0a804402000fe079034016009004201c00dc05e029011006002401000700280092e05700f806002f013009401df00e006c832418009904001fc0d00610268100070020f8070032418e0c004382000fe06803081340800380105e41c008003c81840ae0500278083e01c00d806a03401980c9061030011008704001fc0d006102401000700208003f41f40f307602d40f9fe0fd07883401840b5058027813808703e01c3e01c00c00480204021f00c906002a0132090047021c10007f034018409003801b8080030010a083e010007903b01d00d0038f806002000fe079034016008203801b80825c0ae01f00dc06002f01500a401dfc0ae02080fc06ffc0f807303781b00d706302d812c07602b6a832416a094048822010b880b504a0244110085c2060022810c08402070030010006102f01700b004101f00e004160070035019808003c81840bc05c0278083901a80cc062830816c08401b7f03601a80d0066032418c08804201f80917e0bb05b010407ffe0f105f02c015e0aa04700bb601ae0d5068032411008702401175c1920af0530264122088043d801c008003c81840b80570278082f00f804001e40e80680308154071a80c206002d015008a044021810006802a012008203801000600212806702a011006802701200700300120060020004bc03f81f00c9063830811408604202000f20680308138071b60d806b835419e0c604b015bfc1fa0f1068033c160070ce061022810c084027504266072032013408403c01800bc05202701200880192806a83241840b4054025012208a04301a009004101c00d0030010ff07e83c41a00b005781c2000ff07883b01a00b005781c3e81dc0ec075836819c0cc06102a811406a0278137f41b60d806b835418809402a4a01ac0a804401a00ac04801c00c00480180080013401600910458220021a00c2054024411008602701040620109403901b00d406803301920c605402100f2068026812008203500c004000d9e0c90530258122088043ff83c41d20d806b83541920c205b82c014c09e04e025810e07002b00d80677807f03e01920c704382000f206803081380718c0b70578258122088043e802dc1600a8048822010e04101f80c4021780aa03e01a808003c81d00be05c02c015c0aa04401c74035019e0cc06483081700b50580250122088043815409a04801a0043f41f00f007483801980c905c02d41600a104e021c0e004801c0060021e00b805802a414808804381c00820319402a0110068024010807a03801800a40440180090040014004a083c01c00c9054025810e08003c81c00d004d02400e006e0300100060021e0091047821c0e002ea003c01d00c005c02c011008003800f0070020b083e01e00e906482e01600a9050826411008703801840780380085e01f00f004c825c10e08003801a00c2038bc03e010007903401840ae03801bff03dc1e00c004001e40e00610278104078038017d041fa0f807803a01c00d806482e012208804282000e004d02400e006a02000c78029c10e070014809e800f0074030012208804382000e003c01c00dc050020,0x2376225d21f92148209720261f341edd1e461dfd1d181cb41c2a1bb91b7d1af31a9d1a541a0b198118f61893180917cd176a16fa1697162615b514dd14381379131612c0127711c510ec109610320f8e0f2b0e860e3d0dc00ccd0c770b850aed0a970a0d095b08760791071406480555050c0474039b0310029f01fb00fb00b20000) else (0xfe07783a01c00d506803241800b004c824411008003c81800900380100043f81800b705802bc1540a604702000fe07603701780820380170083801980c004001e40d806102a814009a04402080e0041e60bc05c02dc16a0a404a00d3a01a00c90620290142099046022010a048e006002000fe06102c015c09a04101c00bc041fc0ef06b031c18408f04301fb5819c0c7061022810c084023d302800cc06002000b8050026811008203801053019805c0280134088031fe07c03c41d80e807003581a00cc06503141800b805802b813809404282000fe07903801b80c205802a813809a04402080e004000efe07003581a80ae04001fc0f206e03081600a804d0208083a01a00c90618220091c00d6061030015c08a043021010007f030816009a04101c0083f81f00f107603a01c00d406603241800b0050827013209104382000f2070030812008203800c00425012605402980cc03801b00c005c0290120088010006a605001a80cc06483141840c004202000b805502801340820380100033f818008003f81d80bc04f02080e005e020fe06002000fe07603701780820380178083f81e20ef07403801ac0d406803381980c906303081800ae04f026412c08804202000f206102c012007000efe07c03c41dc0e807003401800b004001c3f81f00f107403801b00d406603241800b004e024410e08003801840900380100060021fe0f107603a01a00b003873035819c0c7061022810c084027ff03bc1ac0ce06603001600aa053023810007903081300820380107f030010007f03b01b80bc04101f00e0041fc0f107783801ac0ce06383001600aa054029812c08e04001fc0f2069030813408c04101c00800300100037f03c41de0e006b033818009604001fc0f2061027013408c04101c00a40400180035f82ac14e07f03bc1ac0c704b023810007f03b01780b0057028013c08c04100c004802000a0037f038018008003f81e40dc06903081780a004101f00e00416007002000c205e02c0134041e20ef06701fc0de04efe06002000fe079037017808203801b8083f81f00e006b033015008003c81a00c20380140083f81f60ef073033815c06ea603300d805f02e014009e04d0078032820b405402200f2074034012008403c01c00d406002901100600240100057f03e01e20e907003781920c005f02c0130096047020009a04801c0080030010f807883a41920b4048022010005802a812008203801a8060021dc0d0067831811c06102f815c09df00d006703081600ae04f024411008603c0042820f807003381980b404001e40d006102a80e0041f00e004001e40e806803081540a004d01c0083fc1fa0f107783981c80c205a82880f9a00ce06002c015c09e048822010c0400085702a0082031f806b03501680ae054022010007903401840ac04802080e0030010f606f035c192099043815be01c00d406703301800b404001a00800380105e02c00f8070035c1a80d006603241840c005c02dc150099045021810a08003c81a00c204802080e00400180086102d811408604200dbf81aa0c906002a0132091045021810007e03401200820380100060021ac0d506483081800a804c824411408604001a00ac04802080e00400180087c038010007f03c81a00c205702680e0041e20cf05802bc1540a604880bbd81b00d706a83401920c604b02541100560247f03e01ee0e606b02dc16a0b303b6b83501a00cc0648308132088043815409a048d806b83501a00cc0648308110087042015409a048a083f810007f03b01b80bc03ebc830010004101e00e0052020bc830010004101e00e0060020f806c035c1a00cf06483001700a804c824411e08504001fc0d005802401000700180087c038010007f03c81a00c205c02c015c070020,0x2ad429e2290a285927f6276c26d52672260f25772520237822ba227121a620661fb41ece1e441dba1c601bd61abd1a6719f7191f1895173b162f14fb143d13d9139013061262120c118e109b0f9c0ed10e610dca0d250c8e0c110b870b580a800a2a0993082b07e206fd060b0581051e04870417038002dc0278021401b000970000)) else (if page < 31 then (0x7f03e00fe07903701a00bc05802080e006f40070830010006102c81040780380185702a011006e034012008403e01c00dc05e0290110060024010007002800d5c0a804401b80d004802100f807003001780a404c02200c004802000e005001b901c20d406803301920b4050027013208f044021c1080610240063fc1fa0f106782440e1c00c003f81840b804f02681040780380180082c00f1070034419009104001fc0b80480107f83f419009103801840a204d0247f83f41f00e0068032016008003a01c00aa04d02400e00410007d03c41bc0c803f012008203f01bfc030010007f03c81d00b004101c00dc041880b504c8244110085a003201800b905b826410004801c0083c41a00cf05f02bc1220880170043b81900b0055023809004101f80dfa01900b805b82c01100480147f03d81800b805b82b814c09e04b00f806dae0d505c02dc1320940440063e01d80e006a834019e0c806002e016e09403f81c009a04801c0080030010fd07c03c81c80e006c03541a00c806002e416809e04e02580e8070026812007002000c0043e01e20e906403001720b403f81d00c204801c0080030010c005a02a011008003c81d00d0048021010407803801a80c005202201000600240100057c03c41d20c806002e416c0b403f81d00c204801c0083f41f00e807003601aa0d006783201800b904f027013209603801340900380100042fc0fe07e83601ae0d5068033c1720b70580278138096049024411408804382000fe06e02b00f8021ae0cf0530258122088043f003000fe06102e014009e04101e00e0060020e006002000c205e02e014008203c01c00c0041fe0fa07603ac1940af035504150088034012008403801b80c005e0290110060024010005001a500a804401a009004201c00dc06002f0148088030012008002800dda0d006782bc1220880085801c008003f81840ae0550268083801980c003c81840aa05002681100820380107803601a80d0066032411e08804381c0091aa0c40520264118088042fb03c01b00d5068032417008804381c00ac04800c5801c008003f81e40c20570268083f41f20f10740340160070f1064824011007902080e4021ec0de06b83481920b7043815bf81de0e806a034019c0cc064830812208f044021c10806e02a8134091fa0f305c02dc16a0a401a5501a809403a01700b005702a811007403400f00700300120050013e01e00e907003541a00c906002a014809104702300e004d02400e006002f0100060021aa0c90520264118088042fc03c01d20e006c03401920c0054024411c087038013409003801800bc0400180087f83e01e00e907003601a00c9054026412208e044021c10007002701340900380107c03c01d20d806b83401920a804c82381100870380122820d706482a013208e044021c0d004802100e006002f0148088030012008002800dd00d706a83401920880438123a01aa0d006783241220880438123a01b20d5068032418c0880246b832417009904a022010e018ff07e83d41e20ef06102d414407cd805c02dc132094044021c0314006002e413209004001fc07002000853824010e07f02080fc0210107e83c41de0e8070035c19c0cc06483001600af04f0270132091047822811008504001fc0c004801c0080031c00ce057027811e08a04301829c0ce037017809e04d023003bf81c00d406803301920c206002c0132091044021c100079037018009e04801c0080021fa0f807883bc1d00e006a033c1980c906002c0142099048822010007f0300120070010,0x284b27c1274326512552247a2431239a230f229f21e1216320d9209020121fa21f321ecf1e451de21cf01bca1b0c19f31942183616f5169f16081571151b14421369131312a2120b1181112b108710160fc00f5d0efa0e150dbf0ce60bcd0b770a6b095f08ae07a1073e06ce066b06080598053504b7046102f90296023201190000) else (if page < 32 then (0xf006c035014009c04c823c1100870380063601a00b505002641220880438060021c00c005a02000e806102c015409e04202080e8070035018009004402000f0048014006f806002d015c08003c81980c805802b815409e04202080f807003501800bc0480220090038014006f806002000f205802b815408203801b80d406002ff2075039819a0c90628308145fa0f305c02dc16a0b104a7403541a00cd0648264110048e806b8340192099044021c091f00f005a02a011008003c81c00d005802a812008203801800bc030010f806a02a011008003c81a00b805802a812008403801a80c005202200c004802000a0037c030015c07f03c81a00c20570278104070030017803bc01800a5044021410007003401200780380100060021c00c005082781380980488063541a00cd06483181320880246a83401920c60620264110048f806001fc0f2068030815c0820380178083e01800a803c81a00c205702080e006e02f014fc030010007903401600aa04101c00d4060020f807883b01d00d006483101840b004c823c11008603c01c0091f00f1074832418008003c01200700350100060020004fd07c03b01c00d0066831011808003f81e40d006102b80e0041f00d606483081800b405702a0132091045021810007903401840ac04802080e00400180087903c41c80c205f02c015e0aa053028805de20ec074034019c0c906203001600af04c822010a0700240103981ac0ce063830010a040fd07c03b01c00d0066831011808003c81a00c205502780e006a020fe07b03801ae0ce064831813c09904b021c0bc056fe07003601ae0ce064831816e09e04c825810e07702f015bf41f40ec06e02f016a0b304a81f3f81800ae04001b808203801b80c005e029010003bf81c00d4067032418c0c0057027813209604001e40a804101c0083f41d80d0066831011806102e8157f41f20f10668324160070f807002000f207403401840b805502780e00416007002000c205c02c013c041f00e006a03001680ae0540220100068024010007803800c0042500ce05b02a011006802701200700300178060020006a083f41f40f8076038019a0bc04001f00f206803081780aa0380106602700f80700240060021b00d406402801380960440210090018d406402d01380950420123f41e20d8064826412008802080e4021e00e806c03401920ae050026411e08804302140e004800c7e83e01e00e9070832418009c04281c009003800c00434017a0a00488220021b00c105a82801320880428063e01b00c906002d01500a4050024011808503401200700180087883bc1d20e106a83241800ba055028013c09c04a824010e07c02400f007001800873035819c0c70480218021fa0f905a826410a034f806002a010007903b01d00d004101f00e00520269402a00d003d01c00c0052008fd07a83c41de0e906483081780b50580288118085d806a03401980c9061023c11008702a8134091fc0f807783601a80d006603241800b004c024411c07f034012007002000c0043601ae0d206302dc12c07702b5d02be828813c09c0117203601a80d006603241820a004e026411e088043821009004100c67030815c097047822810c084017ff83d81760b7059029812c0368003f81f00ef07303841b00d406803381840c00518280138099047822010807f03a01a009e04101c00c0031b00d4061028013e09c04c824411e08a0440210031fc0f807303601a80be051828013809904401fc06c018,0x279c27122695257c243c2398233522df227c22192134201b1f6a1eb91e561df31d901d061c6f1bd81b0d1a5c1991186b17e1171616c015e81544148614161372129a122a11d4113d10d9100e0f5c0e830e2d0db00d5a0cdd0c1f0b6e0b250ac209f708eb0895084c07a8074406a00609050a04a7045b0383031302b0015500b10000) else (0x1f00d506682bc13809103e01c009003800c0043e01e20ef070034019a0c806002e41680af050826411e08c04402140fe07c02781200700360107e83b016a0b0055023010bde0c806002ac13c091047821810007f02400e0041f00e904e02440f807002400e0030010c806002a011008003401200700350100060020004ea07483901840be05c02dc16a0a6051025806d3809104381f00e004800c0043201600a604401e409004101cfc03000f2068030815408203801a80c0041fe0fd07883b01aa0d006102c014409e04e024811407c03864827012207c0380120030010,0x6ed0656052304cd042903ac03080271020e01ab012100630000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2060 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10033 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x100000000202000000080001002000010010000000001000100000001010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10034 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10034 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10034 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10034 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10034 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10034 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10034 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10034 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10034 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10034 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10034 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10034 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10034 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10034 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10034 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10034 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10034 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10034 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10034 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10034 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10034 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10034 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10034 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10034 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10034 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10034 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10034 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10034 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10034 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10034 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10034 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10034 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 12, refAt (2048+i.val)<10034 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2060) : refAt i<10034 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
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
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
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
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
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
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10034, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2060) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10034, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2060
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6dd038381c6c0e1a06830392839bc009a0e710801804960e420143018e401361cde06990392819e40e3a06dd038381c340e36072b067a81a3c0c460545038781c5c122a064302a3819ec0c520539029a8228c0e52068d031d81c2419a20611023b81974144206db038c81c2c0e0a0691030a8187c0c9a06970396833c40c3a0125031681c441a1e00a3031e80a5409be04c90268810dc086201290335819a40e46066503908191c0c96096906928074402c20ce506a383f7419da0fdf064c80c741a16067300f88097403f201ff067b834040c6e071504868241411a6001f00d5801340c66003f01cc81a040c2608a907ae8185c0b560a2501b181a1c0b9206310279819bc197e02fb832982d5a052b0e6f039281c5c12a607290384833440e3a0acd017681c4c1ac6092307f1833b41b750129838b8028c1cde07250387824540e5204c9021881c8c15760ce5001583402024b0709073781c1c0e36071d02a281c3c0e2e091502a381c940a7205350394833c40e5a06dd038681cac19ea0953038c82e8417260b8d05c281c140db60bc505e78334414420477038580bec12d6029507f181c7c0e42016700a180c74159a04c9021b81c8c19ca020300f8807fc024a0fd507df80084003e018905ea82f9402220be305eb8114c17060bd1027482e2c17920b91047282e94007e0b950454822ac172e01290188c046c17390125838b839bc0e3a07090668811dc0dba0707038681c6c0e560cf5017d825ac1fc60721039481c940286031d039680a540e3e016704b4815140e1e091502a3814e40a6a0cf104a98228c0e320ba105c982e34170a0705036d82f14179e070b018880084003e0bd505f282f8c17ae0b8305e882e2c024a0bc8818ec1c2419a2071d075981c4a024b071b038c82e44174a0b9505cb81c740a8a070f047281c940e2e0709029c8151c122a072d03908059c0622001f0010826e4135e09bd0737814d40e520ba10668828840e56070d0566813240e4601d10672807c4007e08a9045580494063e02ef018e81c541e520cef0541816ac126e054b01c6811441f89031d80b38074419ca025d06b4807fc03f20143004e83dfc017201a9048f80d6c1766098504ea82e74063a037a818fc1c5c0e5a072500b381ca403a20e6f0672809741ad201ff00fc81c6c0e320b9105d282e54172e072100a182e84057e0399038a802741efe00b900d48247c06b60bb304c282754173a0379018ec0534023605910093404961cde072503948339403fe01f500e881c840286070f038b824540e120cd1036d81c640e1607050491806fc1a160feb003980494012e009d00a68019c023a0c27003240c46137209af04de81ca40e4a0143073781c5c1442072b038d81c34200a0fb3073481c4c1e1a0ac7038a83ca4014600a707e840bee0e120e6f038381c6c0e3a0545038781c5c122a05470392814e40a6a0729067881cb412a608a306688288408ee072b036d81c1404d20acd017480bb40e2603b106b18248c064603f1027883f8c155202fb05898104c083a0723067981c7c028201d100b08339419da09ad00888097403fa02010763836da05f7072b038e826f4135e0db90634409a61cde0725038781c5c122a07290264810c40e460abb067283c2c064e0d0080a7c02240e2e071d0393815140e1e0547029c814d40e520fb10510811dc0e56071b038681c24029e0711004880be4131a098f04c580bec0e4a0e6f00e181cb40bde0da102f4816040a9a0d6d058a816640e460fdd038a4070e0e1e0717048a8228c0e520709066881b6c0e32070b038281c7401460fdf056383c6c0e450091838b81c7408ee072b036e81c1c0e12008f00488070c09ae04ef02fc8276c04f2026904c3814bc061304f903964053e01120717038e81c9c0a8e0545039481c2419a20fb10510811dc0e560e370396809a4029e01c3017c8262c05f60725073681c5406460aa9057181c8c08560fd480e1c1c740a8a070f038b824540a8e0709066881cac0db606dd038c81c2c0e0e0705038d81c3419ea008f004880c2409de05f904868278415a200b703898070c1d6d014f838e8151c0a8a070904de826bc012202f904c680bec0e4a098b039481c5c04d20709066881c741cda0715019182aa406ba0fdf0391402460e5606dd038381c6c0e1a0cf50047817e415ad008f838b81c94004603108044c3ec412ea1001042d81e64106606f303a581dd410be047904e7829cc156a02a5015380bd40602081f08048257c0a82008901d5837ac011b0f9b03f8402260f3206f303a5820cc12be085903ba829cc10b609cf023c8288410be0975042e8023c0122008d00448401c0f7a07f1040480c74133a0ad3029d80c7c062609e107b380aac20260a9d058083ca406fa07d906ec8377c080a08f502c8821541402038501b0833741226028d04308050c088a02eb04c38028c09c608cf02748141400b604e5022a804b4091a014f00954150620020799037981d2c1066100904af822840eea0fb104ba829cc10b6047904e780a940602081f018280bd4156a085901538288410be0f6902fb83cc40b02054302a0840541bb20e3f0430809ac2022100d080981fc2202b08a1040f8216c1c6e034704308404c04d6100f880681fc21ed3100103cc81bcc0e96083308048257c0eea0fb104ba829cc10b6047904e780a940602081f018280bd4156a085901538288410be085d013c8403c1da60583043084044202607f10491840540fb20dd904898028c0356028d022f8118c08ba00b7005e8014c0806085500a1806fc1a160f6900e88075410120857022c80b3c1ebe002b07ae4116605b602e5025c4100e09e20403022c440562002077507d8825d41066074b03cc81bcc14e6085b023c8273c054a0301040f8217c1442100904af80a9c05ea0305055a8216410ba027908078160c1da6086108088404c0fe20923056f8158c06a2034f04298059c1d7e0809080a83d7c122a00b700fc8405c10aa014300df807b403a201d5042b84066059e038a880bc405c1f61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcd10510811dc0e56071b038680a3c04d20295017682b3405d20d6301d8813c4064603cb01ae829fc135a056d063540136029e0089038e81c9c0a8a09530384833441f620a21023b81cac0dba0707038d81c3419ea004d026b813bc0bf205cb02c082434135a09e104ed82d141f3e0d628026c053c01120717039483ec40e4e0a21038e811dc0e56) (ReplayFast.packedGroup 0 0xc7e0522029307f481c7a04d30709016281c740a8e0539029a8151412a6))))
def a0 : List (Nat × Nat) := [(38,0xf8074830016009e04e021c0f807002400e0030010), (68,0x27012207c0380120030010), (70,0x3f41f20c804c8214090034), (71,0x3801800a104f0270120010), (72,0x1e20e9066830014209e04e02400f807902400e0030010), (146,0x1f00f1074835016809004001e40c204802080e0030010), (148,0x1f00e907003641920c0054026412c090047022010e07f03400e005e010), (167,0xf807483001600a104e021c0f807002400e0030010), (225,0x7c0300150090047021c10007f03401840900380178080030010), (308,0x3e01e20e907003341800b0057828013e09c048021c0fe07c02400e0030010), (330,0x1f00e006c034019a0c0050027012c09004381fc0d004801c00bc030010), (381,0x4001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e407183881c00df06e036c1b40d906b83501a60d0066032c1940c8063831004c), (388,0x1c20df06d82400fc010), (392,0x6db06d015c0aa053), (398,0xf807883a416809004001600aa04802080e0030010), (399,0xf806002b813e090047821c0fe07903401840ae04101c00c005e010), (513,0x7e83b01aa0d00668328118085), (556,0x7b03781ae0c605c8284132056), (2055,0xc806002d015008804001a00900380100060020004), (2060,0x7b035c17c0b805b8298132036)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161067683f5419ca0fdd00d383fac11a6001f00f88097403f201ff038a81c7c197e0399022b811561e5204538222833ba01230e6f039281c340dba0707038d80a3c12be071d02a381c5c0e52009100118262c038503078278809e60b1e05c68026c02240e520709066883ec40e4e0a21038e811dc0e5606dd038381c6c0e1a004d04af80fd401b20713013c815fc1da60add02c183fc40876044102fc817f40e5a071703908137c09920a0f0392806fc0e460f9d00e88058415ce056100f681c4404ba0ca4813cc02241f620709038e833440e1a06dd038381c6c009a095f006c81c4c07ea0977045081ca40e4e0a21023b81cac0a8a0535029c8151c051e09df02fd8160418d604f10277813a40e42072500a18099c04f2031c8133c1c940bf609df039481b740e0e070901838099c0e5a02f1817880fde07d603c581e080eaa060f072900df81c94028605fb04ef81c3c11c607090668828840e3a0477036e81c1c03d201f10663824440e22055f038f83f2c060e03bd81f580d36076a0a3c8147c1c740a8e054503848334401b209770394803f409ae00f9017c8024201fb0709066881c740a8e08a102a281c3c0e2608e3038b82454198e00bb049181c941cde00b70011803e409be04d1018e81c8201f30709066881c74168a096107d040366133e0ada8026c02240e520709066883ec40e4e0a21038e811dc0e5609530026815fc1da60add02c183fc41fde05f902fe81cb40e2e0721039181c94028601d100b080fdc0012071306b1806fc03da01f1012e807d403f200d70388806ac194900d7838b81c4c124601bf03968228c0e120cd1036d81c640e160705038e81c9c15ce0563038f8091c19560d69078581c54059202ef01cf83c340e1e00b30471801b4001e0cc7062b8306c03360ee08004c1c9c1442071d023b83b4c0e5a0725066883fbc0e4601610394807441fe2072100a181c5c0b0608a3038281c1c0dba06db05e282f3c0e32070b038d81c3401f2098304c08232c051e071100d58028c122603cb064c8091c0042025b01288095404b20bd506cd82f7411f2091f05c08333c00aa0b8904a080a4c17620ba505ca82e5c173a014d008d806240272041d007e8035c01b200088147c0b141196098104c181c9c07ee072d039281c8c02c2072900e88050c0e2e0705038381b740db60bc505e781c640e16071b038682b9c051e056301e280ef40a360915001080bcc17aa00a701a682f74048e0abb05c08095404b2041d05c48366c0272091f008d80e36189a0bb0807cc1c9c1442071d023b83b4c0e5a0725066883fbc0e4601610394807441fe2072100a181c5c0b0608a3038281c1c0dba06db05e282f3c0e36071905d081c2c0e1a00f90388806ac0146091301e583264048e0021000f8096c04a20255012c82f541b360be3047c8247c17060ccf002a82e2c12820b9105d982e94130a0b9505cb82e74029a011b00c4804e4083a00fd006b81c7c01b20ccc807cc1c9c1442071d023b83b4c0e5a0725066883fbc0e460161039483fc40e420143038b8160c0e0a0707036e81b6c178a0bcf038c81c2c0e36070d05738155c0aa20563038f81014078a019d00cd8245401f20715016480ef4071a0021000f82e2c17aa045185c182f8a078b070f01d280c5415f9038d838e833441fde0717039281ca41fe2072100a1810140e5a072300b0807440e0a0707036e81b6c178a0bcf038d81c641742070b03868067403360915007c81c540732032301c68029c078a024705d9809540863091f06cd40ef60ac6072d039481c8c03a2071701de80846014e0ecc807cc058403a2014305d0802741d7e0cab00108007c04b60255012c82f541b360be3048f82e0c17160b9105d982e94130a0b9505cb82274173a089f00a68046c03120139020e803e408820c0901f980844177d0405839681c8c02c2072900e8832641efe0f0b005381c540592039901c640fde0e5a07250391805840e5201d100a181c5c0e1a008f001182634131203cb03888158c077a0ebf0389806fc124601ed00fc83c34016e03f1848a8379a079701ab076d40ef60e5a07290391807440e2e055702b183afc0e2a0399019180e3607260e8f01c54013612a608a3004481ca40e120cd107d881c9c1442071d023b81cac0db606dd038c81c2c0e0e0705038d81c340a8a0535029c8151c0e1e004d04ef817ec0b020c6b0278813cc09de04e9039081c940286038d071b836841d52071102e681c4c1ac6091100e08238c1fd602790178835241a3a0715063f81c8a05e302f1017b80fb4075703b704c340e360e52072b051081c740a72070d02fd814d413be071b0635813bc0e4a04f103908050c09d204f302a38151411460709066881cb404ce038d01e580b140756031d01d182b3407de04c9005880ef40e46071100d58326207570721038781ca40e120cd1036d81c640e16070501f582ae4077a03aa81e5c1c840e5605fb04ef81c740a8a070f02a3814e40e520709066881b6c0dba0719038581c1c0e0a071b0386833d4130e05cd00e0807a403e201ff0636828cc0796031d01d1839cc07de0a8301d981c44004a071481e5c1c840e1e07290384833440db60719038581c1407d60ab901da80eae0e260711048883faa071b072903928099c0e4201430395817ec13be071d02a38254c0e120cd10510811dc0dba0707038d81c34060e02f1017b83a0419ea072302e68132408320f1300e08110c1ac6038581598053e03d2012981fb82992009b0089038e81c9c0a8e0539029a8254c0e120cd107d88288408ee072b038d81c340e2e014f002680b14025204d70277817e405da0acd02c082bcc0a620d630389831ac132a04ff028183f8c124609ad038f81cb403520dbc8094c0134029e0089038b81c740e4e0539029a81ca41f620a21023b81cac0e36070d0392839bc0252072d02f7836840b020ea902a680494063f04f10134c34ac15a10129839281c24058a071d02a281c3c0e2e091502a381ca419a20477013481c44052a04c9009480c7c0e45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5cd027980704199201e9038f807c403f201ff07dd8330418da0023001580094007e0715048280b24073200b901778029408f3037301c94115e0e52072503908050c1cde070d036e81c1c0e36028f04af8228c0e3a0547029c814d40e1e071703848334414420477039581b6c0e32070b038281cb419e20091056681324086e0723020283efc03a2) (ReplayFast.packedGroup 1 0x115e0e4a070d036e81c1c0e36028f04af8228c0e3a0547029c814d40e1e0717039481c2419a20a21039581b6c0e32070b038280c1c0e420143022b836840b96))))
def a1 : List (Nat × Nat) := [(4,0x7c03a01c00cd06002d416009c04c824010e0800380120070010), (38,0xf805802700f807002400e0030010), (72,0xf807883a41c00cd06002a014209c04801fc0f804801c00bc030010), (107,0x2fc14009a04a01fc0ef07603a01800b405802bc140094048021c10007903b01c00bc05502400e0030010), (108,0x19a0c905a8264110085), (124,0x1f00d806002d01500a0048023010a06802400e0030010), (126,0xf807883a41c00c005a024011808502400e0030010), (148,0x2f20d4066832418a07402e01600aa014), (167,0x1f00d4066832418a08003c81d00d005c02c0154070014), (264,0x3f81800bf04001fc0ec06e02f0104070020), (307,0x3f41f00f107783801b40cd06203041600a804e024011806802a812008003801a8060020004), (308,0x2000fd07d03a81cc0dc06a830814407c), (316,0x8003f41d80dc06a82f016a07c), (327,0xf807883a419a0c004e024010a07c02400e0030010), (376,0x4001fe0da06082f016009c04c8248114040), (387,0x8003f41d80d506682f016a07c), (399,0x2000fd07d03a81cc0d5066830814407c), (422,0x3681820bf057827012408a), (450,0x7c035019a0c906282d413209504001e40e806802e01600aa038), (454,0x18dc1b40c205d016808403a), (469,0x7f83681820bf04f027012408a), (478,0x4001b40c105e02c015e0a004e0248114040), (482,0x3fc1b40c105f827012408a), (485,0x3f81de0c004001fc0ec05e02080e005e020), (504,0x3c41920b8058028812008802080d8062010), (507,0x4001fe0da06082f01600a004e0248114040), (514,0x7f03e01cc0d605a826412008704001b80d006102c0104070010), (536,0xa003000c204101f00ec070030), (552,0xc205a9051027804401e), (553,0xf207883a419e0cd06583241840a2), (554,0x1fa0f1074833c19a0cb06483081700b705a8290144034), (555,0x8003e01e20ee074838019a0c005e02d41540a8052027012008c04001f009003801800bc030010), (572,0xf505f02e016e0b5053025812a036)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7430376820b41b8204d1015883ff4060a0e95073c8209c05960f1301cc8200c004a01d30197833041cc60e270127805bc015b0d930411402261052082100a9820b404da079103a283704139e047d07168022412be097301558398416560adf041280c141046008b80dc83eea011309e10417820a4105a026d03dc8206c1042078f03a181bb41b8208a3013e829f4054e02f501828230c135e09b9074a839e41cf608270221839d405960aa9015880ff41c42032704018074c1cc6008901ab81aec122200a901bc833040d6e00870042402261052082f00b78200c13c2082104a48054c105a026d005680f5c130a09d5028a80de4037606c70518811ac03f606c50075400161f620089039381c240e3a072b06688001401160729026e83ef41f560de9038b4022e0e4e0a21023b81cac0dba0707038d81c341e5e071706f480ea413be05fb056e80f9c07da058102a2814d40a7202f70387831ac011604e9038a80496076609868002c02240e120cd107d881c9c1442071d023b81cac0db606dd038c81c2c0e0e0705038d81c34000a0b2d029f813740bee0fbd039082b640306043d021d82c7c151a090b06f48271c1396071f03918283c07e603f5038b81c440e1e0c97053d831ac1146096f0279813bc0e4a013d00af801340e260d63047180bb405d6002301d081c540132002505b58396c0176013101358010c0e5a0c6d06d9802460b1a05cc8026c17dc15560ea9075d4001601120709066883ec40e4e0a21038e811dc0e56071b03868013413660de900488001409ae04ef02fc82b5c087a043b02e382a34142a0a27050783fd2000b008907d881c240e3a070d038d81c1c0dba0727023b83344009a0de900488060c0e460ff103908271c0e22071704e5826cc12160729051081cac0e4a0e6f00a1804940e2601b30396817bc151a055302ac800141f3a00a184af8003e07ea04408002c1c940e46071f00af81ca40e2e07110390839bc0286071300d981cb41fee071500df81c3c11c60923038281c1c0dba06db05e282f3c0e36071905d081cac0e16070d03848228c12a602c9000e80774000a00a5004a802841ff6002105ea82f7417020b8900fb8260c13020bb305d882e2c174a0b8305ca82f7c172e0bd705ce82f44029a011b05e48003c00da020180978049a03ef0a5902e58018e0bd204e9028c400160e52071703888050c0e2601b3039683fdc0e2a070f0384833440db60705038581c64124601bf06bd8066c033a08e3038d82e8417260b8d05c281b740e0e070d06cd83fe4017600bf0002801c400da000f000682f2418ae0bd1002182f5c00560bdf05f282e0c130203cf05c580e2400c60bb2800ec057c02860ff700df8248c1a1601ed004a8028403ea020107fd801b40042000f060c82984003a0137808d804da036700a300e88342a030704c907f782a92024b0fb1004481c9c009a0de90048826c40e3a0477039581c6c0e1a012502f782a340aa60f110754804e6126603f30567404960112071d0384833441f620727023b801341bd20091038681b740e0e071b04d882b6c12be0fef039181ca41fe2072103928050c1cde09cb03878271c0e22071704d4826cc12160705036d82f14179e0a21039581c640e16072d00518074402c20d0b0092806740336018300108007c17aa01f7009c815cc03560247012a80974017201ed047c8247c0b2201b30667817340b8e0025050a82bfc09d2071501cc8092e1e52037b0107c0d840b690139838581c3417ba0b8105c481c5c0e3a0cd107f881c841cde072903928050c0e22072d005181b740e0e071b056d8257c1fde072300e88342c02c2070f038c80a3c13060981009c81c7c052a04130148811ac13e609f704fc82aec088e002b0107823cc034b01a506674083e171e0ba305918226c02c201d100a180a4c17620ba505ca82e5c113a0b9d044f8053402360bbb05838083c1812024a8149c2324123e0b9f05818227c03660259858382eea0273098104c18058401460d6900d3836d404a20259047c8247c00aa0ccf05d880a4c00560ba5055d82e54083a0b970188804e2052b070d036e81c1c0e36071d066882b6c12be070f038881c7c08260291022082aec08d603f3001581114065e0a0101cc83ca2051f0723039281cb402c2072900e881c440e2e00a300a1839bc0e36071905d081c2c0e1a0be305c182e2c1722028f05d28115c189501f78394833440e3a02cd0164825bc0e2a043d001280b7405b2008101bb807dc038301c100f640a3e0e36071905c882e94172a0b97044e8227c0e4607250396805840e220717005182e840e3a02f9038f80a3c082609f304fb827e4160e029505dd4115e03660b0300f68247c04ba0bb3012582614041e0b9c817cc058401460d6900d3836d404a20259047c8247c00aa0ccf05d98001c00560985055d82e74083a0297808d804e2051f0723039281cb402c20711038d81c340e3a071f02098110407e6028f014ac23cc034a0ccf0123800ac04a20abb014b80152051f0bbf02228152c08de0cdf028b4060e02c201d100518050c1dea0ac7076e8064c04aa01f900c18091c03da011700d2806cc18790125838b81c841cde072903928050c0e5a00a300e88342c1146070f038281c1c0dba06db05e282f3c0e36071905d081c2419a2070b038681c7419ca0fdd064c833b41fbe01f100ff834040e2a01a704828234c123e001f001580b240732071f001f82f5408260abb014882f8c17060b8b05c882ecc174a098501b082e5406f60b9700e082e74029a0c6c8048c271c0e2209cb04d8826a4136a09b3048581c2419a20a21038e811dc0e5606dd038381c6c0e1a05710147815f412be0091026b813bc15ae05c7067a8289c05f202c5067780bb4159a0a19058d8358a0123071d029c814d40e2e0729051081cac0e36070d0392839bc08ae07130491802441b420c690092402461cde0725038681b740e0e071b01478257c0e3a0547029c814d40e2e0729023b81c240e5a0cf10048833b419460294822bc39bc08ad) (ReplayFast.packedGroup 2 0x6ed03a283704139e047d07168287c13c2058102de802240fa6091100b78257c11420973015583984165602a7041280bd40372014307538341c051a0a9d00dfc39fc0732080280b7c20bc1052082100a9820b404da0dc100a68209403720e8d00a18209c02c20e81063380c1402220cb7041140536114607b903e982444105e0829040d81e440f1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x82500a1806fe037e0e828135c20a4105a026d03c881d1415be027d04118257c022202ab07308209403ef01b9075540226105e08290416809b40f72081b03c881e3c0e86) (ReplayFast.packedGroup 0 0x28f815583984051a))))
def a2 : List (Nat × Nat) := [(2,0x13807c0380120030010), (7,0x74034019a0c9063022010a048), (14,0xf807003581800b404b02000f2076030815c0aa04f021010407003501800bc04802200c0048014006), (38,0x3f41f20f107783b01cc0e406703081780b505702880f806e), (49,0x2000ff07e83e81ec0e006e835819c0cd05f02780fc05e), (68,0x7f03f41f00f107703981c80e006603241840c005a82a013209103e81c00d004802000e0030010), (69,0x7c038010007d03c81a00c205c02a813c070020), (72,0x8003f41f40f907602f00f8075), (80,0x74034019a0c90630308144092045022010c048), (86,0x5f81fc0ce06002000fe07602f010006e02f), (146,0x6d030417e0b704f027012408a), (155,0x15606b01d80bc05b02c015c0aa016), (156,0x3f41e80e807283341920a4), (166,0x1fc0f807303801aa0d0064830016a0ae054026412208704001a009a04802000e0030010), (183,0xfe07c03981c80e006803301920c206002f016a0b005702a013209104381f40d004802000e0030010), (193,0x74035c1a00cd06483081440990490228110048), (210,0x7f02b810007f03b01ac0bc03e01800bc054026), (217,0xf806002000fe07902c015c0aa04101c00d406002f), (223,0xf806c035c1a00cf064830016a0ae054026412208f044021410007f03c81a00b0048021010007002f01480880300120080038014004), (224,0x17807c03d410007903b01600aa038), (251,0x7c038010007d03c81a00c20550280134070020), (256,0x9a83500e805c02c01540a4014), (263,0xfe07d83c81d40da05b82d416607a), (293,0xfe07e83ec1e80ea06d02f01700b705a82900f4034), (300,0x1c0c1e40ea07201c80d4064), (309,0xf807003401920c206002d415e099048823c11808a04401f40d004d02000e0040010), (327,0x7c03601ae0d006783241800b505702a0132091047822010a08003f81e40d0061024010808003801780a40440180090040014004), (331,0x15606b01d80bc05b02c015c0aa046)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54702a28104c0abe058103018163c0b7e05b900a68086c08af0ebd048a802dc07af01f9010ec33941c120818810dc1b640dae04a70256811a2029b058f02688370408fa0413022180ff40abe02b101d48273c04fa02a704dc826bc118609bd053e80c1405ea08a30139824940a8e054500a68219c0f8a07a3037d820fc0eaa088d04088054c122a009d010d802dc07ae00bb07a080d5a029b058f02688370408fa0413022180ff4056203a904e7809f4054e09b904d78230c137a09c1053e80c1405ea08a304ac8256c04e60e2d02a38151405960f4b072080c9c130e014d00a98087408ad014d82af8151c0a8a014d010d8115e10de07bf04058027403a60f98810dc24941292021b01ab8244c0d8200b70235803dc0d7e00ea810dc25241ca609d5056380de401ee06c7007581b1408d5014d84928151c0a8a0dc1010d806ec06f209d501b380d5c19de0913049b8152c016e06bf005d803dc01d606f5041a81d340f360cc103df402261b8209cf023e838b40a8e0539029a81514000a0745041681bb40e86078f03c88206c105207b90136802240fda092700dd8053412be0973059580bd408ae07d307db83a9c122203fb06bd832c402820826822bc370412e60b2b01828188408fa09cf015382284105a000503f6806ec0d0a07b904718249c0c6a082904108054c0cde026d034c825241036078f03a181bb40cf2067b0314819740c220643032a81a340c760615030f819340d060adf01458196410460e9f030982d3402220fbb026880fec055a066303368191c0886061907e68106c0c92036f034a820bc1c6e055b068d81a4c043e0681011a8089c046e018506fa8331403de016b0333824440b46062b03458111c0cc204a5025e8164c144e0a29016780b440d1e05e30318818e41006061b0534818f40c09044782428121c09ee03f582c98128a06df011104a48054c04da016700c28065c040602350782807bc05230239011240536105a0005004481fb403760927041082524105201530136815140f72081b03c881e3c0e8606ed06e08273c08fa0e2d02a3814e40a6a014d03e983edc122204d106bd80504104e02cb020c8110c07fa036f06948124c090e0d1d0789833bc1ada02f501d88286c052205a102858116206df0827020c813440fa607b903f68238c1052081b041081e440f1e0743041681d1408fa09cf041780dbc1046011100b380fd416560b45046180ad4088b0b3b007440fd6083202cb017a80c141f92018500ea80f3e040601ee81b7c0b2c122208e3071682a5c04fe0f4b072080bd4054e002b04c38230c065e00410466801d403e20b0d0605801c403de0a3104798253406de01cf051c40536105a0005004481fb40376092704108252410520153013683704139e047d07168151c0a6a0545013e829f4054e02f5018282704079e082f071b8156c043e0581011b807a402860141041280534052103cf83dc81fb411c608290410820b41d2a0e7b073c8209c1cea02cb07108200c07620a310789807d404d702b5003640226000a082104a4820a402a6082d0136815140f72081b03c881e3c0e8606ed03a283704139e047d07168151c0112026b03e982444079e095f0450825cc05560e6105958209405ea01b900a183a9c03d20e3f01f6c07c4046e0e15010f40f3e04d607d30002802241052082100a9820b404da079102a3814e40a8a047d06e080f3c0ab20d6d04118044407da082500dc83a3402860c6701f9c057c104d03ed845181ee412220829040d81e3c0e8606ed06e08134405620ffd01d480c14100600250660806341bea01850413805ac0b2e0ea081e7c228c0a8a07b903e982444000a082104a48054c105a026d040d81e3c0e8606ed02a3811f41b8209cf01e7820940372014300f4807c403fe02370636800fc120a021f050f817bc0b0103cf8451815140f7207d304888206c0f22078f03a181bb4105a0dc104e7811f41c5a0547029a8134405620ffd017a80ea41006002501978330403e20e09041380b2c08320f4b069480a44090e0a1b067740ea607320f0e8148c13440f220745041380a4405960419069481214090e098701d0c269c19dd02f9816583d2c1e26002b01cc80cba04d7082103c881d141b8209cf023e838b40a8e00050135800140112055b04148208402a6082d01368151c08fa0dc104e7809f414fa02a70182827040b0202f90412806e41d1a014307dd807a4104e082301018104c1d620186817cc11f41b8209cf013e80a9c135e09bd04e0829f4060a02f502ad820841292082900a9820b404da0e2d02a3814d40a8a02b100a68208c0222029100a08057c1bea0c670101806ec037a0e09062d8200a052308230268820840f220745041380b2c08320d2902428121c19de09370536838ca029b04d106e0809f4054e09af0461829f4060a08a303dc820a41036082103c781d0c0dda0413022180ff4029a014100df811a402ca05d500c380d5c06be018d04888330a037f011107dc805be032a00e880a6c104c1b82027d0153826bc118608a303dc8206c1042079103c781d0c0dda0827028580b2c1e960ea1023483884064e05d3008882a0401d20911007783302011308290416809b40a8a07b9040d820840f22078f03a181bb40e8a0dc104e7811f41c5a0547029c814d4105e0089014881f4c029a095f0450825cc05560f67073082cac054e0437041280bd4060a0143075383a54051a01bf0413405361042094904148054c105a026d00a6805bc104a090d04f080bde037202dd80a180a56043e0293811b807a20523082104a4820a402a6082d013681e440e8a09cf023e838b40abe082300888059c0522026b84af825cc165602a70182809aa052308290410809f414fa02a701828230c1cf60185073c839d4032a028f85448110a011309cf023e80a3c1052082d0136802240c0605808147c20bc1052082d013681ee41036082103c881e3c0e8606ed03a2837041c5a09bf04e0833ec054e02f5018283a541cf60827013581f4c02de095f075382284051d) (ReplayFast.packedGroup 3 0x12b6129200ea822bc02dc158e091301ea83d8a029b0dc10158813440752047d04e7809f4054e08c3053e80c14011200050139824940a8e054500a6812b408ae04f184928219c10e607c504468054c09df0111048a83d22095b04d10451809cc124a0dc1020c82aa40886032701fe813a402a604ac8274c1bd4106a074d03cd81efc09cb0915026ec02dc01760cc08256c09cc124a0949010d81edc0f9a07c1004e80444158e0477807b803a204370915005b802ec01ee00410519803ac01d208df04728000c117a092d008881d3c1829014d86e080ac409a203a9023e8273c04fa02a704e0829f4060a00890002809cc124a))
def a3 : List (Nat × Nat) := [(68,0xf807883a41c00cc064830818009c04c82440e004802000e0030010), (166,0x3f81f00f107483801aa0cc06483081800b5057827013209104381e40e006102400e0030010), (183,0xb083300d805c028013408800c), (223,0x70033010006c03081700b004f026811004000c), (269,0x3381980c0054022010006c03401840b804d024011008203c01c00a404c02000c0040018006), (270,0x2f00fe07c02d810007903401840ae038), (309,0x2680d505a026412a07401e00e006a024), (327,0x2980d806a83401980c906302200d805c028013409000c), (328,0x2f808003f81f40ee07403781b00b803c), (329,0xbe83e010007903a01a00b0038), (330,0x7e03e010007d03c81d00d806802e0160078038), (366,0xfc07c02000fa07903a01b00d006102e0154078038), (379,0x7e03e010007d03c81b00d006102e0154078038), (380,0x73035c19e0c905a82b81500a204c825012208804380bc052018), (439,0x7c038019c07f03e81e40e8068030813c09a04601e00e004000e), (464,0x7903c41d20c906102ec1560a2), (468,0x6c02dc16a09904a022010e018), (487,0xb083e010007903b01d00d0038), (491,0x2820fe07c02d810007903401840ae038), (502,0x17907e02a011008003e81d00d806802e012008403801800a40440180090040014004), (505,0x1ac0c0030817c09e040), (506,0x7e03e01e40e406e03601aa0c405a02500e8054), (546,0x1980b403a01b00b8050026811007803801a809002800c), (547,0x7e03e01c80e006c035c1aa0d3066031016809c04a01d00b8054), (555,0x5001fe0f1068033c1800af048822010004101e00e0040010), (571,0xa083300d805c028013408800c), (598,0xa603300fa05c026812808800c), (622,0x6002a0110080034012008404101e00e006002901300880400180090040014006), (626,0x30015008804001a009004202080f007002901300880400180090040014006), (628,0x66030015008804001a009804802080f00700260100060020006), (631,0x7003000fe06102e013c09a04101e00e0052020), (632,0xfe070035819c0cc06002a00fa06102b0104070020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7db027480094101500fb86e0800140a8e00890139811f414fa09cf0153826f4124a054500a683a94016e01f904dc814c4056203a9046180bd40326095b0716814d402a60949017c803ec0b96032f02fb81f12065f08a304ad8370400620aa901974172e02820e0907dc82032065f00f7005d821cc0b9601110076403ee045a00f704ac8256c08260e3f02ac8110c07fa00fa817cc252402a60dc1015880ea4124a02730752802dc03f2095b010e817f405f204f10554800c6065e002b001840be61b8202b101d4803dc01760413017c8110c07fa00ea82fec256c1d7a05f783d981edc1a960aa8817cc228c1b8202f902e5c24b4117a07a303aa820441e8207e0817cc256c155202f90197800c6006207d080a6c00140112092506e08273c08fa0e2d02a381514029a07a703ab8210c0eb20869044881f1c1292026f048a8172c12be097304cf83d9c16560adf079181004060a0875043f802dc02aa05d5805d803dc0b5605d380748038c01d505cb83e3824541122026f042181e940eae06fd0492811f41b8209cf0451809f414fa02a70182826f4135e09b9005b802ec04aa01f90660814c4064e0aa904438172c102603a90158821fc0b9b01b9009f807a20b9709cf0012834b41d2603590449821d40ac605c980b8832aa029b00050044824941b8209cf023e838b40a8e0539029a8151404e6014d02778212c0ec2086d03d781d7c0f96015304a48257c122a097307b382cac15be04010182821e4016e011102e3c02ec01ee058d82d5803a209df00050139824941b8209cf023e838b409de0305053e82cac16d20973064d838f402a60949008880b5c0a7f0c8f00dc8050c0afa0c67011b8059c043e0e37064140b5e139e097302a082454135e028301398249408fa04d1015882b34193e0ce904af83a6c132e0a41016b8163419060e3702ad816fc1b36022d010f806ec0a7d05bf81ea8026406b5058d84b9833a41d360c9f04af809cc124a009d00e98366c018201f90673807bc0a7f01bd02c8413be000a0273049283704139e047d0716814fc0512058d00a98252409de0e3702df82cc40ae600b7005d807e401ee057d064781f0c0ea2087107b3816ac022204010074416fe129201530139824941b8209cf023e838b409a202b10730815041c7a09150088802dc032600bb007b808b41be20b19010f806f40b2e05ab007480ff40b7b04a302dcc12940b6b09e7027b416ae120e08b9045f8010411c20cc482cbc1ccc114a095e82c8c26f41372029b01bc8327c1332095e82c6c326c10c6097304cf83c8c09cb04e50432413be04e60925023e8370402a604ef02b9802dc03f2057d044283dcc10e1057d80dc839220ae70273048a838ac011607c28277c3704139e047d071680ac41d320e6102a0813bc1c79053f813982494139e047d071680a9c137a09b904b98326c02a6094902a082454016e022d029f838dc043e0b4900dd806f4191e02b101bc815c61332097d04af414fe139e047d071680a9c12e60541048a8326c02a6027304928320c1d2a0c9d029f83dcc1c79053f84e7811f41c5a02a704b98326c1962053f02a1c2954191d0541851b81cdc12bd053f81588273c08fa0e2d0153825cc1936094900a9826e4135e08c304de8270404e6055f0207832c40b0203fd03018163c0a7e00f70075803a40222046b035f81b1406b20ce3062d81a940659053f8153826bc124a00b705638244c1c5606cb01ab40536011200050139824940a8e0545023e83704139e08a3013e829f4054e030504d7805341096086d038181d7c0f5a07cb00a982454016e00bb008683304064e0aa90445813e4004a005100278205c05920ae307138107410f2051780af83c1209f309cf069683a4c11320f73043c4053608fa0dc104e7809f4054e09b904d7826f414fa030500448001404e6092502a3814e40a8a014d0598813e41c6e055b007280d9c08ae01930116811c40a17086504318139602a2008a8238c09cc02a6094905a4821c41c96087c822bc02dc158e091301ea80d5a06cf08a306e082aa4064e04e9074681f0c0ea206f903d08139201cb055b023e83704139e027d01538230c14fa03050139824940826045700c9807e401ee022d0072811c41ab603668238c09cc02a6094905a4821f402820fb9075883b0a01cb027d053e80c1411460273049280b2c1e96050b0193811a408e204e90088803940a07015304a4803b209f3027305988370404fa0a7d0182824940a0604f9075e813c4122a0141005b807e419ca01e900dc8221209f30dc1013e829f4060a0953045181324059604190554813e408850503813982cc41b82027d053e80c1412a6092502098140c1d7a0915005b8064c03f20531072a8145c19ca08668298c137c05c202e5028dc2d6403d10517872a833f41e66087c8281c104c1b82027d053e80c1412a608a3026480b2c1e960cb1027cc39541c42032702058395c013a04e9006380324158e07c303a881be40f420c570279c02ec1465014d823e83704139e027d0153826bc11860a7d018280bd4011200050139824941c5a0547029c814d40a8a04d1015880ea4029a0e3702ad813cc09f2051700a98140a0a2f07bf074380d9a0a0709590139824941292050301fe8110c12e2035901af8244c079200b704c3808b41692021f00de814560946050584f3812920a0704ff00a0806fc0f82080d048a83a141c1104ff843981f1402220915058e803a209f304d104518256c04e6092506e080b2c08320aa9022180c9c07fa04e900a982524043607c10088806fc01d20141007b834a4016e0ac702438244c07aa0a848279c156c1b8202b1026880ea408fa09cf013e80a9c137208c304de829f4060a02f504ac8256c04e6092507168151c0a8a0413022180ff408ae01f9007b808b409e6036700a9803ea06cf080b07048219a01f709490075803a4043e00fb00dd806f408d2046b01bc81424089a098701b3833ba09e7027d053e80c1411460273049280b2c1e96050b0193811a408e204e900728054c0959) (ReplayFast.packedGroup 3 0x2506fa805ac101e087d02e5c16841d4102f98451809cc124a0dc1026880ac4088603a901fe80be41d4a08a30492809cc016e00bb0274803dc03f2019304ac8054c129205cb008883d1c161200e9058c82d4402d60169045e8241c118208bf0717812fc090a09870466818140e6a0787053041816120e05ab0020817de0e720531801281d0209d30fb503ee403ee000a05470044809cc124a054500a683a94016e01f902be802ec032608a306e0803ec1662086503ef81f0c0ea206f903d08054c1982002b001282aa4101e087d0164805041c4e032f87dc821c201f7000502a38022404e6047d06e0829f4139e02a704de824940a8a014d0752802dc03f209b902988228c056203a9007d80be60f7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14d0752824941b8209cf023e838b40a8e00b700c9802ec03f2057d007d809ec12d60967013f80be41662086503ef81f0c0ea206f903d083f0410e201530660804441cb2) (ReplayFast.packedGroup 0 0x3ee0a8a))))
def a4 : List (Nat × Nat) := [(24,0x39816c0ae054029c144029), (114,0x7f83f01f00f1070035019e0cc064830015e0a804c824410e07d03c81a00c204802080e0030010), (125,0xf807883a41c00cc06483081800b504e026412208704001f40f207003081200820380100060020006), (166,0x1f00f107483801980c9061030016a0af04e026412207002400e0030010), (363,0x3e01e20d506483081800b505782a0140099048823c11a08a04402180fa07903801b00d006102e0104070018), (407,0x2c00e006a033810006102e01600a8020), (435,0x1ae0d406803301920c206002bc150099047021c100068024010808203c01c0080030010), (555,0x14007f83b81800b005782a811c08002080f0070020), (568,0x17c0b003f01c00d606a03380fa0790308134082020), (626,0xf8070035019808003e81e40d00610278130070020), (628,0x2500ce05b02b815008803401380900380180060020006), (631,0xf807883981c80e006603241840c005a82bc15009c04c824410c07903801a00c204802080e0030010), (633,0x50415006801c00a404c008), (636,0x3e01e20e006002bc1540a604882380f006102e013408203c01c00c005c020), (639,0xd606703301800a804001b00c205c02b013408804101e00e004000c), (641,0xa603300fa061028013409400c), (642,0x7a03741b60d806a8310128054), (645,0xf8070035019c0cc04001f40f20680308130070020), (650,0x3d01b60d806a8310128054), (651,0x14e06701b80c2057027813408c00e), (653,0x17807c02f01700b5052025010007d03c81a00b0038), (664,0xb601780a404e013), (671,0x3e01e20e006a03401840b0057822810c08404001f40f207003601a00c205c028013c078038), (672,0x1e20c906102c01500990450218108028), (673,0xe406a033018a0c2045021810804d), (696,0xc2059822810c084), (697,0x3e01c00d4068030815009104402180fa07903401840b804101c00c4040010), (702,0x17807c02000fa07903401840aa038), (710,0x5302500cc05402200d806802e014009a04802201080700300148060024010), (712,0x3d01b00c205a826412809104782341140880430210068018), (715,0xc20450218108013), (725,0x2500a804401a009a04802100e006002900c004802000d), (730,0x3f01c00dd069833013805c), (732,0x7e03d01c00dd06c03541980c404e02500b8054), (734,0x3f01e80e006c03541980c404e02500b8054), (735,0xff07702c015e0aa053010407e037), (739,0x2820cc05402200d806802e014009a04802201080700300148060024010), (740,0x2fc0fe04001fc0f206e02b813c082037), (741,0x7f83781ae0c905b826410e056), (742,0x17807c02000fa079034015c0aa038), (745,0xa603300d805c027813408800c), (746,0x2820cc05402200d806802e013c09a04802201080700300148060024010), (763,0xb605700a404e013), (766,0x7f03e01cc0e0066032416c0ae054026411c08804382000f206803080e0050020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb45022180ad4092603fd008a8028c0d9606c503f98219c037608e300a08340a0d8b015304a4805e40fea07f9008881b120daf04f90074405e61292015300bc41b2e0d9607f30437806ec11c60d0300a0834a20d97015304a481b2c02f301bb04718340c00da0179007d41b2e0fea08010088834a40d8b00e9035fc050402be04f980ca8062206cf01bb047180876180e006c808ac1f6c0f9e07dd00a982524037608e300888111201f700f3007440396124a047d06e0809f414fa0305007281bf40eae07a50421822440f8e07fb01378245403760f528072c11f41b8209cf013e80a9c135e08c3053e80c14124a0273027c80454166203670072802dc043a01f902be81f0a01cb0dc1023e809f414fa030504e780a9c118609af027c8045404e60915007d81f0c1d7a0ac70756838dc01c904f98139809f411460925043681f2c0ffe015304a48245411c600b70602802ec029a03270024813e2022b0273023e8370404fa0a7d018282494139e0115005b807e4045a021d03df81ed402a6094900dd807bc03d2021f00a0838dc0f8a07cd01658106403a60e2103db40876124a0273023e8370404fa0a7d0182802dc03f200bb00c98273c054e09af04618228c029a08e1019382aa4043a02c905718389c0d7e0049036281b1e0dea083503a680be40fe506c580c982524180a08e30360c1fd41bf207f8835fc09cc1a5a035902788388c1bf20ece810ec2384124a0273005b807e4043a00250329c1fac100a06eb03a080be603760eb6810ec09cc139e0e9306968087409e1014d85198010411be08e3047281fbc0dd2073d062b4045604e6047d013e829f4060a0925047e824540f6a01bb007d82b1c03f200bf00f4801b4028202b503e280b2c08320f13071080ec201f70913048a8273c04fa02a704d78387c0f6e009d004f839440f9900e3800280224124a0dc104e7811f41c5a0547029c81514029a0ea5007d81e9c0dfa075703d28210c0eb20869044881f8c0f8e0949013780be412be08a104b98267c1ece0b2b015383c8c080202f50182821fc1e0e00b700dc80554017601f9007b808b40b560cc500f782d24044a00eb00748239c12960f7504a38038c1126011500e7830f205f308910137821a4129207c7042181e940eae06fd03d38249408fa0dc104e78228c05f2087f00dc805541d1a0887009f807a41fd601f100fc807fc046e0cc1005c831b4169200250051800fc143e08130449823bc073205ef07948377205f308a303e38210c0f4a0757037e8370409a202b107fe80ea4060a02f90409403ee0a8a008900a683a94000a092506e08273c08fa0e2d02a3809cc01f60653042581d8410da07af038181d7c0f5a07cb03f38054c1292095f0450825cc133e02ab07b382cac054e0f23021b810ac080202f501828220c1d5e00b707eb80a34032600bb005e803dc045a05ab0662803ac01d208f7008881a44102e0399017580b3c1116013d079e8061c11320165071f8156408de021f02268071c19de06bb81b1829d20ca700fb00448001404e6054500a683a94124a0dc104e7811f41c5a0547022782cc40c9e065300c9802ec03f200bd007b815f4191e0753043281f7c0f860751037c81e841142097304cf80aac1ece015304a4816ac198a0b2b02158100411ee02f50182803ac01d20111043880a340d22080f01cc83a7410fa01410676807a4030e088505ac805940ab209d9023781a96089609868348c02641ccd0653813982494139e047d0716802dc017203050595825cc1936036506478054c129200a3004c8050c0afa0c83074d8080c046e039905a48355c1eea0c9d06f9838f20c9f02730492838b414fa02a70182825cc016e0c8f030bc07e40af9044f813983a94124a0dc104e7811f41c5a04d10158839840a82036502278183c06e60e3d000382afc0532098b017640dce1b8202b1073080a3406e5060f805b802e4060a0099067483a6a06e70c9b04a48054c056204d101398370403f20373074d80e641eb602eb064e825ec0282095f00f4826640ba301bb02a5c06f414e90373807b802f403f200bb01b283a940132002501b98016e11f6005a8227c37041c5a02b1073080d941936094900a9809cc1d4a0925053e80a9c060a09bd0461826e4016e00bb00fc802f401ee0375074d80264004a03730020838f411ee0111002d80e4e1d720f4681bac0ac407320f5b05ac83274028201e881b9c0d940b2e0c9b0752837041c1200990012832741466004106588237c11ee03fd002d803ac117608b104968330206cb0789039d8257a01f700890002809cc0a8a014d0752824940a8e047d06e08228c01f6084b043681c0c0ebe07ad03e581f9c02a6094901b28220c1d1a088b009e80dcc04fe087900888057c1e8e018900108007c031a019300ca816ac017200e905658313a06e707cb03d681d7c0e06084b04518370414fa0305005b8064c01760fb90660821e400560025020982b8c102d036583e581eb40ebe070304258228c1b8204d1015883ff407520305040b80be61e8600b6807dc254c1146095904ad80224000a027302a2805341d4a092506e08273c08fa0e2d02a3814e401f60305067d829f416560ffd06f2809ec12d6028104b48259c118609af05978137c099204d1021b8192c192a0647017c81bd40e9a079b05cd81efc0fb60865043382f14174a057d07ee82f2c03f2080b06e2802e4073203d105c08025407260b8901b082ec205f3066b0002809cc1d4a092500a980be41b36019300fc815f410fa0df3043840be6000a027304518181402a6066f0332819a40c3a06270309819640c46095904ad818b40cf2067b0314819740c220643032a81a340c760615030f819340d0600a50051802640c7e0695031b80be40732100b017780e2c0726093702a6829b4056605a501b080d9406ea03730340816040d1e054b030b81a24130e062f031981a1c0bde05d104f78113c0d26067503308193c0c1d02f9840780be41019060583ee81f7c05f301b90643403ee114600890002809cc01f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9cf023e838b4016e00b9018280084003e0a7d05958379404f6096b01408259c1186001103df81ed40f760735037281e1c0f6607c100a98252403760ba1008883144172607c305c681344175a0b45022182f8c056a03fd05ea803a4179a00f305e48181611d2006c8008c007c0042027307528228c1b8206c5059881814002206f503a681e6c0fe6086500a88050c1fd50011804a809cc16620ea50451824941b82015304a4800441d460141036c81ba40e7a078b03fa81fdc18c6057c836cc06ec11c601e900f88300c0d97004700a64004612a608a304ac8370409920e8d068e81fdc0ea206f903d0821c405760e2900888004401de0ca88302c228c1b8207db03ef83a340c0906c581398249409a2) (ReplayFast.packedGroup 0 0x461b82))))
def a5 : List (Nat × Nat) := [(8,0xa003e01e20e407003301920c206002d015c0a80510270132092048821c10808003e81e40d006102401040780380180060020006), (45,0x9702b807c030017809801c00d), (113,0xf807883a41c00cc06483081800b504e026412207002400e0030010), (114,0xf807883801980c906103001680af054026412208703e81c00d004802080e0030010), (125,0x9a83300d805c028013408800c), (138,0x19c0cc05a02b80fa079030811007803801700a402800c), (166,0x12805a02a011006802400e00600290130060020006), (188,0xf806602d010007d03c81a00c204d02200f0070035014808402800c), (270,0x2d00e806c01e00e006a030015009002800c), (380,0x5041680a804401f40f2068024010807803801a80c005202200c004802000a), (434,0x1840ae045021810802e), (435,0x5a01f40f206c01e00e006a03001500a402800c), (441,0x2820f806a834019e0cc064830816a0ae054026412208f04502180fa079034018409004101c00a4030010), (442,0xbc03e01aa0c205e02dc16a0a404c822811008604202000fa0790340184070018), (457,0x2980e0066030010006c03081700a004f0268104078038018008001e00c), (551,0x3e01e20e006a83301920c206002d415c0a804c824410c07d03c81a00c204802080e0030010), (636,0xa6838010006102f01700b0050), (677,0x5c02d416409403e81e40ea034), (744,0x2e016a0b204a01f40f2075), (770,0x9a02d00e803c01c00d4028005), (775,0x2800d806103001320940488228110086042020008203c01c00c005e018), (779,0x14107c02000fa07903401840aa038), (807,0x3e01a80d00610300160099048823811008603e81e40d006102080e0060010), (809,0x14105b02d015008803e81e40d004801e00e006c0300148088030010), (840,0x12e057010406e03001780a805200e), (850,0x67832c17409e04e024811404b), (861,0x3d01e60b805b82d4128034), (863,0x14d07002000f206102e015c0a004f), (864,0x5801c00d606702d01000790308134068020), (867,0x14106602d015008803e81e40d004c02400f00700300148088030010), (869,0x4a01680a804401a009003f01c00c005e02b0148060020006), (875,0x70033010006c03081780b8058028013408800c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3730307411161f12036480fec135c1b820303064f829f41c5a082d03c8820840f720e5d03e98379412920ffd04b58208c0fda0b450221806ec11c600e5016b8126c03fa0271029440b5e10420f930412407f60fda08e30416806ec124e04d704b58110c1222081b03c78334c056a03fd024d80d9c00da0c0f0590823cc03ea082f00f782bc4039e01c9061f40396124e04d704b58110c12920153008883ddc056a03fd0222401f609ae0dc101818327c08fa0a7d055a825cc139e0e2d0002809f41cba054102cb8257c124a091504cb82664114e06e303ca81ebc04de00e505a281e34149201bb047180ad41d6e006d0681802e400ea01f50020807bc0276007d064e83a6c059e05a701e680e2201cb0005000c83704139e047d071682ad412e60303053e809f41cba04d7064f8257c0f5e026f02a08245419360949049282da41c7a09af04e0800e4045a00e30647806e416920e3702fc81ec41f0a05808071c08b403f20303064f825cc12be07af03ca81b8c114e0597053e826e4137a02b1067483a6c01120ce302c8806f403de021f00e9813b416420c828044c02fc03f200bb00dd8238c155a01ef00208331400f608a90039400e609ae03030566838f419360e5d023e802e4007202bf01588323c19fa0ed1026b8355c09620e9b0295802740be60c82801cc397401720c9f04af8265c139e0ce9030783a6c013a009f052f8320a00330dc104e7811f41c5a0ab504b980c0c14fa027d072e8135c193e095f03d7809bc132e0541048a8326c12920925014582da4135e08c300a98006405ae078d0382800e4016d0019872e809bc193609490492838f4191e057d067e807e403fa0237005b802e416920175036681b0c0daa0f050008c158c06b5000386e08273c08fa0e2d02a381514000a00890071800440e120273007281c1c1d4a00050384809cc124a0dc104e7811f41c5a000303da815040f6601bb04b982cac054e02f50182802dc200a0e4700fc80fec03de01e9009d83f4c19620abd03e04000e1d4a00050384809cc124a0dc104e7811f41c5a070b005d807e40afa0003019281fda000700bf005d806ec11c60aad05a18010400da08b504548000c003204ad000b80ad4055e0c8e8256c06ec017e08e3003682d0c189200f704638235c11aa0eb70495824b4095a08348385c3a94000a07090139824941b8209cf023e838b4016e00b90182829f4165608c304b98326c06ca070500a98252401460c8f0641806e40286057d011b82d241c7e0e3d00888001c18ce029900af83e0c09920c9c8384c24941b8209cf023e838b40f4e06fd03ab81e9410860759044881f1c0ff6095f01378245403760973075b82cac060a00b68072c004401c6008906e08273c08fa0e2d02a3814e40a6a05450002809cc01ca070783b081ebc0ffe095f0450825cc1fae0305059540396000a0273049283704139e047d0716803940a7e07bf03da8150402a6094900dd825cc16560adf018281f04016e10050088808b41c8e0f49010f81ade1c6e0e98829fc09cc124a0dc104e7811f41c5a053f005b802ec03f200bf02be8391c064a01bb047183124155a0b430020801b4116a02b504548000c0032001704638235c1d6e003904a4820d2064b0e3903c681cfc00d302ad04af400e6045a00bf00fc802ec037608e3062482ab400e20b4300f78087c044a00410036822d4129a091d003d8250c11520653000180c9400d20039001a81adc00c9053f86e08273c08fa0e2d018282cac16d208c304b9838f41936011100a9825240a7e070582cb8326c1b8204d1064f82d1412be02b5045381b8c0f2a078d00bc806ec11c6006d003a81bee007e08ab066240396000a0273049283704139e047d07168240c122a0e2b03df81ed40a82015300dd825cc165602a7056f80c1405160fbb02b98134407f602ad022181b9c083600e501b7812c4095e04b3074c812941c6e055b02c98289c043e05e3011681bae07aa0ac68373c29ec1d2d00e582688370405d603b1023e8110c000a027300a983eec0222092504e7838b40836036f074c838dc0b42021f0223808d4030a0df500b5812f2002300e3000280224124a054702a28370401ca0ea5000881bf40eae07a50421821a4112207e303e381fec1292026f00dd835ec1d6e04df005b802e4060a0b2b05a28230c0db602b50372c005410fd06db8471806ec06ce006d002381b2e00ea00408008c15140112000502a38038c01ca0ea50451824941b82027300088212c10da070303af81eb40f9607e703ff8054c129208e30360802ec01ee05ab00a6800fc198a002b0012822ac102e00e90164804441c4e08788360c1f2c0ffe08e303d681d7c0e06086d04258228c12b2095b06e08273c08fa0e2d005b802e4060a0021000f8025414fa0b2b06f2825ac118608790088808e401d20acb05308031401920fe10441408e601de06cb058540046011200050139815140a8e00e3007283a9411460925029c814d408fa0dc100088095403f200bf007b808b40afa06c103df81ed40f760735037281e1c0f86015304a4806ec09a201ef00f48087c044a014103e281064088603fd011c809fc0f82011100748241c118208bf00368305c0bfb02b5000b408e609a20dc1023e81f140832044301fe80b2c000a07bf04a48054c12b209cf0716829f4054e02f501828230c01d2011103e083dd40bfa07cd02d3808f404720e9107a683c4a0d83000502a3807e40afa00f7005f802ec032608a302a2811f41b8209cf00a6823840d8a002b00128194c05920e270360809ec12d606db059881fdc0ea206f9017c41b6e0a8e054506e08001409a2044301fe81b6c0fe607ef039e81fd402a6094902d581b76022200e8836dc13440592054702a283704000a01bb047182ab40db201ef00f4801c400da08a902d3805041c8a0ea10712805ac1f8d06c186e0829f415520305036c81b040fe506d980dd8238c155a01e90036822a402820e2e8362c1f540e7206e7017c81f3a0023027307528254c1146095904ad824940021) (ReplayFast.packedGroup 2 0x7af01378111406e600e30647806e414aa0cfd06588117c193a0581009f817e40b2301e90256c08dc169100e381818327c12e60ffd04af81ebc04de092501588038c0c1d037386e08273c08fa0e2d053e83ff4159a0445064f8257c0f5e026f064d825240a82037306478050c0afa0cb3011b8320c1c7e0b4881b9c09bc06ca0ea50492837040562))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fb0087808e4029a01e900f5823941286004b068f8311201c70ea5026b8370406060c9f023e829f4156a097304de82704139e0e2d07fe82b341936054104af80d941292) (ReplayFast.packedGroup 0 0x27f01bb06bd4012e12920179007481fbc0dd2073d03c581fd401de))))
def a6 : List (Nat × Nat) := [(1,0x7c03c41d20e006603241840c004e026412207002400e0030010), (8,0x7882f81600af05502980de02e), (12,0x3e01e20e106603241840c005782a013209103e81c00d006102400e0030010), (28,0x14007883981c20ce06603241840c005a82bc154099048822811008604202000c004801e00e0060018), (37,0x1f00ce06602d015008804001f40f206803081780b8058028013409004401f80f007403801800bc05202100f00700300140080038018006), (52,0x6a830814409904a8248114086), (62,0x3e01e20e607083301920c206002bc15009c04c82440e006802400e0030010), (68,0x14107c02a011008003e81e40d004802100f007003701a80c005202200c004802000a), (113,0xf807883901c20cc06483081800b505702a013209103e81c00d004802080e0030010), (114,0xe407083401980c905a028013809904a823c11008704201f40e8061027813409003801a809003000c), (159,0x1f00b4054022010007d03c81a00b004802100f007003501800bc05202200c004802000a), (254,0x3e01c80e106803301920c206002c015c0a804e026412208403e81a009004001c006002000c), (284,0x29a0b405402200d806802400fc07803801800bc05202400c0040018006), (363,0x6c03501a00cc064830818008f044021c090040), (402,0x12806a83241840b4054026412208a04301a009004101c00d0030010), (546,0x67030815c097047822810c084), (598,0xbc83f00fa079036015409a041), (671,0xf807883801980c906103001680af054026412208603e81e40e0068030812008203801800a4030010), (712,0xfc07c02000fa07903a01b00d005802a8134082038), (766,0x11406a82640a801c00c0054024004), (859,0x3f41e20d506803241800b005782a0132091045021810007e03801a009004101c0080030010), (864,0x2800f807883301920c206002d0150099048821c10007803601a00c205c024010407803801800bc030010), (866,0x14105a02b815008803e81e40d004801e00e006002e0148088030010), (869,0x9a82a00d003801800a404c024), (876,0x17809a04a01f00d605a02a011008003e81e40d006102400f007003501800a4030010), (877,0x2d015007d03c81b00d003f01e00e006a03001780a402800c), (878,0x14c06601b00c205c027813408800c), (882,0x1c00d404a818006a015), (883,0x1cc0d606a83381920c70610300150099048822810c080034013c09004101c0080030010), (885,0x14007f830017e0af0400104070020), (893,0x9402a0110068024011408403801800a404802200c004802000a), (900,0x3e01e20e006483081800b4054026412208603e81a00c004802080e0030010)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29b00fe8088c0efa013b00dd806f40362006b023481de40d8e05f302c0835b406c6059902ec8110c12de03c781c480f1c0bbe06cd8553814ba0bb3049b0249814bc0bb205868234c133408260443024d811a40b02038102f981b1e0f0a06c580518163e034e06b88280c05c4048d046982b6815640ac2052f03c281404085700a302c540e060b0202b7828e811a2027701e9009d807ba04470419010bc0b4c157501fd82668228c0eee094903b381e0c0ee20763039781b8402a6052702c0807f40ef201110074803b407fa00db0221810640efa026500a08311403d101fd83c18156416ca0785067281df200fb01bd02c78087a006b077303b281cc41b8209cf023e838b400fa076f02a281d9c122a092503c1809bc0eee094903b981d940e620dc104e7811f41c5a05470187802dc045a004f001a8257c12e602a7002881dec16920a1f0809817e4068e05808028c0adc1cc1003586e0815140a8e078303b7824940ece0915013780c3c016e004f0116807e40eee0949023e8273c04fa02a704e0812840f0a003503bd806e4169201e902fc813641f2205808027c1d9c0ee20763039781b8405f2076a801ac1334139e047d06e0809f4054e09c1025081e14137209af04de8151c0a8a076f049281e0c04de0767048a80c3c016e00bb039781b840ec60771045183304064e01f9007b807f40eee05ab0086809541292077303b280e04006a022303bc801ac0856004900148013c00a20c0504728085c08860419020e81df40d8701710782412860be60e34810bc308401ee01f904a480ff409420af10622824dc01b60c13010b803aa085704cd03b7834b406b2035d03c2815b40ac600a702158110c0832077d035cc05c40b1701d10123410ae0f0a04cd03b7810ac09360abb0297805cc1d7e024703b680744075f02d303be4088e045a01f90492809bc12920547029c806f40b16058f00f7833bc15060b4901118250c126e035905788252c00920c3f0610823b41809006b84de8316c075e0a90801ac02ec11460cc10193802fc03f201bb047182ab4011201ef060283314128600490454800d400e6006b0033825341236006481c0c0c9c04fa047d04e78293c0826055f071383a4c0a3a046901af800940d72076d01c080e0e070602c381be80b0c06f501fd86e081ddc0ece07710397816ac1292078303b181dcc0eca06e103988273c08fa0e2d02928054c0a4e057d03bd807f412be08a104b980fec198a08ef0471835e4056e076a80fec1e0c0eee047d06e08273c04fa02a704e081604149e055b03bc81e1402220ce500748038e1c9e077c800ac1dbc0a8a0767048a824940f06026f03bb825240ee2076303b981d940e5e06e1039883704139e047d07168151c0efe0153000a81da401c60a7d059583e941bca08c304b981de412be000700888228c04f6096b062c807f401d200ed01fe8036c088604d302618318c0efa01e900f58057c036e01b100eb8062414a6027780c68099611ca08ab001f407f60e62076503b98257c1146077105d082e4c171a0b8503b781d9c122a0763039781b8401de00f70660802dc01720021000f8011c17ca0b0b05ec82394191100e383bf81dbc0ece091503b881d8c0ee60765039781b840e620dc107168008c1fca00b704c48262c032600bb0153825cc12be08a30660800ac15760e27020c81de41bf2077c800ac1dcc0eca073106e08273c08fa0e2d000a801f614fa0b2b013e82a52002b077f03b7815140ece091503b881d8c0ee60765039781b840e620dc104e7811f41c5a0547001183f94016e098904c582634131e00bb015383ad4135e097302ad8257c06be08a306614000e0a8e047d06e08273c000a0003040e82134106e0cbd06f08249404de0949026f8132409a204d7048a82104107a084500a8806e40afa01f9011b802dc16920305000a81f5c19da084f071f820ec02220c76800ac2114109a047d04e782da41c6e083b00888324418cd000386e08273c08fa0e2d02a3814e40a6a054500028000c156a0303026b8230c12e60c9f003e807f4124a0ea5007182d14002a0c9b02a08165c12be036504a48229c0dc6079503d781e341492026f00dd80ad41d6e06db005c40056000a09cf023e83704156a08c304b9807f401c604d701818327c14fa09af04de827041c5a095b04b380ba407620015013b809bc04e6026502c0814ac11320d6d02ef817640d830aef0025c0db414ad0015823e8370406060a7d013f80a0409ae0b4504e782ad41186097300fe824940096001503e581efc0f6a01bb036083e4c0f8506c183e081ecc0f7607cb026b825ac088608a307528334c09360b21029681f3402e601a70051802e404aa01f9005e804341ad20ddb05788014c1e0a094300a580352002b04d706e0825ac08860b4507528005410da07ff043c8238c0d820f93044141b0610da094903ff81f9c124a04d7015a80ff409360b2102968226402e601a700518317c01720255005f8092400da0179810b8174a002b04d706e0825ac08860967045182d141d4a0c9f00bc80aec081608c50495822b40d860015037c81e8418420c57036041b0e0fe60f9303fb41b0603760aad000a807c415e1017985a283a94124a02b5024d8124c164205290296817e402f200b9005d80954017e014d047081b1406e607f50400805cc1ad201d100ea8183e097607f881b9c06ec1a5d017987528249402fa017904a4805fe0fb600a30437405f60f9e017b80518200202f301bb047181b6c00da07e900fa808ac02ef01ef00bac08f40445004b826b8370408fa0303053e825ac0886027f01408228c168a09cf055a8230c12e601fd0752824941eee02b501fe805d4009607bf03da81f041292015300dd8044401d201fb007b83df403d1017587528249410da07e7043c8252402a60111023b81b0200970ea5049280454009600bb00fc803dc029a08e103638252402a600e900bd8044403d201bb03fa4012e124a00b7005c805dc02fa017f0010805d4003e0095002581bd4106a074d03cd804fc0fe5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x64d03be805240b020067028e833620293077d03bc81dcc0eca0c9700a4834a40913048706b6405260efa07790086807e40f06077103b181e140ace0937061c830fc01aa01490782807ac02e6007382d3812e200cf061903be8199c0d0e0663030e8192c0cda076d031b81cc40cba061f034181a040b0205f302fc8147c0a3a069703c281a4c0ce204a7033a812e4014604850244807540c7a0987032f81a240c160361031840196004a00bb02d5802fc03f2094900dd8238c155a01ef060283314181a08f10454801cc00ce094d071d8019208d3094900a981b7203fb04cd03b681dbc124a07830137815140ece09150187802dc01ee01f9012a802ec05fe077303b281cc40a8e0539023e8273c1382) (ReplayFast.packedGroup 0 0x19e0cee077905a6819640c26076d03b4818b40d320783033d81a340c76))))
def a7 : List (Nat × Nat) := [(1,0x1f00f107483301920c004e026412207002400e0030010), (10,0x3e01e20e907003301920c004e026012207d02400e0030010), (26,0x7c03c41d20e106603241800af04c02440fa07002400e0030010), (37,0x3e81e60be05e02ec16e0aa), (39,0x2820b4054026011007d03c81a009003c01c00c0030010), (40,0x1aa0c905a8244110085), (50,0x2820f807202d415008804001f40f2068026812008804201e00e006a03001780a404e02200c004802000a), (51,0x1cc0e207003681a80d306803201880a083e01e80f107603981c80e106c03541a00ce063031416a0b0057028413c09c04c025811408003901c00d006603201800ac054026812008203801b006001c006), (53,0x1f00f406002d415009804a0234070034), (57,0x6f03601ae0c605b82580ee056), (62,0x2f80f506a82d410007d03c81b00b803c), (113,0x3601aa0d0064826011008702b012008a018), (157,0xbc03e010007903a01a00ae038), (186,0x2f80fc04001fc0fa07703a01b007e03c), (187,0x2f817807e03e010007f03e81e40e806c03400fc078038), (188,0x2980cc03e81ec0ea06c027813408800c), (189,0x1fc0b402080fc06802f), (190,0x1fc0b4057010407e034), (191,0x1fc0cc057013008203f), (254,0x1f00f107483841aa0cc064830016a0a6050826012208d045022010e07d038019809003801b00bc03000c), (267,0x35c18c0b70530238110087), (273,0x35c1920b70530238110087), (306,0x9402a00d004501c00c0052005), (315,0xb082a00d004501c00c0052005), (347,0x10107703841a00cf063028411c04e), (353,0x3541780b805a82c8148034), (441,0x13405a01f40f203c01c00d4052014), (448,0x7883b81d80e1068033c18c0b005082380e004e), (449,0xd505f82f01700b705a829012e034), (471,0x16e09804b821c0ac018), (483,0x10007f83d81de0e106c03541a00b7059029813c09604902280c0036), (533,0x2fc0fe04001fc0f206e02f015c08202f), (564,0xa603300fa061027813408800c), (580,0xff07883bc1c80d706a834c1840a2), (592,0x7f83c41d80e106802c015e070), (640,0x17e07f02000fe076037015c09e03e), (709,0x17e07f02000fe07903701780ae03e), (711,0x17e07f02000fe07902b813c07c02f), (775,0x7b03601a40c605a02580ac034), (860,0x17e07f02000fe079037015c09e03e), (864,0x7f83e81e60e106f82f81780b7055027012408a), (865,0x14e06701fc0dc057027813408c00e), (866,0x17e07f02000fe07902b813c08202f), (867,0x2fc0fe04c02000f2057027810405e018), (870,0x4001c20de06c03541a00ba04f0248114060)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd500c482f34031a019505e48122604ca046881e9c207c0f7a091504288216402a60925042e809bc1292083303a581e640eea06f30539813ec060a02a904de8230c135e09b9024480bfc075a00b901e98026409fb035f01918202209f7081f03de8245410a2085900a98228c124a085d013781dd41062079703a481bc41e8e00b700af8064c017600f7042b837c4198205ab023480b2c064e0265055d83314183a0a0b04738032c092b0a0302a441226103e07bd048a8228c1066074b03cc81dd40de60a73041881e5c0e9206f104d780a8406b2035706b880c9c10120cc1004f802ec155d0049800182144000a085900a98228c103e0925042e809bc18e60949041981d2c0f3207750379829cc1062079703a481bc4139e0049067d829f41f4a02a5054b809f404f6096b04b48259c118609b9042981f64122603ad029d81244068203a501cf81fc4101201bb06288026410aa0aaf00fc808b403d20e0905188087c028e08570430817bc1a52048902c041246103e0913042c8249410ba026f03ba80bfc067200b9017480bbc0146009900528051c0582086104048138c0b42038a81d6c207c1226085100888054c12a608a30419820c4174e0b9105c582e0c0e92074b037981bc4178a0bcb04928217404de094903cb81e640f7a02ff005b802e40042001f06e28025417c60b8105ea82e24179a0b8f05d882f2417520985047280c86172a0b9705ce82b2c01de0b0b0023833020093000304288001410b20153045181d240e9606f3037882f141796081f04928217404de0c73041981e640eea0a73041881e5c05ea030507c68012404fa027f04b58259c0fb20853048980444016e0f4907a38064c017601f90430805ac02b6015f07dc837c410ae0147042a834a40972048502d08168c173a080900f782e5c03760b9503f882ea405620b8f017582e24074a0f4105d54012600060775018282144000a085900a98228c103e0925042e809bc18e60949041981d2c0f3206f30539820c40f2e074903788273c054e09bd04d7826e4002a01f9005e802fc045a057d042a80194009207d9017f81ef406ba07f100dd807bc044a094b01d680b7c056a0d6b01a0801b410120321047b823ac11d2009900ec80164128a0a5281d6c000c0eea085d063980014103e026f04e782494060a083303a581e640de60a730153826bc002a01f9042c826f41372057d042a82144129201530032801240fb202ff03de80d740fe201bb009d8215c059601e900a3808b4043e01ef029d803dc118602f5017580ccc1eaa0f5707a5821840b36048702c48214c1ede04bd0252811a40da60f4681aec0ac4074a0b5901a0807a412da0147017540bfe10ba01f902be82154045a00bf03ba8052c067202f903f880dcc037602b500f4804ec028e0a8b042b40be60562007d05ac80ddc0d5e021e80a5c07e4017608a3042e81dd41062079703a481bc41982002504048052c03fb02f903f84052e0562039901d482d6409aa01e88024c217418e60859040f809bc139e0925041981d2c0f3207750379829cc054e09af000a807e40afa08550116826e402a60949002481ef4062a0d3b01a082024074a07f100dd828c4043e0e370430401260eea081f013782164135e09b900328273c124a00150116802ec137a01530451831cc1292083303a581e640de60a73041881e5c0e9206f1002483304062a0339003381aac043e01bb00de81fc400d702b1058b40126103e026f042c826bc1372006504e782494002a022d04618054c12920327003380124004a0c0504048238c0fe202b1003e80e6415210067842c8207c139e0e9306968214c1ee608608032c20cc0e9607990379829cc103e09cf048a8244c0f7a07d9018a834ec1d260d2d01ac8202410a6086102b1800d602ce0ebe800ac207c016e0ac7048a8244c0f7a07d9018a834b406ba00a704304000e139e000506e0811f40a8a053902a3838b400060731037081cbc0eca077303b181dc40eee078303b781d9c04de0925048a80054006a07690033833ec14fa0b2b06f2825cc0ef2095f0451825ac12d209670086802e4017601f90660801940ef60f9300dc8051403d1006583b3800940eda0dc103c181dbc124a09150027803dc03f202550461809bc0eee077103b181cbc0dc204cd022180ff408d2006500a5804ec0d8e01bd05908126c00d5014b82668110c0ede0783013781df40296006b00de812441f1e01ee80a5c1df4099a0443024d83a441642052d02d381e1409fa0d688086c1dbc0ee60765005180264014a078503b6817cc0b020d6d02cc80e240716036301d64019e00060005000a800d40ed2076f02a281d9c122a092503c1809bc0eee094903b881d8c0ee60765039781b840e620dc104e7811f41c5a0547017f80c3c016e00bb00fc808b4009e006704af8228412e6099f002883314054e077b047b8238c03720b4900f4804ec143e101302fc8278409b2077d02c083e54142e0ab101bc8258c0886040f055e81de200cf0005000181dbc124a07830137815140ece0915000a80c3c016e01f903bb81dcc0a8e047d06e08254c00ce077b00dc807a4027604d9074581df200cf0003000280054006a076902a281d9c1b82054703b7824940f06026f048a80c3c016e00bb039781b840ec60771045183304004a076d0014800ac0eee05ab00278043401ee01f9031080bfc139e047d07168190c0caa04cd00fe80a9c12d6028104b3809fc0886077901fe811a400ce01ef009d81df40b4e04b9025d813ec09fa049503c282bc4034e014b028ec03541e0900678002837040a8a053902a381b840e5e076303b881e0c0ece026f0492824540ed2004f005d83304099a044301fe801940c66064503bc800940eda00290015809541a1e077303b281cc40c520611029a81854037201b700de806c400ce09bb04df8286c0aea0cef01b180de4093604930297805240d8e059907c382bba0293077d02ce812ea00cf077903b6809540ed2078303b981d940e6200670363817cc0b020d6d01b181664078d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf706f883ee4198205ab023482154028e0025013282024201a07f101d6c0ac4075102c5840f81ef4122a0851042c8054c12a60925042e809bc1292083303a581e640eea06f30539820c4174e079703a481bc4137a08c304dc80a8405fe03ad005b802e4130208cb01628008401460095005282184176202f305c48143c0a260b81042b82f740282) (ReplayFast.packedGroup 0 0x162c1ef4122a03d303ec80b1405520305005b8064c0176))))
def a8 : List (Nat × Nat) := [(1,0xf807883a41980c9060027012207002400e0030010), (10,0xa003201800b0055023810e08002400f0070020), (26,0x7f030010007f03c81b80c204f02080e006e020), (36,0x3e01e20e907003401980c004e024410e07002400e0030010), (50,0x7883201800aa052026412208e04382000f206102400e0062020), (51,0xf107003201800af055029812208e02e013409003c01c00c005c020), (53,0x7a03541780b805a82a4132034), (134,0xf807883b01c80e106803001600a8053026012c07001f80e005e018), (164,0xf306c034818c0b704c02580ac018), (165,0xa083e01aa0c805e02a014808804382000fa06802400f007003001780a4030010), (254,0x5041900b405402200fa079034012008403c01c00c005202200c004802000a), (354,0x7c03b81d20e006883301900c005802a0138099048823811008704001f40f206803081700a004f026812008404101e00e00440180090040014006), (380,0x5f01aa0bc05c02d41520a404c82000fa0790360170078029), (383,0x2820f807483201780a4044021c10007d03601a00c205c02400f007003001780a4030010), (400,0x1a2c1b40cc05402200d8068030814009e04d024010807e03c01c00c005e02901200880300120080030014006), (430,0x5e01f00d505e02d41600a9052026411008704001f40f206803080e0050018), (470,0x6c035416e0b504c822010e018), (580,0x29812806602a00fa068030813c09a03801800a4018005), (584,0x3e01d20e006403001780a90530290140096044021c0fa06c034017009003801780a4030010), (586,0x3e01d20e60640314150068), (638,0x1dc0c805f02c015e0aa047021c090036), (654,0x29c14606703180dc06602f015809e04d024010801c006)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79903ba81bcc14e6095f04b982ad410b2015304508207c124a085d0137831cc1292083103cb81d240de209cf03de82454066e02a50241811d40ade057b042980b140a5e0549026582abc017601f9007b816ac198a057d00748238c10aa040907b381fc209970a09026581f641bb200a30052826540bca08608265c28341412074903a581bcc0de20bc505e58216400420bd30429820cc10620ba703cb81e6405060dc505c082e24099600a3004a80264014a086105d8820240bca0af704c2805ac13ae051902cdc0b3c0711052f84b9822841066074b03cc81bcc14e6085d05028280c156e0f6706bc821540fe202af00dc8050c1b7d04cb8419820c4174e074b0504828340896080901e6828d4119e0d8104308179413da0af68225c024c013e0bb104c2828d2066f081f03de8245410a2015304508249410ba026f04a4820cc0e96079903ba81bcc14e6083103cb81d240de202f5018284034016e07f1005d807e4017a00f7011680aac1ece05ab0662815f4140608f70473821540a92007d0204824d408d200eb042980a24051a07d903488202407320f5b054e8215c13c209d9009d80884130e01b104988251c089600e1861d8038201bb0851041981d2c0f3207750379829cc12be0973055a8216402a60749037882f141796081f04928217404de0c73041881e5c139e02a701548120c08ea057702b7815ec05ea0305042982dbc16f602c504ce814ec0a6e0337029783d241e8e00b70430805ac02d2015b00af8064c01ee085707dc837c4099608550156835e40812046905848230401b600dd007f82f4c08420be105c082e24171e0ba905ca82e5c173a0485025f8130405b602cf058a80d0410120a6d05aa83d140655052f84ce82164103e085d04288244c0fb20d3b0404814bc158e0193007b837c41dda085502bac10241e6d052f842c821740e9606f3041981e64013a0f6104308268c134a09870500816b41ed6050700b58215c030a0491810183822066f074b037981e641066095f04ce8214c10a2085900a9820c4174e0b9105c582e0c103e09250137825240eea079703a481bc4122a0339019a83d1c016e016900af8064c01ee0be3042b837c410aa02ad06bc83d6c08120809023482c24120e08fb04608040c01fe010105ea82f9c08420be905e682dc416f20bc705f582ddc005a0b7505f682fe417e20b7305fb82fd4135a0bf305f740b1610b208a1040f8249404de083303a581e640eea06f30539821441062074903de84034122a07f1005b83d9c032600bb007b837c40b5604690204821520093000500018207c124a085d0137831cc1066074b03cc81dd40de60a7304288273c12a60049055a80c0c090209c104de8230c13720a7d013e809ec12d6096904b381f64122602c5029d80cdc074a039f03f882024037600990557807e403d2013b00f7828c409b6085700ef82d3c10c10337840f8244c124a085d0137831cc12920775041981e6405d202ef026d8133c1f5a085500dc807a403f20237005c82d24014600990052817e410c2080902c081534201502c5840f8244c12a608a300028249410ba026f063981dd40f7a02c50557807e40296085507d7806e4064304db00f440b160f7a091300028249410ba026f0639825240eea074b0379820c40f2e074903788028c013208610404817cc0b020a0706c880b1410aa0faf00dc8055409b601e906e883fac046e039901bd82d2406c20a5905228173a058b07bd03ba8133c159a02ed03f880ad40db5004984a98000c1066083105d382e4417160b8303a481d2c0de606f105e282f2c000a081f04928217404de0c730428825240f320775053981e5c139e085900248120c08ea056f02bd8214c058a029f013e809ec12ce07d9048980c840a760537029780084003e0dc505f182e0417aa0b8905e682e3c17920ba9045f82e54172e033701e98202401320aaf007b82b2c08d20b9d045782614180a08f105d840f4e12a6077505a980e7c0aea02ef04cd80b041f5903378428822fc12ce096900028216402a60949040f821740eea0339019b80ba405de049101608373c10aa035d806282d2a0643081f04898214402a608a304928217404de0949041881e5c0e9206f103de80bfc017601f9007b808b4198205ab0234803b400520265006d83114198a01ef01128239c12960a52817fc1ef4103e091304a98228c1066083105d382e4417160b8303a481d2c0de606f105e282f2c10a2079703cc802dc01720021000f83714012a0be305c082f5417120bcd05c782ec417920ba904c282394117e03208162c11d410a6057b02b78120c10a2085900a98207c124a085d0137831cc1292083303a581e640eea06f30539820c40f2e074903788273c058a053b029b80bfc07a60913029780c140042001f0154826f4118609b902ba8202401320aaf00fc802fc01ee057d070482b2c01da0855042b8036c098a035d016581fc405da01bb015a807bc00da0a5b00ec8073411d60589802f8291a0aeb039f06b5414be10b20153040f8249410ba026f04a481dd41066079907a483d1c016e086100b58057c032601f901168215c1be20fb9016582154028e051303f8806ec03de021f02d18147e1b4205ec8289c0ac4074a02ea81e9c14dc0a760859040f8217404de0c73041981d2c0f3206f305398273c0fb2031501ac829fc135e09ab04d18269414ee0d3b01a08280405ea0305040480e94130e009f03f882b1c1ace01bb00c9807e40b5a01ef07a88061403be016b02f640bfe10b20153040f8249410ba026f04a4820cc0e96079903ba81bcc14e60915019c80cdc066a0513018280aa4137a03d303ec8124405fe02c9005c8026410110513840f8245410b201530492809bc0eea0f47005b8057c032600bf042b837c41f7202cb042a8051c05d602b1015a813ee06e607f081e9c0cd4066e081f048a8249410ba026f04de826bc06b2035f017f81a9c017102c584288216402a608a3040f8249410ba026f041981d2c0f3207750379829cc1062079703a481bc40589) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81f0492809bc122a09cf015280c14016e022d007b80304032602f5042882ad410b20153041882e9c17220b8b05c1825240f2e0749037882b7c10a6011107dc811a41e920f4706fa8051c1182086100b48215c05d6055b071b82f8c1eb602d1010f82f54101201bb00de80794179a07f1058b82f1c135a002d02df80202066f00dd0428820cc0e96) (ReplayFast.packedGroup 0 0x997097303ba829cc133a02ad06bc81024000a))))
def a9 : List (Nat × Nat) := [(36,0xf807883a41980c004e024410e07002400e0030010), (110,0x3e01e20e9066032018009c048823810c07d02400e0030010), (112,0x3280e406a03301900b404e025810804400a), (354,0xe006603201800a804882140fa079034014009e04801c0080030010), (383,0x14006603201800a804f027011008704001b00d0061028013c09003c01c00bc030010), (400,0x2f00f8070836413208003c81d00d0038), (411,0x3e01e20e906603201800a804e024410c07d02400e0030010), (430,0x3f019807d03c81b00aa0500268104018005), (489,0x6402dc1600a9050027012c0880438120050018), (549,0x66031b83b81600af053027813809202080fc06e02e), (584,0x16107c02000f2068030815c070037), (613,0xf106a83401980c806103001700af054829814409c049024411408604281e40e004801c00a4030010), (637,0x2680c805a01f40f204801e00e0052014), (649,0x6c035416a0a904c8258110018), (655,0x4001fe0fd07b03b81cc0e406f030814407e), (663,0x3e01d20e5064026412208504001f40d006102400f0070029), (698,0x354148099046022010a045), (708,0xe406a03301900b404201b80d406602200f007002400a), (717,0x7b035c17c0b70590298132036)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88500dc83a3402860d19044640da60996016700d38335c06d2080e8128c0944048d04cb83f481f7c02ce0368808ac054c12920dc10180829f412ce096b0451813441ffa02ed06a68110c056a03fd0074803bc01e6014d008a8249c08df03df03e74045606e6011501efc00940fd5037b848881f6c0fd2015300888059c06c607df01b4c06e402860c6681b1c244411fe0dc1053e8259c12d604d107fe80bb4088602b501fe80452066f030104518370410c606f703a781e74107207dd043d8252402a60911019b80e741a9a0d57026f8134410e608710672806e403e201ff011b831b41f2e021e819bc228c1b82080d02748074c03e201ef00f5806ec09be0ffd03fa4012608fa0dc104e78001404fa02a7053e8270411860301018580c340eee004903bc8027c0f0a00dd82fa838d2013f077f03bb8054c0116077b008883a5402ce077d00c2810640986019502218020e07fa04688024c11f41b82027d053e80c040616077f03b381dc40ec6072f037080bf4061a09cf0153826e4135e09bd04e08228c12b20e2d00028104c0abe058102fa80f8c07be078501af83d8c1d2a03230193825b41222077d03b683304015201d30043807c4010a01ef00f5815f4037601bd00a381dec0ed6037b07208011606d209868001c001400060799041981bcc0e960775042882174103e0a730639809bc124a004904af825cc156a085900a980374066e053b029b8011401060483023a815dc0ade057b014f8214c013e07d906ec82afc1226099304ca811bc155e01f901b1815f4074a085503f88375c0376014700f4411be10b2085d03ba8026401460809043081794073e05a1017780ba4055a014702714027e10a60851041981d2c0f3207750379829cc12e60ab5042c8054c103e0925042e809bc129209cf06c180a0c1012009f00fc808b406c60e0901d28215c0fe201bb052e807bc043e086100ef83684079b05eb01e4c17b4072303c90082c141c130d009f81418214c133a085904b981d240e9606f3037882f141796081f04928217404de0833041882e9c0f2e079904e780e44016e00b9001083714013a009900498027c17a60b81043082e24171e010505d882ea4068a098505ca8270c172e09d305ce83dac0bd6015b058840e46133a085904b981d240e9606f3037882f141796081f04928217404de083303cc81dd414e6085103cb823f41202039106e282e04171203cd042a806e41afe057d07b3835e403ea07f1020fc0abc00d903cd84ce8214402a609490419820c4174e085d03ba81e64055a0d790204803a403f600f301178382410ae0d8f01d281fc403760a5d00f78087c00e2086100ef8368400be05eb01e482ec207230851042c8054c103e085d0137825240e9606f3041981e6401160ac7042a80274013e02ad0430835e408120eef00df8065402820185042b805ac14e20135858a817920107004500028000c00920337029b814ec01ba0851041981d2c0f3207750379829cc12be0973055a8216402a6081f04928217404de0c7304a48273c054a02f501828020c0fb20dd90489802dc032601f90116815f410aa02ad01c880e7c1eb6085701e6805041f72013481e6c15a40ab20f59043040e460e9606f303cc820cc12be099d042e820240672034101d281fc403760a5d010f80d261c7e0860819cc20240f32032b85aa80caa0107077504e7820cc0e9607990379829cc12e602a5018280bd4133a0851000282ad410b2015303a481bc4178a0bcb040f8249410ba026f04a4820c4174e0797056f834ec10a6080900888022c10aa02ad06bc81024010601930060803dc045a018106fa8061401d20147042b8059c02d208c1043082f4c1c6e0be101108087c170201bb00f282e240fe203a505ac827640a26034105d880b4416aa0335848c802020107099d03ba80ab41af2040904288216402220d3b04048054c103e0925013782524016e0ac7004e821841c6e0eed01178087c037607f101d280d0416aa09010428821640222080900a98207c124a026f04a481dd40e9606f3041981e64055a0d79020483bb41e7601bf007a808bc0282014701108087c10ae02eb00dd806f403ca02d103f882a7401060a7504ec826fc06d609870500816cc090a093707a2827a4094d004580028000c00920337029b814ec0e9606f303cc820cc12be099d006e821440eea0a7304b982ad410b20153040f8249410ba026f06398273c122a0339019a801140906047502bb815bc0af6029f042980d8c0172034903ec83764157e0099005180294132a02ef01748202410c205e501568051c1add0349814180d2206c70859042e81dd4032601f902be82154055a02e706c78051c06a70aa1042b40d26103e0915042c81d240e9606f3037882f1417960833041882e9c0f2e0799005b802e400420dc505e982e041712010501a980d24013200a3004a8270c1012086105d88274413a6098501c88179c0b4206a9028c404161066083105d381d2c0f32044b040480f3406b60a3504d28233c14020d810430816640b5a05ea8022c001400060049019b80cd40672081f048a814dc0a76074b037981e641066095f04ce8037410a207750539825cc156a085900a98249410ba026f06398273c054a02f50182802dc032600bb0060807e4017a00f70116815f410aa02ad06bc8102409960dd9014680d8c008a011107a3804141611036383ec8207c122a056902b08156410c20fc307ac82022008b07d903ba8273c1066074b03cc81bcc14e6095f04b980a94060a02f5000282ad410b2015304508217404de0949009a8202401320044809ac1d2c0de6079904198257c0eea0859042e815f410aa02ad07ad8215c0282013b0761807ac037601bd00b2804d40fe20b17020f829d413b2046f01b181126130e04490500401160fb209150492809bc1066074b03cc81dd40de60a73041881e5c0e9206f1040481a44004a08f704798014c008a0c5704598020403a601d900e682184035e0f7506208169e036e021e8265c1d2c0de6079904198132c12bd) (ReplayFast.packedGroup 2 0x7e0819bc370406020b2b0461811f414fa028107d28273c12ba095b0716825641bca05f502fd80cdc06f601eb03ed821bc02ce01a7066b8202c073a0d4d06ab8355409be0c990433407ae0602037b06e0829f412ce028104b5809ec02a60111008a80da4073a0d4d06ab8137c1922018906338080c03720c9300f540da60222015304ae80da41032))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b5027480e56124e007501b940dee1b82030107d28257412b60e2d04ac83794122a091101b180fac07ce07db03ee81f7c072a0153008880da603720e8d00a181f441a32) (ReplayFast.packedGroup 0 0x132e09a20ffd0176835340fea))))
def a10 : List (Nat × Nat) := [(1,0x7c03c41d20cc060027012207002400e0030010), (34,0x6d02d416609e04e0248114033), (36,0x1f00f106603241820af054027012208704001e40e006802400e0030010), (65,0x2980d5066032418a07d030813c09a00c), (79,0x3e01c00d0066032413008804382000fe07d03c81a009e04801c008003000c), (110,0x7f83c41d80d006082c015e070), (130,0x7f837c1ae0ba04f027012408a), (138,0x6a834019c0cc064830415c0a804c824410e07d03c81a00c20500268120070030014806002000c), (154,0x4001fe0ee07503901bc0d706102f814407e), (245,0x1fc0f8070034019c0cc064830415c0a804c824410e08003e81e40d00610278134090038014806002000c), (296,0x9783f810007f03b01b80bc03e), (405,0x1cc0c805b02b81520a70510218090037), (410,0x13605b01ec0ec03b01c00dc04c016), (411,0x2020f807883801980c906082b8150099048821c10007d03c81a00c204801c00a4030010), (412,0x73032016c0ae054829c10c048), (420,0xfd078834019e0c805801f80e0048), (425,0x5801c00d606402000c205c02c014009e048), (433,0x6a834019c0cc06482b8140099048821c0fa0790308120070031014806002000c), (436,0x7c03801a80d006603241840b6057026411008704001f40f206102e01540a004f026812007002e), (445,0x4001f00e006803301920c105802b813209104382000fa0790308120070031014806002000c), (456,0xff06f835c17e0af04f027012408a), (458,0x9482d00fa07901c00d4052014), (484,0x10007f83e81ec0ee06b82fc15e09e04e024811407e), (486,0x8003fc1f40f6077035c15e09e04e024811407e), (495,0x16c0b401a00bc052027), (527,0x2680b404c825410a07401e00e006a024), (548,0x7903981c80cf06583081740a204f027012408a), (567,0x16c0b405700d0052027), (613,0x6a834019c0c906082b81500a004c825812208804381f40f206802701200700300148060020006), (723,0x17c07e02000fa07903601940b803c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96b0140825a412ce08c303bc804240bfe0581064b8035406f6077b00dc805541f26014507f5802c403d1037b82ff81d9c1222077704a481dc40ec6072f03708228c12b20dc102668110c0a5203fd00ab82a9c09d605d30077808bc1982002503b680ecc158603eb01cb824940ed601eb80dd8087a01ab0779064b817fc0ece0769048881ddc0ee20763039781b8411460dc100a9803540ef601b900a1815f41fd600b180f8807cc03fe076b0660831b4004a003f03b6823dc072e00550561802c407cd00d583bc8325c0bfe076703b4824440eee077103b181cbc0dc2095d04518256412b60dc10266807ac0886076d01fe811a401de0cc10014803541ada03bb02cc80fac071206cf051680db606da02d38577817a201ab010f00fd8095c0ef2094903b481d9c0ee20763039781b840f0a056700b383394126e0f05006a8307c11ca037b00e480b4c187201b700f440dee1ad20d59016ac0e5c188d010983bc81d9c0ed2091103bb825240ee20763039781b8411460dc103bf8054c0222010903bd806e40286057d07f58319c03e20c6303b58059c198207850012817d40eda014981cb80f9a0213077f03bc81d9c1222077103b181cbc0dc2095d04518256c1b8201eb03b6804240bea03bb02c080fbc07d60d6d01cb824940b32076b01c4806ec145e0d7b00a08051c0291010983bc81dfc03d6076d03bb8044402a6076703b881d8c0e5e06e106e081e1402ce010900c6803bc0312046900a3808e607fa04428084c059c0222015304888370419820029008480ff404ca0443060e8331409a608e70633806e40195010980d38059c0222015304888252408d20195012b807ec021e01890672804241e0a00db006a8307c11ca02d306ac807bc049a024701cb80864047102d380e48079418220c3880f5c1d9c1222077703b881d8c0e5e06e106e080094198200ef00f8811a41c1203fd03be8038e098604428015c151401ca076700018151c00920769048881ddc0ee20763039781b8412ba09530451811f41b820005018580c340efe0153007181dec0286057d0045807c40ef20cc1013f8104c00560025055d833f40eda02d302704038e01ca077700028000c0616077f00a980bf4061a095d03b882e8417260b8d05c2815140ece0547002481da412220763039781b8412a6095904ad83704139e047d0716807ac0ef20111007182304117e05ab05e480634179a018505ec805a417c900e383b38244405aa078503bf81ddc0222015303b881d8c0e5e06e104518370401c60cc1001281db406f6077d020c8130c05a605a10221812e407fa05110235c11a4089b019500c240dee02a6008b0088825240282015f00df8319c07fa026500db80ca6183a00ca8071c1dfc0eee011100a98063401de0fb906fa811a4028e00e2816ac1dfc0eee011100a981d9c0ee2072f06e08059c013e018500c6816aa03d70777018581dfc02a6030d04a48151c08fa0dc104e7809fc054e09c10461807ac0b0205f5016a8027c0f0901eb820981dfc12ba095b02a3814d40a8a0dc102ac8153c0f0a0cef074a81df4098601eb024380b4c029102d5820981dfc0a8a076703b4824440eee077103b181cbc0dc2095d04518256c0a8e053506e0817d40ada0785023583a540efa04c3022180ff403d602d3011180ca4198200ef00758113419de048700a4407ae0ece0769048881dc40ec6072f03708228c12b6076d001880094015201d3055d8330405aa014d80438020201cb000302a28151c0092095d04a98256412b60dc104e7811f41c5a0539000280c0414fa0b2b06f2833ec12d6028104b38230c029a04d702ff83ff405da0d4d02218160405760f7701bd80ff40f7e07b303e081ed40f6e046900a980444192e01bb0078807ac16c208f7007240aee12ba095304ac814ac0a52049b04f280aec081606a30350813d206f70dc101808135c1ffa0a7d04a983ddc06c605190265405361b820003018082cac1186047d053e8259c12d6027b07d2833ec139e095d04ad838b412b20de502a381514000a014d03df81f1c0f82094900a980da409a20ffd01768110c0f6a03fd024f8126c124e01bb0234808bc043e0cf502fd8173a06d307c703df8044402a6095d03e1806e41d1a0143063380cde02be07c480f5c23fc11fa07bf06e0829f412ce096b026883ff405da044303da80ad407fa01bb059d83bb2029b0dc1000180c04165609b9023e829f412ce054502a38012412ba095304518256c0a72000500a681bf40eae07a50421821a40fc609490488807ac10fe01b900aa83a341f260887026f804ec19020feb00f8807fc046e03a30660831b405de00290012800fc0566081304828239c11ca0127010f804741e520a53049b833ba03d70911042181e940eae06fd06e080c0414fa09670451813441ffa02ed06a681fec056a055f0409405361b82030105958230c08fa0a7d0140833ec139e095d04ad838b412b20de500248228c000a033702c080dec09d20c97028c82cc4029a06f503a681e6c0fb6086500dc8050c0afa015107dd807c403e601ff07f5831b40fe60c6f001f405361b82095d04ad838b412b2030106f280dec09d2051907d28054c022201eb06a480da4029a080f00dc83a3402860c6702b4c057c1021014d8180837041f4a0d490274829f4050208a30012815a40aee05d900208053411ee03a3055c831841a46057d0704821f20bb3018d002e83ee400a600b581e1802d407d5057786e080c0414fa028107d28254c09be014307fe83e2c18fa03ea82b4c00940bc200a901f78014c0746005d00a640da60222015304ae80da40fbd051986e080c0414fa09670451813441ffa02ed06a680ad40a3206f5041a81d340f3607db03f98202c0abf092701b98009400ea0cc0828cc0444022904e986e080c041f4a095d04ad838b412b20de504518218c0dee074f03ce820e4129201530265821c41d1a014302be83fac10e601f1011b81fd409d203a3055c8352407de0b49043d802c40da20c988265c370406020a7d04b38228c0995) (ReplayFast.packedGroup 2 0xab9053e8379419f60fa501f5809f412d6028104b38160407ce0c7b01ce8012409ae00ab817680aec08850049837e81d5c0f4a084303f181f1c102609110012802ac1ef1002b84ae8228c12b2095b06e08273c08fa0e2d02a3814e40a6a0545000180014009200e5037081cbc0ec6077103bb81d9c0ed209110015829f416560de5067d83e9404f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x76303b881d9c0efe07850185829f41bca0cfb07d280fac04fa028103bc81604077603c303b48325c1ef6076c8024c25741146095904ad83704139e047d0716800140602) (ReplayFast.packedGroup 0 0x15c228c12ba002b0137809b404c20601002481b840e5e))))
def a11 : List (Nat × Nat) := [(21,0xf807883a41c80d006603241820b00540288138092048822811008703e81e40e006802400e0030010), (85,0x4001c80e106c03401980c906302d014009c04c825811008703e8180090018), (90,0x8003fc1820bc058028007e021), (113,0x6b83541a00c90630310110048), (164,0x8003041780b705a82c0140040), (166,0x9482d80ec03e01c00dc04c016), (245,0x17c07e02000fa0790360170078035), (284,0x6c03541a00c90630220090045), (349,0x2000e407083601a00cc06282d014009c04a821c0fa060), (361,0x4001fe0fa07b038417c0ba04e024811407e), (362,0x8003e01820bc05c82dc1600a80500260080038), (404,0x3100c80540240114084022009002800c004), (411,0x1ac0a8030817c09e028), (436,0x1f00e006a03401980c9054026411008704001f40f20680278120070028), (438,0x10007f83e81ec0f307082f816e0b304e024811407e), (550,0xa6838010006102f01700a0020), (565,0xe006602000fa06102f01700a004f026811004000c), (692,0x1ac0b6030817c09e036), (748,0x4a42000ff07003041780b0057028010006e03081700b004f01800bc04c00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7990379829cc14fa0967042e809b40056014701608131405de085701d18057c0fe2003f80dd8319a005707750180820cc0e9607990379829cc14fa027d03ec81ef41222096707fe8353405da07f1040480ad4124e01bb0471800940d96006c8014c000c139e06550346818ec000a0615030f819340d060dc1023e815140a7205470308819741c5a0629033d800ac0f060761043681ebc109a03010311829f416560cfb07d282a5c11860973032c821e412be0b4d013e825ac0502096904b3818b40c96061303138187401560153001f800a40cde06650441809cc04ea02630746829541f260641055c80fac0d36058101f381a541132066904458191c09be04d7031a81ffc0bbe03c302ee8176c0aba039d01718351c0cd6067900e2819d40c7a068b0347819fc0c720817030c81a141a8a060c8055c11f41b8207830180829f40ec209cf071681ebc109a0b2b04b98257c12ce096b04488135c0bfe0ffd0055400a61b8207830180829f404fa07e704b3825ac1146084d04368054c0222003f0441833f41d1a04df04458057c005204d700c4400a61106086d00888054c0f96091104a481eb40ebe0703042581e0c031a019500cc8330408d200ed001480094018600c5006d8294c102e0cc500da80474073a08e3009380bbc056607fe801fc1f2c1b8207830180829f404fa07e70488825ac10da04d107fe83534088607ff040b80ff411c600250234803bc0081002b86e08273c08fa0e2d0001800140056003f0137809b404c20601024f81cc40eca077303bf8257c061604d384b982caa093f09cf023e838b406020a7d0595833ec1f4a03eb04b98160413260c8301a8815640bbe0f07026b814aa007f002b06e08273c08fa0e2d02a38151400060005001f81cc40dc2072f03b281dcc0ec6077103bb81d9c12be09490450825cc165602a7018580c340efe0153015c81dec0372014302be8022c040601f100f9808dc0ef20ec3014480a340ed209110662823dc120a021f01128287c1c7e05fb02c081e140ac20241002a40ae61b82073104e7811f41c5a077303b28257c12e60b2b018581dfc02a602fd018680a9c1292076701fd801440ed6092700dd8238c02ae077900888127c057204cb855e81da20573077f03bc8044400a2076b00dd8249c07f6015304b98252408fa09cf014580ae40f0a016702658319c028e0442815cc249c0ab60e3702c08087c1376022b06bc80ae400d904cb83bc81dfc1d2a036f020d81df2093f077f02fa817ec0f0a0465810f8118602ce024f811a8061202af076b03b381dc40ec6072f037083704051207690488835ec028201470043c32bc0ef9003f801583704139e047d07168151c0a6a054500018001406020a7d0595833ec1f4a09af04b98326c01ca003f026b817fc197a0c9f02c08257c133209fd0043814ac0a52099502318279402ae0e3d04c38093c09ea05bb052b80ed40bbe037b864b8159a049f04d7064f8257c13fe09fd04cc817fc0b0204eb01278128406a20c830105c295c0153020b02db4021e1b820003018082cac12e609cf023e838b40056003f026b832f4193e095f067d817fc0b020005064d825241f4a0a7d02a3814d40a8a01530043838f401520f8306478050c06f603b3855e8012206f705ff02c0812840ac60351064180fac1f02016707bf402a61b8203010595825cc139e047d0716838f40a8a00e5053e8151c0152024f82228093c0091008786e0811f4197a09cf071680c041656097300728326c19f60a7d006a8117c010e0cfd0647400fe1b820003018082cac12e6002b04e7811f41c5a003f03d3802c60eb2084504af400fe139e0dc1023e815141c5a002b000180c041656097300728326c0a8e0539029a8001402a6003f0058832f4107604df02648134402220841041e8057c03720c668058c001402a609cf06e0811f40a8a0e2d018082cac12e600e504a4829f40a8e0e3d0088802c4088a0049000380a6412fe095f012783e0c191e04df0264806e418ce015f064e4093e122204d1017480bb4159a0a3f015a80e540f19013f849380dca01630dc1018082cac12e6047d067d8273c1c5a054700548323c0372014306338059c01ba0c828054c273c1b82047d02a2838b406020b2b04b98039419f60a7d02a381344193e095f009f8244406aa00b102c083a6c0bea0c8300b38069c015201d301238354c049e0a41051f80ba2027f0dc1018082cac12e609cf023e838b409a20c9f04af8310c19060167009f83a6c073a0a51051d404fe1b8209cf023e838b406020b2b04b981344193e095f06218320c135e0fa5067d829f40a8e054500e9804fc0b020a4b02b180d44048e03ef01f58093c04ba03a3019280d6e037601ee809fc265c0ada013f01ad8249c07b6078d015882c12027f099702fd815b406b603db017380ac40f1a01bb052e80426046e021e8072c37840a81003f86e08273c08fa0e2d018082cac12e60cfb006a8320c16d20049053e80a341936015304a483e94122200870598800fc13c60793037781d1c197a083d06588137c0372057d0420807c403e601ff011b80394100e039d06aa832640356058102fd832e4043d003f859883704139e047d071680c041656097305b48012412220cfb006a8320c14fa028d064d8054c12920fa502cb8323c197601b9052a815f4196201f100f9807fc046e0c9d007283a6c073a0d55064c806ac0b0205fb010f824140082003f04708009c18da06e3036f8257a01cb09110012802a41cfa0c7e8043c37041c5a0c83018082da400920a7d014681344197a0c9f06f2802c41d36008700548118408ca01a7066d8110a01ab05f5059e402c60f2a06e304538165c09a2091106e080e741aae0ce9064e80ac40282078d0493804fa010f07b104ff81344197a0911074d80094015201d302d48021c147e004101738238c0562078c8043c1ec409a20cbd074d8074c010e01f10040838241c860a41064e83a4405d9004983eb80d9200570dc104e7811f41c5a0547029c815140006000504ad825640055) (ReplayFast.packedGroup 2 0x2e901778051c0582085500dc815f418ce01fb00b3803b410c2010102fa831c2005707750180820cc0e9607990379829cc14fa027d03ec8273c054a08c301408228c18f2085304288044402a6085d0136825241062079703a481bc40f7a09110015821540372014302be83fac18ce0c6303f88059c157200ab82fa82182005707750180820cc0e96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc748015c273c1066074b03cc81dd40de60a73018080a94137208c3053e8259c12d20281013e83e9418f2085304288044402a6085d0136831cc1292002b01d3814ec0a6e) (ReplayFast.packedGroup 0 0x1760e9206f103de8152412220c5306a482024004a0cc1002e8014c0132))))
def a12 : List (Nat × Nat) := [(20,0x7c03c41d20cc064827012207002400e0030010), (21,0x7c03c41d20e006803301900c1048821c0fa06102400e0030010), (31,0xf807002000fa07903401840bc05c02c0140070035), (36,0xae045021810802e), (46,0x2000f807783a41cc0ce06403041780b005702a014009904401b80d004802100e005e02200c004001c006), (67,0x1b00d006783241880980440158090018), (84,0x7f03f01f60f207503680fe07d), (85,0x2020f106403040fc048), (88,0x1c00a20450218108060), (106,0x7f83c41d80d00678304160070), (114,0x7883401920b005402641140880430210090028), (132,0xbc83f010007d03a01b00b803c), (159,0x9a02d00fa07901c00d4052014), (171,0x7c034019e0c906202d0150098048823c10007903a01a00c204801e00e0030010), (261,0x7f03f01e40ea06d02f81780bb05902a80fe07d), (295,0xbe838010006102f01700a0020), (348,0x3e01e20d50648304150098048821810007d03c81c00d004d02400e0030010), (429,0x17807c02000fa07903b01a0070035), (445,0x7f03c41de0ea073033815c04f), (473,0x6702b813c08f045021810804f), (560,0x17d07002000fe06102e014009e020), (562,0xfc07002000fe07d03a01b00c205c028013c078020), (613,0xce057027813008f045021809e018), (617,0x3c41920a0048822010a010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x241839f81e3412bd00198002809b41b820003023e83b9c139e0e2d01b480a2416560cfb04b9836741da60c9b02a0839741906094900a982494122a00190647806e40286057d0101807e4046e0d9b057a80894014602410053817e406ca0f6300c4804441c79001984e78370408fa0e2d000183b9c06d202890595825cc0a820e5d048a833ec1da60c8302c1829f4000a04d1021e810ec08be0a0f01fc838f403520cd5000c813bc0a7d028981b48001404da0dc10001811f41dce09cf071680c0c060a044f059880fb4129201530144814e40222008b041281f0c191e0751072382494122a0f67005b810040b8d03ed8136820840f7e0537043240a2608fa0dc1066580c140606026d07738273c02a60549014480fb40ab20561022f810f409be04db0492815cc0ac700b700fc815f40abf0ee904424151e1cba0ee5064140fb6139e0dc1023e83b9c0606030500a981524053609490136838b41dae058301f683dd413760ef7072e8151c191d0549871680a9c12e60e5d02b98193a07db015304a4811f41b820ccb013683b9c139e0e2d076b8160c1eea09bb04df82704143a0adf02a18228412c603ed03dc81f0c0a8f057d0272c08dc15e903ed80a98252404da0b31027280fb4124a05730593414be045a00b681f6c1bb40e86078f03e98209c122203ed009d41396037601b903fb8209410fa07df05ac83f740732080e8227c0c14060603690002809b41b820003023e83b9c139e0e2d0268810ec07f603fd064d8165c0a820e5d049282454016e00bb00fc803dc089e0e3d0088811a4163205aa8227c37040006047d077380da4139e0e2d0268810ec07f60e5d01fc810f4000a026d066581044193a013b00dd80c9409de044e81b4c001404da0dc10001811f41dce09cf07168256c12b2095307f780da41b3e0a97053e833ec09be04d10235c135c04fa027b04b580a0412ce0583076983b6206d30dc1023e8000c1fde0005013680c0c060a046b0297814e406d204e502a2c09b402a6011100458209410fa0925048a814ee02be0f46829cc09b4104607c10438814de124a0915029ac3a140af9052f818280c0c000a026d023e83704000609cf06fb809fc054e09c1076983b8c0a570821026dc39ec105d046b818280c0c1b82047d07f78228c04da09cf026883c5c1bde043d021d82704118609af014d825bc083a097101fe8160c1da60ebd01a0c00a41922005d013ac054c0055005d876782082005701110235400a610c608230764821ea000709cf00028000c00520799041981bcc0e96077504288217418f20a7301808252418e60853001582164156a048102ff82704137a09b904b9829f40b02095f013e80a0412d20967064b8228c00ba03a701a082d6c07ce02e903598136c099e085500dc816420057002903ba8000c18f20853042e831cc0602083303a581e640de60a7304288273c000a026d00a9804440056095f0450825cc156a02a50154815bc0af6027501d3814ec0a56085500dc8050c0afa0d7f0633808dc1ece016703f882184124e0ab304ef80fbc07ce03bf06e5414ae10ba026d03ba80ab40a52052b0173409d6139e083303a581e640eea06f3053980c0412be09730152815ec0ade02a9055a8228418f2085304288044402a6085d0136831cc1292083103cb81d240de207bd013a821540372014302be8319c03e201fb00b3805ac02be0857029781f6412220d0702d581fc408d200c707b3414be10c2085d0639809b40afa023700dc81d2c0de6083303cc8273c050603bf02f2829c40bce0b15052c814bc15460af50486816cc05e10275841981d2c0f3207750379829cc0602095f04b980aa41142085304288044402a6085d013682adc0a92052902958375c04ea0dd88295c2174028e04c506338057c10ad052980dd806f40fe2051981d1813a613ba0a9a813ac1d2c0de6079904198257c0eea02ad03de8228410a2011100a98217404da0949041881e5c0e9206f107d180bb419d207f106c282024124e01bb0471809d41b9a03b5052e409d60f7a074b0379820c40f2e074903788218404ea03bf057b8244414b20cc501f5c089c043d03b584508252403e201fb011b83314043e091507768277c081203eb071880ed4130d02758506828240e96086101df82bdc0bca09ed051a400ae005207750001831e410a6085100888001402a6085d0136820cc10620ba705c882e2c17060c73018081d2c0f3206f3053981e5c0e9206f104e78254c0056048102b7815ec036a03a702748051c04ea04e3042a8363c0372057d004583eb418ce01ff04ee80acc15720167046d80fbc02460021043080f0409eb00c50275c2f8c19150275842e8051c0eea02c1026280bbc10ae02c9013a413a61066074b03cc81dd40de60a73042e82d4c14d60809042b83824093f01410193c057c18c901b584518217404da085303ba80c041066074b03cc81bcc14e6083103cb81d240de207bd00da821540372014302be8319c03e201ff00b3831b410c20a33019381f641222002507f5820240fe203c384ee83522064f0301013e829dc077e03270131c26bc06bd01b5842e809b410a607750180820cc0e9607990379829cc036a07d901318051c058204c5042b8057c03120c670101806ec1c1207f10404827741b29026383de824441146085d013681dd41062079703a481bc41a9a02630404406d610ba026d042981dd40602083303a581e640de60a73013e829dc137a09af00da8051c058204c506ca8215c04eb080900af831941c1101b583de8228c10ba026d03ba820c40f2e0749037883534101201b504888098e004a0cc1003a807c41c120857016582b3405da07f10130c0ad4027d01b583ba835341012085d01ac80d5c12da03bf056680bb410c207f1015a8074c0333092700dd80dcc020301f500f7400ae11460775063c8214c10ba0c730180820cc0e9607990379829cc139e0a7d0152833ec1f4a027d0140825a41372002b02ff81604192e005d01d380d040d6203e6802ec281c0fb20775041881e5c00b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16700d480d0c08d2039f012b832ac1d350289823e8370409a2043b01fe80fec04da0ee704e7838b406060305014480d0419360e5d071e8252402a60925008880dd405f20ed3064180fb602ce0f490480800aa05f30e5d0492826ec143e02f9010f8299c067601bb04af80e940e7d0375811680da6045e0eee817cc3974124a0915005b808b4043e01bb0120826fc137603a5017c40d0608fa0dc10268810ec07fa043d01368273c11460fef06f7825ac12de041d04b882704118609af04dc80cf40b060ed301a040a26060a0303023e8370409a2043b01fd809b41dce09cf0716837dc19960c9b072e83274124a0e95064183b4c137609bf04e082b7c00920913005b807e41c12013b074d806ec06ea) (ReplayFast.packedGroup 0 0x95e19360e5d02c183b4c12be045f06418265c0f3e))))
def a13 : List (Nat × Nat) := [(1,0x3e01e20e9066027012207002400e0030010), (12,0xf807883301920c0054027013209103c81c00d006102400e0030010), (20,0x3f81e20ef070035819c0cc0600258100079030813808c0380148080030006), (21,0x70033010007d03081780b804f026811004000c), (46,0x7f03bc1ac0ce06603001600aa05302381000790308130070020), (128,0x9a83e010007903b01d00d0038), (204,0x3e016808003e81e40ec06801c00d4052014), (218,0x8003e01dc0e006703201820b0054024410e07d03401840b805002400e0030010), (288,0x1840b40450218108034), (299,0xf107603a01a00cc06383081800b00548290132092047822811008604202000fa079038018408800c), (304,0x2680d505a026412a07d03c80e006a029), (305,0x3b817c0b0057829811c08d), (314,0x38019808003e81840bc04f026811004000c), (324,0x7c03c41d00d506603241800a9050826412207d03c81c00d006102400e0030010), (380,0x17c07883b41d00d506103001600a904c822811008604202000fa0790360170070020), (403,0x17907002000c205c02c015c0a004f), (416,0xf107403801aa0ce06603241800a904c824410e07d03c81c00c204801c0080030010), (436,0xbe85001980c004001700a004d0220104070020), (442,0x5f41980c004001700a004d0220104070020), (474,0x17908003601ae0d506603041600af054028013c09c04a024811408804282000fa07403401700a8050026812008403c01c00a404802200c004802000a), (481,0x8003fc1820b705a82c0140099), (501,0x9483f010007d03a01b00b803c), (502,0x70033018008003f81f40c205c028013c09a04402080f0070020), (565,0x1e20ec07403641ac0d406803381980c90610300160099048823c11008704202000f20700308160090038), (591,0x17907002000f206102e015c0a004f), (626,0xbc83f00fa07903601700aa041), (628,0x3d01aa0c105c02d410a034), (629,0x5d40510278138092045021004401e00e0048014004), (634,0x175014409e04e024811408402a813408a02200f007002400a), (652,0x3d01aa0c105a826410a034), (660,0xd5064030413208503e81e40ea048), (661,0x1fc0f807003641980c906002641000680308100070020), (663,0xbe830010004101e00e0060020), (666,0xf806002000fa07903401840aa04101e00e0060020), (669,0xe006002000c205c02b814009e04101e00e0060020), (674,0x1f00e006b035018007d03c81a00c204f02680e0052020), (675,0x3f81c00d6061030015c08a043021010006102c0134070020), (687,0x1fc0e006b035015c08003c81b80c205802a0134082020), (689,0x7f03e01c00d606a030015c08003e81e40dc068030816009a04101e00e0060020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36b04dd82704143a0a1f050d80a9c0ade0957077b810040b22087100dc8050c15ea0235011b808b408ce0ec300f682b1c016e087301228245412260e2b0264821ec067a07dd019d810f40a2205a301ea8284c069e02db025e8178c0b330a2b050041646124a015304a4809b402220375010f8079c0b030fb900df8064c120200b682b7c09b4191e0e3d00a182bd40a93023507dc40dae022e0305017a80c0c04da047d07738273c1c5a0583076980dac12e602a702b7806e40a92043b022083bdc09920ef304ce8117409e1054980a1806e41b3a026d023e8273c1da6060302e08160c124a015304a4810040a920ca7077d80d1c02220ea503ee821ec0af700b70051808b41cb60b03011d808920adf095504ab8249402a6026d0773821c4110a011100b3806a407da0ec507a48100401460915021d81f7c0f860567817282b8206d7026d07738323c1c7a0c8300dc80fb408ba00c70170c327402b304c9021d4045e02a60949018280bd40606026d023e83b9c139e0e2d072e83a9c1046082504b980444037201430153837c4046a011704dd8287c1dee0119810f81004121201be808bc11f4139e0d9d02c183b4c1f9e0347030181704194d0085820e8001400060019002e80c140606026d06e08273c08fa0e2d06658021410420835064d8219410ce09250450825cc0372014300a882b7c0fb60913005b8064c03f2013107dc8061c03020e1d008b824f4080200cd808c80332010b047d06e08000c1996041d00028006400ba03050181809b41dce09cf07168252402a602e104dd826fc13820a1d050f8286c15be015904928159c1dee096302008021403720af501168119c016e091303f04021612ae0925077381f7c122600b70060808b4043e01bb00de8078c0fee0a9d01bc80e9405ca039903e1810f4101e00250208802641402036b00424159e124a0c8f002482bd40abf0913029740566138209bf04dd8054c1292026d077381bb40e860e5d04138209411420ef700a0806e412c6040102338087c12520921049381fb402b201ed00ed8200c073204ff02ca82a7202b3020300ff83b0c0246016300ac834da0a73063101b5818ba09ff09bf04dd80e641df1046780a0808d4046e023302b741176028205388170c054c08fa0ccb018280c0c04da0ee704e7838b40b060ed305738158409fe092502b3825cc054e028d022f8119c08ba043d02208137c05c202e502008157c03720eeb044681fa4122600b702bbc064c03f2013102b7c38741d85056786478050c0a8d04ff81368209c104a082f00a0813fa0a730f3d0295c07441a2d041d80028000c0032005d018280c0c04da047d06e083fbc0a56053904108218c10ca086700af805441cb2041d011a814ee121e0a1f057a414e60a560dc1023e8000c1fde095300028006400ba03050181809b41dce09cf00a98107413820a1d022780a9c04fa096b022082954104a0871043e824941d4a0111029d410760a560dc1023e8000c1fde0005000c80174060a030301368273c1da60ed507718137c104608270412820bc1f7201d1020e414ae1b82047d000183fbc000a0019002e80c140606026d04e7837dc04fe04df0153827041da60ee304108209c104a082f027fc07441e66041d80dc8345a00bb03050181809b41b82047d07738273c1c5a04d1021d80fec07fa005d064d83974129201530492815c4095a0e3d008880dd407da0c830769826ec137e0a1f020e40fb60222092500a980fb2095b047d077381344087603fb04e7838b41cba09250182809b419960c9d0256802dc12260365026dc3cfc15d104ad82b88054c129203050181809b4139e0193011683ccc19060ed307ba826ec137e041d810f806ec037a0ce1012040d06132e0d08802ec11f41b8204d1021d80ff4087a03050181809b4139e08a307f783c5c1bde096b04b78107412e2034104e08230c135e05830769801741292015302358249409fe0ecb00a0806fc10f5046b80a98208c105e025780b3800aa003300050136837040006047d07738273c1c5a0019012b811ac095a0b2b067d825cc1b3a058307698323c19360e5d0641805540286057d04a48080c046e0b4902fc8136c1c7a050b808882db209b709cf023e838b416560973064183b9c16d20ccb02b0832b419320c9c8256c095c04da0dc1018180c1409b6050b018280bd40606026d023e83b9c139e0e2d04a48054c051209250295825cc133a02a7077b8258c080205670769826fc143e0539005b82454067603a50256815b6124a015304a4809b410e207f70088806ec06ea021e82b3c258c133a02890492809b408fa09cf076b81524137e0a1f029c82b1c016e0915048980cec067a039f01a78158e1cca07d082a4c273c08fa0ed704ce836740c0605c1065380d1c142e0299034e81a7c067a053f85088159a0a57026d06478022c1c7904db81828095c04da0dc104e7811f41c5a04db04108326c10ca092504b9815f415be01f903ed813be122600b6826dc11f41b820ccb018280c0c04da0ee704e7838b412920153026d8249409de097304ce80a9c15be0ef704b1814ac1da60f7504df814e4016e091303ef812b6095a057c829cc09b403f2022d02be8087c037607f7029bc0e9416b1052b84928332c04da0ed7022f81584087a04df017280cec122a05628277c054c1292026d0647832740afa0e95011b8320c1eea0af4826dc054c1292047d066580c140606026d077381bb40e860e5d0413820941142097304ce805041d2a01b902be83bdc105e020300ff808dc12c6040107ba8061c0246021f00b180564125209210493834da08d7000500018006404ae026d06e0811f41dce09cf07168256c12b2095307f78136c1b3e0a7d067d82a5c09be046a826dc001400060019012b809b408fa0dc104e780c0c060a044f076983b8c0a560ed48227c26ec13820def015380b9407f3096901a140a2604da082300458209204af026d06e0811f41dce09cf071681344087a043b01fd80ff405120b2b06cf829f419f60c9f0461826e404ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x189026b817e4087600c705a54041e028601b9064d809b41dce01950101811a403da00c700e880b8201d30ee7071e8320c03520c9b0268810f408760a0f01fe8335401d2028b00878041c08360ef080b0c2cac12e6047d053e83b9c1fde0d9f013e809ec12d6028104b38137c09a204d7076c4054616560973023e829f404da0ee704e7838b416d2027f06658158400920e5d0641832741226092506568058403a200858744802e2003300190002809b408fa0dc100018273c06060305002e81074010a036b04108218c10ca092500dc8050c02a20fb900c98080c046a0ac7005b807b412060913057a808940fb60e370288c08f410dd036b818280c0c04da047d07738273c1c5a094900a98045c124a) (ReplayFast.packedGroup 0 0x87c054402c20c9b072e8320c1c7a094900a98059c022200e906478050c020e))))
def a14 : List (Nat × Nat) := [(12,0x7c03c41980c9060028413809904881e40e006102400e0030010), (46,0x1e20e806a83301920c0050826412207d03c81c00d206102400e0030010), (66,0x7f030010007f03b01b80bc04101f00f0070030), (102,0xa883100c804c0240114084004), (116,0xfe07783a01aa0d00670330192099048823c11408804302100d805e02e014009000c), (131,0xb083e01d00d0066032413208a044021810807f03e81e40c2055027812007000c), (135,0x2020fe07c03c41de0e806803301920c20600280132091047822811008404001f40f206102400e002000c), (139,0xf807883a01a80ce06603241800a104c824411008603e81e40e00610268120080010), (140,0x17c07e03801980c9062821410007d03a01b00c205c02c013c09a020), (172,0x74035c1a00c90620264110048), (299,0x70033010007f03e81840b804f026811004000c), (324,0xf8070035019c0c003e81e40d006102e0100070020), (416,0x39815c0a8053821805e029), (502,0xe0066030010007f03e818409e04d0220104070020), (508,0x7402e01600a9052023c110087), (551,0xed07403401920b00548284132091044021c090010), (558,0x7c038010007f03c81d00c205702a8134070020), (563,0x5f41f00e006a02000f207403081700ae0550268110070020), (565,0xfe07003381980c004001f40c204d022010004000c), (598,0x3c41d00d506783241800a104c824411008603e81e40e00610268120070010), (621,0x1e20e8068033c1600af04882200e0010), (631,0xa0030010004101e00e005e020), (639,0x3cc1da0b705a8264128034), (645,0x16007002000fe06102e016009e04d), (648,0x1fc0cc03d81dc09803f), (661,0x16107c02000fe07903a01600ae038), (667,0xbc05a82a414809904a01f40f2075), (668,0x6cc1e60b5), (669,0xbe03c41da07d03c81700aa041), (671,0x3f81de0ea06702b814e06e), (676,0xbe838010006102e016009e020), (687,0xbe830010004101e00e005e020), (689,0x1fc0b6057010407e02e), (691,0x7403641840af05482881420990490228110028), (694,0x3f01a80ce066030016807d03c81840a804d0220104070020), (699,0xa083e01c00d404001e40e806102e01600ae0550268110070020), (701,0x1f00e006002000fe07d03c81d00d806102e016008203c01c00c005e020), (704,0x3801980c004001b00c205c02c013c09a04402080f0070020), (712,0x1f80e006603000fa079034818409e04d0220104070020), (716,0x3ec1d40e6072034c1840a2)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x441062980c3e14aa077a8083c000c0032002303bf800e4000a078303b7809bc124a077704a4811f41b82030f008381dec0372015505a4808dc045a022f005b824041226076900b881de40ba600c7021d813640a4204c700f682a340efa01d101b5c156c0f09017184e78136a020f030f000281dbc04de076503988370408fa0ee704e7838b401a204cd03bc810f4087603fb04af837bc12d6041904b882704135e077d02c183b4c0f0a01a900b8807441d7e0edd03b683bf40ed10039850f817e41b3900238002800640f06076f013781ddc0eca073106e08000c08fa0ee704e7838b402a600230595829f419f60a9704b9836741da6077904af81e1402220d9f013e80a04028e0523062e81da20047001903bb8001402a6078303b7809bc124a0949023e83704000609cf00118041c0ef20111001c81dec06d605250293810ec1b3a00c7050f80dd41691036b80a183cec05c300c700c5c10ec088204250270400e60ede002303b281cc41b820ee70716800e40ede0dc1078c81df40282015f00c58064c016e0915048981d9c0ed2027d012ec2a3c1665010783c181d940e620dc1023e83b9c139e0e2d0002803440ef601b900a18041c12be097301538262c1fca05250293810f408be0a8c8083c1dbc0046078301378249408fa0dc104e7809fc1bee02a70292827041da60ae703c281da41226057a8068c1d940e620dc10773838b41e2e003984af825cc07f602a7021d8262c099a0fe4800cc37040006047d07738273c1c5a0005000c82b7406020b2b053e833ec1186097306ce8160c1da605ff03008032400720761043681ebc11320a9704af821e401d2096b013e806a4194208828064c29f41dce0e2d03d381d64152e095f0170813441b3d003986e080c04165609730461811f41dce09cf0716800e401d200c9064d838f419060c8f00a98044402ce01430083806220193047d04e7838b406020b2b0461825cc01d20fa5053e83b9c11460fef06cf809ec12d6027d01408259c09be044100648218c10ca086f03ed8219c192201b900e8807b404ba0d5906c980e74101500c9806480d5410f500c980a98252402220c91064b8062418a6019500cb8080c14aa040b058c803b41e0a0751037c81e8410fa0c9300648036c01a20c4500f640d5610e20ec1062a403a614fa0ee702688367c19360e3d06418252402a6011100b3803a200730dc10180829f41dce0e2d0665809fc08be0c9d064d8320c087a044100a0807441292015302688150c196a09f500dc8379403da097904bd808dc05de021f01d18249c0e7d001986e08000c08fa0ee704e7838b40032003903b081ebc11220ab501818135c04e70973009ec367c12bd0039800c837040006047d07738273c1c5a00050341804f404e60b2b053e833ec12e60d9d02c183b4c007202e1026b810ec1b3e0c9f064d8257c06a309f502a140b861dce086903d381d6410ea0893043f8257c03520f2a801cc09c40d320dc10595825cc135e08c3023e829f40cb20677032183b9c139e0e2d032e819f40caa063b030a8193409a2043d021d8367c193e0a0f01fe8326c1cba0e3d06418257c124a0b4d00d4828dc0f4e067f066a824540bf2028b01aa80d440d2606130315800e409da052d00b9819cc19d50039872e8273c146e091503d38249419360949071e8174c01ee022f001c8087c0376078c8139c001400060dc1000c804f408fa0ee704e7838b406060305043481e9c0eb20829043a82524124a026f00e2821fc02aa027304dd82704143e0af50116808bc016e0901048a8174c0f8e00c7022783bdc12bd0273800183704003203030182800141052026f00e2804f410ea075903d380bd408fa0ee704e7838b41b3a058307698224c0c0601a902e083c0c12be0973015383c1c1e12055701a38221c14f601c7865381102038b075903d3811f41dce09cf071681344087603fb04af837bc13820583076983bfa027b047d07738273c1c5a0ccb009e82cac14fa0cfb05b4825cc04fe0d9d02c183b4c00920c9d072e809c408be0c83048982494087a0cad00e88137c09a204d70581805960372087e809ec273c08fa0e2d018180c1410d207a703ac820a4129201510492809bc10fe0155009e82704143e0adf057a8157c0fc5013d823e8273c1c5a030303ac81e9c02a20d9d02c183b4c11260f010301400661b820003023e83b9c139e0e2d00028187c00320761043681ebc105a01530139804f416560a7d067d82a5c12e60ed3043c8257c1132011106cf809f4050204df026b831740fcd013d8416809cc124a086d00a9825240f5e0761023e83b9c139e0e2d032a80c0c060a013d043c8044402ca088301708257c12e602a701b5826ec137e0a1d050f8286c1dee0963020080fb406ea0899010f80714038e07ff01bc82a7405b603a5017281f2c087a091507a3805ac02be088b020b82c54140204158517812f206d7082d0139821b41dce0ed307ec82264080203ec8170c220c10da01110416809cc124a015303d781d841dce095307f78222c02be0a9f07a38064c032a0901048a8244c1dbe07cb03f38159c087501658416809cc0f5e086d03b0811f41dce09cf071681344087603fb01fe8257c07da0def044c8058613820ed2809ec0c140c420303033c820b404e6069900a9819bc124a094903d781d840c86047d07738273c1c5a065d0308819f40d1a063b030a819340d060ccb03348222c02a206650441804f41a8e066b00b0826ec137e09c1050e8287c143602a7056f81a4c04fe028d031681f9c12be0613048983bd41dee00b7034a8226412c6040100c9808b40ab20619032283ee41d86021f011081a040cae016500e28071c0cea063303ff81a1c153a02db01d280b940732061d031481f2c087a0639040b8343c08220415022d80264140206490328818f40a7205b103478182202c3082d076982b9c11320ef503f3405461dce04d1078b8043e167e043a800cc37040006047d07738273c1c5a000501368006416560a7d067d8230c12e60d9d02c183b4c021d) (ReplayFast.packedGroup 2 0x9cf06e0811f41dce0731071681d941bca030b03bf809b402a6030d056e825241e2e095f04b980fec00a202a7021d811040ed604c3022f8249c0376077d05468087c0bea0235079981e120047001903bb81d940e620dc10001811f41dce09cf07168008c0efe01070595829f419f60a9704b98160c1da6077904af81e141b3e096b013e806a4099a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8a303b881d8c0e5e06e10398808d4046e0233011783b0c03da012300758143402da015d00e78074c039201d5023681db41e5a09ef006f8261c14a608cd00058291a020f) (ReplayFast.packedGroup 0 0xb80a1806fc0826))))
def a15 : List (Nat × Nat) := [(5,0x5f41f00e006b83501a00cf066032413c09c04c023811408704001fc0f207403601900c205c02b015409a04401c008003000c), (12,0x7c03c41980c904e026412207002400e0030010), (17,0x7c03c41980c9060027012207002400e0030010), (28,0x3f41e20e80708324122070), (100,0x7f03bc1d00e006803301920b005002641220880420180090010), (104,0x1d00d5068033c1920c005802841380980488120030010), (116,0x3f81de0e806a834019c0cc0648280132091045022010807d030812002000c), (131,0x3c41d00d5067832418209804881f40f20700268120030010), (135,0x7403601aa0d00648308144092045022010c048), (158,0x1d00d806803241840a2050024812208a0440210090010), (168,0x7403541a00cf06482881320920488228110048), (176,0x3fc1e20e806802c011a070), (178,0x1c00d403e81e40ea060), (184,0xf1074034019e0af04882200e0010), (197,0x3e01d00e006a03401920c404c02200b0048), (226,0xf107403801aa0c9060026412208804001e40e006002400e0040010), (227,0x3b01d00d006483181780b0055022010a048), (302,0x3a01a00b005782a412208e044021c050010), (313,0x1d00d806803241840a2050024812208d0450220090010), (368,0xf807403801a80d0064826011005802a8134090045), (391,0xe406a033018a0c204c021009a018), (424,0xd406603141840a3045021810804d), (426,0xfe07883bc1a80ce06603141840ae04201fc09c04d), (437,0x1e20ef05782600fc018), (522,0x7b03cc1bc0d806b82cc12c056)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb062240106103e047504298120410b20483041981d2c0f3206f3053983dc41e920193048a8244c158e07bd03ec8027415c20f6504044004e000a000b0428825241066074b03cc81dd40de60a73042e8000c139e0013053e80a9419f60fa5054b8230c12e6057f02c183b4c10a6095f0138821841146027d01408259c03520041042a83ebc0372015500a28065c15ba05ff00c78142c10b1019784288055410ba01b903ec825241062079703a481bc4103e092504898028c155e0c5f0581802f40ba601cf00e480154018a00c304798294a008309cf041981d2c0f3207750379829cc152e0853067d8160c1da6086100d4829f4054a097304af8259c0502027d02bf809c413720fa504288252400820add02ff8216402a6011100b38065c031e018900a38353405d2080901d38074c1b2d018f83ec8063c046a021f047f823e4124e005503f880e8c1aa9019780dd81fc4030f03a300b6c0ac416b10041841981d2c0f3207750379829cc14fa027d03ec8259c0502096b045182184103e092504898028c155e00bd005f8015411ee0041026783ff405da07f1015a801960376006c8020c207c0fb20861042981dd410b2015300888059c18ba0147067c4004e000a000b0428825241066074b03cc81dd40de60a73042e8000c139e0301018180c14103e08590492809bc02a60013042a806e402860041042983ee403260203011a82b1c03da021f0112808f41eda08608020c2174103e026f049282164139e017103ec8244c016e019300fc808b4030e01ed010f80894047603488009c002c10a2000503ba80c0c10b20153042e80c04103e026f049280c1405ea0949041981d2c0f3206f305398000c139e00130429804440032095f04b980ab4054e0dd90020821841da60ae504dd826fc1af2040902c880dd4058a021f00dd806f4164a07f08020c216410a2011100a98207c124a03ed07a481024122a0d7904ce81ef200330303042c80c04103e0305041981d2c0f3206f305398273c003202a704b5809f412ce07d90489802dc1e8e0f4900c9805ac02be086107dc8215c1da60147025c800ce143a0a1b058a400660606085901808207c060a09cf04e0826bc1372029b0769801941e9208608009c002c10a2000503ba80c0c10b20153042e80c04103e026f049280c141292083303a581e640de60a73041881e5c0e9206f100018273c02e207d90489802dc017a00bf01168004c12be08a104b980ab4054e028d000c83d9c1af207f104dd823bc133a01bb0806801c40b060ed303de808940336095102b082184033a00a30103805b400a500198146825cc1142083303a581e640de60a73055b80c04103e0925042e809bc060a07d90489802dc045a00f7005e802ec0326085101818216402a60949041881e5c139e040904b2800641da6055907ba826fc043e022100dd806dc037a01b103f882a6c073203a5040481ef4013206910012823dc11f608f300208014c0ba6019b011f8008e188201ae800cc207c0fb20913042c8217410660799043083b5c035600a30799815540a9e045f02318014c10ae0a0102628121c098204bf02ce80b6c10120fc3001980cfc0f79001383ba80c04000a081f04928217404de0305041981d2c0f3206f30539805c40fb20913005b802fc03260303042c80bd4139e027f0153827041372057f0769821840c060f33042b80b2c098a0f4f017580ad4056207f101b980cec0f79000b80018273c1b82047d071683b9c0032073103b281ddc00160779000982cac14fa0cfb04b98160c1da6095f03c28367c12d6027d00d48110418a6040d01874004e0032000b03bc8273c08fa0003001182b74000a077704a481e0c1b82030b018681dfc02a6026d00888004c0ef601b900a1837c4046a021f048480b84037d00138002800640f060023018581dfc04da077700a980c340016077904e7811f400060add04a481d940e620dc10773838b40026095f01fd801440876076b00a38249c0376015d87dc803ae046a021e8009c0064001607790011811f41b82000304e7800140026009f8153837bc12d60f148009c1ddc0616077f008880c340f06026d023e83c640efa0df5012d8080c032e019500af805041146015304a481dc40ec6072f03708273c138208c304dc836740b060ed300df803b4159603e303c280ff401b600af00e8806a4013e024702208093403da0a79049d8066c0432020501048237414a60a47045682ffa00170023000c81e0c0eee07650398837040006047d07738273c1c5a000506f2805c40616030d03bf809b4020e077b00dc8050c0016095f0450825cc054e028d00098110412c6096501ff80574137e00eb01bec1e14057b05f50594403ae0f06077f03bd8050c0372026d00a981da415ba0949015e80f8c151a056100758087c11fe08f9049381dac072e076d00e982d8405fb01f300f6403ae0f06077f00a1806e404da076903b881d8c0e5e06e1011b803ac03da076700e980e6c0ed902bd83c181dec0372077f01368054c0ed2094903b881d8c0e5e06e10057803ac043e092703b58091606fa03770121c28a40b2900eb84888050c0372026d011a808dc04520ec302be807b40336019d012180914039200eb0029823cc02db002705294057612ca096303c180c2c0efe026d00a981da4061a09cf023e82b741292076506ce8160c1da603e101f1815840a9e07850653823d4156200af0488803ac043e092701be81daa01d70235011b808a41d8601ed012280152015f033b03b34004e0efe0783022f8103c151a077d02fa811740f09000b800c81e0c004609cf06e08000c08fa0ee70398838b40eca0de5018581dfc000a0777008381dec028601b901368054c02e20769017e80c3415ba094903b881d8c0e5e06e104518254c04fe0df7020980a9c09c2044104e08230c018e0a5506ce8160c1da6093301f1815840f0a000b010f82a8c16ba092904908249c040a020703b58386c057a0013052982984039e016d00578037e149a01ec8005c1dfc0f06077b03bb811740015) (ReplayFast.packedGroup 2 0x98702538122c1ad90015840f8249410b2026d04288054c12920ae5000a8064c045a0fb900a3800bc043d0015840f802dc002a091504d5835d2005f077500dd81fc4056203a904048228c103e0925042c809b410a2015304a4820c40f2e07490378837d41f72085700f380b2c0a2607bd048a802dc017600f702d5833040ba600ed001780994028b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19702e28055409450197815a80ac400da07f0802ac1f6412260861002a802940bd205a105b08202202ab055302a6834ac143e0949047a823ec138605d304ed81714080e) (ReplayFast.packedGroup 0 0x5561386))))
def a16 : List (Nat × Nat) := [(5,0x3e01e20cc064827012207002400e0030010), (9,0x3e01e20d0066027012207002400e0030010), (10,0x3fc1e20e807003541980c806002c015e08e044021c0fa079038014009e04801c0080030010), (12,0x1e20e80680320142099048821c10007903801700a004f02400f0070010), (17,0x3b80fc07203801bc0d40660320138084022), (23,0x5801c00d806a83301900c0044021c0fa07903a814009e04801c0080030010), (25,0x3fc1ee0f1076835c1840a2), (32,0x1e20e8068832018009904882000fe05c02400f0070020), (42,0x12e08003e81bc0d706402b80fc06e024010405400e), (50,0x13405a01f40f203c01c00d4048014), (79,0x3a01aa0d006482c012208c044021c090010), (87,0x7402e01600a404c0220050018), (111,0x7f03e010007f03c81d80e806e02f016007c038), (117,0xb083f010007d03a01b00b803c), (162,0x7d03c81d40cc04f026812c084022009002800c004), (170,0x29813407f83f41e80f107783b01b00d506603201840b0055029014409e04e026412408c04501f40e805c02a013c09a04801e00e0056024), (174,0x7e038010007d03a01b00c205c02c013c078020), (182,0xd505e02e016a0a404c81f40f2075), (195,0xd506082f016a0a404c81f40f2075), (199,0x2c20fc06403041780b0057028013208003f81f40e806e036017009000e), (203,0x2680d5064026412a07402400f0070024), (289,0x3f01f00f50720350166074), (290,0x3f01f00e406a02f01700b505202500e8034), (350,0x3fc1e20e8068033c182070), (382,0x9783e010007903b01d00b0038), (446,0xf1074034019e0c104c01f80e0018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d03ba8052c159a019703f88238c16cd0047840f8244c0e9606f303cc820cc12be0925042e8216404da083105d382e4417160b83042881e5c0e9206f1005b8011c003e0be300d44079e1146081f04928217410b2026d04288054c12920775041981e64138209bd04618011c032600bf007b808b40ba6021f0112817bc042a058502a68154c1a5605cf00f380274029501e7841881e5c0e9206f101588065c0936049d03f8823ac11d2032880a5c216410ba0775067480bb4101202cb042b8020602820d188023c207c122608a304928217410b2026d04288054c12920775041881e5c0e9206f1005b82abc0042001f004c80254101202c9002381354058204c501778215c0732039f00af81fc40f7a0189068280644032a03730565822b414c1004783ba80b241146085100a9825241062079703a481bc4159a02ed05a981fc4056a07bd047180dcc06ce007500798011c159605d30021822ac14c1001b840f8244c124a085d042c809b410a20153041981d2c0f3207750379829cc037607f101588006c05520967056680bbc09aa04c501cc8215c1012015f004c8062403260aae800dc1dd410ba01bb03f880ac4036201bd00db8207c122608a304928216404da085100a9825241062079703a4826f4118609b9062d82a44101203a5004c81ef4155e002500c98030401ee014b00768078c03ce019b006d802041f720189061a80b3411b2015f000d4025e103e0925042c809b41066074b03cc81dd40de60a7304e782b940ab6027d053b826bc13720d75048a8025c043e022d05578079607aa0f61027e4025e103e091504d7826f4124a0859013681dd4037601bd03f880ac418b6080907b082abc0326009705668027609aa04c501a94025e101208590165825b410ae035900128368a005f000500058207c124a0003042e8004c002a0481042c809b410a20153023a8214c0906083303a581e640eea06f305398273c00820021000f800bc0fb20913005183694155e014100a3802fc045a0857004b8257c12e602a906eb83762012f094903ba820c40f2e074903788228c05960acd017681fc4056a01bb0037801b416c60225048e823a414c1002f800581d240e9606f3037882f1417960013024082164103e000303ba82144000a0153042e809b4124a0041001082f4c08ea085300b380054006e048304a4820cc0f320a7303cb8273c15ca01e504af825cc055a02a901418371417020b89004b800bc013a021f011682aba03cb055b040f821641066074b03cc81dd40de60a73042e8273c04fa0a770549826bc1372058506ba8175c06ae035f03568369412da032300a3806be159a00f581d880ba2006f081f0492821740902085901368214402a6047504298120c1066074b03cc81dd40de60a73041881e5c0e9206f104308059c00820021000f800dc0fb2091300518069c1b6a0da506b282abc039e014700f28202404aa00bf0674809240562019705af823ac0fe1003783a481d2c0de606f105e282f2c10b2081f001082f4c003e086100b38249410ba026d04288054c1292083303cc81dd414e6083105d381e5c139e003704af825cc055a02a901418371417020b8905c782ea4172a0b97004b800bc013a0aaf011682d8c044a0b9d0104802ce130a0bb0804ec249410b2015304a481dd4013a0d81040482d8c19d20235026a80622005f077501568216410ba0851048a802cc0f7a0d8304ce820241af2033d06c68074c0812031900a08051c1dda02ed007a800ba012f077501568216402ce081f0492809b410a2015304a4820cc0e9607990379829cc1062074900dd806f40fe20f6704cf81024014e0915004b82abc032600bb007b806240ba6014700f380b9c074a05aa804bc1fc41066083105d38025c013a0bb1040482764073203768053c1d2c0de6083303cc81ef4074a0ae0801bc216410c20167040f8249404da085100a9825241066074b03cc81dd40de60a73041881e5c0e9206f104e78228c14ee08c304dc800dc1aea0915002a82abc032600bf007b808b403120acb02e98089402820209042b82984059608af00cb8051c05d90055805180274014e0d890404400de137a085904308059c103e0925013681dd4037601bd03f880ac418b60a91040480e94013a0d6503de8361c122a0acd0557813541a21001580028120410b2026d04288054c08ea08530241825240eea09cf018080a84053e0305040f8249400820861000a821541be20193011a802dc16920913057281f62002b0861000281dd40602081f049280c1405ea085901368214402a60949041981d2c0f3206f305398273c002a08a1055b801540fb2091307a3802dc02d6015f01168215c098a0037010f8287c0bde0a5902c2815340aa60d6d069582c541272048702f48161c097a00a504ea80b3c07b1003783ba821640602081f04288054c124a030501368244c1e8e015f042b81314016e019307dc80304055a083303a581e640de60a7300dd8079403ce07f101628267c074a0343019d8144c1eb6003705608202402ab00990040401560eea02ad040f8249410b2026d04288054c1292083303a581e640de60a7304e782b940ab60055010f808b406ea045702048040e13560d78802ac1dd4055a081f04928216404da085100a9820cc0e9607990379829cc037607f107b38267c08120591016280e940686033b05ac80c640626091504d6820241e8e00b707b08057c032600c1042b83ee4098a01e50289800be15820080800ac2184000a081f04928216404da085100a9820cc10620ba705c882e2c1706074903a581bcc0de20bc505e5825240eea079703cc8257c002a07d9048983d1c016e016b00b48056c02be0193005e802fc01ee022d05f18215c1be204c500178087c143e05ef052c816140a9a055d02a9834ac035200ed02e98040c00aa015504db8173c09ce0b9d05cb82e5417520b8f05c482e0417c20b7d05e982f34180201ab845682f22035308c1045f8322a02ab083302a981e640a9a0d2b050f821440e9606f3047a823dc02a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e7040483614074a002d004c8024c08960bb101a280cb413b20ca702cf80de40af209d702f54006e000a000300058004c10ba0015001b8207c124a0481042c809b410a20153023a8214c09060949041981d2c0f3207750379829cc139e095f004b81f641226001b00f380aa404f6000704b38011c032600bd005f808b4043e0a1f02f7816140aba) (ReplayFast.packedGroup 1 0x25e173a091900594011e07aa07f104cf8156c12a60833041882e9c0eea074b03cc833a405da))))
def a17 : List (Nat × Nat) := [(10,0x1e20e806883301900a104e02440f207002400e0030010), (13,0xf807883541980c004e024410807002400e0030010), (23,0xf807883541980c004e02440fe07002400e0030010), (27,0xfe07c03c41d00d506883301900c0050027012207d02400e0030010), (35,0x63707f83d01e20d8068832018a0b0057828013c09c04a023c11008503f012008203f01a00a4030007), (42,0x6402c015e0a004c824410e07f024010407e010), (64,0x7c038010007903a01840b8057028013c070037), (75,0xdb666031b81ec0b403f), (78,0xb003801b20d5064026410006102e014009e048), (83,0x74032016a0af04c8220090028), (89,0x33018dc1b603a), (122,0x7c03601800b605a02a014009904b0220070018), (129,0x1880ab04a0230110085), (165,0x7c03801b00c8050025011008704001d00b80500278120070018), (170,0x13605b01d808203801b80bc04c016), (212,0x5a804e0248114084026804801a00a), (213,0xaa808a042011402a00a), (215,0x3e01b00c005b02a014009904b0220070018), (242,0x3fc1dc0c805802bc15408e043812008203f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8f004c80f04076e05dd02ef83eb4130e02b300918031418ae005901a181acc12e2021f025b808cc01e3048d009340166004a091106608066c008608f7002c807cc01e201ed00e6802ea024701530091804cc08d101e5842a821440eea083103cb81d240de203a701d181fc411c60dd3062b8010a01df018d0077817641d72018880a5c217410b2014300dc809b410a2015304a4820c40f2e074903788059c1b1a0189063382024032a0203011a80e741ebe01ed011280674033601c90103802ec117e0a528060c217410b2085500a1820cc0e96079903ba81bcc14e609cf013e82a4c01820d8d00db821820183085d042c821540286083303a581e640eea06f3053982024073a0d4d01dc80b2406460e210271812ac071500a7842e8216404da085100a9820cc0e96079903ba81bcc14e609cf0053806c4101200c104928249c0fe203a3015882ae405ce05f5026a8363410c100c183ba820cc0e9607990379829cc0362080904e782174014e08a3042c809b410a2015304a4820c40f2e07490378803040fb201e5068c8215c098a014a80f2c1dd40362080904518217410b2026d04288054c1292074b0379820c40f2e07490378820cc0f32014100a38215c0297014b057d80ad4056203a703f881ef411c6037304888009400ea00f300218315c117e01e384558174a018309cf042e8029c1066074b03cc81dd40de60a73013e829dc152609bd04dc835d4018201b782fa82ce20363039d06a680b24024302c101774030610ba0859013681dd410c20167006081354098a00d380c4814ac10ad00c1842e8216404da077500a580304056200cf847181fc20183085904308059c10ba026d03ba835340296080900cb8074c04a6022b010f817ec0b0a0a4b06ae4029e1066074b03cc81dd40de60a7300dd806f40fe203a3015880bbc00ab0a91001bc259c0551001b80018002c10ba0013000a800140902085901368214402a6047504298120c1292083303a581e640eea06f305398273c103e0925000d8215403720143001b8254c12e602a9002a82184014e019300fc808b4031201ed05a48089402d6015f0572817bc042a085706ec8168c132605e88053c218412a6085d042c82154028601b9040f8249404da085303a481d2c0de606f105e282f2c10a20949041881e5c10660799005381f641bb2091300038260c1302099304ca802dc155e0021004a8026417a6080905ed82dfc170e0baf05d482e54172e0b9d05628375404060235064b807b4169205a5005ec17bc0bc900a78430825cc12a6085d042c82154028601b9040f8249404da085100a98214c1066083105d382e4417160b8303a481d2c0de606f105e282f2c12920799053981e5c139e028305728156c043e0235011b808ac045e0fb905628062403da0021000f8371402d6015f05f182e0410ae0bd505c48168c179a0b8f05e382ea4172a0b9705ce82614176200a7055780f540126091702f1820240b5a09f10167812dc01a6042104f98284c1afe038907b380dc2014f0851047e824541dda07bd00538031c133a07f10521835e200ab085d042c821540286085303ba8363410120d8b0155835da006f000b042e8004c09020859000d821540286000500dc8207c124a0003000a809b410a20153023a8214c09060833041882e9c17220b8b05c1825240e96079903ba81bcc14e6079703a481bc4139e095f0451800dc0fb2005500c9807e401ee022d07dc815f403da0225000f824fc129600bb0461806a40552027b05f1402ee01da05d3006d80276018a009780618294a00ab081f042c82144000a0153042e821540286092506d2821841226074b037981e641066095f013681d240de20bc505e5820c4174e077503cb802dc155e0021000f8029401320095040480b241f5e04e302d08015405de038b01c783eb406c20bb105c482e041b8a050f04b480bca00ab077501648228c10ba0859042a8050c000a01b9040f8249404da085100a9825241062079703a481bc4073e039906be81fc4043e0dd3011a82b1414c10037842c8050c103e092501368054c1292083303a581e640de60a7304e7829dc13720d75048a800b4155e0193011680624169201670017c2b9410c1002d84e7829dc135e027d002a821840ab601e4800dc00140016081f04928000c10ba0013000a8120410b2026d04288054c08ea08530241820cc0e96079903ba81bcc14e6083103cb81d240de209cf000d8228412a60973015680aa4005a07d906ec82afc122608cb06eb80bbc09aa04c5042b8057c1e8e018900108063403220193010182abc01320095040480e7c073207bd03f881b64033a01bb068280dcc08120121000b8033c0195002d84e78002c1066074b03cc81dd40de60a7300018217400260015000d825cc055202ad001780014006e081f04928120410b2026d04288054c08ea0853024181d240de20bc505e5825240f2e0ae50141800b4043e02350116808bc012e00b705578371417020b89004e820cc10620b8f05d482e54172e085104a48216402a60925042e809b4043e022f011a81dd4055a0973045081d2c0f3206f3053982adc12a60ba7067480bb410120d85004982ec4130a04f705ce82d44158a040900a18397c088e04a8804bc2144122a0eed03de81024008f099d06bc400b6139e083303a581e640eea06f30539825cc0552028301568254c1142081f04928120410b2026d04288054c08ea0853024182524037601bd03f883d9c014e040900238064c017600c1007b808b408d20b51058480884120e08c1006d80274103e091500dd81fc4036201b7042c821440eea083103cb81d240de20ce9017680b9c10120d8501d280b44198a01e302c88066c003e0c450523800b406690047840f824540812077501568254c124a0851042c8054c1066083105d382e4417160b8303a481d2c0de606f105e282f2c1292079703cc802dc155e0021000f8371417c60b8105ea82e24179a0b8f05e382ea4172a0b97002381354098a085700af80624032a023505a88025c0441) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdd307dc82b140312007101b9805a414c50059800281dd40e9606f303cc820cc12be08a3042a8052c10c205f504e0826f4118609b902c28157400b207bd01d382d0200b3077503a581bcc0f32083304af8217410aa01b904288216402a6014301368346410ae02cb04518052c10c207d904a4820c40f2e0749037882444004a00ef00f280f9c07de) (ReplayFast.packedGroup 1 0x4ce0b3205ec8077c216410aa014300dc809b410a2015303ba820c40f2e0749037880e8c03ca07f100c6801d411c6))))
def a18 : List (Nat × Nat) := [(13,0x3e01e20cc060027012207002400e0030010), (22,0x3c41900af0500264122087024010407e010), (23,0xfd07883a01900b005781f80e0048), (27,0x58028012e091046022010e010), (35,0x1880a904a0230110085), (42,0x7a02e016a0b0050025c128091044021c068010), (44,0x7c03c41d00e006a03301900c105802b814009c0468220108070028013c09003c01c00dc030010), (75,0x3901a80cc0550268114084022009002800c004), (78,0x1c80d406602a813408a0420110048014006), (83,0x3e01e20e807003541980c8060828012208703e81c00a004f02400e0030010), (93,0xa603300e406c03301700aa05002781340840220090030014006), (94,0x7f83f41ec0f1077037817c07e), (96,0xf807883a01c00d4064030415e0a0048821c10007403801700a004f02400e0030010), (103,0xc805a0120052025), (105,0x3e01c00d606402000fe07903a01840bc05c02c0140090038), (119,0xe006a03301900c105c82200fa079028013c09003c01c00dc0600290130060020006), (120,0x2a80db06b83501a607402e01600aa014), (144,0x6c83541700a004c8258110018), (145,0x6a03300fa07403081600aa04f026811002800c), (153,0x8003fc1ec0ee07503981c80de069830814407e), (165,0x1f00e807003301900c1058026411007f03e81540a004f02400f0070006), (216,0x6a830416e0a004c822010e018), (219,0x7f83c41d80e806082c015e070), (241,0x14c06601b00b804f0268030012005)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57d0755821dc03f2047f056f802dc002f091303f24001e0006085b044a8321410d6000503c080c0c111e01530182820ac04de0925042481d740e0207ab054c8257c000e088100dc8022c0afa0eab043b807e408fe027f0209802dc19fa090b048a80b94054e07c904dc8385a000f0003042d82254190a086b000281e040606088f00a980c141056026f0492821240eba070103d582a64000e0113023980a8c053e0877000b8323411120aa9000d80cc406660e0d018d8385c030a0815005b805ac03f20dc707504006e1146082b03ad8211c0f5206ff03e4824541c0604dc800bc001400060895042d832141056026f043581e040606088f00a980c14000e0473043b8022c086a02a30268824941092075d038081eac153201bb00de81ff4056203a9025181294102a09e7000d8386409ed000783c080c140606086b042d8001c121609b504d8827141392029d079281f92000f078101818223c10d6001700888216c09a2089506428054c060a082b0137824941092075d038081eac153200d30646822240832044301fe80fb4112e0007013e81f94122600b707a3807e402d601ef0077c168c1d410007842481d740e02085b03d582a64054e09b900034034e0f02085b026880c140606082b0137824941092075d038081eac153201bb00de81ff4056203a9040a8006c152202eb002cc259c054d001b841581e0410b602db01d281f24122a0e13005b4005e0f02085b026880c1406060877013f8005c121609c504e483c840fc90017843b809fc0f02085b026882254190a0303044780c141056026f0492821240eba070103d582a64054e09bd04d7826e4000e0e95044b83c7c0026013b00fc802dc12260e1703f280ccc1a59001380dd81ff4001702b1029b4001e0f02085b026882254190a082b01378249411120f1d055480b2c0a260333018d81ff41e6a0e17040a806ec03be0e6b005b4000e000a09cf00018002c0f320833037981d2c0eea085d05398004c09020483023a82164002a001b002c825cc05520017042a8050c000e092703f88014e07460fa30155800961b1e04e28003c217410b2085500a1806e412a6026d04288054c10a6094903ba81bcc01a6086102fa8001c1012039d06a483d7c13be09dd010f81fc401de022b03ec80dcc157e02af01774001e10a20949042c8054c10ba085500dc8050c01a6086102fa8254c04da085303ba820cc0f320d19042b800941b1e02ab015781fc401de07d906ec8001c1326099501f780fa4006609df004c8244c0aba021f011b808a4045601ed0029801ec00dd00ef83f88215410a2074b0379820cc0f3201470021c2b840f790025842e8215403720851042c8054c10a6014301368346410ae09490069821840bea095303ba81bcc1066079901d380e8c0f7a07f104718051c0fb20dd9000382afc1222002504c08264c132a00ef0019815ac0a9a055d05768010c13be021f011b808a4045601ed00298052e00f200708021c154c0aba054d0488817d412a605d904e18010c134208b706b682c54084204b70515817a200670585001981792028f01b904a482b940ab6021f02c2808ac13760a1d01b9835fc025b02af06bc4034e10ba085901368214c0eea016706c68062410120191011a80e741ebe021f04ef817ec1b2a02ab0157813ea002f083303a581e640eea06f305398005c121a092703f880e8c014f0fa307b38018609320a9c800bc1dd410ba05290156825cc1142083303a581e640de60a73055b8273c0552095304288120410b20153023a8120c129200a702fa8005c00c2080901ce8352405de09bf04c8816140ab60dd88030c17d410ba085901368214c0eea074b0379820cc0f3209cf06c68346410ae04c506eb83764077e0ae502ad8087c0b0a0235050d80624162a016b02f24005e0bea0775029480ab412e608a1041981d2c0f3206f3053982adc139e02a904a9809b410a201530429825241062079703a481bc40282014700a18215c1f460ce901738375c0fe2080901d3837640f7a012d02ad8238c043e05850113808ac045e09bb04df801c406e60d79059a8018408120915023482c24198a08c1006d8067403360c33000b4029e0eea085d029480ab4090208590136811d410a60483041981d2c0f3206f305398218402ce00a7040480e7419d20d8f026a8034a014f047504298120410b2086100b381dd410ba05290156825cc1142083303a581e640de60a73055b8254c04da0483041881e5c139e0d8d00e980504028e0143042b83e8c05ce0dd703f880e9c1bb207bd0471804b4043e025f011b808ac014e0a310038806740336006106198068c040e024c8096c287c13be05fb02c280d1c0aae055105418329c1a5600c1824381292014f07f102408216404da0749011a808ac1ee2037304688005a00b3001b00018002c10ba0013000a800140902085901368214402a6047504298120c1292077503a581bcc1062079703a481bc41066079904e78257c114600a7042a806e4028600c103ec80164121a090904928249c0fe203a3055c817d410c2016700c48378c032a01cf00e4802ea00b3000b00028000c002604810241811d410a6085d000a8006c0e9606f303cc820cc12be00a7042a8228c0eea0a7304e78052c10c205f5002c82024073a0d49016480bbc13ba0fac802cc000c0016001302408120c08ea085304288001410b20153042e809b4002a001b03a581bcc0f32083304af8029c10aa01b9006081dd414e609cf002c80aa412d2012d03de804ce074e0afc8096c002c0e9606f303cc820cc12be09cf03ba829cc0006085d00098005409020483023a8214c0036000500538214410b20153013682154037200c1002c80aa412d2028104b5809ec02860d19042b80b2c1146014b0430817d40fb209110012803bc1b1e0fad04ee82ae4056603ef004c80edc130e050700c6804cc0aba05dd0029812dc025a00f080c6c266c0685013383ba8215c0596086102fa8216410ba083303cc8273c0b0a01b5050e8286c03360b150299804cc096d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8cd05304051e060a03030415821240eba0701042d81eac15320915048981f240fca039f018a820541bf6019307004034e111e086b0088820ac10b60f19021d8222407fa014100af806fc12020f468003c000c10d6000503c080c0c111e01530182822541056026f0492821240eba0701042d81eac15320c850003825cc1fce0f230440806e40116) (ReplayFast.packedGroup 1 0x347026f049281d6c108e07a9037f80b6c028e00b707a483d1c032600f7044b805a402b6015f06fd8222412e20b37069480ff4090a046904c382304117e))))
def a19 : List (Nat × Nat) := [(1,0x1f00f1066027012207002400e0030010), (3,0x7c03a41980c0050827012207002400e0030010), (5,0xd505e02d41520a404c81f40f2075), (9,0x1e00d505e02a414809903e81e40ea070), (11,0xf005701c0082031), (13,0x3c01800a8053822010e08003801a009003c01c0080030010), (18,0x7c03801b20d406402e014009904a02200b0018), (25,0x10007f83c41dc0e806f035c1840be05802880fc070), (33,0x3a01900c205c02bc1440920450220090028), (41,0x7c03801a80c806082d414009904402140b0018), (44,0x6802c012e091046022010e010), (48,0xd906a83141780b805a826410a034), (83,0x6a83041780b805a82801320910440214068018), (96,0x7a03cc1b00d706a8310128054), (105,0x7803a01c00d806a83401980c0044021c10007903801b00b804f02400f0070020), (119,0x7f83781ae0c904c821c0ee056), (150,0x310148099046022010a015), (153,0x3a01820a90530264110028), (163,0xf007403601800b9050826412208704001e40e004d02400f0070031), (165,0x2680b403b81d007e03c01c00dc06a024), (198,0x3a01700b505802a414c088), (209,0x3c01d00e006c03541980c906002e414209e04e0264124091045022010e07d03c81c00c205c028013c09a04802080e0040006)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c90710802e403da022503f280254127e01cb005d822fc012f0a6105a880834012d0209844a8223c1102014303ae81c040f56084904af82a640f020205069080afc159a0d23016483502040b088f044a81e041a3a0ce906a04075610d6088f00a9822541056026f0492821240eba0701042d81eac15320781026880814056a02b103fe806ec03aa014100af834640312081500c882d4c06e607c880eac1e040562085b0268820ac1092075d038081eac15320895044482cdc08320d2301658124c09760d29044b807541b6a07e5013e838841ae60aa88103c21240eba070103d58242c122a091303e481f94062a0aeb019e408160f02085b02688228c10d6088f00a9820ac04de092503ad8211c0f5206ff068e833a405da0889040a825bc0282015f021f8062407fa019300ca83bb4016e00b9023482d440042001f00f3c024c01a500c78451821ac111e01530415824941092075d03808216c0f560a9903ad8211c0f5206ff06cf83fbc14fa04df02688222404fe027d04b58220410ee07e502208044402be0913006383d1c03120021000f8064c032a00b9023482d44012a00d3845f82982018b000700028000c112a082b0137824941092075d03808216c0f560a99043581e04168e00d3026b811ec018a095f04b983e9c01ee02a504408242c138a09c905a481f940f92022d0115802e41a62009900f2c33a4102900c580038000c1092075d03808216c0f560a990069811ec14fa0781026b82254190a00050415809bc124a0fff07fe809fc04fa096b01408259c0ffa087703f28110c05da01bb048980ad4093600c505908225c014601a706e4802e2018b085b022180ff4112a07fd00dd820ac04de0925043582d1c02a600c500a0804ec1a0601fb00e9c241c0ba500c5842d8110c092600c504154034e0006085b044a83214000e00050415809bc124a084903ae81c040f560a99043581e04168e075b037f8223c02a600d304b9803dc110201b900a1815f4040601f500fc807fc046e0b4901128085403920de50152821dc0226042f021a810e401160c8d05628319c1ece0021000f8059c112e01cf005c82464186200e70157834c4024e07c904a7814f41a7a093701094039e01ce0d7880e7c1ff411fa0915003681f24055e004680e4c216c0f02084903ae81c040f560a99007b82204112a0c8504158242c138a09c9005c81f940f920fed004c834c41ece081500dec10dc19d100f784b981344055a005107918039e133a0b448069c000c10d6000504478054c10b6089506428001c1056026f042481d740e0207ab054c81e0412be00d30440806e4028600e70089811cc18ce087700af822241a3a0d23015f8348201cf08810447821240eba0701042d81eac153208950435829f41d1a027f0444821dc02220c8c8069c228c10d6088f00a98216c112a0c850415809bc124a084903ae81c040f560a9903c082d1c0eb6084703d481bfc09a200d30089811cc085e0877007380084003e01b503fe806ec191a0889068e8348c056a01bd00e4802e4017e00f70116801b400de02250483823a4123a0ca880e4c216c0f02082b0691806f4059608950642821240eba070103d582a6403920b53019982054155200990708407260ffa082b0492821240eba0701042d81eac1532089503ad8211c0f9203b101b98388400ea07e502d581b6a037b084903ae81c040f560a99048a8244c0f9207e5019983932036b078102688223c112a02b10566834741c16049f04444058e02820aa08073c1e0409a2088f00a982254190a082b0137824941092075d038081eac153200e703fe806ec191a0889068e8348c059602b500b1802dc1e920f4700fc8225c02d601a380f7806060b4604b880b1c1ff41092075d038081eac153208fd048a8244c00da07c903f2806440666027d06fe4039e0f0204d104478225405620acd068e8382c1cee08888069c1e0410b604d104478054c112a082b0137824941092075d038081eac15320ffd053e81ff404fe027d04b58259c0376087703f28110c05da0111024983234018b088906948381c1d21000780028000c112a082b0137824941092075d03808216c0f560a99043581e04168e0303017a80c14111e000700628257c12e600d304408039c022602a306f883cec03260401005b8383c122a02df002381f2201cf089503c080c0c111e088100a1806e412e6086b00a980c141056026f0492821240eba0701042d81eac15320b4703ad8211c0f5206ff00a3810040186043b07b383bdc099202e503fe826c411de099d07f3822241c1e07c900c9807e4017e022d048a8066c1f720ec300c0807b400da00710112821dc125e016300738072c001a091d056f83014148e08f303f24051e1102088f0415821240eba0701042d81eac15320895043583cec02220877066582b7c111207e500c2813ba01a7097304478054c112a082b0137824941092075d03808216c0f560a9903c081344055a03fb002882be41e46043f021d81ff4136e08ef04ce8108c022601bb03e4821dc122a00b707a483d1c032600bf01168225c02be0df100388087c11120e31052c83814130e0d2701d8403160f020303044780c14112a082b0137824941092075d03808216c0f560a9904358034c110200c5008980a8c1be20193005b8383c05ca01468062c22540606088f04408050c037208a304358054c060a082b0137824941092075d03808216c0f560a9903ad8211c0f5206ff0746822240346087700888022c1f72015f079d8080c1e8e00c50061807b4122a0c23049f8067a0347088101818223c060a082b042481d740e02085b03d582a64112a0df7020980b94088200c700c28383c121600b680c2c050c0aed00d3843581e040606088f00a980c141056026f0492821240eba0701042d81eac15320b470268837dc10ee0111006980a8c03460e0f00c9837ec1bea018504b8825b41112016b021f8336405d501a381818223c10d6085b042481d740e0207ab054c813441bee087700888228c02a60305017a8068c1055) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5af052c81652040f01e90683807fc1e4d01d584a981e041f52085a8063c000c10d6000504478054c018a0007044a820ac04de0925042481d740e02085b03d582a640f020b4703ad8211c0f5206ff04af8228c018e01130239821dc040e01d50440806e4028602090264810b41112015f0646834641e8e0189040a80084003e019300ca8080c046a) (ReplayFast.packedGroup 1 0x27808e8046c14c20a470013823cc128a00568106c225c102a07c903f2822541092075d042381c040f5601cb00ee8370c113e089d05cb82e54174a0bb101b08345406fe))))
def a20 : List (Nat × Nat) := [(3,0x3e01980c0050827012207002400e0030010), (19,0x9702b80f6066032015c0aa05302100e806002f014808803c01c0090038014004), (75,0x53019807d03d81c80cc055028013c09a04201d008803c01c009002800c004), (98,0x3e01d20cc060027012207002400e0030010), (99,0x7c03801980c004e024410807002400e0030010), (105,0x16809a04201d008803c01c0090034014006), (115,0xf806c03101800b4050026412808c0440214070018), (123,0x3e01aa0c906002801320910440214070018), (163,0xf807803a01c00d406803301800990488230100074038017009004401e00e0040010), (177,0x16007002000f206102e015c0a004f), (192,0x7f83781b00d706302580ee056), (194,0x5041f00e006a02000f207403081700ae0550268110070020), (209,0x2f00ff07c03781b00d7063025810007903a01a00ac038), (218,0xf807803801aa0c905a828011008704001c00d005c028013c070018), (222,0xe9064831416e0a004c8250110018), (228,0x28013407c03c01d20c0058828012208504001c00b004801e00e0030010), (231,0x2680f006202d013208c04402140e807002080f0070031), (233,0xa603300d805c0278134088025), (234,0x7803a01b00d0057028011e08804281c0090018), (242,0xf006c028013209404401c006c018), (243,0x5a026810808203f01b808803c01c0090034014006), (258,0x1f00f007003601920a004a022010e08003a01c00b8058028013c070018), (259,0xf806a02a012808804001e40e806802e01600ae055024011008403a01c00c005e02901100780380180090040014004), (260,0x1f00f007003601a80c9050027012208404001d00e005c028013c070018), (262,0xc6e0f807803901a80cf05f02f01700b505702a81500a404f027012808603f01dc0e8070032015c074036)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ab04b080254000204c906d88222413920d988000c216c0f02084903ae81c040f560a99007b8220410d6082b0492822540372088f00a180aac0ffa01530157836b401860963043b825cc12a6026f05a3810fc013209c90699836ac05520889044b8369c0836028b000082054003f039f06ab400060f0202ab03fe82584055e089504478050c12a608a1041581d6c108e07a9037f800ec067a0319000f8026c0126003d0000807b4040601f507dc82b140041000180ec801e400fe019f0037806841846000105fe400f60126009b00a1807a418ce0fdb00fa8056c00430021003782984184a0077000082fea003f00b905818064c03f200bf00ec83ee4158a01e900378067c0042001f002f830b2007702ab03fe80abc112a088f00a18254c1142082b03ad8211c0f5206ff0471834c41b520d0300c8807d401360093001d800f41f720ac500f68008400fe0bfd0530402660f0202ab03fe80abc112a088f04408050c037201530415809bc124a075b042381bfc0f9208e30698836a41a06019100fa804bc0456019b07dc82b14031201ed00938087c044a0021000f8059c02be094f048c8225c11120c2b06178168c023e01e10364812bc01e9009584b1825840556089504478050c0372097304358054c1056026f0492821240eba070103d582a64168e090b048a8244c039e0dab015481f24067a07e500c8807d404560897069980d3c0696028300c4807b4043e0889052c80252001b0003042d8009c08e6087704358223c0226089503c0821240eba070103d582a64000e00c7007b822040286000500dc825cc02a6082b0137824940eb606ff05e282f2c168e084703d48026409920433044483d9c1af20c8d068c8057c0ffa09b704d8826ac11de09a104ce82054031202a903e48064403260203011a82454033a019b003880dcc016e00b900f68087c044a011b048b8003403a201dd010a8227c17a60897044e82f6c1a4e03d105cb82dfc172a0b8705d282ebc17620ba305c482c8c1702089b06e28260c0506028704ca82e7c0fca05e300d68375201330003042d8009c08e6087704358223c0226089503c0821240eba070103d582a64000e00c7007b822040286000500dc825cc02a600c50415809bc19d202e70176820541abe0d1906c682224058e009900d982674074a0d79021381004025609c90098c350c0551012b80028000c0e0206ff03d48211c0eb6075d05a3821ac112a082b04478216c0f02084903d582a64000e00c7007b82204004e01130239821dc0372015300a1809bc1a32088906c68225c0ffa012b04ce825cc018a092504e280aa40516033d01a780d2c06320131005c82c0c0326022d02d180624043e016b052c8178a026300030447820ac10d60895042d81e041092075d038081eac153200070063803dc11020027008983cec003e07fd0002824940372014300a9836b4001a026f0239821dc028e0d8d044b8254c114200c505a381d6c108e07a9037f8024c14c20c310616830940002013100f4807b4127e007900cf823ac1a7e007100c4803cc17fa00ff807f82c22026301fb00ed8241c14dd012b879d8007c124a01b900a18054c1b5a000d01378051c1b1a01cd005c82c0c032601310116806240256021f00b581ad4159101cd8471809bc124a009306188076c03d201ed00ce8066c00f201cd0523801c401b600f305844076e03ea01fb011b801c41612021f01128254401b60a590109406ce000a000304158001c018a00c7042d81e041092075d038081eac153200f704408009c08e6087704358223c0226089500a18054c0372026f0674820541b1a0d1904448026405da02c7044b824940eb606ff05e282f2c168e084703d481f24168a0f6702138100407fe0f3b06e282e0417120b8f05d182c8c113600a500ce8066c0236089f044e82e5c172a0ba500a382e7c130a050705d88024c1a71014785628065416a100a580f4807c403f605ab053740266112e085b0239821dc10d6088f008982254028601b904b98054c04de084903ae81c040f560a9905a38240412160915048980aa40f9207e504ce80cf41af2034f01a580c5c084e040101ff829bc16960da100ca807ec031201ed004ac05ac1b5d0027800182254111e085b03c0821240eba070103d582a64000e00c7007b822040286000500dc825cc12a6086b00a9803141056026f049281d6c108e07a9037f829f4054a090b04d882714139207e503e48343403aa04c904448009c10ee029906a18044402be08cb068c80624102a019100c9834c401720d7901778025408020399068281ff2004f000303c08216c1092075d038081eac1532000700628031c14fa097301528271403aa04c90444827240f9207e5044a8223c01ee088100a180014037209530415809bc124a002704b180b8c05b20d3106d48110403ea009900528104403da081501a08047603ba038a8013c001c0006084903ae81c0410b607ab054c829f4050a078100628031c12e602a504e2807540992088903f283434139207c904d8826a412160fa5044a8223c01ee088100a180014037209530450821ac02a6082b0137824940eb606ff05e282f2c168e084703d4835e4080203ff02148051c0042001f06e282e041712002703fe83fb41fee08e300d98067403360815044b8046c113e00a3004a802e4017e022d0038824740449011b85e0834d413ee0bb88051c2e3c17460b23044d82274172e0b9505d282ec4130a0b9f008d804ac025e023300388087c00af0a5906934009e1092084705c782e8c1646089b05cc81f240fca09b104d48242c000a08950440806e41056026f049281e040eba075b03d481bfc0e020027005c8344c03f2013101168075c03b601d100e58077403d2012b010f82054112e019d008d8296407320bb506e180bbc1fe6089f05e182e7c176e050902b28178c070e05328013c1f240fca0005044a822040372026f049281e040eb6084703d481bfc013200a3004a80294102a03990103806740336020d00f6807cc03fe023700958009c0449) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x96b013e8379410ee086b0088810f41bfe02e9064280e9c0f920363008a400060006084903ae81c0410b607ab054c81e04000e00c500008135c08f6000d86cf829f412be01d504b9827140549000180628001c000a0003044a820ac04de0925042481d740e02085b03d582a6410d6078104478054c018e00f704408050c004e01130239821dc001a) (ReplayFast.packedGroup 0 0x784af829f412ce))))
def a21 : List (Nat × Nat) := [(0,0x1f00cc060027012207002400e0030010), (3,0xf006c03401980c906103041600a20500264124091045022010807d03c81c00c204801c006002000c), (6,0x7803a01b00d006483081440a004902441140880380120030010), (15,0x6b832416e0a90500264110018), (43,0x3fc1fa0bc05d82dc15409e04e0248114033), (81,0x37718dc1fe0d406102f016e0b4055027813809204502000fa07403601700b005702a811008403c01d00e006a024), (82,0xf807403601920c6054022010007903a01b00d005c02c01540a004d02401080700300148060024010), (127,0x14c066017c0b8050027813408e044), (141,0xe060f007201c00cc064), (142,0xbe05c02dc14c09603c81dc0ae036), (152,0x3c019c0b0057028012e09104602200e0010), (163,0x38019808003e81840b6058028013c09a044)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x75021f812bc094a04a902e18087c04560071045082adc0b2609390117808dc09ee09eb034781a4c0cc6041b0324812d40cce04b1033a812cc0d160661033e837941a86028b0309820541abe061b06a2826740f920629031c8191c0c320685031a819b40d32066f033c811fc0cb6087705a6819640c460611042381ea40caa068d031d818540c3e064d034182404122a09110776803b40c82062b006d801fc004201ef0518818fc00f606950049c18940c0d007f80ce8066c00ef0c370065401d6000209cd0001821240eba0701042d81eac1532078101808001c12e602a906f280ab405da0d430674820541e46099d0477826dc15f208a1055b83e8c0ffa0005044a80a9408f6088f0136821ac02a6047f043b82d1c190a003b06b080efc00420dcd044b400ee0f92089500dd8249c0eb6084703d481bfc12220cc500f88089c1462021f044b817c40d7a0b348010c000c000e085b042481d740e0207ab054c81e0412e60f2304ce81f24000209cd018080aa41bca02ad01768350c19d20953067f8205411de02e706eb82254000a0fa303fe806ec124e02a5023d8223c04da086b00a9811fc0eb6084703d481bfc07b603bf01da828c4112d0007800181e0400020301042d821240eba070103d582a64139a0de5043b82254000a095f00108135c08f60d4d06cf83ff414fa0007040a809f412d6028104b383ce40fca0443017480bb41406049b01d380aec0a5a0b2103e4809c4112e091100b98069c19ad0021800181d740e0207ab04248257c11460781000080c0410b60a9904e68379410ee0895043580014168e075b042381ea40dfe088f00a9809b402220021026f8132409a2088904408057c03720189068c806540406081500f680e74059201d700e88072c03ba0897005d80eec1186038b0013c25a40551002180028000c0002002103c080c0410b6084903ae81c040f560a9904e68379410ee086b044780444112a026d00a98257c168e0d4d040a800ec004e003d03fe806ec00ee02b5003a801e601020888803ac1ff4124e078101808216c1092075d038081eac153209cd06f2821dc10d6011100a98228c0eb6084703d481bfc166e0d2301fe80e9c0f9208e301b9801d401e6046907768230c117e0a77062b82c3c0fc900778447822540f020d1d0102801be02820888801ec0e8c1bd9002782178009a007708950447809b4110201b901044009e112a0c8503c0821240eba070103d582a6406020d4d040a8223c04da09cd00da81ff4124e01bb0646822241a3a0d23016580ad4074e07c901b9807d4045601ef05188087c044a01df044b8277c0be202150750812ec0a0e048f024b80bc40b9e03dd051182bdc1aa1002183c080c0410b6084903ae81c040f560a9904e68379410ee086b044780444112a026d00a98257c168e0a7d0152825ac11860007026f8132409a2088904408057c03720c6700c483214032a0441054382952000f09cd042481d740e02085b03d582a640f02030101528230c000d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10180821240eba070103d582a64000e02ad06748254c139a0973015480bb419fe03fb003a810fc082e041b025781d6c0dfe0bc505e581ea41bae0f8d05bf82e1c1bca0d43014583c8c133a07c9040a823bc11420ab7044a800141f4607fd00dd8249c054a047b0447809b410d60153023f821dc17820b47042381294095205c3027b8087c0b2608cf04c28089c045602310117827ec00e2005f05d782e8c1646089b05cc80084198a019d00cd82ed4177a00db0584803b4021600cb0460805a41851002180028000c1092075d03808216c0f560a9903c08001c0002030107d181ff4124e09730791823bc112a01bb05a3821ac139a02a5023d8223c02a6026d01fd80ab419d20953015480bb419fe) (ReplayFast.packedGroup 1 0x8600ea043f0259812c4082e002100a183734112e03bf056a817c407ca021f011a808ac1be20ac500c4801b400e208d100b48017c1a9d002180018216c0f02))))
def a22 : List (Nat × Nat) := [(3,0x1f00cc04e024410807002400e0030010), (16,0xf807803901c00d806b83541980c906203081820b905a02bc1440a004f027012e092048822811008003e81e40e807003601840b8050027813409003c01c00dc06a02400c004802000a), (19,0x58029c140091046022010e010), (29,0x3e01e00c105e02bc1500a004402000fa07003601a00b804801c00dc06a02f0120060020004), (30,0x6c03541820b50500264110018), (55,0x1e00d603c81c00c2059), (59,0x3100e406a03301900a80480228108044004), (60,0x1f00f0070035810007903a01c00c205c028013c070037), (73,0x8003fc1fc0fd07e03ec1f40f807a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d0066032c1940c80638310026)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2061 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2061 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2061 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2061 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2061 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2061 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2061 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2061 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2061 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2061 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2061 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2061 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2061 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2061 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2061 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2061 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2061 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2061 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2061 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2061 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2061 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2061 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2061 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2061 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2061 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2061 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2061 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2061 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2061 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2061 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2061 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2061 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2061 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2061 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2061 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2061 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2061 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2061 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2061 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2061 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2061 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2061 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2061 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2061 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2061 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2061 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2061 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2061 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2061 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2061 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2061 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2061 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2061 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2061 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2061 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2061 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2061 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2061 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2061 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2061 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2061 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2061 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2061 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2061 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2061 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2061 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2061 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2061 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2061 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2061 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2061 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2061 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2061 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2061 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2061 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2061 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2061 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2061 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2061 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2061 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2061 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2061 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2061 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2061 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2061 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2061 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2061 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2061 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2061 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2061 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2061 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2061 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2061 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2061 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2061 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2061 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2061 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2061 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2061 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2061 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2061 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2061 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2061 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2061 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2061 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2061 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2061 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2061 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2061 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2061 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2061 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2061 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2061 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2061 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2061 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2061 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2061 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2061 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2061 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2061 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2061 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2061 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2061 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2061 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2061 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2061 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2061 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2061 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2061 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2061 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2061 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2061 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2061 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2061 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2061 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2061 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2061 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2061 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2061 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2061 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2061 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2061 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2061 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2061 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2061 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2061 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2061 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2061 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2061 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2061 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2061 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2061 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2061 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2061 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2061 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2061 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2061 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2061 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2061 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 52, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2061 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10228) : outRef i%2≠0 → outRef i/2<2061 ∧ newAt (outRef i/2)=i := by
  by_cases he0_80 : i<5120
  · by_cases he0_40 : i<2560
    · by_cases he0_20 : i<1280
      · by_cases he0_10 : i<640
        · by_cases he0_5 : i<320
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
              · by_cases he3_4 : i<256
                · have h := routePg3 ⟨i-192,by omega⟩
                  rw [show 192+(i-192)=i by omega] at h
                  exact h
                · have h := routePg4 ⟨i-256,by omega⟩
                  rw [show 256+(i-256)=i by omega] at h
                  exact h
          · by_cases he5_7 : i<448
            · by_cases he5_6 : i<384
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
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
        · by_cases he10_15 : i<960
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
              · by_cases he13_14 : i<896
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
                · have h := routePg14 ⟨i-896,by omega⟩
                  rw [show 896+(i-896)=i by omega] at h
                  exact h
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
              · by_cases he18_19 : i<1216
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
                · have h := routePg19 ⟨i-1216,by omega⟩
                  rw [show 1216+(i-1216)=i by omega] at h
                  exact h
      · by_cases he20_30 : i<1920
        · by_cases he20_25 : i<1600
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
              · by_cases he23_24 : i<1536
                · have h := routePg23 ⟨i-1472,by omega⟩
                  rw [show 1472+(i-1472)=i by omega] at h
                  exact h
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
          · by_cases he25_27 : i<1728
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
        · by_cases he30_35 : i<2240
          · by_cases he30_32 : i<2048
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
            · by_cases he32_33 : i<2112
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
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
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
    · by_cases he40_60 : i<3840
      · by_cases he40_50 : i<3200
        · by_cases he40_45 : i<2880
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
              · by_cases he48_49 : i<3136
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
        · by_cases he50_55 : i<3520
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
              · by_cases he53_54 : i<3456
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
          · by_cases he55_57 : i<3648
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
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
      · by_cases he60_70 : i<4480
        · by_cases he60_65 : i<4160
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
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
        · by_cases he70_75 : i<4800
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases he72_73 : i<4672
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
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · by_cases he78_79 : i<5056
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
  · by_cases he80_120 : i<7680
    · by_cases he80_100 : i<6400
      · by_cases he80_90 : i<5760
        · by_cases he80_85 : i<5440
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · by_cases he83_84 : i<5376
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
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
        · by_cases he90_95 : i<6080
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · by_cases he93_94 : i<6016
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases he97_98 : i<6272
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
      · by_cases he100_110 : i<7040
        · by_cases he100_105 : i<6720
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · by_cases he108_109 : i<6976
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
        · by_cases he110_115 : i<7360
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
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
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · by_cases he118_119 : i<7616
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
    · by_cases he120_140 : i<8960
      · by_cases he120_130 : i<8320
        · by_cases he120_125 : i<8000
          · by_cases he120_122 : i<7808
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
            · by_cases he122_123 : i<7872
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
          · by_cases he125_127 : i<8128
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · by_cases he128_129 : i<8256
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
        · by_cases he130_135 : i<8640
          · by_cases he130_132 : i<8448
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · by_cases he133_134 : i<8576
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
          · by_cases he135_137 : i<8768
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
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
      · by_cases he140_150 : i<9600
        · by_cases he140_145 : i<9280
          · by_cases he140_142 : i<9088
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · by_cases he143_144 : i<9216
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
          · by_cases he145_147 : i<9408
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
            · by_cases he147_148 : i<9472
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
        · by_cases he150_155 : i<9920
          · by_cases he150_152 : i<9728
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · by_cases he153_154 : i<9856
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
          · by_cases he155_157 : i<10048
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
            · by_cases he157_158 : i<10112
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
              · by_cases he158_159 : i<10176
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10228 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10228 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10228 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10228 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10228 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10228 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10228 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10228 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10228 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10228 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10228 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10228 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10228 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10228 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10228 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10228 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10228 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10228 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10228 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10228 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10228 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10228 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10228 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10228 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10228 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10228 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10228 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10228 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10228 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10228 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10228 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10228 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 13, newAt (2048+i.val)<10228 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2061) : newAt i<10228 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
