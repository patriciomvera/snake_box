import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3745c517080db251093d24ac91f0dfc3801344943129854e24ec92f24a491e128c91d05b81361340135133c4ce24a091c04184a503584a203504a1126c927246c91a0de412c0ddc919040c333032c332032432504a4205081020305b4168059c166047811c046c11a04000b402c80b0 else (if page < 2 then 0x253c94c251c93f24cc92d2488525148c52d18bc4ed13ac4f218184f113c06041a8c4c31318954254494e252c94624f893224b0921187c4161020621105c62318803ad0ea86000eb05ff0d9035c178c3610b182b50ad05fd0ae02b7186c2b317f05fb251492016fc21404e45eb171c0df else 0x23787ff18d8637174c5d217588cc17445d517507632318871228877a1d6885e1d608561fc881120407781d287f11d247f01fbc7471f987791cd0960257895b255895325409492504936249095d256894825009231674957164059119a86a615e057915b056e197056f197869f2560952)) else (if page < 4 then 0x8d823008b422a08a0225088c222087c08a022408802046e11b406ca1b246bd1aac6a91a9c6a11a8068c19dc67019ac662197c63d17a45b5168454c14b84f313544c812a441b0ebc3840ce02c9085c17204340e0240c90023e08f9242c8a52248891220086b21a88e221b083f23f4801 else (if page < 5 then 0xf143c40f0c3c10f003bf0ef83950e503930e483900e3c38e0e3438c0e2c38a0e2034b0d283450d0c3400c583140c4c30c0c283060c143040c0c3010bf02fb0be82eb0ba42e80b9c2e60b7825f096c25a0964258095c2560954251094024d09302470914244090424008e823908e0237 else 0x2cc2f103200b9020807a01b096e25ac67f19f867d19f067b19e867919186451840584160c58216045801584560157c55e140c50214044fe13f04fb13744dc12c44b012b048d122448511f847d11f047b11d847511cc4700f983e50f8c3e20f743da0f643d80f483d10f2c3c90f1c3c6))) else (if page < 9 then (if page < 7 then 0x13504d317405cf129c5ce1a48691124c491124069c123c6930e046660cd45cc172865917246571924644190c31a0c486690c4465d1968310192017105c060205bc5ee17b410816f85ba02a4647021460317f85e5120447211bc46e0c002d90b582d5048411f04740d903380c302e00b6 else (if page < 8 then 0x1fb45ae057c1571fa87a002e84941944249178454501d02161fb821520f808d127844f00405cb0c08873243c872239490e243485f23448d021808cf242881523fc8e4204c8fe23f07f61fcc8ce1fd48cd23d08f61df877d237c77c237077b23288c9232075c1d3474c1d0873a153c6c3 else 0xa902ae22c084b22bc89d14a8445050044e0760110194861a0ef01a718702ce001c46a014c2d301ac06901a0067019800c002833d0e583970d3034d0fc46db1b58655195866325b45dc259c51325944b6259096325886ce1a186871990616154c4e100685d900142bc076815620285a3)) else (if page < 10 then 0x1a206b920c8831213489f22ec58915a86cf101068921408a022f08c424109052440906244455513903a51558359155035a15904000d6c518146451c0ff8516207881a221c83320b47c92220915245890720dc91213984e20a704e5138c35813044c00a6c4c212f44bb12f86d7161c6ba else (if page < 11 then 0xd9896f1a0435f1dc44140db40d203040de114485a11200951acc7b90d4c2cb0a48291118c4e9064417d01945a41b105511e3c1490e8451f012814a076c1e206001ad1ff83a00e983a7168057615f47fc1f2854b1f4c87a1f34886159c40116cc548167089e1fe87fb1f0084a21306bb else 0x13804aa190855c13d0562161496c0eec64018fc3d3024845207904b40eb85ac066434616dc01818d083d0b7c44718607a80ecc46c0b401d905185b11b9c0c20ea43d4162c63800b451013344c9111831e06c836809e07a118646c7110c79c25a03200704768196c7891e9481b0178194)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x239c7db0bb830f0bbc0261db845d00f0356117845f225482e185005f1b805f71f941f31198725215404503d85b4018c41016307c202441f7224c52903887662250086039415a1ea41e9014402c0e7444c05d84130ed81a5044441e25a45c019403ce1a5c63e0b28608144855211b44b5 else (if page < 14 then 0x215c913163c30722582c50e7836c01e063b1c5010913e856918986bc0c746d508c820a0908673169c42208a42cd19841f007bc4ba01184240d4027218743621b1431c0b947be18ac7b71ec07e90e604951efc04900707bc119062a20ac7b320e864e1a347b10b5068f1a3821a1ed08e8 else 0x3ac44b113459305f047f01dc8be22fc7ac1f888531f7c85b1fb08ba22e48ed21188291e4079121448ad20347e11f8c7861e1078d1dc876d1d9c73015fc809202c86f1e888c31eac8ef1ed46fe220487e240887023647651c7071b1c1c79f20648622358206081c21123987e41fa0854)) else (if page < 16 then 0xb1c682123867419307eb1cb48b31ee00901f186d423dc8a31b1831f10e443810d843510d043210c442f10ac5b823145b6184c563161896601fc53c07a00e3053c14e056c597133036f19b432a0c8815016bc5a516a8373126832305644980cb00f216ac540150454412741df05040e4 else (if page < 17 then 0x168851e052c143054450c16a00e605744e813a81190cc00fb05882ad0af41e109e40bc15ac1fd0b0c20921043600bd4284075035d11242f2079c84513106cd2300839230888b0ea08bd1e747e00e7c89a19d42700b001120d204af024c10f1eb811620ec7a323047ba0e7022f1a003e9 else 0x7ac07106041cb00e417f07483720740104009c1be031c06d071c43f0ca4757143442504f417a05f842007001ab10481a810ec15c0ff414414c81cd055451b0624477057829d1eb40ed0534399079417805d04c5078c7f816a41d505482bf07fc830110426303e44ee148426d03b8826))) else (if page < 21 then (if page < 19 then 0x1cbc6f21c7c71e1bbc72121ec6e81e4c13c205c8d8238c70e1c306f31c3c8181c447d9235c87621d41960b107c106547bb15f02530af803508645db008853506201f900dc37007d40be070863a07984400778568080803e0698480063813e09b806207b453914e842600d01980110334 else (if page < 20 then 0x6708ee1e9c7231ca483400940a80e247540e142ac25a801d0c846c817e02621ba88e01bc07150c3861521b8716166460f1ad46b41d006e917d87061b947091bb06fc00a05f91c908741c9c6f41e6c8da1bb47021c0c73f1cf47951d7472a1cb06071c487101bc47001cb87221c046f5 else 0x1f7055b03d068b16204b9182860d182429710f472612ac1c6007c5d8033c1651b9832b1bf46171c687191f2c061177834e0fb027701387c30fc051a1498442011c15301480290da809d005430d122036920902cc01502d118301a114746e201306951b6031917340321bdc01e232c1af)) else (if page < 23 then (if page < 22 then 0x14806b80fbc87d09d87dd12585330ac486521e48981ebc49218cc6b21b4826514447c419c486815083ed015c67814a04ec09d427418c08971a1450e1a6031b1a886991af86cc1b4464f1ab86ad1afc6cb0fcc83c23a48ea23ac88d23b084024208f2145c0ea030061e20940c600c00bb else 0x6dc68414dc03a00100971f4837e1f381a90df421b008429900b8762125c19f026c8020b0840d1c205da1c2c0e81b4c566220c84420d822411ac2da0e1c048152867212fc4ae10e81cf06cc6de1ab04bc20e09700f84087212005a0ee482a01647a61f147c721242c81ac084f2138807) else (if page < 24 then 0x9c428b0a30625061c2311e284441f5c30b1e3004f014004b10704651c5c3fa19340a51e00099026088910748900a9c2f90c24072028c01901c02a90a600a4027809f068051408d46b707a82891f508a71f4468a1a0c8b40a344a405ec0022238467175c27c18c47d00a8407908cc2a0 else 0x25c44530a542931d580fd1d4427b1c600000488268099c1731b686dd060803109986dc04a828f14d87550fac3b20fa81f10f5888c149c7c80628290118071307802e01bec3b41e04622008c42306740330fd082f20d432e0aec177210c184016c52f0ee038607b02b90f5c0c5)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xe1479d080c204193420607b016b080479d081422e08685ce064879d0074306010879d14dc1f605985ca04fc22606443a2173021e09385cd11401ef035c2000e0c5de0e9037c080879d04241f01e741ff054c5a8072c4311e742151a98000108c20707105df0ce0183178021c0858392 else (if page < 2 then 0x92c79d1e7479d1e7479d1e7479d1e7479d1e743051e7479d08dc79d049879d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d07cc79d1e7479d1e7479d1e7479d1e7479d1e7479d1e743681e7479d09e01401e7479d1e7479d1e7479d else 0x99079d1e7479d1e7479d1e7479d1e7479d1e742351e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7461911e479d1e7430f1e7479d0ce879d1e7479d1e7479d0c5c79d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e743ed1e7479d1e7479d1e7479d)) else (if page < 4 then 0x1e742241e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d04d079d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7421f1e7479d1e7479d1e7479d1e7479d093079d else (if page < 5 then 0x1e7479d1e7479d1e7479d070479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else 0x1e7479d1e7418b1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7451d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e742221e7479d1e7479d1e7479d1e7479d1e7479d))) else (if page < 9 then (if page < 7 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e741701e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else (if page < 8 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d086479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d)) else (if page < 10 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else (if page < 11 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else (if page < 14 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d)) else (if page < 16 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else (if page < 17 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d))) else (if page < 21 then (if page < 19 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else (if page < 20 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d)) else (if page < 23 then (if page < 22 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d) else (if page < 24 then 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d else 0x1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d1e7479d)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x31c09e047003e3819c09e047c702b813c08f8e049023801e7612f9d84b67611d9d8447d80ec05601bf603b019806fd80f407602b9b84bfb80e406e027ec06e035019cbc25b2f08fcbc23b2f088e202f015809e5a111da02d0158037580bc05600bd603b01780afb01780ac017ac05e02d015f602f01680ae5211d948447480e4052009ce037017809f7017809c00f9c05e029013de029013801f701780a404fa80b40520258f84763e1118e8446d80ec03a01bec03a01b005f601f00e806e32111b203900c8026b80dc03e017ae01f00b801eb80dc032017f806402e007d403a01900acf017803c0173c05e011007cf00f804401f7807c02200f9a02d00e8036680b402200d9a01d0088036d00e804401b3403a00d005cd00880340176804401a00be804401a00ba4032011004d2019004801e48044012007c8044012007,0x9ee09bf099009610932091c090608f008da08ac087e0850083a080c07df07c907b3079d0787075a0744071606e806ba068d065f0632061c060605d805aa057d054f052204f504c804b2049c04860458042b03fe03e803ba038c035e0330030402d702a9027b024d022001f201c401960169013b010d00e000b40087005a002c0000) else (if page < 2 then (0xb884dee2135b884bee212db8847ee211db88447f81bc09e02fe206f02780bff81c40de02ffe071037813fe81b409a02de206d02680b7e81c40da02dfa0710368137e81b40d602de206d03580b7881b40d604dfa07103681af881a4092029e206903380a6c214fb084eec2137b084d6c212fb084b6c211fb08476c2111fe05f02b813ff817c0b601fbe05b027807ff817c0b604ffe06102f807ff81840be04fc205f02d813fe81840ba01dc205d0268077e81740b604dc205d02d8077081740b604df206102c806708164092019f206102c8127081640ae019e206102880478814409a011c20510268047881840a204de205102780470814409e011e2061028813e8813c09a011e205102781370814409e04da784be9e111cf027812c08f9e051027803e7813409600bb604f026812f3c18e04f023e3819c08e007,0x9d409be09a80992097c09660950093a090c08de08b008820854082607f807ca079c076e0740071206e406b606a0068a0674065e06480632061c060605f005c2059405660538050a04dc04ae04800452042403f603c8039a036c033e031002e202b402860258022a01fc01ce01a001720144012e011800e900ba008c005e002f0000) else (0x1f20e106c8327641ae0c904ce7831c11e04fdf067831c09fce0c7043811f5c18e087023f3835c18e047e706b833c18f920c7043811f9c1920c7023eb832418e047cf064831c10fae0cf064831fec1760b3055dd82dc16a0b3e9054829c113ce0a9053821f9c16e0a9053d782a414e087b505682a414b7e09f04d825f6c17609f04ded827c13a09bd904c825c1136e09f04b821f5c16e09904beb826412e087d704f826412f6e09f04c825e7c132097043da8274132095c9054826411392091044821efe17dbf85c6fe161bf853efe13bbf84defe12fbf84b6fe11fbf8446fa171be8586fa12fbe84b6fa111fa06d02e80f6f6159fe07b03580eff81f40f603bfe07d03d816ff81f40f606bf206902c80e7c81dc0b2039fe07702b80dff81dc0ce037fe077033815ff81e40ee037fe07903b815ff81e40ee067b88586e213b,0x9f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203cc03b603a0038a0374035e03480332031c030602f002da02c402ae0298026a0254022601f801ca019c016e0140011200e400b60088005a002c00160000))) else (if page < 4 then (0x2b812002e01180427812002300f0043f813809003f0070021380900118070021fc09804801f803001098048008c030010fe04801f8026010fc04801f0026010e00480180026010fe06701f809c005ce039813800be00ce038013800bfc09e03f007800b01040fd81efdc0efea075f1038f781bfb40dbd606be9034f3819f840c3be05fdd02eed816f640b3ae057d1028e48126fc07f7a03db1018d780beb405b5602ba9014d3809e7c03f3a01d9b00dcb805e440231e00f8d006c480261c00f0107f83bc1bffe0fb075836ffc1ee0e706bff83e41ee0d7ff07c83dc1cffa0f907a82d7fc1de0eb057f883bc1d60affd07683ac15bf20e906482a7c41d20c9054fc83c41d20c9f1074839c153fe0df06d827ff41c20dd06dfc8364192099,0x8ea08ae0872082907ed07a40768072c06f006b406780649060d05d105bb05a60591057c05670552053d0528051304fe04e904d404bf04aa04950480046b04560441042c0417040203ed03d803c303ae03990384036f035a03450330031b030602f102c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x3f013c07c011807bc013c070011807b8013c060011807b3813c04e011807ad813c036011807ab013c02c011807aa013c028011807bf813807e0328073f81c009c03f0180039f80e004e01f00c001cf007002700e006000e7f02b013807e0160073f815009c03f00a0039c009c030008c0399c09c027008c0395c09c017008c039fc09e04e01f803c01ce004f02700c001e00e4f027004601e00e7f038013007e0300063c01c00980380180031e00ae04c01c005c018ae04c00b8046018e004f02600c001e00c7f03800fc060009f803800e0060009f001940c0013fe06701f809c013ce0328138027fc0ba03f00e8027e00ba03800e8027c00ba03000e80279c0ba02700e8027e00b603800d8027e00ae03800b8027c00ae03000b80279c0ae02700b8027fc09e03f0078027f009e03c0078027e009e03800780273c06500f004f8013c06000f004e700ca01c009ff02400fc0730087f02400fc0650087f038012007e0300043f01c009003e0180021f00e004801e00c0010e004801cc0c0010f007002400e00600087002400ca0600086702400e604e0086702400ca04e0087f02e812007e01d0043f816c09003f00d8021e00ae04801c005c010fe05602400fc02c0087002b01200600160043f815009003f00a0021e00a804801c0050010e00480180046010ce0480138046010ba04800e8046010b604800d8046010,0xfea0fae0f720f360efa0ebe0e820e460e0a0dc10d780d2f0ce60c9d0c610c250be90ba00b570b1b0ad20a890a400a0409bb097f0943091408d808a9086d083107f507b9077d0741070506c9068d0651061505e605aa057b053f050304ba0471042803ec03a30367032b02ef02a6025d021401cb0182013900f000b40078003c0000) else (0xb802400f1804e6007b003c6005980178017811bbf621ac7f81f80e003f01f00c1fc0f807001f80f0060fe07001f80e6060f807803800f00700307803800e60700307f03800fc0650307803800e00650307f03800fc06002af803800e006002aff03380fc0730277f02e80fc07301d7f038017407e03000ebf01c00ba03e0180075e00e005d01c00c003ae005d01940c003afe05b01f80e6036fe07002d80fc06001b7e038016c07c03000dbc01c00b6038018006dc00ae039818005de00e005701c00c002ee005701940c002ece05701cc09c02ece057019409c02ece057015409c02efe07002b00fc06001678038015807003000b3f81c00a803f0180051e00e005401c00c0028f005702a00e002e0147801c00aa023e0067018009c023ce05d0138074023e0057018005c023ce057013805c023ba05700e805c023b605700d805c023e00560180058023ce0560138058023ae05600b8058023ae05400b8050023fe04f01f80e601efc07802780f807000f7802780e607000f7f02780fc06500f7f038013c07e030007b8013c073030007bc01c009e038018003dc009e032818003dfc0b604f01f806c01ee005b02780c003600f7f02b013c07e016007b8015809e03000b003dc00a804f018005001efe04f01f804601e,0xebc0e9d0e8a0e780e670e540e420e320e1a0e020db90d700d340ceb0caf0c730c370bfb0bbf0b830b470afe0ab50a6c0a3009f409ab0962091908dd08940858081c07e007a4075b071206c906800637060805cc05900554051804dc04a00464042803ec03b00374032b02ef02b3026a022e01e501a90160011700ce0085003c0000)))) else (if page < 9 then (if page < 7 then (0x7b03580af681ac057dc0ce047de067023e9033809f4819c08fb40cba40cbcc047ac0479c047ac0cf94047cc0cb6c09601bf605d02dd7023805fb815c08f7c0ae047ee05902bd902b811ef81640afd40ab740ab640abcc0276c027cc0b75c027cc0af6c0af54027cc0abb409a00dba04d006ed02e81366812c01bb409a04bba04d025c902380274812408f44092047a303180cc056024011c00d940ab3400b9409b5409b940939808eb011ce023940479804f6013b804ea0139600d005d600d005ec01a00b8e027003c700b801e3803c00f1c0120079c012007,0x6c706a60685066406430622060105ed05d905c505b1059d0589057505610540051f04fe04dd04bc049b047a045904450431041d040903f503e103cd03b903a50391037d035c033b031a02f902d802b702960275025401fd01e901d501c101ad0199018601730160014d013a01280116010400e300c300a400830062004100200000) else (if page < 8 then (0x1ec0be05c02dc14c096bf02000fe07302f00fa5806501e00c005a00c9601b006002d01180337817c0a004f826812dbc0be050027c12c08e88011c060020008803000f550047bb8d8a05a02b5a0240068010e2051024dc01000710370194061e005de04f007fb02f81700b7059025af813c01fbe0d704ff203501980b4056002cd80ec03e01c00dc064026b002000c205e02e01400415500140060026702b811e6c07601f00e006e013fb07582afec1de0ebed07582afb41d60cbfb07683afbc1da0ebe7063829fdc1ce0c7ef073831fa41ce0a7e9073831fac1cff60db04dfd837c1b7be0db065ee836c137f60dd06def83741b7ee0d704beb831c12fee0d7063ef835c12fb20d7063ef83641afb60d7e9064822764192089e906c832744192089e906883272418e089e9064831f641920c7d1064831f1c14e087c704b821e9c12e087c7047821f1c112087e6033f6073,0xa810a3809ee09a4095a091108c808710859082707f807d7078d077c075b071206f106cf0687063005d905a70586053c051a04f804d604b404920470044e042c040a03e803c603b1038f036d034b0329030702e502c302a1027f025d023b0219020401e201c0019e017c015a0138011600f400d200b0008e006c004a002800140000) else (0x310178047880c40230105cdc8286fc173720b1ed617e07f01d80dc06102f00bec008003081700b6050027808220050017808002200e0065800e206102f01700a00209700ec05e02d013003a5c12a05501b80d402f0160098044011007002b7601680ad7c0a204fba009e011007a3c05e01f008003e0160076f028813f901a80cc06402d01580a80220097203501980c8022009002800c004ac81c80d4066032008b901900b405602a01300900120025a40e405a02b015002559032015009804800251c0c805402601200092b03201500980480024340c805402601200090903201500980480024ac04401200500180091b01100480140060025a804e0260038018b5057f04e0072d302700396a0afe09800c5a604c0062e8169c13c01eed60fe03f76b07e01f3771b141ac056dd80d602b6ee36283680b5bb0d8ba68190048d34673c400ae0176202fcdf805400a2fc1746e816a6d315ffb583e00f1c08dda0e00306ef07001837603680b5ac0d360ce02762005a00d2fc02b005955010c00600269a026012320150098048011004801400600269a028813c0232e03700f806002f013003a5803c01800b404600ceb06d82f81780bb055026afc08003f81cc09e03e,0xe0e0dee0dcd0db70da20d8d0d780d120cae0c570c000bb60b1e0af90ad80aa60a4f0a2e09bf095009060897084d080307b9076f072506db06910647060805d605b1057f055a0528050304de04ac04870455043d0418040003db03c3039e0386036e0356033102ff02da02b50283025e0239020701e20173014100ea00a0004a0000))) else (if page < 10 then (0x4081c40c302079038df82dc13f7e0af04fdf8286fc1637e0bdfe03f01dff01f80de040fe079fe03f00fc081fc0c301050c041630105ec0417f010788386020f9070c041f20f18083f41c30107e83c7c80e406be80d405be80d403be80ec06bc80d4033c80dc06bc80dc033e4072037fc06e01ff203900cfe037017fe03b017ff01f80bff017807f880c405f7a0bb04ed0827c13b7e0bb057df82ec13fc20a104ff08284123fe0bf057c041fe0f98083fc1fb0107f8387fc17e09f8083fc1e3f407a02dc405e02dc405a011f407602de2031016f202900cf2037014f2035014e2029008f901c80a7101780a7101680a7880c40530207f03efd01e80ee040fa071,0x7ff07dd07bb079907770762074d0738071706f606d406b30691067b0665064f0639061605f305d005ad058a056905490529050904e904c904a90488046804470427040703e603c603a503830361033f031d02fb02d902b702940271024e022c020901e801c801a80188016701470127010700e700c600a600860065004300220000) else (if page < 11 then (0x13a01f00ec04601d00d740381ec507f03800fc060b002000c2057028013c033d00b805802a4148088be05700fce807c03c01d808c0351e02f00dc04001f003fc01e007ae047003d8010006102f0154041dc0be05802bc1540a6b001840bc0550280083281680ac012005001bf81e007e0386f033c17c09f04d0246c006102b813c09a01d00cdd004f0078025fc0e2061027813405e020008c001c40ba04f02680bc0400119c02b01340457003f81c409e04d016d840fe07102781340400110075c02800b403a01a008803aaa05f829c12e07f01fc0ce05e028013c09402f00276b0bf03f81f007302780fbc01c008103f81cf1004041e80b204a00d2f01600ad055029011910027813405e0200088033b583f80ec06e030813c09a02f00ef6b0bf03f80ec06e030813c05f5f81200100024400a004f017808002200c9701fc0dc030017809801d2e03f81b806002f015003a20050016807402200e8002f00f8078038018008003e01a0075c82dc133e80b403be80ec03bf407a01d8101efa0398101cdc82a4133620a9048c080c7c4162091f105882b6c415e091bf05b82bff01d80dff01d807e0407ff80c7f01ede82c68413a099a104f82668413e091b1050de8286040fe071,0xe350deb0dd30d940d3d0cf40cd30c890c3f0c200bff0bb50b6c0b220ada0aab0a620a0b09d90977091408e5089b083707e2073b06e206a6065a061105ba054704e104af0458040103aa036002e302c102a102810260024b02380223020101df01ca01a80186016401420122010200ed00da00c700b20090006e004c003700220000) else (0x5d105600b2b015002c0146c434d8152e816c03a01b5a02b806802ec420b601b62105d00eb771ac6d3827804401ed620da02d01535883580ac054ba04f00e803db1000bb102c007103081780b00208003881b80d605e028013c08c030015803afc03a01700b00530220051dac2f80fc03d01b00c201ded617e07f02000f406e02f00fa9e08003081780a0049018004401d74015c0980170063dc1900c7043011aaa02000e206c028013c07602f0030013981ac0cf064031c10c04f8003fc1ec0ee067827e3805c01e008003a013b001c40c205e02e013c041ac0d360e70277582f81600af053023b10036c19e0a004d00b804401eba05a70115d009701fc0dc03001780980252e03380f806002f013003a3805501e007402200cb801c40dc06c02800ff20150090044821af007801ec008003081780a004d00ecf019407601ebf02000fe06e02d813c077bb8ce60ce027d7e08802400e204f018008001c00c00262005d82b405d3a03980f807803b0154b00ca03c01800b40556003e81840b60500278083771a6c02774023c09e02f00ec04401d0074780bc04f017808003e01ab001f40c205e0278074023fe0ee06d827c12c08edd804edd8073b001f40c205e0280134041a00c9054828012208ed88673ddc6c5009cbc0dc05e02d814009e04601f008003e00ed005f824411c088c205f02bee02ec14009d04d02335c18e0be050027c11dc20db06c034013e09dd4066032016c09804801100125c03e017808c02200e,0x111b10f610c710a210731044101f0ffa0fe20fb00f7e0f4c0f1d0f050eac0e220dc90d700d0a0c990c5a0c1e0b9e0b480afe0ab40a5d0a2b09e2097c095708f1089a0850080607ca07aa0753072406cd069b061b05e9059f055504fe04d90473041c03c5037c0364034c02f502ac0294026f01e401a80187013e00f500ac004a0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x70834419fa20cf048ff03e81e80dc05e027808003e013ce60ce027804e3c07f02f008003e013e606d83381380860270088014004d805c0280132096044670244058022afc0fe04001fc0f406e02f00c005e02000f8038009f808003e81e40d805c01f00f006a0300100067381900ac016008bc419c02c0117883b01ce0d006382c3ac1b60bc05d82a813f9cc19c0c80276ee06701a809c04c0110013b583f81f8081ddc0d606701380996809804aec507f03e01cc0d606702b810005a02a813806002f0077f03e01cc0e0067032017c0b8057028012008704001380450107303381900ad0435a02a014b55025c06e03380f805e02d00700125003501680a404c008c420ba05b00feaa04b80fe06e035813c05e02d0025f80fe07d03d01b809e01fbf01fc0f407102f013c077ae0c7057827c1235c005b083c0100071037019c0a003e017803a000f1075832418e0b0ed617e07f01cc0e204f017d7e08802400600200090038018008d004f82441180888003c41dc0c906382c3380d406602b013800b2008003881b80d006100880300117e02580ac01d80c00540240067702f81600af053023afc84b815c06e01d80b401d74022009c048014009e0300168088024004afc090037014007c02f015008001c00c0024b00d804d01800b405401db001c40c205e02c01400411e03f817803e016008803ac008003081700b605000fdd006f028013a096047021804401e8f017805e02000f805801dac019c07203501980c805a02b008802400a8003b00f807803801b80c80600260106ec34dec402c813008fac41d60d603301680ad5c09e017007b6201975881680ac054aaa09e0110078025b1019c0540275f905700bafc82d00696a4045744150028,0x13db13b91397132812f612ac123c11f311c4111d1086104a101b0fd20f890f570efe0ecc0e8d0e6b0db70cf90caf0c8d0c1a0bd00b9e0b2b0ad40a7d0a410a2c09ae0964090b0898085c081207c9075906f306aa065105c4053704e00489043203db036803110284020701ef01bd01710142012a00f800b900870062003d00250000) else (if page < 14 then (0x5a02b014bf80f807af6b0bf03f00fe06e02f00ee7407f03e80ec027f20f1077033c1920b0b002000c205e02c01400232c038813406002d0150076e80e204f01e00ec05e02300d4400a0011002dc00e206e03281840a1940af056827c13a086aa80860238026e883b811c07d01e80bba01bb8ce617e04001fc0bc04f01f00df771b140fe05f027fe02fc102071ddc5a7009f0307e01f2d3827812001e00875833c09e02f011004801f74419e0bf059028012208e03700f806e02f0150043b59d08bf217e07e03e01dc0cf05f02c013c08003f81ec0dc06a02f74233985f810007f03c81b80d405e02d00fba11c0cba20cf05781fc0e2066032018407c0300168082d30284030010e8470333984b80fe07b03b81b80cc05a02b015007c0300178088025dac1420770348166aa03f815c08003f81b80d206702f014009e03e01800bc01dd08e0617007f02b80fe07103681980c805e028013c07c030017803b3983f810007f03981c40dc05e02800c005a029aa812e07f02b810007f03381780a004f01f00c005e00e0026ee36284bc1fc0e003f81840bc05002780f805e020ddc160070027010006102f014004402000e8067f813c08003f81f40dc05e02780ec03e01d008e9a038814409fbb8d3606102d0164033bb8d36073a1009cf013803c013cf0580274123d08e0607f037819009f9e0b004c82467c12208fa104f8256e802700395f8047e20cf06482741237e019e0c905000b004401000257e09704780dc030017808003e00e00500240099e0c90578274123ac0cf02b0134045d08e06071037819009f0007f835c19e0a004fe7827c11f00070835c19209fd8a0e606b01c80cc06402d015ba11c0c0d406603267824411f5f8aaa012e8470307501a80c9d08e060e60330192bf0240024010cf057823fc41a20cf,0x14bb14991477141e13e11398134112ea12871257120d11c41192114610c6108710581033100e0fcf0f790ed20df70d6a0cb60c840ba90b6a0aa909ce0934087307cc0732069b0669061d05f805e305b405850539050a04e804c604a10489044d03e7034d031102d50289023f021d01e0017a013b011900f400b50076004400220000) else (0x220050018008002200e00458010006102e01600a0020b002000c205e02c01400417c04001f40f405501e4400a002900c804401d2e03700f806002f011c401e00a8010004400b0007f83ac1b60cf05f7f83f41d60de06782fb9c18e0be05802bc11de80bc05c02d4148094f405e02e016a0b20526c02e014009904b0253d817c0b805b82c814d7c0b805b82c814c0968003f41f40f406e02f2000fd07d03b01b80bc8003841bc0dc06c0343841bc0dc06c0340141fc0e006f835819c09eec05e02c015a0a40467602f01600ad0550233a01700b005482981490007c83d01d00d805c7d03781b80db065026af01700b50590290129e80bc05c02d4164094dc05e028013a0940465e028013a09a04a0233701780a004e8268119d00b805802a414c088d805c02801320940446802c014009104702231814c096047022010f7a03e01ec0d405a01d5f02f01760b2055026be817c0bc05d82a8135f40ee07603ac1940aade05f028013e09a0474001fe0fa077037817ddc0be05802bc15408e8003c41dc0ec0740343c01c00d106703201219c0ae04f024011e086fe07803bc1cc0ce0577e83ac1c20db056ff83e81ec0ee06f7502e815c0ac055fc03c01d20e606468024411c08c0447302d815c0a70437302d81500a70436b02d813c0970436f027c1340960477e03801ba0da04e7c03a41cc0c80547c03801b20d6064554017804401f55009e011007d5402780bc01ffe0fb07b832e70130095b404e0256b01500a5,0x110610af105810010fb70f6d0f230ed90e8f0e460dfd0db40d6b0d220cd90c900c460bfc0bb20b690b200ad70a8e0a4509fb09b20969092008d7088e084507fc07b3076a072106d7068e064505fc05b30569052004d6048d044403fb03bf03830347030b02cf02930257021b01df01a30167012b00f900c700950066004400220000))) else (if page < 16 then (0x2e00710328184023d041fc0e003f0183a11bb41c0060011df80fe073037017b800ca06002d015b8419e09f04d025b981ac0ce064021bf81f80fb06d02ebc419e099048f4107f01f800b9e0ad0500247f019c07cff06f835ee816c0b3d62073d62013bf820007c03c01c00c00417d04000f80780380180082e208001f00f007003001058410003e01e00e00600209d820007c03c01c00c00413504000f807803801800825e08001f00f00700300104a410003e01e00e006002088820007c03c01c00c00419c046ce0634e02363013b3902d806d9c817403ace46219e027007800b7006782000e206502780c25c06e03580f805e02d00744009e03001000440180088e017007802000e80500191c01e008003a01a00a00325806c01e00c005a02a0065f010007d03d01b00b803c9d01e807c03c01d80c80553a01f00f0076032015006af808003e81e80e806c02e4d807c03801b80c804c0168e017007802000e80680291c02e00f004001d00d0032fc08003f81e80ec06e01f5f810007f03d01d809e03ebf02000fe076037017807d3a03d00f807803b019006a6807401e00e006a0320124d007803801a80c80480149601b006002d01500900192803400e006002901300926c07601f00e006e02600b4600b0038010006402c008bf02000fe07a037017807d7004001c40d806802800c2e008003881b80d00500185c010007103701b00a00309701b807c03001780a804d2e03700f806002f015003a20050018008002200e0064400a00300100044018008,0x118a114d110e10cf10921056101a0fde0fa20f730f410f120ef00ece0eac0e940e7c0e250dce0d770d200cc90c720c1b0bc40b6d0b580b430b2f0b1a0af50ad00ab80a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 17 then (0x5f80fe07a038817809e03ebf02000fe07a02f013c05f550220050017808002200c8801c40a00200088038019c0056026808804001d0067883ac1a00af053023805d7e04001fc0f206702f00fbc014807403201300600225806b02680f005e02d0065c00fe071028013c09a02db801fc0e206e028013405b6102500a803400e006002ec207602f01600ae04600b5840d0058028012408c0088881b00b805002681280197003f81c40d004f0180046c008003081780b804f008cb80fe04f01800bc05400eb001f40c205e02780740231002800a4040011007001efc08003f81b80ae04f01bd380dc05e028012808c00eb001e40c205702800467809e02f011004801fc20dc06b834018e0a0b001c40c205702780667407a01e00ec05401388013c09a02d00f80465c06e01800bc04600eb002000c205e0248066c0079030815c0a00209b00f8070037013004e5c06e01d80bc05a00e8003841b60d80680282e007903881b00a0029fd07c83a01b00b503c4001fe0f606f033c17d0007f835c1a00c604fff83c41d60de06d82fa000f1076034019e0afb001fc0c204f0268076000ff075035c19e0bed006482b41400910476c03241520a004c82525806b02680bc05a01d8003c41dc0ec06782c2fc07f03d01d80dc05e8f01fc09e01f00d0046e007f03881b009e0118d016803c01c00d802ab007802c8158090018b401e00d206602400a210048014006001200686013005801c006802bb81bc0d0065031811d2a03500e805802b0054001c20dc067827f7816e09f04e823a000ff07d033c17d9e0b00500274123680ac04d01100778414202200f0043a083f01c007c03074107e02780f801e,0x132b12d4127d122411cd1177112110ca1076101f0fc80f710f1a0ec30e6c0e150dbe0d670d100cb90c620c0b0bb40b6a0b210ad80a8e0a4409fa09b00966091c08d20888083e07f407ab0761071706ce0684063a05f005a7055e051404ca0480043603ec03a20358030e02c4027a023101e701aa016e013100f500ba007e003f0000) else (0xaa812e05701b807603701800bc01d5809003600f005a020008803800b550220090027812406001d008803a3e08003f81ac09e030017807c01d55023c057017808003e01d00700137014007603001780b403a0110075c410006e030815c09e04d010003be81840bc05b02500f807602a00d4001b807603801800bc05a0200077103701840bc05002480c0040009aa812e033813c07c0300178028009bb8d8a11e02f00ec06e02000f803a5c11003f814009e02f010004400f3809001e00c003a01a008803000b6107f02000fe06e02d808003e00eb882000fe06e030815c0a003e0104001fc0ec06e02f008003e01a00b4001fe0ee075035819e0af053021e000ff07583781ac0cf057823805dc40d806102f01700a004f01780820007c03c01480800320110070032aa04400a003001680800320110075540880140060029010007402200e8003700f006e03001780a80520208003f81b80b603b010007c01dfc0f2057027812403e0190074001fc0f206e030815c0a001f8003081780aa03e00f805801dc40dc06102f012408e0300104b00d803c01d80c005e02d0064e817407d02d80f807602a00ff103081780b804f00880380190007d03881940b805001e00c222080030815c0a003e00f803b700f807803001780b404600cbf01fc0f207602f013c07c02faa81100280134052020008803b881b80d805001f00bc05a0239602b00e206b01e00bc05a00ccf03881840b804f02680b40230007f836c1a00cf06482f811d1004801c40c2030008803801155022005002780c00400110064780bc05b02780bc04001f00ecb80fe04f01d80c005e02d007554088014006001d00c804401d3805001680740260110075c010007903881b80a00299701c40dc03e01780a801dc20de06d83401900a004c5f80fe07603881b80bc03ed803b01780b404c0240074b00d803001680a803a00cb802000e206e036013c0234e03d81ac0bc050023003bfc1f40ee06782f815e09fb002000c20570280124041a00ad054828012208e0084a015006801a80b4052008b802000fa071037014005b7e04001fc0f406102780beaa044009e04d018006402300071032818402200e0044001fa0f107583701b609d,0x194018cd185d17ea177917061697162615b7154714d8146513f21381131112a0122f11bf114e10dd106e0ffe0f8b0f180ea80e450de30d800d1d0cbb0c570bf30b910b2e0aca0a680a04099e093c08d80875081107ad074706e3067f061905c3056c051504bf0468041303bc0365030e02b80261020b01b4015d010600ad00570000)))) else (if page < 21 then (if page < 19 then (0x1d60db065821ab413a08d0435d82b4156086af05682ac10d90091046821bac15e0ab0437883b41900adca055026811c08c0437603701a00ca064023218017f80dd06d0324139da0dd0647e03c01da0ea064ed82741360869f04e826c10d9009d046821b6c13e09b0437e03801ba0c904e6d82ec136086f10688320123c20dd06d8323f01e00ed06482b3f01da0ea06482b25c07f02780bc0540110075800fe06102f01600a0011cf056827c1232e03f81b805e026008803b3c15a09d048e2007402b411007901cf8838419e0910278042c008003f81840b804f008e9a2bf1550220050016808002200e0025a82aa8240024010d606730640122c20ca04001c80e206e02f01680a805002300c004400e0050013a11c0c2fc17003f81c40c805e028013c07c030b4c11006c02e014009602800c0052020008803ba11c0c2e014e04001c40bc04f026812806000e9702b80e406e03200ec06e030017804801c004ba04001fc0f406e02f00f807803b015006ba11c0c25c07f03d81dc0dc06401800bc01d6103701780a004f02500c0040011007001e9c11e037016c0a004f02300f804001f0075f82e00fe04001fc0e206e036019c0bc050fe04001fc0f405e02780f807602f016803bf810007f03d01b80c205e02e016007c020ae04001c40dc06c02800f806002f015003b771b142fc0fe04001fc0dc04f01d80df771b1429c07f03d81dc0ce050027803abf05fc0dc05e01800bc04001f0070012000bc03e01e00e006002000f805801d2e06f02b814009f04d01b806002f011dfc0dc05e0278128092030010004401d840bc05c02c014003a01a0088038019fc08003f81e80dc05e027807c034011aa814e03581780ae05002780bc0560048003881ac0a004d01f00ec06002f0077030b803f810007103601900a004f01874238185c010007103601900a004f0184001fc0f206e02f00f80780370180082aa044012005001680a404001100700138010006102f0140092047018004401d55025c0ae03700f805e02d0148038009fc08003f81b80c205702800f8040017,0x17b517861757172816f916ca169b166c162315da15c515891567152b14fc14cd149e146f1433140413d513a6136a132e12d71280125111fa11cb117f113610df105f10200fee0f220e880dee0d540cbc0c320ba50b1a0a8f0a04097a08f0086607e6076606e6066905eb056d04f1047403f4037702f7027701fa017a00fd007d0000) else (if page < 20 then (0x11007f02b013807e039814002200ef107703b01d00d0ee05782a814c08eeb06e03401940c8055821bac1b60cf06402ec10dfe0f6077036c17609fc703501980c804f026011c04400a0025d02180e603a0036701cc07e02e00f00733817c0a004f821f3c17c02e016008803c01cb801c40dc06502780c0023da8e8269baa812e03700f806002f0070034012004dd8013e80073d6067306481332017e0910470220021b80bb0500274118086fc07003741b40c9de04f825811a086de057827c13a086c904e0138027b10d600c90277d03c41d60cf0650320155f40be05d82a813a086b4c17c07e02ec14008c04301f40f406c03080f3c01ac0ce06481c009de00db06703240e1e20ee07383401900ad05481c2000e106f033c15809c046821fac1940bb04e8238118086d600c90270132020de04f825810da00bd048822010d0106f02bc13e09a0436d833c15409f046021bb817c0af056823810d55010e00a00269a0648133ac1900bc05802b410de00ed0750324159d60cf05f02c015e086ab046821bb419008df107683ac1911e08d04355823c10d9608f0436482b013808d043e4827012008d043e482b0138090046f502e815c0ab043e7832c190086eb065832010d9004dcb04d821aac1360869b046821a6c11e086db067832c10dd60bb055821abc13e08f0436402b411a086,0xf710f000ec40e880e320de90da00d230ce70c9e0c620c0c0bb50b900b100af80ae00aae0a650a1c09e009a409680939090708b1086807ce0785074906e60682062c05fa05bd0581053704ee04a50473044e040503c90380035e033c030d02eb02c902a7026b022f01f301b70188015901440122010000de00bc008d005e002f0000) else (0x8003841b00cf048e782f81600af04300e806d7441680ac04000f80600290130080011fc0f00408187a11c0c2fc0cf05801fc0ec06402f00f8077c0cd606730b803c00fe07202780c005a029fe06701f80cc056027673067019809dfc0ce03f01680ac04eba011c06702700b4056027012005a022008c4410007103701840bc05002680c00419e0be05b82c015e086cf05f02bc058028ddc62108f02e80ac04f010007c01dc0cce61700b005381e00cf0308178090046018008002200e0068028009ac0ce604c0246ee08f033c16005e01f00b804001f00e801f7719cc29c06e028013c09004600f803801b700b60500278132094044021a6c03e01d80dc06a02600b4001e20cf05f02bc11c086cf0277f835819e09f04370835819e09f0436782bc15a091bf00cf057828013e04f01100133809e049ba05a804c006376033c13a09100f4400a004f02680bc03a011dd813a09703f81b60cf06482b813e09b00e80440099e0af04f824776033c17c09d00f5f806782c013e09103881b80ac05002680f805ffc0f0037813c05f6007f03c00c205b028013c09a020bf0554097033c15c0a004881b807c02f0070012380fd07603ac1760ad05080f003a00cba011f04e02400d805002780c005a01200257e04801b80a003e017808003600e00580123c0ce02700f804001f00d6703240ac04e011004800d9c08602b013804401200300133810e04e009e701680ac04e011cec10007f02f016c09e03e01d808003e01add0670277f81c00ce06402b013c090043019c040012ce043019c09c0120026b0338192086033816809c012eb070035819c0600275d004f01f40c205e028013404001300767207d02a813a08601f80bf4013e09d048822010dfc0de06b03381920a004f826810c080033818409c03e01780800260110027f03380fc065d8a0fe07002040fb9c0a004f8274118065009ed83381920c704e82440cc047d6067032015809c048013801a004fb07883b819c08d0437422e803981ae0ce04f02400d404e02600c005a02200e8030014004f107703b01920c7f106783201740ac04301fc0e604f017807c03400e,0x1858181b17c517451716168915fc15b31581153814ab142d13e413a81335124d121b118e1101109e10470ff00fdb0f9f0f630f340ece0eac0e7a0e3b0de40d3d0d0e0ccf0c350bf90b880aee0a7009e3095608ff08a90846081707db0750072e06a4065b05f805af052f04d6048d039b036c032d02d70274020401bb00e000a40000))) else (if page < 23 then (if page < 22 then (0x17e07f03f010007c03d018409e02fe060f00386782f813e09d00f4001e20cf056ff02c409e02d00e8046000e106e033c123c0c047b142c20fe07802000e206402f01680ac05002780f80618802020cf01880473c17c0af054e782f815e0ad8003c41d00cf0587883781940c60477803ac0e0023e8007f037813ff01e007c0387f03f00fc07c8003c419e0c905002440217e419e0be05680bb3c17c0b004f82478185f81fc0f803f81e80e406a032017a000f10678324153d042e00f004001c80dc06802800c33c17c0a004f826803d7e02000fe056028012004f018008803a004dda0d106781c80e0064030740037813c05fd04202072036813405b0007f028009e02d00e8046000fe03f81c809e02d00e8047a001c40de04f8003f41e20d006782c3f41c20de06802800c1e20cf057828013e02ee8006a03369b07f01f8027d001d406ae800e603376a3a081cbf81f007e03c7f03f00fc07cd8a0fe03f01900b4056ed40f003901c3a083c00e4070e86072fc07c01f00f19e0bb050027c03dbe0cf04ff0837c19ffe0df067f883bc19fde0cf057ff83bc19fc20df04ff5039b681ad9e0c9050024406202f88018409e030010004401c008e806ee362853825c07f03d81dc0dc05e028013c05e00e003e7307f03c00fc051027c001c20cf04edd003701780a002f010007c022007aa811f037014007c02f010004401c00d0026e02800f805e029010004401c007,0x10690ff80fd30f970f670f1e0ee10ec90e150dd60da70d780d3b0cff0cd00c9e0c6f0c400be90baa0b6e0aee0ab10a3e09f50968090f08dd0891083a07d607a4075a071106c806a30671064c0627060205d305a40558052604f404dc04ad0471044f042d040b03e903c703a50383036e0359031002ac01eb019f016f00fc006f0000) else (0x16a023c09c04c015c05e02000f803b811bb41fa0d006782800c1d08e0617e0b803c00fe06102f013c07c030ba011e04e02600bc03e011008003e00e0025a01d008803801b009002800c004afc090037018409e03e0178080036012007001a000e106782c0123bb8c420ba02b007c0379e0b705782463c0ba04e02600bc01f00c003bf81b80c205e02d814009e01f00ddd004800480219e07f03b01c40d406402f01680a804601f008002200e0050012fc04001fc0ac04e013c046011e0655407801fc0bc04f01f00c00400110060012000f106782f815e087ed40238f00f804001f009803a3c0fe057021809e02e011007c02200680038419e099bf010007f02b014009c0278047f81c005f027807e000ff06f036c19c09d04d021b6819c06602d0138091fe0eb06f03701b609a04367027012008e04301980b4056027012004402000f806c02200e0047e02fc15e07ce8017e07f02000fe05e02780f8076037cf05d82c015f0007c838419e0a0f106782fc13f9e0bf050027c1200130085a706782f814009f04c808b3c1920be0260078038013ba00cf05f008803c01cdde10007e833c0c002200f004000974419e0be03880c6fc85f81f80f8077033c17c0b004f02000fe07b03701a80bd74419e0be01880a6e8833c17c02e01467307f038010007303881b40d206403081780ac05002780f8060020ce655407f038015c07f03881840bc05002780f806002f01680a404000eddc55407f038019e0ae05082780fe07003081780a004f01f007801df80f804081ffa0834019e0a103e01c80e1c0c2e00f004001c80dc06402800b4053e20ca063027fb51c0f841a00cf058828013e06000f70306b03380d404e002fe83841bc0d00506702b010c06a02d013809002c0110012e8036c19e0be050021804401ecf05b828013fbb42c00e607001c80d406603201780a004c0240088040004ff063828013e08eff063827c1239e0be0578280123e20cf0548287a085c00e407103701a00c2011f807801e00e1fe0fd0678287fc1e20cf050e782c413e09a,0x177d170a16b1162415971528148e1451140513d61372130312d1120611a0110610bc10a4105a0fdc0fac0f460f0a0ea60e5d0e070d2f0d000c800c510c140be50b8f0b360ae00a940a2109e2092108e208a307c806e0060505d6057d04fd04ce04b60453040703cb034e02e802b901f801bc018d0151012200bc008d005e002f0000)) else (if page < 24 then (0xbf04001fc0f004f01fc09e02f016807803a011afc09004001d80a004f01f00f006e03001680a4040011e066732aa03f81e009003f817809e03001680a4040011d8a0e003f817c09f55022009002800b4052020008803abf027812001e0086d83201780a004e82681190006401380410007883b81900c7048f0306401a809c013ce05e028013a09a0466402180fe071030817809c02f0110080022004e06554075032010c07f03081780b404e01780b404001100257e04301fc0dc056028013805e0220100048022004fe06b032015e09f048021809c0220107002180c004e01170831c15e09f04340004001fd360e003501980c005a02b69b073038019c086030013c044006e106402c012208e04667024009e022008001b3819204e011004000d0007f837818e0af80033819209004681c40bc05002700c005a0230104001e20eb074034015f70038819409e02f008ce807c03b01780b4027fc0ce03f01980900138800c004001100700173815c02e011001bb51b10aa80ce033001800910067013c044020008803800bc0c22207f03881900bc04f01f00c0023c0c19c031011004777033809c022003555067013804401200367306701380440120034780bc02000f804c01d8801f60f7077033c17c0b00174001fe0cf05f00f807602e0118043a09a6c1e0070e8012e02780f807603701800bc01dac0ba211005602a009e01f008c001fe0cf05f0246000ff06782de000ff06782bc123fe0fb07b83c01020618003fc1c20cf0488182000ff06782eeaa044010e05002780c005a020008f6a3a005c01e008003901c40dc05001800ac04f10027812406002000c804401d5f82c011007f03c419e07e030817805a01f00880340120060024001f20f106782bf5802400c2051027808b7702e80fe07b02b0150098048ddc17e0b004401fc07f03701840bc04f018008003e011f003f81c80de04f8003c419e0af048c001e20cf01880b80235f822009002780c0040012002dd00480088021e20cf05600c405c011,0x1708167015bc150814c91456141713c113911347130812bf1228116710c0104310070fcb0fa80f4f0edc0e930e4a0e010dc40d1f0cd50c8b0c410bf80bae0b720b190ab50a3509f609b7096b091f08d5086f07fe07cc075906f306b606860649060005b605860513047904150347030a02be025801a40168012b00e1007b00490000) else (0x10006402780fe030010007a000c80578278041000640080023c08d3612f07f03800fe04f01780800239c0af04f821f39040019e0be04f81c409e04c017808c03c0110068027ec17409c04d821f39040019e0be04f813c06002e011807802300078833c19009f0434001900220107f03c01c009c04802000fc05002780f806002f011008003a01900800380179c82000f0070033c17c0b804f8260120087040813c05e02201000480230007f833c17c0ac04e026012008704001b80a004f0178088040012008e782f815809c048021c0dc05001f00ec05e02201000780240110076c507f03c01c008103f6ed078038010207fba055406782f813008002800f8076037018008804001e008803aaa044019e0be043814009e030017008804001e008803400988019e0be05e02e016009804a024011c04f017008804001e00900477683f81e00e004081ff8195501fc0f004001fc0bc05002780f805e020008802f10038019e0b8050027c13a09904382000fe06e030014009e03e01d80dc05e020008f4238185841e007f030817809e03e0184001e20cf064028413e087f1067832014009f043807a000f1050027c10e04f017008803dfc0f0070027810207f00f6c534d955025c0fe07802000fe070035014009e03e01800bc01de009e03f81bc09e01e80038419e0afd360f0037813c05f00078833c140091afc554048021c0dc05001f00bc05a020008803b4d99c81fc0f007402f01740b805b02c015a0a604e023010007f028013c07c02f01000474d99c8aaa0f007002e80fe04f01f00bc05a022ce06402f014009f04e821b8183f81e00ae04001fc0bc05002780c005e02a0075d0067027012007d030817804001d009ef031c17c0a004f823810d9c09e043013c04401ed005f824411c08cd8a0fe03f01900c205f027f402aa04b80dc04f01f00c005e02d00700280099cc25e0fe078038019007f030813c07c0300178082fc83801780bb05b826810007f03701840b4050027813007c03c01800bc05a02000c804801d7401d00cf05f02e81700b605a02c01580a604c022010c07a02800bc04401e00d004802200e0026782ec15e09f00f6782dc15e09f80038419e0be04fe7209b02e816c0b401f009802de00e0028813c0235500dc05001d80dc05e01d00c804401d0007083781b00cf0505f92e815502000fe06782bc14809f043014009e030011008002200ebf00f0067828013e07002780d805c0220026c508883f81e00e003f81b80c204f01f00ec06e030ba00cf05f028013e099043008803d7401b80cf050027c1180860110078039d08e065f909702e80e206e03200f806e030017803b3983801900510278046000ff078838419e04f00f46006a01d00c8058022007,0x1f151ebe1e811e511dd11da21cee1cb21c251bdb1bab1ab919d118eb181317c7178816ba15f9151e14d2141e130f128f123811e21171111b104d10040fd40f950f580ebe0da20d080cb20c0b0b8b0b350aec0ab00a5709bd091607ed06b7067b064c060f05a9056d04ed04a303c8033b0294022101a100fa00ae00570000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1598 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<2417 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x10000000000000100000000004000000080000000000000000001000140000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<2418 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<2418 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<2418 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<2418 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<2418 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<2418 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<2418 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<2418 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<2418 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<2418 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<2418 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<2418 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<2418 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<2418 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<2418 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<2418 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<2418 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<2418 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<2418 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<2418 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<2418 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<2418 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<2418 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<2418 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 62, refAt (1536+i.val)<2418 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1598) : refAt i<2418 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<2418, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1598) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<2418, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1598
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d007fc164401ff022d007fc1a6c01ff086d007fc005401ff02f1007fc29ac01ff00ff01e9c040c07a707b901e9c189407a701a301e9c001c07a701c901e9c10f407a7014d01e9c17d407a704ef01e9c124c07a703d30294c04340da1014d829980536029a0672821dc06a40877070b021dc2fdc08770bfb021dc03cc087702f1021dc1554087705f104ef40ac601d602b1856180ac6087209e68054c305c015301a90054c2f74015304630054c108c015304270054c1f04015305930054c00cc015301c30054c08c4015302970054c2bf401530aa90054c158c0153028f0054c182c015302f10054c2b8c015306e30054c311c0153070b0054c2fdc015305f10054c0234015300c50054c29840153077b0054c0f6401530a390054c0ccc015303ef0054c0d5c10a9007785b08295a006709910019c2fc400670c690019c0bdc006702fd0019c0c6c006703670019c0dac0067036d0019c0dbc00670af30019c2d7c00670abb0019c0bc400670c770019c10ec006700a90019c01dc006707cb0019c1f3400670a4b0019c16c40067007b0019c10b4006707c10019c185c006704270019c108c00670b690019c1aac006705070019c2c3c006704390019c03c4006702b10019c13cc006704f50019c12c4006709dd0019c1f0c006703850019c25dc00670c350019c30ac00670bd70019c1a9c006701c50019c25640067041b0019c14bc00670aa90019c02e4006706f10019c12e4006700330294c170c0a5304570294c03340acd02b1805480ac617e202b1863480ac616be02b1803b80ac60f9602b1821d80ac605fa02b1863b80ac615e602b1817880ac60b6202b183e080ac6084e02b1821180ac616d202b1858780ac6087202b1807880ac60a0e02b1835580ac6149602b1821680ac60f9a02b1803d80ac606da02b181b580ac6063602b184c880ac613da02b182c380ac6185e02b1854880ac60fe602b1821a80ac6039e02b1854a80ac6039602b181e080ac60bf602b1830a80ac617b602b185f780ac60562052982f2814a60972052980668170a00ef00a9003bc10ec00ef0c77003bc31a400ef036b003bc0db400ef0abb003bc0dbc00ef031f003bc0c7400ef0bf1003bc2f7400ef088d003bc2aa400ef04b9003bc03bc00ef0529003bc128c00ef0b9d003bc2e9c00ef080b003bc2bec00ef01f9003bc080c00ef01e3003bc14bc00ef04bf003bc1ebc00ef007703ba414a617e205298054814a618d2052981b5814a606da0529855d814a606de052985ee814a6087605298446814a6155205298077814a609720529863b814a615e605298178814a616be0529821c814a6097a05298280814a60eea05298031814a6026205298294815ce09620573827d815ce0ac205738213815ce0f82057382f9815ce0bea057384908164a0ac304f702b0c13d40ac3069502b0c0bf40ac3042302b0c2da40ac3094d02b0c19f40ac30c2b02b0c20240ac3041102b0c06940ac306a702b0c14c4080905298054814a618d2052981b5814a606da0529855d814a606de052985ee814a6087605298446814a615520529825c814a617e205298077814a616be0529821c814a6097a052983ba814a60a020529863b814a6154e0529860d814a60a4605298213814a60f8205298215814a6184a052983fd8185a0a470afb0291c1dd40a4700770291c2a840a4702fd0291c0c740a4704230291c2da40a4706a70291c141c0a47094d0291c2b640a4705610291c2c540a470aa30291c10440a4705230294c06b40a5305310294c10940a53057f0294c23440bf100a9821d802a618ee00a98634802a615e600a98178802a605fa00a985f8802a60152052983e5814a60b62052983e0814a6084e05298214814a608460529827c814a618e6052985b4814a6130605298322814a60a36052983b681fca0153043b0054c31dc01530c690054c0dac0153036d0054c2aec0153036f0054c0bf401530bdd0054c122c0153088d0054c2aa4015303eb0054c02a40a5304a30294c2e740a530ba50294c17cc0a53064d05d740fae05fa03eb824b80fae01b203eb827c80fae03fe03eb84a680a7a01b301bd006cc2cdc01b30ad905b4402a618d200a985af802a6087200a981b5802a606da00a9855d802a606de00a985ee802a6087600a98446802a6155200a98280802a617e200a985c5802a605fa00a9863b802a6091600a983e0802a60b2600a9834a802a615e600a98178802a6063200a9818e802a6015200d9827c80366096200d9827d8036603fe00d9830380366054a00d9815380366129a00d9833e80366185600d9849080366034a00d98097818c201530c690054c2d7c015304390054c0dac0153036d0054c2aec0153036f0054c2f740153043b0054c223401530aa90054c140401530bf10054c2e2c01530af30054c0bc4015302fd0054c31dc0153048b0054c1f04015305930054c1b8c015305f10054c24f4015303eb0054c10ac015306170054c306c0153041b0054c231c015308ed0054c04cc015305090054c141c01530b690054c07d401530b310054c02a401b30845006cc036410c9013385af804ce0872013383e0804ce0b260133834a804ce154201338579804ce05e20133818f804ce06360133858a804ce154601338568804ce07ea01338326804ce0bea013382f9804ce035a013380d5804ce124201338099814a6026a052983d4814a60a5205728446c31ac111b0c4d06254122e084e048b82148122e0846048b852082da208770c77021dc31a408770af3021dc0bc4087706a5021dc107c08770b5f021dc0c7408770bf1021dc2f740877043b0245c1b6c091704230245c109c091707c10245c10ac091705b10245c1a3409170c790245c1844091702730245c31ec091704390245c2e7409170ba50245c2e9c091702770245c1f940917064d0245c13dc091706d70245c30f4187d02738352809ce083e0273836d809ce0cfa02738346809ce09160273824e809ce0972027381398223604ea088d813e822361616088c863dc2f7418f5) (ReplayFast.packedGroup 3 0x1970549402a614aa00a98620802a60d0600a9803b802a6182e00a985ee802a608c600a98599802a615d600a982ff802a6035200a98211802a6084e00a983e0802a60b2600a98215802a6006600a98054803fe056200ff807f80f4e046a03d3814a80f4e087203d3862f80f4e052603d3861480f4e0c1603d3859080f4e0e1603d385fb80f4e05e203d3853580f4e0be209de807fc295401ff0bdd007fc118c01ff0423007fc109c01ff07c1007fc10ac01ff0c41007fc2bac01ff05ff007fc1a0c01ff0077007fc02a401ff02b1007fc305c01ff0b33007fc164c01ff05ef007fc00cc01ff0bf9007fc311c01ff06c5007fc2a9c01ff0ac5007fc10ec01ff060b007fc0d1c01ff06b5007fc08bc01ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6110054c1a0c01530c410054c295401530aeb0054c2cc4015305ff0054c2ccc015300770054c305c015300a9007fc2a7401ff0b9d007fc2e9401ff080b007fc20dc01ff05e9007fc193401ff05f5007fc078401ff0499007fc2ff401ff0ba1007fc0a3c01ff041b007fc120401ff04fd007fc15f401ff0b21007fc200401ff041d007fc1dbc01ff) (ReplayFast.packedGroup 1 0x15301a90054c2f74015304630054c108c015304270054c1f040153042b0054c185c015305ef0054c107c0153))))
def a0 : List (Nat × Nat) := [(25,0x400190020), (59,0x2000f106782f815e08e), (84,0x80033c17c09e0170088040011), (108,0x33c17c09f03880c4024010), (153,0x18841fc0cf05f028013e080037013c04601e), (166,0x1b00d705b8280132088), (313,0x33c13c031017808c03c010), (344,0x69b07f01c40de04f), (501,0x33c13e07101880b8046010), (541,0x19ccaa80fe07803240fe07102f014009e03001680a4040011), (581,0xc400cf04f80b8024010), (657,0x5f806782f813e08003700f806002f011808003c010), (688,0x2fc04b019e0bf04f80c0046010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49800880126158e0049800380126158200498574801260dee00498438801260c760049823c801260a06004980ea801260dfa00498024803fe111600ff83b58181200170a550005c00cc001701c30005c2f74001706110005c31040017000b007fc0bf401ff06a5007fc2bcc01ff027b007fc157401ff041f007fc0bc401ff0423007fc17c401ff0427007fc1f0401ff0a61007fc024401ff00ff009fc1b6c027f069d009fc2e24027f0ba3009fc293c027f025b009fc09f4027f0281009fc09d4027f082f009fc040c10d900ff85ee803fe0c2200ff8620803fe001600ff813d803fe14aa00ff8579803fe05e200ff82f8803fe006600ff80e1803fe05fa00ff82ae803fe084600ff8213803fe0f8200ff8530803fe012200ff82c9803fe027e00ff8255803fe0a3200ff8259803fe050200ff813b803fe0bd200ff85fc803fe09d200ff807f8056e04fa015b86218056e08fa015b84908056e0272015b809d8056e07b2015b819c81e22027f0bdd009fc1844027f0c41009fc002c027f027b009fc2954027f0af3009fc0bc4027f05f1009fc00cc027f01c3009fc0bf4027f055d009fc108c027f0427009fc1f04027f0a61009fc0244027f0683009fc2bac027f0b31009fc01dc027f0275009fc2ccc027f027d009fc0054027f00e7009fc13fc027f03f9009fc0164027f00f9009fc1e0c027f03e503c44002e17ba000b83088002e0d06000b854c8002e1882000b80198002e08c6000b82f78002e0846000b820f8002e084e000b83e08002e0856000b82c98002e0c2e000b8005804fe17ea013f834e804fe0cfa013f85c4804fe1746013f828d804fe16de013f8527804fe0882013f85a3804fe0d5a013f82ff804fe0bd2013f83f2804fe0c9a013f8382804fe087a013f8054804fe02b6013f823b804fe09e6013f827b804fe0b1a013f8615804fe0b2a013f80d1804fe027e01e783008079e0e0201e784d48079e091201e783a68079e13f601e780d9829ea02b7042300adc109c02b70b6f00adc17d402b704c900adc146c02b70b4700adc193402b707e500adc293c02b705ff00adc14c402b70aed00adc2cc402b70b0d00adc1c0402b70b3300adc11e402b7050300adc1d3402b707d500adc181402b7006500adc00ec02b7002103cc402a618aa0c5e8005c2f74001704630005c108c001704270005c1f04001705930005c184400170c410005c2954001700330005c070c001700a90005c11dc001701c10005c13cc001704f50005c13dc001704ab0005c1464001704b30005c17d4001705e90005c03fc00170c170005c002c02b7052100adc11f402b7023100adc0a5c02b70afd00adc2aa402b7056300adc0a3c02b7060b00adc0bc402b70ae300adc2fe402b7070b00adc17c402b7092100adc298402b7013700adc04e402b706f500adc250c02b70a3900adc0ccc02b703ef00adc0d5c10a9000b852a8002e1882000b860b8002e17ba000b82da8002e08c6000b82118002e084e000b83e08002e0b26000b82158002e0066000b80e18002e07a6000b81588002e0016015b811a8056e0872015b862f8056e0526015b80f38056e1852015b83058056e1642015b83858056e05e2015b82f88056e14c2015b85358056e1156015b80068056e066e015b819d8056e07ae015b84968173200170a550005c2f74001704630005c108c001704270005c1f040017042b0005c3104001703d30005c0ac400170c170005c16d4001705930005c17bc001700330005c070c00170bf90005c311c0017000b00adc182c02b7034b00adc0d3402b7034700adc1f8402b7059100adc08b402b70af100adc2a9c02b70a6100adc0bc402b7094300adc0ce402b7078900adc04ec02b70a7700adc191c02b7010d00adc046c0d1d000b852a8002e0846000b82138002e0f82000b82158002e0562000b860b8002e0b26000b80e18002e0016015b82f88056e1242015b85308056e0256015b809d8056e1156015b819e81e2200170a550005c108c001704270005c1f04001705930005c2fe40017042b0005c0ac400170c170005c070c001702f10005c106400170bbd0005c22ac0017000b00adc2a9c02b7034900adc0d1402b707e300adc2bc402b70a6100adc0cec1285000b852a8002e0846000b82138002e0f82000b85de8002e0296000b83008002e0e16000b85468002e0346000b84558002e0dde000b85908002e0386000b86278002e0dea000b84a18002e0ad6000b80e48002e0676000b82268002e08a6000b82258002e0016015b82ff8056e06d2015b80d08056e02b604ef840b813be0e8604ef8055813be031a041c81b4c069406d3096d01b4c103c06d3097901b4c205406d3000101b4c151c06d301af01b4c10f406d3015901b4c1c0c1051000b852a8002e177a000b84558002e0dde000b83858002e151a000b824c8002e11aa000b85cd8002e00160369836880da612120369837480da606d204ef8086813be103604ef81a182d9a029708ab00a5c1bbc0297070b00a5c22dc0297085900a5c1ddc029709df00a5c103c029703d700a5c10f4029707e300a5c0c3c02970aa700a5c313c029706f500a5c15ac029701c900a5c24dc0297014b0277c17ac09df03570277c215c09df0137042a40f4e182e03d385ee80f4e08c603d3821180f4e084e03d383e080f4e0b2603d3801980f4e038603d3811880f4e052e03d3857e80f4e155203d382b180f4e051e03d3830580f4e05e203d3857180f4e188e03d3860680f4e115603d382f880f4e124203d3853080f4e027203d3819d8250a01ff0519007fc12cc01ff07e5007fc108c01ff0427007fc17d401ff04ab007fc13d401ff04f3007fc070401ff0477007fc1f0401ff0593007fc1a0c01ff0c41007fc00cc01ff0ad5007fc1a0401ff0af9007fc2e1c01ff0b93007fc20c401ff0ac1007fc2ba401ff0701007fc180401ff05ff007fc1bf401ff0953007fc2d2c01ff01d5007fc124c01ff0499007fc1da401ff0875007fc283c01ff07d1007fc181401ff01b3007fc00ec0f29) (ReplayFast.packedGroup 3 0x4630020c2be4008305ff0020c00cc00830ad50020c1804008304230020c109c008307c10020c164c008305ef0020c107c0083000b0020c11fc00830a550020c0074008301a90020c06ec008306430020c070c008300f10020c12f400830a810020c04fc0083060b0020c0d34008307e10020c08bc008305910020c2a9c00830a610020c0bc4008300150020c1514008306290020c01740083004f0020c101c008300410347404fe0352013f80dd804fe0c86013f861d8103a01ff0099007fc025401ff0419007fc17c413bd0049857c8012600660049856a801260e02004983408012615360049820f8012603520049852a80126150e004985ac8012608820049838280126087a0049857b801260a62))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4180dd801060c86004180e18010600920041807f801060082015b811a8056e052a015b821c8056e0526015b86148056e0c16015b85908056e13ce015b85fb8056e05e2015b85658056e00ba015b80468056e018a015b82f88056e1206015b85308056e0a26013f837a804fe07b2013f8056804fe0666013f81f7804fe06ae08548020c2f740083) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x41857c801060bfe004180198010615aa0041830080106084600418213801060f82004182c9801060856004182f78010600160041823f8010614aa0041800e801060352) (ReplayFast.packedGroup 0 0x4185ee8010608c6))))))
def a1 : List (Nat × Nat) := [(5,0x100067827805c020), (32,0x8003f81e20cf04f0088040011), (84,0xdda6c507f03c01c0081), (127,0xce60e0064814409e011), (159,0x6ee362858029c08003701840bc050026808002200e), (165,0xe066732d315502200f006482e014008003f81b80c205e028013c07c03701800a4040011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4230024c17c4009304270024c1f040093042b0024c2984009300950024c0124052702750149c2be40527027d0149c30fc052708470149c0174052700fb0149c21e405270a450149c0cf40527025b0149c225405270a870149c13fc04f50049823f80126003a0049800a801260a8a0049802c8012600ba00498202801260a1e05808020c002c0083047f0020c29540083001d0020c06a4008301bb0020c190c008300330020c070c00830bdd0020c118c008305ef0020c108c0083041f0020c109c008307c10020c10ac008305930020c010400930c3f0024c060c009300490149c2e7405270ba50149c17a4052705f50149c1934052705b50149c0a4c0537029b017cc182c05f3034d017cc1f8405f30591017cc08c405f3022d017cc2a9c05f30a61017cc0bc405f304ff017cc301c05f3005d017cc03ec05f305af017cc0cf41215029b821180a6e084e029b82fa80a6e14aa029b83e080a6e0306029b821580a6e187e029b823f80a6e003a029b80dd80a6e0c86029b847f80a6e00ba029b803480a6e011e029b806680a6e01f6029b845580a6e0efe029b80d180a6e053602f9852280be6110a02f9845b80be6001a02f9822080be6087a02f9830080be6136602f981eb80be60a1602f9829280be614b602f9802180be605fe02f980a180be614b20604814dc295405370183014dc277c053705f1014dc0bc405370419014dc2bf4053704ff014dc0a6c05f3058b017cc02dc05f3060d017cc0d4405f3034f03be40a6e13be029b83f180a6e0be2029b817880a6e0afa029b857e80a6e1612029b827f80a6e14aa029b80c180a6e0386029b82b380a6e0ef6029b822880a6e0532029b84d980a6e0dd20a62814cc070c053302f9014cc25b40533030f014cc05a405330855014cc0dd405330357019540a4e08c60293821180a4e084e029383e080a4e0bde0293852a80a4e003a0293854380a4e16b20293822080a4e087a029380bf80a4e0c160c148024c010400930bdd0024c118c009304230024c109c009307c10024c164c0093000b0024c2954009300330024c070c009300490149c0a4c0533060b014cc1f8405330591014cc0a5414c1029385ee80a4e08c60293821180a4e084e029383e080a4e0b260293821580a4e0c2e0293802080a4e00660293800580a4e00920293805480a4e14aa029380c180a4e003a029380e180a4e045e0293853080a4e064a0293814b80a4e0ac60293814980a661852029982ac80a6611820299819e82362052f0617014bc02a4052f047f014bc0074052f01bb014bc190c052f04bd014bc2fe4052f0297014cc106c05330c75014cc156c0533085d014cc311405330055014cc0dfc053303d7014cc221c0533012b047340a5e097a0297819280a5e08fe029780dd80a5e0c860297857e80a5e18a6029785b180a5e177a029781eb80a5e067a0297847380a5e01f6090c814ac0bc4052b0419014ac2c84052b0afd014ac156c0871022f82c9808be0856022f830b808be0152022f852a808be187e022f823f808be003a022f80dd808be0c86022f82f8808be0fc6022f8178808be0832022f8553808be1642022f821c808be097a022f85fc808be1866022f8629808be16c6022f8627808be1366022f81eb808be03ce022f83bf808be11ce022f8374808be011e022f807d8298a03cf0b2100f3c10e403cf0a5500f3c007403cf005d00f3c056c12950049852a8012608c60049821180126084e004983e0801260306004982f78012603860049854380126009201e782208079e02fe060a80c1c02540307009b00c1c277c03070afd00c1c0bc40be1017f81a5805fe068e017f83f0805fe100e0a608024c17bc00930b590024c10f400930a870024c110400930a550024c118c009304230024c109c009307c10024c10ac00930c3f0024c11fc0093001d0024c070c009308a50024c01640093005d0024c03cc0093012b0024c012402ff05ff00bfc05fc0307051300c1c12f40307043900c1c158c03070b2100c1c279c0307089500c1c0bc4030705f100c1c29840307055700c1c038c030700dd00c1c071c03070adf00c1c2adc030707250548405fe08c6017f80e1805fe14aa017f8211805fe084e017f83e0805fe0bde017f8543805fe0882017f823f805fe003a017f85ac805fe087a017f8452805fe00b2017f802e805fe01e6017f8095805fe0092017f82ff805fe153e017f833f805fe0856017f861f805fe080e017f83c2805fe03ce017f814d805fe0872017f82b1805fe1642017f84f3805fe1732017f8178805fe0902017f827e805fe0be2017f856f805fe1562017f8530805fe02fe018382ab8060e0eba018380e38060e03060a9080f3c295403cf046300f3c108c03cf042700f3c1f0403cf042b00f3c30fc03cf005d00f3c11fc03cf001d00f3c1e1403cf040700f3c04ac03cf00f300f3c023403cf059300f3c06ec03cf064300f3c056c03cf02f100f3c17c403cf06b700f3c1b8c03cf0a6100f3c155c03cf01c700f3c244403cf0a9100f3c079c045f04850117c1404045f02990117c2aa4045f0725055b4079e187e01e7823f8079e003a01e783c28079e037601e783218079e122201e783cf8079e188a01e781ae8079e103e01e7819a8215202b7012b00adc03cc02b7047f00adc295402b70b2100adc2bf402b7063d00adc140402b707bd00adc207c02b7086100adc2a9c02b7037d00adc0ddc0d1d0049821580126187e0049800e8012603760049832180126037200498298801260022004985ff801260872004982b1801261642004984f380126116600498178801261576004982f8801260ca2004985308012601ce05bc8020c2f74008304630020c108c008304270020c1f0400830a550020c002c0083001d0020c06a4008301bb0020c190c008300330020c2b5400830af90020c1804008305ff0020c010400930b9d0024c2e9400930c030024c17a40093064d0024c17d4009300ff0024c00f4009304930024c11ac0093005d0024c01a4009309070024c21040c15) (ReplayFast.packedGroup 3 0x3f0002c0014009707b70025c012c0c9d004982f780126083e004985fa801260cfa004983468012608c600498211801260376004983218012614aa004983518012615ba0049856a8012615360049857c801260fde0049828f8012608f20049827b801260a060049835a801260c0200498380801260bfe004983828012615820049857480126104a0049837b801260c160049842880126073e004980ec8012612a60049837e801260e3a004981e480126079a004983b580126133a004984c5801260c0a00498207801260e6e0049801d80126007e0049844c817a20083000b0020c2954008300330020c070c00830bdd0020c00740083047f0020c0104009302fd0024c2bcc0093055d0024c0bc40093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8050002c2a1c000b0b590002c2dcc000b0a9f0002c2bd4000b0a7f0002c20ac000b0b450002c2c6c000b05950002c1104000b07050002c10f4000b04750002c1434000b01cd0002c0e74000b05ff0002c1bf4000b06010002c1c04000b017f0002c14c4000b071d0002c1dac000b060b0002c0694000b09c30002c1814000b040f0002c0084000b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbdd0002c0104000b05ef0002c107c000b0bf50002c19f4000b068d0002c118c000b04230002c109c000b07c10002c002c000b01bb0002c190c000b00330002c070c000b) (ReplayFast.packedGroup 0 0xb))))))
def a2 : List (Nat × Nat) := [(2,0x2000e10678278044020), (32,0x1000678278040011), (36,0x100078833c19209e017808803c010), (173,0xe0611107f03c019e07f01780ac04e011), (191,0x673024008803a013), (193,0xce60f0064814409e011), (243,0x70308883f81e00cf03700bc056011), (279,0x35899ccaa80fe078038019e05002400bc040011), (330,0x6ef07f03c01c004f02680bc040011), (331,0x6c534d95501fc0f007001fc0a004f02680bc040011), (332,0xa7051819e0c903701a40bc059028003801a00b)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3b0020c12240083003b0020c141400830c490020c2c5c00830a910020c147c008306970567400ee15f2003b8340800ee1536003b8560800ee104a003b831b800ee12a6003b81e582c8a000b00330002c2f74000b0005001dc1f2c007707cd001dc05bc0017000b001dc0bf400770af3001dc09e40077055d001dc0bc400770423001dc16c4007707c102134002e08c6000b86168002e0846000b83598002e0f7e000b850f8002e084e000b853881f02000b00330002c070c000b0bdd0002c2954000b000b0002c0104000b0005001dc0c74007702fd001dc2bcc007701fd001dc09cc0077055d001dc0bc40077068d001dc108c007705f1001dc109c007707c1001dc10ac00770a61001dc00ec0093027d0024c30fc009300930024c012401fb00e9007ec2e7401fb0ba5007ec2e9c01fb0277007ec193401fb07e5007ec13dc0dad00e9813d803a605fa00e982ae803a6084600e98213803a60f8200e982c9803a615e600e98178803a6050200e9825e803a617f200e9836081dd200930af30024c0bc4009305f10024c070c009302fd0024c1574009304230024c109c009307c10024c298400930a550024c024c0093042b0024c185c0093067d0024c1a34009301d10024c12b400930b9f0024c2df40093082b0024c0a040093027f0024c09d4009304bd0024c038c1169003b8579800ee05e2003b82f8800ee0386003b817e800ee0aba003b8211800ee084e003b83e0800ee14c2003b80fe800ee0cfa003b81b5800ee06da003b855d800ee06de003b818c800ee063a003b852a800ee03ba003b8351800ee15ba003b857c800ee128a003b812d800ee1606003b8593800ee04ea003b813d800ee002e003b8140800ee01d2003b83cb800ee0196082e8002c0104000b000b0002c2954000b00330002c2f74000b04630002c108c000b04270002c1f04000b00490002c00140077003b007ec03f4023b0097008ec024c023b0419008ec17c413bd00fd857e803f6051e00fd8178803f6012200fd82f88277a00770005001dc2f7400770463001dc108c00770427001dc1f0400770593001dc10ac00770617001dc00cc0077000b001dc010400770049001dc0da4007700a9001dc295400770c3f001dc17bc0077041f001dc2fd40077067d001dc1a34007701c3001dc0cac0077034b001dc0d3400770317001dc0d1c007707e1001dc1ad400770591001dc08c40077022d001dc08d40077017f001dc2a9c00770a61001dc20ac00770a8f001dc1654007702f1001dc12f400770bf9001dc313c00770441001dc17fc00770601001dc15f400770b21001dc0f6400770625001dc165c007706b1001dc21ac00770801001dc07340077050d001dc04ec00770101001dc03f4007705dd001dc2f24007701e3001dc1d7c00770761001dc26b4007701df001dc075c007706d3001dc1cec00770233001dc047400770195001dc206c00770605001dc1254007704d3001dc00ec0f350369852a80da608c60369821180da6084e036983e080da608560369802480da6187e036982f780da6083e036985fa80da60cfa0369834680da6173a036985d280da6174e036982f480da60bea0369832680da60fca0369827b80da60dae0369841580da6009a05fe8195c29540657000b0195c214406570bdd0195c182c065700050195c00cc065700410195c0124065704630195c108c065704270195c1f04065705930195c17bc0657041f0195c2fd4065701bb0195c0cac06d3051101b4c12e406d30a8f01b4c2bf406d3056301b4c0a3c06d302f101b4c2fe41655032b85ee80cae08c6032b821180cae084e032b83e080cae0066032b80e180cae14aa032b800580cae0b26032b802080cae0092032b821580cae187e032b800280cae0c16032b842880cae0c2e032b805480cae0526032b853080cae064a032b82f780cae083e032b85fa80cae0536032b835b80cae154e032b817c80cae0836032b819580da60692036983c480da60f160369807380da601ba0369819a80da60bfe036983f580da612920369836780da60aae036982c580da6109a0369809c80da601aa0369842a80da606ea036981ae80da61576036982a08279a0693010301a4c23cc06930a3901f740cae17ba032b823180cae0846032b821380cae0f82032b821580cae0c2e032b800280cae14aa032b800580cae0b26032b801980cae0082032b802480cae187e032b830580cae10a2032b805480cae0386032b814980cae14c2032b819280cae0536032b835b80cae154e032b817c80cae0836032b82f780cae083e032b85fa80cae0cfa032b834680cae0376032b832180cae0ac6032b825e80cae17f2032b836080cae1656032b862280cae1056032b8325817fa05f301bb017cc2c8405f30afd017cc10e405f304bd017cc2fe405f30c33017cc015405f300fb017cc04c41271005585908015608720055825e80156037600558321801560a7600558361801560d1e0055802a80be60bc602f9818480f5a05370593014dc10ac05370617014dc02a405370c3f014dc0bc405370419014dc2c8405370afd014dc10e405370bf9014dc0a6c05f300cd017cc03ec05f303d9017cc0ce40f11029b82c980a6e05e2029b859080a6e0872029b85fc80a6e097a029b857e80a6e0832029b819180a6e064a029b821580a6e0c2e029b805480a6e187e029b80dd80a6e0c86029b836180a6e053602f9809d80be6020602f9847980be60ff202f982a080be6110e02f9851c80be6154e06cc814dc164c05370b21014dc10e405370bf9014dc12f405370789014dc1e2c0537004b014dc2a9c05370345059740a4e0376029382f880a4e0fc60293817880a4e08320293855380a4e0afa0293859080a4e15fa0293821c80a4e09720293825e80a4e17f20293862780a4e0ad6029381ec80a4e012a0293856980a4e0d92004a804ac12f4012b013b004ac2384012b0887004ac0d840c19004b85908012e0872004b825e8012e0972004b80dd8012e0dda004b83638242a007f00f3001fc04ac16f5) (ReplayFast.packedGroup 3 0x996807ec295401fb0005007ec2f7401fb07c1007ec109c01fb0429007ec108c01fb04f9007ec290401fb0a99007ec307c01fb0b3b007ec2bec01fb0aeb007ec2bb401fb0b83007ec1f0c01fb052f007ec104401fb0425007ec123c01fb0011007ec012401fb05d1007ec224401fb0bb1007ec141401fb0b01007ec293401fb01ad047240126084e0049821480126000a0049827c8012615d60049820880126084600498520801261706004985ee8012615f60049859d801260d2a0049852a8012616ae0049857b8012608f200498281801260d6a00498284801260d520c568020c1a5400830a550020c2b5400830af90020c2d0c008300770020c190c008306070020c108c008304250020c10440083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11d85438047616b2011d860d804761882011d858f804760d26011d858a804761546011d85a2804761826011d858d8047612d6011d81d9804760e0a011d823b8047609e6011d83038047614a2011d83f2804760dfa011d81cd80476073a011d83fa8047616ae011d84cd804760e96011d81c4804760e86011d8329804760a8e011d83ab80476079a) (ReplayFast.packedGroup 0 0x4760352011d85508047614aa011d80e880476095e011d833f80476101e))))
def a3 : List (Nat × Nat) := [(2,0x40013c020), (5,0x67027810c01e), (29,0x2000f1067832416009f), (31,0xe8470308883c00fe06102f013c07c030), (32,0x8003c419e0c904f80b804401e), (36,0x18802000fe06780b8044020), (37,0xe847030b803f810007103701980c205e028013c05e00e), (42,0x3a11c0caa812e07f02000e206e03201780a004f01800bc05600e), (74,0x35885c410007f03701840ba054028013c05e020), (116,0x3f81c009e037014009e030017808c04001e), (126,0xce410006780b8044020), (142,0x10007f038419e0c904f80b803c011), (329,0x6c535895501fc0f007002000dc05002780bc04000e), (333,0x1bbcce655407f03c01c0050027813406002f011008002400e), (380,0x1d08e066c52aa03f81e00e004001b80c805002780c005e00e), (420,0x6ee36285c41fc0f004001b80c2050027813404000e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d82db804360272010d806a804360bba010d83cf8043606ba010d848f8043611260aba8057c03f4015f00050057c00cc015f01c30057c2f74015f00af0086c181c021b04f90086c2bec021b010d00a5c0d1c029707e100a5c155c14c1010d80248043617ba010d800280436015e010d830380436183e010d82f980436183a010d82fa8043609f2010d856d8043615f6010d85768043601fa010d82c9804360856010d830b804360066010d802080436023a010d80548043614aa010d80c1804360c06010d80e180436021a014b82f88052e0d6e014b85308052e064a014b806b8052e0ac6014b82bd8052e1852014b81588052e14d6014b80a58054e0d160153820f8054e0886015382e28054e016601538458817fa0297070b00a5c22ac029708b700a5c004c04cd00d782ab8035e015200d783018035e14aa00d785c58035e124200d7809c8035e027600d7806b8052e0836014b82bc8052e105e014b82228052e0882014b828482cfa01af0b8b006bc0c9401af0aa7006bc15f401af0afd006bc243401af0ad3006bc155401af00dd006bc17f401af00d7034740436015e010d8002804360c0e010d827c8043615b6010d85ee8043615f6010d85768043601fa010d82c9804360856010d830b804360066010d802080436023a010d80548043614aa010d80c1804360c06010d8178804361642010d857e804360872010d81588043617f2010d80868052e0d16014b820f8052e0886014b82e28052e0c02014b82ff8052e0d8a0ac48086c0014021b00af0086c181c021b04f90086c2bb4021b0bdd0086c00cc021b00410086c2954021b0c1d0086c0124021b0c1f0086c1934021b011d0086c17d4021b02f10086c2c84021b04390086c03f4021b05930086c1064021b05f30086c10ac021b0afd0086c0ac4021b0c0d0086c1dcc021b0bf90086c2b6c021b07010086c060c021b070b0086c2d8c021b0c590086c103c021b0c110086c21640c0100af807e802be0b2600af8215802be0c2e00af85ee802be006600af8002802be008200af808e802be015200af8024802be14aa00af80e1802be084600af80578043605ea010d81a6804360fc2010d835a804360b22010d855c8043602fe010d85538043614c2010d858a804361546010d85268043605e2010d820c8043617f2010d85c5804361676010d8192804360bea010d82f9804360c9a010d811d804361642010d827a80436189e010d84a1804360672010d840f804360276010d82ee8043614ee010d808d80436021a068e8057c108c015f05c50057c107c015f00fd0057c164c015f042b0057c185c015f0bdd0057c00cc015f00050057c0104015f011d0057c02a4015f0a550057c060c015f01c30057c1a2c015f070b0057c07f4015f02b10057c02bc029705f100a5c29840297032500a5c052c02a7034900a9c1e2402a7033d00a9c0ce402a708c100a9c02e41851014b807e8052e0066014b80e18052e0be2014b85308052e064e014b82158052e0d6e014b85538052e14aa014b85ee8052e000a014b80208052e0306014b808e8052e03fa014b81588052e0e16014b82c98052e0c2e014b80548052e0092014b83018052e0af6014b820d8052e17f2014b80a58054e09ee015382848054e1676015385248054e0026015384528054e16c6015380468054e01e6015382de8054e066a093480a5c0c9c02970a5500a5c001402970bdd00a5c2c5402970aa300a5c17d4029705f300a5c19340297092100a5c2d8c0297013b00a5c0cf40f1100af852a802be01fa00af8215802be006600af80e1802be17ba00af8002802be008200af80c1802be023a00af8211802be0b8a00af820f802be0d1600af80fe802be056200af8385802be0b2600af830b802be015200af8178802be083200af8590802be087200af85fc802be015e014b85308052e14d6014b82a98052e1156014b819d8250a015f0a550057c03f4015f05930057c2f74015f00330057c0014015f011d0057c0bc4015f0b210057c10e4015f0bf90057c1064015f042b0057c070c015f00410057c060c015f04230057c1714015f041f0057c1a2c015f01fd0057c0ac4015f070b0057c185c015f00a90057c0124015f07e30057c08c4015f04110057c052c015f04f70057c1424015f0aeb0057c2cec015f05d90057c2294015f00c50057c159c015f09430057c2134015f00af03064052e0fc6014b85538052e14aa014b82118052e0b8a014b820f8052e0d16014b83858052e0066014b85ee8052e000a014b80208052e01fa014b80c18052e0352014b834a8052e162a014b85518052e0bea014b83268052e0be6014b801f8052e189e014b85c28052e1156014b83bf8052e0ace014b84a18052e0c4a014b80d28052e0346014b80e68052e0392014b81198052e08ee014b82798052e09ea014b80a58054e084a015380ca8054e02d2015384d98054e0012015381858054e061a015381878054e0d4e015383a48054e0e8a015380ab8054e02a6015f839e8057e0ce6015f82f68057e02be01af832d806be11e201af8549806be02b201af836e806be031e075680cac2954032b094300cac0734032b01a300cac2c84032b05c500cac0014032b003300cac2f74032b040f00cac3024032b000100cac06bc032b052f00cac167c032b043d00cac2424032b06dd00cac1d04032b041d00cac1c0c032b018d00cac06540ea102338019808ce14aa023385ee808ce000a02338020808ce01fa023380c1808ce115602338385808ce18b60233862c8302a04630aa70118c2c84046304390118c2954046300050118c2f7404630ac50118c2cec046301c10118c13dc0463003f0118c313c046308ab0118c2e6c046309430118c0694046301cd0604407f60e1601fd82c9807f6085601fd830b807f6015201fd857e807f6175a01fd82b1807f605e201fd820d807f615c601fd85fc807f60be201fd8530807f6064e01fd80ef807f6115601fd819b807f6067601fd8006807f6128601fd849680f5a03bf008d00efc0314027d) (ReplayFast.packedGroup 4 0x10d85ee804360066010d8002804360082010d81788043615fa010d8590804360872010d82808043614aa010d807e804360856010d815880436015e010d8024804360b26010d8086804fe0c0e013f827c804fe1482013f8620804fe183a013f860f804fe15b6013f8576804fe1706013f820c804fe17f2013f82fa804fe0be6013f8326804fe0c02013f82ff804fe0d8a013f8249804fe0932013f8553804fe0fbe013f83ed82dea021b0afd0086c1404021b00050086c1a54021b0a550086c00cc021b0bdd0086c108c021b0b830086c2904021b05070086c19f4021b06430086c2c54021b0aa30086c1654021b06a10086c17d4021b05f30086c1934021b04250086c1264021b04930086c1f7c021b07db0086c1004021b07bd0592402be000a00af8057804360936010d824780436021a013f8303804fe09f20a668086c03f4021b00330086c070c021b0bdd0086c0014021b00410086c02bc021b047d0086c2bf4021b02f10086c17c4021b0a610086c0c9c021b042b0086c2eb4021b09e10086c2aac021b05a50086c2954021b05930086c0474021b05630086c2fe4021b0ae30086c185c021b041b0086c126c021b05110086c02a4021b01830086c0124021b04230086c1714021b041f0086c1a2c021b070b0086c0434027f04f7009fc12c4027f0c0f009fc17cc027f0921009fc04dc027f0139009f4043614aa010d85718043615f6010d84f5804360aae))
def a4 : List (Nat × Nat) := [(87,0x4001fc0cf0170088040011), (107,0x3771bb4d8a0fe078038019e0be05602a013e09c03f81c80a004d01d80dc060022), (134,0x6ef08003f819e05001800b8044020), (239,0x3771b1422208003701840bc050026808002200e), (254,0x33995501fc0f007001c00a004f02400c0040011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20982128082604ae020980218082605fe020980c68082603020209841c83062035f056300d7c2bf4035f0a3b00d7c065402d1019782b18065e097a0197823f8065e003a019780cb806be0d1601af81a6806be048601af811e806be15520baa80cbc28ec032f047f00cbc0074032f01bb00cbc07f4032f07c300cbc23fc0f890195800e8065600ba019580668065618ea019582378065612860195819d8103202d30afd00b4c11fc02d3001d00b4c06ec02d3064300b4c0b9402d302e100b4c093402d3041b00b4c0b4c02d302c900b4c24cc02d3013100b4c16cc02d3085702334057e0082015f825e8057e15fa015f81788057e0b8a015f820f8057e08fe015f83018057e000a015f85508057e14aa015f80198057e0cfe015f85438057e16b2015f85a28057e1636015f83538057e1492015f85838057e15c2015f85948057e01fa015f82618057e0a5a07ce8043c0104010f0bdd0043c00cc010f00050043c0124010f05630043c12f4010f0afd0043c0bc4010f0a550043c28ec010f04230043c1714010f041f0043c11fc010f001d0043c06ec010f06430043c180c010f01c30043c2bec010f0c1b0043c2cec010f01450043c305c010f0a490043c03f4010f005d0043c0234010f00c50043c04ac010f07850043c02bc010f0c550043c152c010f06170043c278c010f0aa90043c1034010f068b0043c155c010f00c30043c2444010f0abb0043c153c010f00870475402be182e00af857e802be05e200af82b1802be015e015f805c81afa01fb047f007ec007401fb0a45007ec229401fb09b1007ec16940d1500af860b802be0ac600af825e802be15fa00af851d802be08fe00af800e802be037600af8321802be05ca00af8126802be083600af8554802be0d1600af830b802be114a00af8206802be00ba00af8046802be0aae00af83c2802be018600af8361802be12220aba8024c108c00930a550024c2be400930b430024c00ec009304110024c2bdc1675004180028010600920041825180106174e004180a9801060c8600418303801060846004182e280106083e0041829f801060066004180e18010601fa00418002801060092004182518010617ba004180a9801060c0e00418211801061676004180bf801060b8a0041820f801060d16004180a280106173a00418214801060be6004183218010618360041857d80106008200af852a802be030600af80578057e08fa015f812a8057e15fa015f81628057e05e2015f83858057e0be2015f85308057e0aae015f80098057e0166015f80e38057e0b16015f80528057e14a6015f848a8057e006209b280a9c128c02a7080b00a9c2a5c02a7069500a9c054c02bf069700afc20b402bf050500afc0f440e5d0153854b8054e0d2a015385508054e1522015385298054e11b6015382ce8054e071208dc8057c00cc015f0a550057c2f74015f00050057c0104015f00fd0057c060c015f00490057c128c015f0c1b0057c2bec015f080b0057c2a5c015f05d10057c2a84015f01c30057c108c015f05c50057c2cec015f041f0057c05fc015f068b0057c02bc02a70b2100a9c2bf402a7015300afc120402bf04fd00afc1b7402bf041d00afc1dbc02bf019705494054e17ba015380028054e0092015382518054e0846015380a28054e0066015380208054e03860153852a8054e01fa0153854b8054e0ba2015384058054e15f60153860d8054e03060153859d8054e02fe015382e28054e083e015383458054e015e0153857e8054e0e16015385d28054e173a015385508054e01be015382088054e15d6015382148054e0be6015383268054e18b605f480a2c1a54028b0aa100a2c1424028b0c0b00a2c051407e900df852a8037e0a6200df80088037e0a6e00df802c8037e01e600df81fd8037e02a600df85538037e0d3200df84858037e111200df806f8057e0dba015f83b781a2202a7034500a9c1f8c02a7087705304043615fa010d8553804360d320b248057c10ac015f06170057c0bc4015f041b0057c17c4015f0ba10057c2984015f05570057c004c015f00b30057c162c015f08ab0057c031407b1004985ee8012600660049800280126008200498057801260092010d80868054e02a6015f83038057e09f2015f85208057e15da015f85c18057e1666020880a9c043402a7069500a9c108c02a700d700a9c2e0c02a7048900a9c290402a7050700a9c19f402a70595015940436090e010d824b8043601ae010d83038043609f20a66806bc108c01af0411006bc25341705004980578012601fa00498215801260c2e004985ee801260066004980028012600820049852a80126038600498086801260be20049853080126009200d780498035e012200d7857e8035e083600d786208035e027e02108024c03f4009300330024c070c0093010d0024c17c400930a610024c10ac009306b70024c02bc00930049006bc185c01af0593006bc2f7401af0005006bc010401af0a55006bc054c01af0607006bc13e401af0a41006bc310401af0c1d006bc307c01af0afb006bc2b6c01af0aed006bc2e0c01af00a9006bc17d401af05f3006bc193401af0601006bc17fc01af00d700afc124c02bf049900afc158c02bf07db00afc0ac402bf00e703c44054e01fa015380198054e0386015380868054e0be2015385308054e064e015382158054e0d6e015380578054e00920153830b8054e0b26015385ee8054e000a015380208054e0d2a0153852a8054e0846015385c18054e0a0e0153833e8054e0b2a0153858a8054e1546015383508054e084a015382fa8054e0be6015383268054e0932015382498054e027e015380548054e0fbe015383ed8054e0296015382b18054e05620153807381e2202970b8b0490404fe0cfa013f8283804fe03a2013f858f82dca021b00af0086c2f74021b00330086c0014021b00410086c2954021b02f10086c2bf4021b010d009fc0714027f0097009fc1064027f04af009fc3104027f0b1f009fc181c027f0b73009fc108c1705) (ReplayFast.packedGroup 3 0x5630043c12f4010f008700afc13dc02bf04b100afc13ec02bf015f00cbc0714032f046500cbc305c032f018300cbc2a1c032f0b4500cbc2c6c032f07c300cbc1f14032f06a700cbc2c1c032f0b2900cbc14bc1211015f80028057e010e015f827d8057e0962015f827b8057e0082015f85ee8057e0066015f80248057e0ac6015f825e8057e15fa015f82118057e0b8a015f820f8057e08fe015f852a8057e003a015f80dd8057e0c86015f80e18057e02be019780cb806be00ba01af8034806be18ea01af8237806be0efe01af8215806be081a01af8006806be0f8a01af80d78082618aa0209827480826090a020982768082613c6020985708082605ce0209834580826116e020984428082607ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15f85ac8057e1836015f858f8057e0d26015f86098057e1492015f823b8057e1522015f85288057e0392015f81cd8057e073a015f81d98057e0fea015f80d58057e0712015f82f08057e0eee015f80038057e092a015f801681e42010f0a550043c0104010f0bdd0043c00cc010f00050043c0124010f0a3b0043c108c010f047f0043c2a84010f) (ReplayFast.packedGroup 1 0x57e0846015f80028057e1542015f80198057e17ba015f80e88057e095e015f833f8057e101e))))
def a5 : List (Nat × Nat) := [(32,0x10006780b8044020), (36,0xbf010007f03c419e0c904f808803c011), (67,0x2fc04001fc0cf0380088040011), (87,0x2bf05801fc0f00700270100070027812005e0220100074032011), (107,0xbf00cf04f80b0044010), (111,0xe0667307f83801bc0cf05f02000e205002400c005a022010007402200e), (126,0xddc57e08803240a004f0178074032011), (134,0xe0617007802000e4064028013c05a029), (159,0x2000e1067827c12201e), (162,0x174019e0be04f826404401e), (165,0x1bb8d8a17e07f03c010007f039013c076037), (169,0x2000ff06782bc13e02e), (175,0x5f82d404001c20cf028008002200e), (180,0x7803801740b604001fc0e006e030013c05e011), (202,0x70209783f81c008003f81840a004f02400bc040011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b855d801ae1566006b81a6801ae05b2006b8167801ae0d1608fe8022c2954008b009b0022c28ec008b047f0022c0074008b01bb0022c156c008b00b90022c011400d7046f0035c069400d7006b007ec019c01fb0c33007ec065412a1006b8530801ae0fc2006b8345808ba00cf01b70033c02e400cf047f0033c007400cf07c30033c1f1400cf004d0033c104400cf07550033c076400cf081f0033c03ec00cf013b0033c252c00cf08870033c226c00cf006b0033c019c0fb50045852a801160172004582ad8011601360045851d80116018a004580958011601c600458312801160ace00458443801161136004581788011606b20b8e8004c00140013008d0004c13ec001304b10004c0704001306030004c2954001300410004c0074001300870004c026c0013015f0004c2f74001300330004c012400130a3b0004c11fc001301c30004c0024008b02df0022c15ec008b07fd0022c0b5c008b02cd0022c17ec008b0bab0022c1034008b005d0022c03ec008b046f0022c0cf40f11000983018002614aa0009802080026003a00098043800260136000980af8002608320009800280026011a0009827d800260962000985ee8002600660009802480026147600098211800260b8a0009820f8002608fe000980dd800260c86000980e1800260286000983e1800260f8a0009800480116083600458217801160c2e004582cc8011613c60045830780116081a004584998011600ba0045807d8011608de0045819e81e22001300050004c0234001304fb0004c00cc001301c30004c2954001300410004c108c001305c50004c107c00130bdd0004c0124001300870004c026c001306030004c00740013015f0004c1064001301430004c1f14001304b10004c1f0c001307c10004c13dc001304f50004c13cc001301c10004c11dc00130a3b0004c11fc001301bb0004c190c001300e30004c11bc0013077f0004c0694001300450004c1a2c001309e50004c01a4001300fb0004c1e240013078b0004c07640013033d0004c0754001309b10004c000400130a490004c03f4001306a70004c2d5c0013000900a4c234c02930c3900a4c1d5c029303d700a4c1094029301b300a4c0564029302ff060c40006003a0001823f800060136000183bf800060eee000180008052609920149846a80526084a014980a481042008b04190022c026c008b047f0022c0074008b034d0022c1694008b024b0022c2a9c008b040d0022c0cf4008b090f0022c207c008b068f0022c03ec008b004502e04052601360149800e8052608de014980d28052608fe014983bf805260376014983218052613ca014982ea805260fa6014980ec80526099e014983ab8052602b2041280a1c17c40287042b00a1c164c02870a6100a1c16940287068b014b403f6008200fd823f803f614aa00fd800e803f6000a00fd834a803f6154200fd85ee803f60f8200fd83e1803f60f8a00fd8628803f612c600fd830f803f60e8e00fd80a4803f6028600fd8548803f6082600fd84db803f6099600fd8267803f6036e00fd83e98254201c70a550071c28ec01c7047f0071c007401c7005d0071c079c0a71008d83018023614aa008d802080236003a008d8043802360136008d80af8023617ba008d801980236000a008d8024802361476008d8211802360b8a008d820f8023608fe008d80d4802360376008d8321802360d2a008d8550802360386008d857d802361676008d80a2802361492008d8071802360a26008d82938023614f2008d8280802360832008d821c8023618be008d816f80236049e008d83fe8023601fa008d8590802360b26008d82fd802360d16008d80168023600ba008d803880236011a015b820d8056e081a015b844f8056e080e015b82ab8056e038e015b85488056e1486015b85688056e0e2a015b823c8056e0356015b86328056e12da015b82078056e11d6015b81808056e1576015b83c88056e06aa09108071c180c01c704230071c2f7401c700050071c051401c70a490071c2cec01c70afb0071c295401c700410071c007401c700870071c026c01c7015f0071c00cc01c700490071c171401c7041f0071c038c02b7015b00cbc10e4032f0b2100cbc0bc4032f00fd00cbc0314032f00f300cbc2134032f06bf00cbc2f2c032f055700cbc02dc032f0c2900cbc26c4032f06b900cbc17ec032f035103be4056e17ba015b80198056e000a015b80208056e0092015b80438056e0c06015b852a8056e003a015b804d8056e02be015b80718056e0846015b80a28056e1492015b859d8056e15f6015b82e28056e083e015b805c8056e02b6019781788065e01fa0197806281afa02b70a5500adc2f7402b7003300adc001402b7004100adc012402b7008700adc180c02b7001d00adc026c02b7015f00adc038c02b700b900adc12f402b7042300adc051402b70a4900adc2cec02b70a3b00adc171402b7041f00adc11fc02b701bb00adc070c02b70c3300adc079c02b708a500adc1a2c02b7034d00adc1ad402b7017f00adc2a9c02b70b1500adc2a8c02b707c500adc1f0c02b704c900adc14bc02b707df00adc1f6c16f500e383018038e084600e380a28038e149200e3859d8038e15f600e3852a8038e013600e3851d8038e0b8a00e3820f8038e08fe00e3800e8038e037600e383218038e038600e3820c8038e01fa00e3801a8038e00ba00e380388038e01e600e383c48038e0f1600e380ec8038e02b600e3821c8038e05be00e382bd8038e0ffa00e385908038e0b2600e382fd8038e083600e382068038e002600e382ab8038e01ce00e380718065e01ba019780e38065e0822019781768065e15760197855b8065e1522019781bb8065e1486019782e08065e15a2019782878065e097e0197851a81f0a02b7012b00adc023402b7005d00adc295402b7009b00adc28ec02b7047f00adc007402b704bd00adc252c02b7053900adc056c032f041b00cbc185c032f040d00cbc155c032f033500cbc030c032f089b00cbc0d7410a9) (ReplayFast.packedGroup 3 0x180e18000602be0001800480006008a000180358000608de0001821c800060efe0001807e8000601f6000183c480006067a000184d880006157200018345800060002008f85248023e03b2008f83c58023e1796008f80668023e011e014980d180526034a0149827b8052608ee014980dd805260c86014983128052608da014982b3805260392014980e68052608a2014983a0805260ce60149814c8052602ae01498205805260e8a0149842c8052616ae0149838180526084a014980ac81d5a01fb047f007ec007401fb01bb007ec190c01fb09e5007ec2eac01fb068b007ec0d341565006b821c801ae0376006b802e801ae01e6006b844f801ae080e006b83c4801ae0f16006b81be801ae06ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1851d80006010e00018046800060382000182798000609ea000183e0800060962000183e18000609f6000183e280006003a0001823f800060b8a0001820f800060136) (ReplayFast.packedGroup 0 0x183018000608460001852a800060082000185ee80006006600018002800060092))))
def a6 : List (Nat × Nat) := [(0,0xce45f808003f819e08002f0088040011), (4,0x5f808003f819e0800300088040011), (34,0x17e0afc0fe078038019e0bc05d02d816008003f81c40c204801f00bc040011), (51,0xce45f805e02e816c0b004602000fe071037018409e03e01780ac040011), (53,0xafc11107f02e816c08003f01c40dc05001f00c005e00e), (70,0x2fc04001fc0cf05f0088040011), (113,0x38184441fc0f006781fc05e011), (126,0x3b515f825c06e02780f8076037017804401a009), (161,0x6ee33995f81fc0f007001fc0a004f02400bc040011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8782ac8021e010e008d820d802361852008d846080236067a08d88043c1f04010f00330043c070c010f04390043c2c84010f02f10043c17c4010f0a610043c0c94010f042b0043c279c010f09e10043c2ae4010f01bb0043c190c010f00050043c2a84010f0bdd0043c12bc010f067f0043c306c010f0b450043c2c6c010f0b150043c2a8c010f01c10043c2ac4010f0aaf0043c17d4010f05f30043c131c010f04830043c1f4c12650057852a8015e0082005780248015e01de005780ee8015e0002005782138015e0f82005782c98015e08fe0057800e8015e0376005783218015e0066005780e18015e097a005780358015e17f2005780438015e0ab6005784ef8015e0be2005783f18015e05e2005785538015e01c6005786198015e189e005782378015e036e005784a18015e0ace005781868015e012a005785e58015e0f12005783c58015e00960057849c8015e089e005781be8015e00ae008d81bb80236026204688043c0104010f04bd0043c2954010f00490043c03bc010f01dd0043c0004010f04270043c1f04010f042b0043c185c010f047f0043c0074010f06030043c0014010f06950043c2a84010f00330043c070c010f0bdd0043c106c010f04190043c038c010f05f10043c1adc010f01430043c11bc010f0a610043c2a9c010f00130043c0cf4010f03250043c110c010f081f0043c2bec010f080d0043c03ec010f04b10043c301c0be9006b825e801ae14aa006b8077801ae084e006b83e0801ae0376006b8321801ae000a006b8550801ae0066006b80e1801ae17ba006b8257801ae0cfe006b8407801ae150e006b85ac801ae1836006b85a2801ae1636006b858a801ae1546006b80e6801ae0e0a006b823b801ae09e6006b837e801ae0fca006b82fa801ae0be6006b83a5801ae0012006b8302801ae05e2006b8265801ae099e006b8590801ae0dba006b83e9801ae0fae006b83ef801ae117e006b82a6801ae0df209328024c0004009304270024c1f040093042b0024c185c009305930024c010400930a550024c00140093006b0024c03c4009304bd0024c0124010f04e90043c13b4010f00870046c02a4011b0b070046c12bc1689008783e08021e08560087852a8021e00820087800e8021e0352008780028021e0d2a008785508021e0066008785ee8021e15f2008785a18021e00760087857d8021e1836008782828021e16020087820c8021e1546008782d28021e0be6008786308021e185e008784c782c8a00d700010035c109c00d707c10035c10ac00d70a550035c010400d7001d0035c06a400d700050035c00cc00d701c30035c2f7400d704390035c158c00d70ab90035c2c8400d709e70035c2be400d70b430035c00ec00d702f10035c2b2c00d70afb0035c141400d70b010035c17c400d70b150035c2a8c00d70a610035c17cc00d7064d0035c155c00d70c610035c071c00d7095f054840126000200498213801260f82004982c9801260856004980208012608fe0049852a80126003a0049830180126000a0049834a801261542004980198012603860049807880126097a004980068012615fa004985d68012605e2004982f8801260dc600498530801260092006b80e8801ae03be006b80a1801ae08de006b8522801ae0676006b8221801ae1286006b8406801ae0272006b8372817d2009307c10024c00cc009301c30024c2bf4009302f10024c17c400930a610024c0c94009305930024c2954009306e30024c10ac00930bad0024c2784009306170024c001400930aa10024c2f740093041b0024c2b34009304af0024c2d1400930b1b0024c2c5400930aa30024c2c1c00930ae10024c17d4009305f30024c120c1211000d852a8003601e2000d8213800360f82000d82c98003608fe000d800e80036000a000d8019800360386000d85ee8003615aa000d857c800361686000d801d800361836000d82828003617f2000d858a800361546000d82fa800360be6000d8004800360832000d80068012600ba0049806680126026200498237801261286004982b3801260b660049842b801260676004983068277a001b01bb0006c18b4001b094b0006c00f40bf900098078800260b260009821580026037600098321800260be2000982d2800260d6e000984908002614c20009809880026064a09328000c01040003047f0000c29540003001d0000c06ec000306430000c180c000300050000c00cc000301c30000c2f74000304230000c17140003041f0000c012400030a3b0000c021c0003009b0000c057c0003008d0000c0704000304b10000c13ec000300010004c29e4001305010004c1b84001304fd0004c317c001302df0004c093c001302e90004c0b8c001302d70004c0b34001302eb0004c164c001305fb0004c1a2c001309330004c10340013005d0004c01a40013046f0004c1dfc001308850004c22dc0013000d0004c0964001304250004c0f5c001301810004c0634001300430004c0bfc00130839060c40006000a000180468000609f6000182588000609ea00018279800060382000183018000614aa0001802080006003a00018043800060136000180af8000617ba000180198000600920001851d800060846000182e280006083e0001823f8000603860001800480006008a0001821c80006164200018178800060be2000180358000608de000180008023e0b26008f85308023e0692008f819e81e2200030a550000c01040003001d0000c11fc000300870000c026c000304230000c17140003041f0000c2f74000300330000c0014000300490000c28ec0003008d0000c0704000304b10000c13ec000301c30000c180c0003015f0000c13cc000304f50000c0024000300450000c01ac0003077f0000c11bc000304390000c2c84000302f10000c06ec000306430000c1f0c000307c50000c03f4000300cd0000c03ec00030bcb0000c1e240003033d0000c26c400030ab90000c1adc000300010047c162c011f00b70047c115c011f03510047c0d3c0ef9) (ReplayFast.packedGroup 3 0x490043c02e4010f00570043c10ac010f05930043c1694010f06c10043c1a2c146d0057824e8015e0f86005783e28015e092608ee8024c1274009302d30024c0b240093049304774000614aa000180028000600660001800080126084e004983e08012600920057807f8015e0306005785a18306a009300010024c109c009307c10024c10ac009306170024c164c009300050024c012400af01dd002bc015c010f05010043c13f4010f00a90043c2ac4010f04af05a24015e14aa005780208015e0092005780778015e0002005782138015e0f82005782158015e0c2e005782c98015e08fe0057800e8015e0066005780e18015e00ae0087821c8021e1642008781788021e0be2008785308021e064a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6170046c06ec011b041b0046c1064011b0c330046c17c4011b05a50046c0134011b0a750046c1a2c011b02d10046c03ec00a90087825e8021e14aa008780438023607c2008d8384802360d16008d81a6802360486008d811e802361792008d855480236026a0b488043c2bf4010f02f10043c12f4010f0a550043c03c4010f01bb0043c190c010f) (ReplayFast.packedGroup 0 0x46c1274011b00f10046c164c011b0bf90046c1b14011b0aa70046c10ac011b))))
def a7 : List (Nat × Nat) := [(0,0x2000fe0678088040011), (4,0x37719cc1fc08003f813c09003b01b80c005e00e), (6,0x17e42000fe078833c10007f02800bc040011), (36,0xf007002e816c08003801b80c002f01680a404000e), (43,0xce40ba05b02000dc02f01680a404000e), (53,0x5f908003f81c20cf04001fc0e205001800bc04000e), (67,0xbf057e07f03c01c00cf05d02d814009104001fc0e005001780b4052020), (70,0x33995f81fc0f007002e810007f03881800a004f01780b405200e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x870059c2f7401670ad50059c2be40167003b0059c1414016701bd0059c147c01670aa30059c084c0167020b0059c083c016702150059c124c11dd0087821c8021e14aa008785658021e1476008785598021e00760087828f808a200e700530039c10e400e70b210039c0bc400e705f10039c000400e700410039c001400e706950039c2a8400e70a550039c00cc00e701c30039c203400e70b150039c141400e705070039c12bc00e7003b0039c2e0c00e702270039c08a400e701fb0039c089400e70a3b0039c158c00e704230039c2acc00e704270039c1f0400e705930039c298400e70c290039c155c00e700b30039c16dc00e708d90039c035400e700dd0039c0cd400e708550039c0f541575005380008014e0082005383018014e14aa005380028014e0066005380e18014e17ba005380788014e010e005382138014e0f8200538029801ce0e120073802a801ce162a00738551801ce0bea007382f9801ce00de007381a3801ce0fc200738530801ce0aae0073857d801ce09ea0073835882d0200df00050037c180c00df00550037c010400df06950037c00cc00df068b0037c24fc00df041f0037c253400df067d0037c2a3c00df05950037c171400df06010037c17fc00df04990037c013411a10055835a801560a0e093e8029c295400a700870029c109c00a707c10029c164c00a700010029c010400a704bd0029c014400a70bf90029c10ac00a706170029c03c400a701bb0029c190c00a706030029c001400a706950029c2a8400a700330029c070c00a70bdd0029c014c00ab04b1002ac2a8c00ab0afb002ac141400ab06b5002ac142400ab0507002ac00ec00ab053f002ac24fc00ab0443002ac10fc00ab0293002ac298400ab0325002ac155c00ab01c7002ac0d1400ab0a91002ac2a9c00ab0155002ac1c5400ab006f002ac053c00ab05f5002ac215c00ab0131002ac04e400ab082f002ac087400ab041b002ac12e400ab0055044f401be068a006f8553801be038e006f8548801be0686006f8191801be064a006f852a801be17f2006f830b801be01e2006f80dd801be0c86006f84b6801be081e006f84c3801be0ada006f8037801ce09720073817c801ce1276007384268106a00df03450037c2fe400df04bd0037c03c400df0afd0037c2eb400df021d0037c2aac00df02f10037c1b0400df00b30037c20bc00df00a50037c150c00df00d50037c2a2c12490053852a8014e010e005382138014e0f82005382c98014e0002005380208014e097a005380288014e17f2005380788014e0376005380198014e0386005382f98014e00ca005380378014e0bea005380398014e0972005380048014e05e20053820c8014e186600538029802de016e00fd81a6803f60fc200fd8553803f614c200fd8627803f6064a00fd81ec803f6180e00fd8347803f6067200fd807d803f602620928805bc0104016f0a55005bc0004016f00f1005bc021c016f0427005bc0194016f01bb005bc1f04016f0593005bc12f4016f0051005bc2fe4016f0033005bc070c016f006f005bc17d4016f0073005bc12e4016f0009005bc0bc4016f0c33005bc0134016f0603005bc0014016f008d005bc1a2c016f093f005bc107c016f094d005bc17fc0b89008d82c9802360526008d814d8298200e705930039c2fe400e7042b0039c185c00e70afd0039c2eb400e702f10039c106c00e70b490039c17c400e701370039c04e400e70a610039c1dec00e703d90039c28e400e703330039c0fbc00e70357042a401be0002006f8020801be14aa006f8078801be010e006f8213801be00ca006f83e0801be0b26006f825e801be00a2006f85fc801be0856006f830b801be0c06006f8002801be0d2a006f8550801be0066006f80e1801be101a006f858a801be0d6a006f8284801be0a0e006f849f801be0d0a006f821f801be0526006f8221801be14c2006f8297801be064a006f82ab801be068a006f8553801be00e6006f825c801be0536006f817c801be0836006f8059801be105e006f8052801be0d82006f846c801be018e006f8492801be113e006f819e801be00de07a48039c0d1400e704bd0039c03c400e7021d0039c2eb400e70aab0039c02cc00e705430039c029400e7010b0039c249400e7011b055d401960082006580028019600660065856a8019615f20065801d801960a0a006580de801960a3e0065858a801961706006582fa801960c02006582ff80196092608ee8028c010400a301bb0028c190c00a306030028c001400a30aa10028c00cc00a30bdd0028c12bc00a3067f0028c203c00a30a870028c2d6400a30c1b0028c1a4c00a30b450028c2c6c00a3013f0028c2c5400a30aa30028c2d0400a301cd0028c1c1400a304770028c13cc00a30a510028c1bf400a3053f0028c1f9400a305f50028c17cc00a3093f0028c1d2c00a304430028c10fc00a309b30028c0fb400a3052f0028c008400a300510032c00c400cb00650039c1e9c00e7007303d64021e00820087825e8021e14aa008780788021e0002008780028021e0d2a008780198021e0386008785ee8021e08460087806b8021e0b8a008785c18021e083e008782838021e0cfa0087809f8021e15ba0087858a8021e1546008782ca8021e084a0087804380236011a00b78384802de0d1600b781a3802de0fc200b78054802de02fe00b78530802de167600b7827a828f20153049d0054c1f0c015307c50054c126401530bc90054c124c0fad008f84f18023e069a008f820d8023e0496008f81208023e021a008f808082f22011b00410046c0014011b00010046c035c011b04230046c2e0c011b05c50046c107c011b05070046c2f74011b013f0046c00cc011b0add0046c2c54011b0aa30046c1a54011b067d0046c1654011b04250046c021c011b049d0046c12f4011b0a550046c03c4011b01bb0046c070c011b00570046c164c011b0bf90046c0234011f0b2d0047c1a2c011f03470047c1f84011f017f0047c2984011f0b3b0047c13d41479) (ReplayFast.packedGroup 3 0x13f006ac010401ab0053006ac000401ab0073006ac02cc01ab0563006ac12e401ab0087006ac10e401ab0b21006ac0bc401ab05f1006ac295401ab01c3006ac035c01ab0425006ac015c01ab0593006ac298401ab057b006ac0d2401ab00e703c4402de008200b78029802de000200b78039802de016600b782b1802de097200b78019802de000a00b78043802de087200b78590802de05e200b782f8802de037600b78301802de14aa00b780e1802de170600b78113802de03e600b78109802de042a00b78211802de127e00b78260802de11fe00b78213802de019a00b7807d802de0f8200b78028802de0f1200b782c9802de14c200b78112802de067200b7861480f62016700330059c00140167))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb780e1802de17ba00b78551802de016e00d5809f8035601aa00dd8213803760f8200dd8326803760be600dd8215803760b2600dd853080376121e00dd84f3803760af600dd819280376069200dd855d80376185200dd83c4803760c8200dd819c80f6201ab0005006ac1a5401ab0bdd006ac2a8c01ab00b7006ac19f401ab0033006ac165401ab) (ReplayFast.packedGroup 1 0x2de008200b78029802de000200b78039802de016600b782b1802de097200b78019802de000a00b78043802de087200b78590802de05e200b782f8802de14aa))))
def a8 : List (Nat × Nat) := [(40,0x31084001c20cf01f0088040010), (41,0x8003f819e08003f8140044020), (42,0x5a82aa828413e010), (50,0x18842000f106782000dc03b011008002000e), (55,0x15542000cf04001b80760370110080024010), (57,0x10007f033c16e080028008804000e), (67,0x10007f033c19209f03f01bc05e010), (70,0x6ef33995501fc0f007002000dc050027812006002f011008002400e), (71,0x780380174080030014009e03e01780b4052013), (84,0xce40ba05b020007c02f01680a4040013), (89,0x4001fc0f106782d810007e017808002000e), (91,0x10007f033c140080028008804000e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96703aa400f608fe003d852a800f6003a003d83e0800f60f86003d83e2800f6084e003d825f800f60846003d862d800f60b8a003d820f81a2a003f00ef000fc2b2c003f0c3f000fc2aa4003f040d000fc0d140aad001782518005e10160017834a8005e15420017834b8005e0e66001781dc82a42000300410000c2954000300050000c00cc00030001000bc005c003f0043000fc0224003f003d000fc2e0c003f001f0024c108c009304270024c1f0400930a890024c00ec009300b30024c14141629003d852a800f6002e003d8021800f60112003d822f800f6038a003d8000800f60082003d8002800f60d2a003d8019800f617ba003d8283800f6129a003d809f800f615ba003d82ca800f6162a003d8551800f60092003d801e8014601260051804b8014613be0051820c817c2007b045f001ec2bf4007b003d0028c0bc400a300910028c17c413bd004983e080126084e0049806b8012600ae0424801ec0ad4007b0049015c4007e0082001f825e8007e002e001f80218007e0002001f852a8007e000a001f80198007e1706001f82118007e084e001f83e08007e00a2001f800f800f60a0a003d801d800f6007a005f804b8017e1722005f857e8017e05e205f0801ec2954007b0053001ec1064007b0093001ec17c413bd001f80008007e0082001f825e8007e1706001f82118007e084e001f80288007e0f82001f852a8007e002e001f80218007e0112001f822f8007e000a001f80198007e0386001f85ee8007e162a001f85518007e0bea001f82f98007e00ca001f800f800f6012e003d85c8800f615fa003d8178817c2003f0419000fc0874003f04b900044005e0002001780208005e0376001783218005e0c06001780028005e0d2a0017852a8005e0066001780e18005e17ba001782898005e0a420017800b8007e0872001f80438007e1642001f802f8007e0b72001f800f800f60e12003d802a800f600e6003d858a800f61546003d84a6800f60cfa003d809f800f615ba003d82ca800f60ac6003d853c800f6056e003d816f800f605c6003d8166800f605ae003d8127800f60576003d820d800f60816003d801e801a6009a00698523801a601ce006983c3801a604de006980318189a00bf0001002fc005c00bf0439002fc2c8400bf0033002fc001400bf0041002fc021c00bf0521002fc06ec00bf0643002fc070c00bf0bdd002fc017c00d305070034c253400d3013f0034c2b7400d30b150034c2a8c00d305630034c29e400d30c5f0034c0b7c00d302e90034c0b8c00d302cd0034c0b5c00d3024f0034c0aec00d3041b0034c17ec00d309330034c013400d30a470034c103400d300630034c1bcc04dd005f80008017e002e005f821c8017e1642005f81788017e0be2005f80198017e000a005f80208017e010e005f82898017e0376005f83218017e0c06005f852a8017e0386005f85ee8017e1706005f829f8017e00e6005f82118017e083e005f82138017e0f82005f80288017e0b26005f85308017e18be005f81128017e15aa005f857c8017e1686005f801d8017e0416005f81078017e15f6005f82828017e1206005f80fd8017e0aae005f859f8017e019a005f82af807da002f0521000bc144c002f0041000bc06ec002f0643000bc0014002f0695000bc2954002f0033000bc070c002f0bdd000bc03c4002f0501000bc13a4002f0485000bc014c002f0b15000bc2a8c002f0017002fc16e400bf001f002fc1c2400bf005f0034c253400d3067d0034c04fc00d30add0034c165400d302b90034c0b7400d302c90034c317400d302e50034c0b8400d302d30034c093400d302b50034c013400d30a470034c2aa400d3040b0034c1b6400d3003d0034c09ac00d30ab70034c1e1c00d3006304134017e0c06005f829f8017e127e005f820f8017e0dbe005f859c807c2002f0bdd000bc0014002f0033000bc1404002f04e9000bc014c002f0aa3000bc2c54002f0041000bc2954002f00f1000bc14ac002f0527000bc1484002f0513000bc1a54002f01c3000bc01bc002f094d000bc19f4002f013f000bc2b74002f0595000bc0ae4002f02c9000bc3174002f02d3000bc0ad4002f08a7000bc0134002f0617000bc291c002f003d000bc017c002f0063000bc01a4002f0131000bc1034002f026b000bc155c002f0627000bc005c00db00c30036c043c00db03390036c1e9400db08230036c01b407b5006f85ee801be000a006f8019801be0a02006f8274801be00a6006f8551801be162a006f8276801be0082006f852a801be01e2006f8290801be0a26006f80dd801be0c86006f8301801be0386006f85c1801be0a7e006f8211801be084e006f83e0801be00a2006f82fa801be0be6006f810f801be0436006f820c801be0442006f810e801be03de006f8499801be0be2006f80c4801be1536006f8340801be15f2006f85a1801be00c6006f8530801be0e5a006f8106801be15f6006f80ec801be009a006f83138110a00a705050029c141c00a704af0029c00ec0439004380008010e0082004383018010e000a0043834a8010e14aa004380198010e17ba004380298010e010e00438021801be0e12006f802a801be162a006f8551801be00e6006f833e801be0b2a006f8054801be084e006f83e0801be0bea006f82f9801be0856006f855c801ba015306030054c015401530b150054c108c015300d70054c1094015305c50054c107c0153068b0054c2ae4015302450054c10ac015304bf0054401ce03e6093e8021c00cc008700050021c0104008700010021c014c008700870021c10e400870b210021c0bc4008705f10021c06ec008706430021c180c00870a550021c070c008700730021c02cc008705630021c12e4008700b70021c1424008705070021c12bc008704b50021c0154008701f70021c2e0c008702270021c084c008702250021c07ec008704230021c130400870c670021c109c008703d70021c1f0400870043006ac164c01ab0a61006ac101c01ab0c29006ac03340b6d) (ReplayFast.packedGroup 3 0x4980e380126105a004980b380126106a004981d6801260332004980cd801260aae004981e8801260792004981cb8012607320049838a801260dfa004984ef80126035a00498637801260e96004982f88012613ae0049838d8012605e2004983aa801260e86004985908012615fa0049836e8012618420049830080126083a00498211801260bfe0049845080126091a0049821380126093e0049832681f6a008700330021c070c00870a550021c010400870bdd0021c0014008700010021c128c00870afb0021c005c00870b030021c007c00870b050021c1424008706b50021c1414008705030021c2e9c00870b9d0021c06ec00870a910021c294c008707710021c266c00870c630021c265c0087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43852a8010e0082004385ee8010e000a004380008010e09460043857d8010e002e004385818010e003e004385828010e0d52004382848010e0d6a004382828010e0a060043823c8010e1016004380f18010e174a004385ce8010e0fca0043854b8010e0ba2004380dd8010e0c860043834a8010e15420043800e8010e08fe0043801e8010e0086) (ReplayFast.packedGroup 0 0x4380198010e0386))))
def a9 : List (Nat × Nat) := [(0,0x10007f033c044020), (11,0x10007f833c14009f), (15,0x3c013806f027812005e022), (30,0xce40cf05f02e816c098040014005e0220100078024011), (33,0x40019e0800280088040011), (41,0x80033c1920a104f81c00c0010), (57,0xb5055507f02400fc010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa30020c0104008705610021c109c008707c10021c17cc008705f50021c24840b2500418007801060002004181b58010606da0041855d8010606de004180188010615520041825c80106001a004185af8010608720041825e8010614aa0041807880106000a004185ee801060a46004180998109a0063000d0018c000400630b5f0018c10e40063000f0018c12f400630a550018c03c4006300050018c00cc00630bdd0018c2d0c0063003b0018c1414006301bd0018c04cc006304270291400360002000d85af800360872000d81b58003606da000d855d8003606de000d852a80036000a000d85ee80036001a00318280800c609d200318242800c6155200318340800c615f2003185a1800c6164e0031857d800c6183600318132800c6158e02a28006c003c001b0a550006c0074001b00010006c2d7c001b04390006c0c6c001b00f10006c252c001b005d0006c11bc001b047f0006c12f4001b01bb0006c0dac001b036d0006c2aec001b0af30006c0dbc001b031d0006c00cc001b000d0018c2aa4006309230018c0cf4006309b10018c31d40063006b0018c108c0063042100af40036001e000d80008003616be000d821c8003614aa000d80028003617ba000d857c800361686000d8006800c615f60b648007c0004001f0b5f0007c10e4001f036b0007c0db4001f0abb0007c0dbc001f00050007c1a54001f000f0018c1404006304e90018c2aa400630b430018c01dc00630c1b01554003e0002000f85af8003e0872000f85798003e05e2000f82f88003e06d6000f81b68003e1576000f81b78003e05fa000f852a8003e000a000f80198003e0386000f85ee8003e001e00318245800c60f82003182c9800c614c200318371800c6004200318554800c61716003181f5800c600620041827b801060a0e0041825780106096a004180ff80106040e004185b48010603f200418575801060bfe004182db801060206086a8018c0bf40063048b0018c1f04006305930018c2d7c006304390018c2bcc006302f10018c295400630b150018c2a8c006301330018c17d4006305f30018c13e4006309210018c181c0063012f02b0400860d2a002185a18008600760021803b800860a3e01fe8007c0004001f0b5f0007c10e4001f0af30007c0bc4001f036b0007c0db4001f0abb0007c0dbc001f0a550007c0014001f00330007c2f74001f000f0010c11e4004304f70010c140c004305050010c12d4004306a90010c00ec00430aa90010c2e2c0043047d0010c00c4004305930010c008400830c1d0020c307c00830aeb0020c2bb4008307e50020c2d94008307010020c109c0083074d0020c17d40083064d0020c17cc008306050020c2484008304cf0020c132c0fbd0021852a800860002002185af800860872002185ee80086000a0021801980086023a002181b58008606da0021855d8008606de00218007800860a0a0021801d8008615520021823e80086004a0021805c800861716002185798008605e2002182f8800860386002180188008614c20021853580086096a002182848008608f20021818f800860632002183038008604a6002181308008616ca00218009800860b6e002183dc80086019e0021808180086034600218003800860f160021814e8008603aa002182bb8008602b2002182fb80086099a002180108010609a207988007c0474001f0b5f0007c10e4001f0af30007c0bc4001f05f10007c0dac001f036d0007c2aec001f036f0007c2954001f01c30007c2c54001f0aa30007c003c00830aa90020c2e2c0083047d0020c0094008300310020c164c00830a610020c0104008704f90021c0a94008702a70021c2484008701390021c04ec008709430021c0ce40f110041852a8010615f60041809980106084e004182148010615d60b648018c2954006307c10018c31b4006304f902144009606de002585538009614aa002583fd800960556002582178009609f2002582c9831b2001f0a550007c2be4001f0b430007c00ec001f0abd0007c0a7c001f0afb0007c2bdc04c100018002800060d2a00018550800060066000180008003e152e000f82518003e0ba2000f84058003e0e0e000f800780096038a00258457800961026002580b382a42001f00330007c070c001f0a550007c0104001f0bdd0007c0014001f00010007c128c001f0afb0007c005c001f0b030007c007c001f0b050007c1ad4001f0c1b0007c202c001f0ba70007c2e94001f0b9d0007c2a5c001f05d10007c003c004b0ba10012c0094006300530018c1204044500258290800960a260025800e80096004a00318240800c60dba00318401800c605aa00318165800c604da0031820d800c617560031830b800c600ba0031852281032004b001d0012c06ec004b06430012c2bf4004b02e50012c0b84004b02d30012c0b24004b026b0012c106c004b09330012c185c004b005d0012c29140819000f80198003e0386000f852a8003e0082000f85ee8003e000a000f80008003e0946000f857d8003e002e000f85818003e003e000f82848003e174e000f85d28003e173a000f80dd8003e0c86000f83018003e0086000f85c18003e0a7e000f802a8003e0846000f82218003e087e000f83848003e084e000f83268003e0be6000f82fa8003e0a5e000f82648003e001e0025825c800960fa608fe8007c180c001f00050007c0004001f00170007c1424001f04a30007c2e9c001f00410007c06ec001f06430007c14fc001f043f0007c2e94001f0b830007c108c001f04270007c17d4001f04c90007c2f74001f0afb0007c110c001f0b9d0007c17cc001f052f0007c1934001f07c10007c2954001f00550007c1c24001f0b030007c2a5c001f05d10007c0784001f0c1b0007c00cc001f01c30007c2bf4001f021d0007c0bc4001f05f10007c2984001f05570007c071c001f058b0007c157c001f00250007c0294001f0a530007c0344001f07d90007c1e4c001f08670007c26cc001f005b0007c022c001f00310007c003c10d1) (ReplayFast.packedGroup 3 0xaa10006c00cc001b000d0007c003c0063065f0018c1404006304e90018c2aa4006300530018c1a0400630add0018c2afc040d000f80068003e0002000f85af8003e0872000f8007800c6097a0031852a800c601e2003181b5800c606da0031855d800c606de00318002800c6006200418554801060972004183ba80106019a0041807d80106026200418569801060082004382838010e095e004381038010e0172004382a08010e0d96077a8020c000400830b5f0020c10e40083000f0020c12f400830a550020c03c40083036b0020c0db400830abb0020c0dbc008300310020c2aa4008304b90020c1dd4008301310020c018c0083000d0020c2bcc008302f10020c001400830bdd0020c2c540083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x330010c2f7400430b430010c00ec004300210018c1414006301bd0018c12f4006301330018c109c0a45000f81b78003e154e000f81b58003e06da000f855d8003e14aa000f804c8003e0812000f804d8003e0c2e000f85548003e0ff6000f85a18306a001b00010006c2d7c001b04390006c0dac001b036d0006c2aec001b036f0006c0014001b) (ReplayFast.packedGroup 1 0x4300050010c00040043000d0010c003c00430a550010c117c00430b5f0010c10e40043))))
def a10 : List (Nat × Nat) := [(0,0x80033c044020), (6,0x10007f033c0a0020), (7,0x2000cf04f8144046011), (16,0x2000fe078833c100020), (18,0x2000e0067827c0c0030017008c03c011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4984bf801261306004984ba8012612e2004980d28012617be004985f08012608fa004980e58012603ae0049850e8012614e2004983e080126084e00498211801260b8a0049820f801260d1600498374801260f02004980628012601e6004984a7801260ace004983ff8012606ae045c8007c0004001f07cb0007c00cc001f07cd0007c05ac001f0a910007c05b4001f0a930007c05bc001f038f0007c0e4c001f03910007c18fc001f0bcd0007c1414001f06430007c20f4001f000f0024c010c0093007f0024c026400930bd902044010e0f96004383e68010e02d6004385488010e0396004380b68010e1526004380b78010e17c20043804f8010e137e004383f08010e143e004383098010e0ada004385db8103a001f00050007c00cc001f00010007c1f2c001f07cd0007c05bc001f016d0007c2a4c001f016b0007c2a44001f063f0007c1434001f00410007c0e4c001f038f0007c2f34001f06430007c19a4001f096d0007c070c001f000f0021c01fc00870bc30021c00840087033f0021c0d34008703650021c27c40087040b0021c12640087004d0021c12fc008700150021c16ac0087007102a240086006600218000800860f9a002183e58008602da0021803e80086156a002180028008602de002185498008602d600218548800860c7e00218286800860082002184b68008615660021801d8008608720021801081f0a008309850332400ee0f9a003b83e5800ee00fa003b803d800ee00fe003b8548800ee0396003b82c9800ee0cf2003b82b281a42004300330010c0004004307cd0010c1f2c0043016d0010c2a4c004303930010c0e3c00430bcd0010c01fc00430bc30010c00740043007d0010c190c004306690010c126c004301d70010c05bc0043096d0010c12640043004d0010c229c0043005d0010c018c0043053d0010c16a40043001504f94003e0066000f80008003e0f9a000f83e58003e02da000f85498003e0726000f81c78003e179a000f83218003e0c7e000f82868003e0a0a000f827a8003e0cd2000f80028003e02de000f80b58003e1522000f84af8003e0396000f80eb8003e12da000f833a8003e1446000f85f58003e1102000f84d18003e1352000f83f48003e0e66000f83328003e093e000f80e78003e001a000f80188003e009a000f825f8003e001e002182d58008605b60021809a80ff2001f00330007c0004001f07cd0007c1f2c001f016d0007c2a4c001f03930007c0e3c001f0bcd0007c190c001f016b0007c2a44001f01cb0007c075c001f016f0007c25b4001f000f0010c284400430a6f0010c09240043056d0010c0f5408b5000f80008003e0066000f83e58003e0f9a000f80b78003e12da000f80b68003e1526000f80eb8003e02d6000f85488003e0396000f81c98003e071e000f85e68003e001a000f83218003e000a000f831f8003e0a1a000f82828003e12be000f833a8003e17d6000f84d48003e0cca000f80188003e097e000f83348003e009a000f80d28003e1446000f84408003e0fd2000f824f8003e09ea000f84d18003e0e66000f81db8003e001e002180e7800860042003b808c800ee1566003b8498800ee156a003b818a82872006307c30018c08fc00630a1f053840086000200218334800860066002183e5800860f9a002180b78008612da002180b6800861526002181c980086071e002185e6800860c86002180b58008615220021833a800860c7e00218286800860a0a002180028008612be002185f580086034a002184d4800860cca00218511800861102002183f480086093e0021827a8008613460021839980086076e002180eb8008603960021800680086001e002180e78008607220021841e8008617c20021824d80086038600218026800860df60021808c8008602560021809780086026a0021809c80086027a002183bc800861096002181f98008607f6002182cb8102a001f049b0007c00cc001f00010007c1f2c001f07cd0007c05bc001f016b0007c2a44001f016d0007c2a4c001f097f0007c076c001f03790007c1cd4001f0a710007c0764001f07c30007c285c001f08c50007c0164001f00750007c21ec001f03f30007c2f24176d000d83e6800360f96000d85e180036057a000d811b80036057e000d8160800360ada000d8040800360c1a061a8000c001400030bdd0000c0004001b02fd0006c0c6c001b031f0006c0dac001b036d0006c0dbc001b0b5f0006c2aec001b000d0007c2a5c001f04a30007c1744001f0b9d0007c2e94001f0ba70007c005c001f0afb0007c0784001f05090007c2c0c001f0b050007c2aa4001f04370007c1204001f000f0010c080c004302010010c07e4004301f50010c0364004305170010c14bc004304c9030c4003e0002000f81b58003e06da000f855d8003e06de000f80068003e000a000f800b8003e1606000f85548003e16be000f85828003e086e000f82408003e17ba000f80198003e0062000f82518003e15e6000f81788003e0be2000f852a8003e08fa000f80078008601de0021800e80086108e0021802e8008601f60021829e800860efe002183c480086067a002184ef831c2001f00010007c0dac001f036d0007c2aec001f036f0007c0034001f00050007c005c001f0b030007c2aa4001f0b5f0007c2c14001f04370007c1204001f05090007c2a5c001f05d10007c0784001f0bdd0007c128c001f0afb0007c2e94001f0b9d0007c0c7c001f031b0007c054c001f02a70007c0a94001f02610007c094c001f05170007c14bc001f04c9030c400360002000d81b58003606da000d855d8003616be000d81b780036000a000d80198003617ba000d821c80036001a000f8007800860062002185548008616860021801d8008600420041860d801060a3e004182748081a0063000f0018c2bcc006302f10018c17c40063036f0018c2a9c006302fd0018c2954006306bb0018c024c006300970018c185c006309df0018c1fec006307c10018c04fc006304270018c108c16d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa910024c257c0093016d0024c2a4c009304f90024c260c009309750024c0144009300490026c013400a706b50029c274c00a704f10029c1ccc00a7023f0029c0edc1399005183e5801460f9a005180b78014613060051827c8014602d6005185488014612da005180b680146039e005181ad80146185e005184ea801460d6a0051833a8014605e60a2c8026c11f4009b00010026c1f2c009b00330026c1f34009b016b0026c2a44009b01cb0026c05b4009b00490026c0d04009b03470026c091c009b06090026c1a44009b03790026c0dd4009b037b0026c1e2c009b013b03cf40126000a00498019801260002004983e5801260f9a004980b78012602d6004985488012612be004980b6801261526) (ReplayFast.packedGroup 2 0x4d8000801360f96004d8019801360f9a004d80b5801361522004d80e58013602de004d850e8013614e2004d83e080136084e004d8211801360b8a004d820f801360d16004d85f2801360ada040e8024c0014009300330024c0004009307cb0024c1f340093016f0024c05ac0093))))
def a11 : List (Nat × Nat) := [(0,0x40019e020), (6,0x6702b80d405a02700b804400a), (7,0x4001fc0f10400088040011), (16,0x10007f03c40e40500278088040011), (24,0x19c0ba0430138074004), (29,0x19cc1cc0d606701c809e00a), (32,0x1d60db05e02ec13e086), (33,0x7003381920510270088022004), (36,0x40015e08003f81c80e20500270088040011), (38,0x4000fe06e028013805e0220100048022004), (40,0x3381920af04f817c09c022)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34d0015c0d94005703830015c0104005704470015c27cc005709f10015c2074005700150015c1e7400570071029e4007e0066001f80008007e0f9a001f83e58007e02da001f85498007e02d6001f85488007e0396001f80068007e00fa001f803d8007e0c26001f803f8007e000a001f80b78007e12be001f80eb8007e12da001f80e18007e0946001f80c28007e17a2001f84198007e169e001f85a98007e0c86001f85e18007e138e001f80e68007e0aae001f823f8007e003e002b84ef800ae13e6002b84f4800ae0aca002b8115800ae01ea002b82e7800ae037e002b8297800ae008207c28007c00cc001f00010007c1f34001f07cb0007c05b4001f000d0007c01f4001f0ab50007c01ec001f007f0007c05ac001f0a910007c072c001f01c30007c003c00570a110015c10e400570aad0015c2f1c005707ed0015c164c00570bc10015c1f040057068b0015c109c0057041f0015c108c0b89000f80198003e0002000f83e58003e0f9a000f80b58003e1522000f8007800ae138e002b8006800ae00fa002b803f800ae000a002b81c8800ae071e002b8026800ae0396002b80b7800ae02da002b8549800ae12fe002b80eb800ae12da002b85ee800ae01d6002b80158017e069a005f81b28017e00be006382078018e13e60063802d8018e0d160063814a8018e083e006382d88018e0b8a006383e08018e084e0422802fc003400bf0005002fc00cc00bf0001002fc1f2c00bf0391002fc0e3c00bf07cd002fc05ac00bf0a91002fc013400bf03e7002fc179c00bf0bbf002fc2fe400bf012b03fc4016e0f96005b83e68016e00fe005b85e18016e06ca005b81a68016e00fa005b803d8016e12da005b82078016e13e6005b83458016e0aae005b84038016e083e005b83758016e13de005b82e28016e0802005b82ff8016e0276086c8015c00cc005700010015c1f2c005707cd0015c05ac00570a910015c003c005709c70015c0034005700eb0015c11f40057007b0015c10cc0057007d0015c01fc005701a90015c0014005703910015c0e3c0057004d0015c072c0057016f0015c05b400570a930015c25fc005701d70015c25b400570aa70015c00ec005703dd0015c1f040057040f0015c109c005704230015c17140057041f0015c1a2c005706b50015c015c0057002b002dc156c00b700b9002dc06ec00b7001d002dc12f400b709f3002dc1c9c00b70373002dc27a400b70923002dc03cc00b7013b002dc06dc00b7053d002dc21fc00b701a5002dc078c00b70a0d002dc1cd400b70b57002dc1a9c00b7018f002dc30c40fd1002b8019800ae0002002b83e5800ae0f9a002b80b7800ae001a002b803f800ae02d6002b8548800ae0396002b803d800ae00fa002b80b6800ae1526002b80eb800ae07ba002b8207800ae12da002b801d800ae0f82002b8213800ae0846002b82e2800ae083e002b8345800ae0d6a002b80d4800ae000a002b84af800ae12fe002b8214800ae09f2002b84c1800ae12ea002b8399800ae12e2002b81db800ae0056005b83e18016e0b5a005b84e682662005700050015c00cc005700010015c1f2c005707cd0015c05bc0057016b0015c2a440057095f0015c05b400570a930015c25fc005709830015c25d4005709710015c06940057000d0015c01fc005701cb0015c01ec0057007d0015c075c005703dd0015c103c0057096d0015c00ec005707c10015c109c005704230015c17140057041f0015c1a2c005703150015c0c44005700eb0015c11f40057002b002dc104400b706eb002dc155c00b706a7002dc27cc00b7052f002dc1ed400b700f504f4400ae09e2002b8002800ae0066002b8000800ae0f96002b83e6800ae02de002b80b5800ae1522002b84af800ae02da002b8549800ae12fe002b84c1800ae12ea002b84b8800ae034a002b8006800ae01d6002b823e800ae0932002b80158016e13d2005b807c80fea005700050015c00cc005700010015c1f2c005707cd0015c05bc0057016b0015c2a440057095f0015c05b400570a930015c25fc005709830015c25d4005709710015c06940057000d0015c01fc005701cb0015c01ec0057007d0015c075c005703dd0015c103c0057096d0015c00ec005707c10015c109c005704230015c17140057041f0015c1a2c005706b50015c13e4005707330015c073c005703910015c0e3c0057004d0015c10cc00570aa70015c015c005700eb0015c11f4005701c30015c27cc005704590015c21b400570a6b0015c04ec005701030015c1f6c005707810015c1e7c0057094f0015c00ac00b70111040d4015e0836005783fb81a1a001b00050006c00cc001b00010006c1f2c001b03910006c0e3c001b07cd0006c05ac001b0a910006c0134001b01cb0006c05bc001b016d0006c2f84001b00570006c0124001b04e90006c003c001b000d002dc028c138d005784af8015e12da005783e58015e030a005785e88015e16a600578321819d2009b04af041e400360002000d8019800360f96000d83e68003602de000d80b5800361522000d80e5800360092000d800780036138e000d823e80036000a000d85ee80036001a004d81a280136069a004d80f5801361456004d8182801360606004d83bf801360256004d80298013601da004c8029c0d1400a707cb0029c1f3400a7016b0029c2a4400a701cb0029c1f8c00a709bf0029c201c00a702c10029c27bc00a7005101fe401260f9a00498537801260492004980f6801260ada004985db8103a001b00330006c0004001b07cb0006c1f34001b016b0006c2a44001b000f0006c271c001b047d0006c0014001b016f0006c257c001b01cb0006c05b4001b0a930006c075c001b096d0006c0e3c001b03910006c0124001b06430006c003400a706750029c12f400a700ed0029c12d400a705850029c2f8400a7004d0029c0bec00a703410029c0d1c00a702470029c2ee400a706090029c1a4400a702f10029c284c00a703750029c0dec00a70b210029c073c00a7078b0029c04ec08e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16b0006c2a44001b004d0006c05bc001b016d0006c0034001f007f0007c003c003f0099000fc2f640811000f800f8003e0066000f80008003e0f9a000f83e58003e02da000f80068003e00fa000f855a8003e02d6000f803d8003e0866000f80028003e0722000f81c78003e1522000f80268003e001e00218010800ae18aa002b853c81ff20043001f0010c003c0043052b0010c144c004300010010c1f34004307cb0010c00340043007d0010c01fc004300330010c05ac00430a910010c072c0043016d0010c2a4c004301d70010c05bc0043096d0010c0e3c004303930010c001400430bdd0010c19a40043063f0010c2f34004300210015c143400570af70015c190c00570bc30015c0e040057) (ReplayFast.packedGroup 2 0x3e0f96000f83e68003e02d6000f85488003e0396000f80b78003e12da000f80b68003e1526000f81c78003e072a000f85e98003e05e6000f82b68003e0102000f833a8003e0c26000f850a8003e13a2000f810c8003e042e06908006c0014001b00330006c0004001b07cb0006c0e44001b038f0006c1f34001b))))
def a12 : List (Nat × Nat) := [(6,0x800088040011), (7,0x19c0c904f8138044010), (36,0x3f819c08603f016809c022), (38,0x2000e106d83601a009f), (41,0x5f819c0c904f82000fe07302700b804401e), (43,0x3a11bb41cc0e003301800b4056), (45,0x67032813e08604001fc0e607103501680a004f017008803c004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x580628001614e60005805d80f62000300330000c0014000300010006c1f2c001b07cd0006c0e44001b03950006c0e3c001b016d0006c05bc001b016b0006c25b4001b0a910006c0134001b000d0009c0bf40027036b0009c0dbc002703f10009c1a9400270b5f0009c004c0043001f0010c00ec004307c10010c109c004304230010c108400430b690010c0154004306ab0010c282c0043082b0010c1cfc00430b0f0010c18e4004304430010c1044004301bd0010c146c0043051f0010c10e4004301a50010c14c4004304290010c2e2c004304bd045d4007e15e6001f81788007e16be001f81b58007e0f96001f83e68007e02d6001f85488007e02da001f85498007e02de001f81c78007e072a001f81578007e040a001f85388007e0cba001f83558007e0a0e001f84158007e0e7e001f85878007e0c72001f84dd8007e0f82001f80de8007e0a36001f828f8007e0872001f80d28007e0082001f82138007e0852001f85728007e055a001f80768007e013a002a8009c00340027036f0009c2a9c002706a50009c0dac002703670009c0014002700330009c0004002707cb0009c0e440027038f0009c1f340027016b0009c2a440027004d0009c05bc0027095f0009c072c0027096d0009c05b400270a930009c004c003f007b000fc00ec003f0433000fc1a44003f07c1000fc1fec003f0427000fc0264003f0423000fc1084003f001f0010c128c004301850010c2f44004308330010c2d3c00430b530010c10a400430ae50010c0734004304430010c11fc004300ef0010c0074004304ff0010c211c0043005d0010c033400430a450010c18540ef9001f80008007e0066001f83e68007e0f96001f80b68007e02d6001f80b78007e12da001f80068007e06de001f80098007e0076001f83e08007e084e001f85488007e1526001f80028007e003e002182148008612ea002180108011e0f86004782d68011e0cca0047825b82d92004300330010c0004004307cd0010c1f2c0043016d0010c2a4c0043000d0010c0e4c0043038f0010c05ac0043016f0010c25b40043036f0010c004c0043003b0010c1f040043001f0010c10a400430bcd0010c2b940043047d0010c001400430a910010c257c0043097f0010c25d4004309830010c25c4004301a50010c2d7c004304390010c2e2c004303910010c013400430aa70010c01ec004304330010c1fec004300b90010c13a4004304270010c108c004304210010c0264004306a50010c0dac004303670010c0bf4004302f70010c072c004303950010c070c004304f10010c0084008f04550023c115c008f0a6b0023c1e04008f002b0023c1bac008f04430023c16dc008f052f0023c040c008f07d90023c2184008f09470023c011c1031002b818c800ae063a002b8208800ae0c62002b807c821aa004300330010c0004004307cd0010c1f2c0043016d0010c2a4c0043000d0010c0e4c0043038f0010c05ac0043016f0010c25b40043036f0010c004c0043003b0010c1f040043001f0010c10a400430bcd0010c2b940043047d0010c001400430a910010c257c0043097f0010c25d4004309830010c25c4004301a50010c0e440043004d0010c2a9c0043007b0010c10cc004307fb0010c2d7c004304390010c02e4004304270010c108c004304210010c0264004306a50010c0c640043031d0010c159c004300c70010c032c004306310010c1bac004304430010c14bc0b7d001f80028007e0066001f80008007e0f96001f81c88007e071e001f83e68007e02d6001f85488007e009a001f80068007e06de001f85538007e0026001f803d8007e0866001f83fd8007e16be001f821c8007e09d2001f804c8007e15e6001f818e8007e0386001f800e8007e032a09508009c003400270af30009c0bc40027036b0009c0c74002700050009c00cc002700010009c1f2c002703910009c0e3c002707cd0009c05ac00270a910009c01340027016f0009c257c002701cb0009c05b400270a930009c289c002702af0009c29c40027065d0009c0d5c0027035b0009c1f040027009f0009c007c002704a30009c061400270bd10009c20cc0027019d0009c2d3c00270b530009c10a400270ae50009c1cc40027095d0009c098c0027047f0009c1894002701db0009c0f1c002700130010c0334004300c70010c032c004307750010c2464004306f30010c143c004304bf0010c0a8400430a3501564007e0002001f80028007e0066001f83e58007e0722001f81c78007e0f9a001f80b58007e1522001f80268007e001a001f81578007e15e6001f81788007e0cba001f804f8007e0396001f85138007e06b6001f81ae8007e06ae001f80d48007e16be001f80b68007e1526001f821c8007e129e001f809c8007e0196001f800f8008615ca0021823e800860042002b8076811ca004300010010c0014004300330010c1f2c004303910010c0e3c004307cd0010c05ac00430a910010c01340043000d0010c0abc004304e90010c0dac00430a710010c1f04004301cb0010c289c0043035b0010c0d740043016f0010c257c0043016d0010c2a4c0043097f0010c0aa4004304f90010c260c004309750010c25c400430bcf0010c0a84004305ad0010c26d4004302ad0010c076c004304f103cf4007e0f96001f83e68007e02d6001f85798007e05e2001f832e8007e1522001f80b68007e1526001f80b78007e0c7e001f82868007e037a001f828e8007e0082001f81508007e055a001f800a8007e093204048006c0014001b00330006c0004001b07cb0006c0e44001b038f0006c1f34001b016b0006c2a44001b004d0006c072c001b016d0006c2a4c001b016f0006c0e54001b000d000fc003c003f007f000fc01ec003f007d000fc2f54003f0613000fc2ad4003f06ab000fc141c003f0671000fc282c003f073f000fc2c3c003f09bb000fc155c003f051b000fc147c003f0041000fc26c4003f09df000fc190c003f0bc3000fc1f0c003f09e7000fc103c003f04bf000fc30dc0871) (ReplayFast.packedGroup 3 0x4e30002c1384000b000d0002c2a4c000b09750002c0644000b072f0002c267c000b09a30002c2624000b0beb0002c00140027016b0009c280c0027095d0009c2a44002707590009c0f240e9d00058000800160f8e000580068001614aa0005800281fca001b04e50006c1384001b076d0006c0f14001b03c10006c26840ad10005852a800160cc6000583e080016084e00058211800160372000580008001609ae000583f48001609be00058005800160f92000583e3800160352000582738001609ca000582718001609c2000580f280016038e000580b9800161526000584ba8001603220005839780016034e000584d1800161312000585f5800160d4e0005845180016016a0005829b800161442))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c90010c1f1c004301c70010c05cc00430a930010c075c004306610010c0bc400430b210010c2fb4004304390010c28ac004300bb0010c0c1c004303030010c188c0043003703bf4004e0c860013852a8004e08520013811b8004e143e0013853881f02000b00010002c135c000b04df0002c2954000b07c90002c1f1c000b04e70002c1394000b) (ReplayFast.packedGroup 0 0x4309910010c29540043))))
def a13 : List (Nat × Nat) := [(0,0x200020), (2,0x3f81e20af04f02180c205002700b4040011), (6,0x101073831c15e086), (9,0x57021809c02e), (15,0x38019c0c904f8138046010), (16,0x1fc0d706402180c205002700c004402000f804401c004), (21,0x17e015807f03881b80a004d01d80c004600c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69820f801a6014600698076801a60d16006985f0801a6081e0069826c801a60ada00698184801a60fd2006982f5801a6080e006981a8801a60652006981a9801a6024a00698347801a601b60069808a81eaa00cb00210032c295400cb000b0032c018c00cb096d0032c071400cb07c90032c1f1c00cb00010032c139c00cb04e50032c138c00cb04e10032c079400cb000d0032c2a4c00cb01d70032c25d400cb00470032c0e4400cb016b0032c2a4400cb09c90032c015400cb01cb0032c19d400cb047d0032c028400cb00430032c198400cb00490032c288c00cb09650032c2fac00cb09bf0032c136400cb02f10032c13ac00cb075b0032c100c00cb09a30032c1f8400cb07e30032c1fa400cb01cf0032c00c400cb072f0032c287c00cb0aa70032c046400cb01db0032c1a1c00cb078f0032c04ec07d1004785498011e03ae004784b68011e0f92004781968011e038a0047852a8011e0f8e004780d48011e0002004782738011e1322004783318011e085a0047832a8011e0fe6004783e08011e082a004783358011e084e004782f88011e0fc60047824d8011e0846004781788011e154e0047857e8011e0146004785f08011e09b2004784278011e0fd2004785118011e008e006583538019600220a048031c1f2400c7032d0031c295400c707c70031c000400c704e10031c079400c7047b0031c137c00c704db0031c135c00c706690031c2f8400c707e90031c126c00c7009f0031c127c00c7040d0031c105400c705f10031c1f8400c702f10031c2c8400c704390031c107400c704eb0031c02ec00c7004d0031c190c00c700130031c287c00c700190031c29c400c707c10031c109c00c704230031c171400c7041f0031c1a2c00c7040f0031c15b400c703090031c0c1c00c706230031c246c00c708c90031c018400c704c70031c135400c705eb0031c11ac00c707c50031c104c00c703a90031c0eac00c700310031c058c07c5004d852a801360f92004d81968013609be004d85f080136013e004d820680136082a004d82f88013605e2004d826b80136038a004d83e38013609ce004d82728013609c6004d827080136001a004d85498013603ae004d84ba801360322004d839780136133e004d84d1801361312004d85f580136009a006380218018e02d60b1c8026c2a4c009b09a50026c1fcc009b096f0026c0e840e250021852a800860f92002183e3800860352002180008008609ca00218270800860042004d80d0801361452004d81c380136071a004d80ba8013602ee004d85dc80136176a004d85db801361526004d8178801360f82004d80eb801360b92004d859080136163a004d8213801360852004d821c8013607ae004d821180136097a004d8386801360b8a004d823180136083e004d80198013615fa004d8076801361462004d851780136006e004d8541821e2006704e10019c1394006707c70019c0e34006703870019c1f24006701770019c2a4c006705c90019c05bc00670a550019c139c006701e50019c11ec006704df0019c136c0cad0021852a800860f92002183e3800860002002182738008609c6002182708008612da0021800580086004200338026800ce0c8600338009800ce0032003380198018e0386006380b68018e02d6006385498018e1522006384e48018e03ae006380e58018e0cea006380248018e12ca006385f58018e12fa006380768018e034a006384d48018e1632006382378018e08060063802e8018e107e00308019c11fc0067096d0019c2954006707c90019c1f1c006700010019c0794006709910019c198c006700330031c1f0400c701730031c109c00c70a910031c197400c704230031c072c00c702f10031c171400c700490031c2bf400c7041f0031c03b400c7005f0031c1e2c00c7032f0031c10b400c704150031c1f8400c70be50031c1a2c00c7056d02074017e08fe005f800c8017e01ee005f80798017e01f6005f834f81dfa009b00210026c2954009b000b0026c25b4009b07c90026c1f1c009b00010026c139c009b04e30026c0034009b0a930026c075c009b00330026c070c009b016b0026c2a44009b09c90026c072c009b00550026c19d4009b004d002fc259400bf0beb002fc25f416310055852a8015605e60055858e8015605e20bb88026c2954009b000b0026c2a44009b01cb0026c0124009b04eb0026c1f1c009b000d0026c2a4c009b097f0026c25d4009b096d0026c139c009b04e50026c138c009b04e10026c0794009b06750026c288c009b09650026c2fac009b04030026c268c009b00310026c1cbc009b01db0026c0f3c009b074f0026c073c009b07590026c1364009b07e90026c0464009b08890026c04ec0f1d00338549800ce03ae0033852a800ce0f9200338000800ce09ca00338271800ce03ca003384d7800ce0fe600338335800ce0742003380e3800ce0936003380198013607ce004d831a8013603d2004d85e28013606f2004d81ba8013601e6078a8019c264400670a550019c1984006700330026c0bc4009b043905904011e093e0047852a8011e0352004781f38011e03d200478072823f2006704eb0019c264400670a550019c1f24006707c70019c1984006702f10019c2fb400670a1f0019c28ac0067056f0019c0c1c006703030019c01e40067077f0019c2d44006700370019c030408c10021852a800860016002184b6800860f92002183e3800860002002182738008609c60021826f800860cd2002185f080086000a0021832180086002600218010800ce02da003380b5800ce152600338548800ce0eb2003384bf800ce0cea00338511800ce12ca003385f5800ce0e9e003381e78281a004300190010c126c00430be10010c2954004307c90010c0004004301e50010c2644004306630010c1f04004304270010c108c004305c50010c107c004300210019c2a44006707f30019c1974006701cb0019c0eec006702f10019c0124006700bb0019c241400670be70019c10b40067068b0019c1f840829) (ReplayFast.packedGroup 4 0x8614aa002183e4800860f8e002180d4800860002002182728008609c2002180f2800860042004781968011e008e006380d08018e1452006380b78018e070e006381c68018e02ea006380bb8018e0066006385dc8018e176a006385db8018e085a006385488018e1526006381788018e0f820063820a8018e0396006380eb8018e0b92006385908018e17760063857e8018e163a006382138018e0852006381778018e0872006380518018e0846006383868018e097a006380768018e1436006382e28018e08c60063826e8018e083e0063832c8018e0bd6006382ba8018e06ba0063848e81e7a008f00210023c0714008f0a550023c1f24008f07c70023c0004008f04e70023c138c008f096d0023c002c008f00630023c0194008f06430023c011c00d303910034c05b400d3016b0034c010c00d30a930034c1c9c00d30a910034c136400d3097f0034c19d400d30a230034c259400d30beb0034c1d6c00d309a90034c25f400d303b70034c25540e690047852a8011e0016004780328011e00260047800c8011e09760047823f8011e0c86004780108011e00c6004783e48011e065a004783e38011e0002004780f28011e0cc6004782168011e008e006983e0801a6082a006980e9801a602e600698213801a60be2006983f0801a60fc600698548801a6084600698178801a6154e006980e5801a60b8a0069857e801a60092))
def a14 : List (Nat × Nat) := [(16,0x1fc09e0270088040011), (25,0x4041fc0f1048021c09c022), (38,0x8083c415e0860288138044011), (42,0xd60350138044005), (47,0xafc171037014005e02000f8044014004)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d83e3801360352004d837480136081e004d8456801360ada004d803c80136006e004d85a6828ba008704e70021c138c008709610021c259417d500358253800d6094a00358273800d609ca00358271800d609c200358006800d61526003583f9800d61326003580c9800d612ea003581d0800d60fce003581d4800d60e5e00358391800d61346003584c4800d60792003585f5800d60e26096e8010c2954004307c90010c1f1c004300010010c139c004304e10010c0084006b09ed001ac25b4006b0065001ac2a44006b01cb001ac0124006b00350021c0714008700430026c013400a303910028c05b400a309c90028c2a4c00a300a30028c075c00a30be10028c015400a30585033a401360002004d80108013614aa004d82738013609c2004d84f6801360f8e004d8032801361522004d80e5801360092004d801a801360086004d83e480136065a004d80e28013612be004d80d48013609ca004d82718013603ca004d823d801361322004d861a8013617c6004d8331801360fe6004d8216801360cba004d8321801360026004d83e080136078a004d81de80136082a004d81788013608fe004d825e80136084e004d83f08013615fa004d8211801360146004d8076801360b8a004d83538013617c2004d820f80136152a004d826c8013612ae004d83458013607ee004d844e801360fd2004d83ad80136081e004d838680136028e004d82968013602a2004d8184801361296004d83e2801360bc2004d824981f4a008707c90021c0cb4008707c70021c2954008704e70021c1384008709ed0021c019400870a910021c072c008701a90021c138c008704df0021c135c008706690021c013400870be10021c1fa4008701b90021c126c008706430021c004c0087009f0021c010c00a3065d0028c103400a30c350028c198c00a307f30028c0bc400a304150028c282400a307c10028c0eec00a30b210028c1f8400a307e30028c109c00a30aa70028c108c00a305c50028c1a9c00a3041f0028c018c00a3068b0028c1a2400a3040f0028c0ca400a3056d0306400d614aa00358000800d609ce00358270800d60042003584f6800d60f8e00358032800d61522003580e5800d60092003584af800d612da003583e4800d609c60035801a8014600a2005383218014e00260053825e8014e00a6006980e1801a602da006984e4801a615260069833a801a601da006980eb801a60082006985f5801a612fa00698018801a6034a0069858c801a600d2006b8035801b6176e006d83f0801b61792006d84df801b60202086a8029c295400a700010029c139c00a704e10029c008400a709ed0029c014400a700130029c11fc00a706430029c00d400a707c70029c019400a70a910029c072c00a700490029c1f2400a701e50029c264400a707f30029c197400a702f10029c2bf400a700ed0029c014c00db07e10036c172c00db042d0036c0cc400db032f0036c1e2c00db00f30036c1dfc00db01a70036c30bc00db01cf0036c2a5400db0be905f04014e14aa005383318014e0f82005382138014e0846005382e28014e083e005380008014e09ce005382708014e0042005384f68014e0f8e005380328014e1522005380e58014e0092005380288014e00260053801a8014e13220053832e8014e05e20053857e8014e01da005383218014e0f92005383458014e17ca005382b68103a00a300350028c295400a300010028c139c00a304e10028c008400a309ed0028c1f1c00a300650028c2a4400a301cb0028c012400a3095f0028c25b400a307c90028c06a400a304e50028c138c00a301e50028c260c00a3000d0028c2f8c00a309b90028c2a4c00a301c30028c014400a709c90029c0ed400a701d70029c010400a709750029c015400a700310029c1cbc00a706750029c13c400a701db0029c1bac00a70b190029c014c00db034d0036c0d0400db03470036c1f8400db02470036c182400db09bf0036c1a4400db086b0036c0dec00db013b03cf4014e0002005382708014e00420053852a8014e09ce005384f68014e1306005382728014e0f8e005380068014e1526005384ba8014e0e5e005380ed8014e00ca005385488014e12be005384dc8014e076a005384b88014e034a005380eb8014e00aa0053801a8014e0352005385f18014e13920053823e8014e00a2005380e18014e17be005385f08014e0376005380e58014e0092005380d88014e0f92005382cd8014e03ca0053850f8014e14e2005383e08014e084e005382118014e0b8a0053820f8014e0d16005383748014e0c66005383c08014e06e2005380628014e0256005385358014e00a60b12801ac2954006b0001001ac139c006b04e1001ac0084006b09ed001ac1f1c006b0065001ac2a44006b01cb001ac0124006b095f001ac25b4006b07c9001ac138c006b04db001ac135c006b0669001ac1fa4006b0047001ac190c006b0013001ac00d400db016d0036c2a4c00db06750036c12f400db01d70036c010400db0beb0036c00c400db01a50036c268c00db01190036c30bc00db01cf0036c01a400db006b0036c2ee400db0bb70036c0d3400db02470036c2f2400db01350036c2b5c05e1006b824d801ae060a006b8184801ae07e6006b802e811aa00d3040f0034c1c3400d3087b0034c0c2400d3005d02354019607be006581d5826f2006b0a55001ac19a4006b0001001ac138c006b04e7001ac1384006b0021001ac27b4006b0c35001ac198c006b07c1001ac109c006b0423001ac1a9c006b0011001ac1714006b041f001ac2644006b07c7001ac011c006b0013001ac190c006b049b001ac135c006b07e9001ac137c006b0be1001ac1f24006b0a91001ac1974006b01cb001ac0bc4006b0049001ac2c84006b0063001ac2fb4006b068b001ac103c006b087b001ac15b4006b0079001ac00d414d90063824f8018e022a006380278018e01c2006382ef8018e024607b28023c1394008f04e10023c260c008f000d0023c2a4c008f01910023c25d40e5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3983e4800e603ca0039801c8010e0742004380e38010e02e6004385498010e03ae004383308010e05e20043857e8010e17da0043850f8010e0d16004385158010e0dd20043803c8010e1106004382c182d4200730001001cc1f1c00730a55001cc0084007304a1001cc1294007301a9001cc1cac00730035001cc004c00730019001cc12ec0073047f001cc198c007307c1001cc109c00730423001cc17140073041f001cc264400730be1001cc129c007307e9001cc2a44007307f3001cc1974007301cb001cc074c007302f1001cc2bf400730043001cc1a9c0073052d001cc02d40073004d001cc1a2c00730b5d001cc00e40b9d004d8000801360042004d82528013617c2004d852a801360f92) (ReplayFast.packedGroup 2 0x6614aa001980058006600020019801080066094a00198250800660f8e001980d4800660e560019801a800660e5200198321800660002001983e38006614aa00198010800660942001982528006603520019839580066006a0019800980066003200398331800e60f8200398213800e60846003982e2800e6083e003984c8800e617c2))))
def a15 : List (Nat × Nat) := [(12,0x32013c0860270088040011), (16,0xfe0270088040011), (26,0x8083fc1a00ce064031c15e086), (35,0x2020f106382bc13e086), (50,0x10106b831c13e086)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x210018c00c400730089001cc117c00730465001cc026400730409001cc301400730617001cc1f040073041b001cc109c00730aef001cc10a40073057d001cc2c84007306dd001cc108c007307fd001cc107400730463001cc1a9c007300390026c1af4009b095b03e1400c6000200318548800c60d0200318272800c60032003182e9800c60cce003184b4800c6134e00318010800c612e6003180ec800c609c2003180bd800c60eda003184ca800c609420031826f800c60062004d800e80136009a005181788014600a2005382d28014e0dbe005382158014e0882005383e08014e1146005382138104200a300010028c006400a3004d0028c0bc400a304df0028c128400a309950028c05ec00a30a910028c139400a304e10028c174c00a3076d0028c1a0400a306670028c076400a309730028c269c00a309690028c008400a300310028c007400a3047f0028c190c00a303c50028c0eec00a301cb0028c020c00a305d70028c05e400a309910028c135c00a301a90028c014c00a3041b0028c014400c701ad0031c256c00c700630034c2abc00d300690035c0a1c00d7025f0035c02d40aa100698000801a609420069826b801a6155e0069826d801a615620069800e801a609be006980f2801a616aa006982d0801a6006e00698064801a613fe006982cf801a60ace00698429801a60ef600698138801a6014e04568031c006400c7001d0031c11fc00c700010031c139c00c704e10031c03c400c700550031c2c5c00c705ef0031c17a400c705ff0031c23d408810055805c8015601e20055823f801560b420055801b8015601920055809682e3200a300190028c007400a3047f0028c000400a300210028c190c00a301cb0028c135c00a304db0028c128400a301a90028c138400a301e50028c11ec00a309710028c1d3c00a30051002ac1c8400ab01e3002ac059400ab0ab1002ac2abc00ab0765002ac018c00ab0287002ac0a2c00ab04c1002a4018e0002006382508018e09ae006385578018e09b6006385588018e08fe0063826f8018e0032006380d48018e03ca006385aa8018e09760063802a8018e04d2006382968018e016a0063842d8018e024e07b0802ac17c400ab0001002ac139c00ab01e5002ac127c00ab00550031c108c00c704270031c1f0400c705f50031c164c00c7093d0031c131c00c703ef0031c1f64111d0055824f801560b8a0055831580156024209ca8029c10bc00a704330029c164c00a707c10029c109c00a704230029c104400a705c50029c118c00a706a70029c28cc00a7041f0029c1a2c11ed004d826f801360942004d84ca8013602f6004d85488013609ca004d8270801360ba6004d83b6801360d02004d83338013603b2004d84b980136134e004d84b4801360042004d801880136003a004d823f801360396004d80bc8013609ae004d826d8013609ce004d80f2801361642004d836e801360872004d820e8013601e2004d80268014e00a2005380d68014e12b6005380218014e162e005382f78014e0bd2005382ff8014e11ea04408028c25c400a3074f0028c06dc00a301e30028c217400a301310443401360942004d8590801360872004d80788013609b6004d820e8013609ae004d836e80136003a004d823f801361522004d83408013609ca004d82e9801360cce004d84b480136134e004d80108013612e6004d81e28013609c2004d80bd801360eda004d81dd801360396004d8041801360bae004d80bc80136132a004d826f8013603ca004d801c80136035a004d84ad801360086004d81428013604ba004d847a817a2008704bd0021c03c40087001d0021c11fc00870b550021c208400870a010021c244c0087012d0021c23e400870aa70021c0464008706d303e1400e6097a00398078800e609c2003980f2800e608f6003984b8800e60e9e003980db800e60e42003980f1800e602ca0039842e800e60eca00398098800e60c92003983d1800e6021202888018c190c006301a90018c184400630b810018c181c006304290018c006c00630b550018c108c006304110018c1a9c006308a30018c0044006305370018c28cc006300590018c168c006308970018c17cc006301b70018c256c12e1002182738008609c6002184b281d1200330603000cc0004003304e7000cc1394003304e1000cc07940033047b000cc1f1c003307c9000cc295400330021000cc1284003304a5000cc129c003304a9000cc1fa4003300190018c068400630a290018c05bc006303870018c27b4006303850018c0e2c0063038d0018c05d4006301770018c2ee400630bb70018c2ed40063070f0018c2a4c0063071f0018c0bc4006304190018c1f04006306730018c1724006307430018c2c8400630bbb0018c2bf4006304270018c2f0c006304250018c1074006300a30018c108c0063070d0018c1234006305c50018c118c00630a490018c24dc006304bb0018c02ac006300c50018c03cc006307cf0018c1df40063011f041d4006614aa0019800080066004200198253800660fd20019825480066094a00198250800660f8e001980d48006609ce001982718006603ca001985f0800660072001984c8800660cc600198395800660032003183e0800c6006a00318588800c600ca0031861a800c6084e00318321800c60026003184cf800c6134600318548800c60fe60031832e800c608460031823f800c6030a003181e1800c6078200318178800c60d4e003184fa800c60e4600318590800c615fa00318296800c6016a003180188010e03c6004381d88010e083a0043825f8010e12de004380ec8010e0f62004380938010e0252004383ee8010e0146004380008010e03ca004383be8010e0226078c801cc25b4007304a7001cc128400730a55001cc1f24007307c7001cc139c007304e3001cc05b40073016b001cc2a4c00730a91001cc075c0073097f001cc067400730055001cc19d400730a23001cc259400730beb001cc25f400730b4f001cc26a400730955001cc067c0e69) (ReplayFast.packedGroup 3 0x39830b800e60072004d8178801360836004d8532801360192085e801cc17cc00730499001cc145400730001001cc1284007304df001cc2d54007304d7001cc136c007301e5001cc2c84007306dd001cc10e400730119001cc00e4009b04190026c217c009b01390026c032c009b054d0026c16a415ad003982f9800e60a2a003983e0800e60b26003980e3800e6074200398000800e603ca00398218800e616e2003985128230a006300190018c020c006305d70018c05e40063017b0018c2654006306810018c0004006304d70018c136c006304a10018c137c006304e50018c1384006301e50018c2a44006305d30018c0eec0063076d0018c0f14006306670018c25cc006309690018c269c0063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d833980136009a005182f780146050a005181168014604a20051820f801460d1608d48026c04c4009b00010026c1284009b04df0026c0794009b0b550026c163c009b08730026c015c082d003980e3800e6000200398250800e609be003980f2800e60c22003985c0800e60c0e00398214800e60036003985aa800e60822003983e0800e60856) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4d82738013603ca004d823d801360872004d820e8013601e2004d825e8013610ba004d802e80136019a004d8098801360efe004d84a1801360a9a004d80d180136154e) (ReplayFast.packedGroup 0 0x1360032004d800e8013608fe004d80008013609b6004d82508013609be))))))
def a16 : List (Nat × Nat) := [(12,0x270088040011), (16,0x2020dc06d8274118086), (24,0x1e20d6067832018e09e0430088040011), (28,0x1e20d706782e815c0ac04f01a80b804f01700a8040011), (33,0x1fc0f1070033c1900ba056021810007f03e81e40b404f017807c034011), (38,0x76b07883981b40d8056027812c05c02b014008c02f0150088040011), (42,0xddc0fe03f818409e02f010007c034011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7170014c1f9400530b810014c16ec005307010014c26a40053098d0014c06cc005301cf0014c0ebc005306730014c1da400530bf30014c25bc005307050014c0764005300290028c018c00a300990028c017400a3005101784018e0002006382738018e09c2006380f28018e162e006382f78018e0b8e006385988018e087a006383268018e000e0a7a802ec000400bb04e5002ec2d1c00bb04e1002ec29a400bb07e5002ec2bb400bb0aeb002ec006400bb001b002ec014c00bb0039002ec131400bb0515053e4014e0be2005380008014e03ca005383e08014e0be6005382fa8014e0b260053849e8014e11d20053821a8014e0192088e8028c1c1400a300010028c138c00a307e50028c135c00a304db0028c1bf400a3047b0028c1c0400a307690028c2e0400a30a9b0028c128400a304e70028c138400a301e50028c2c8400a306dd0028c10e400a3041d0028c013400a30b170028c17bc00a305e90028c108c00a306e70028c10f400a304410028c13c400a306050028c02d40cd9004d83f2801360032004d80008013603ca004d800d8013609d6004d801c801360be6004d82fa801360906004d808c801360212004d8263801360fbe07a0801cc0004007304e7001cc07940073047b001cc109c00730549001cc108c00730411001cc1094007304d3001cc1244007305c5001cc1f3c126d00298000800a609ae0029826d800a60dfa00298270800a609ca00298534800a615d6002985a3800a60fca002985c0800a60d060029854d800a60e5e002984c6800a6005a002984ca800a615ce002980e7800a6135200298271800a6152200298273800a617e60029826f800a60e1e0029838b800a608f6002980d4800a615da002982dd800a60ce600298382800a600520039801c8106a00530a910014c0064005300010014c139c005301e50014c10bc005304330014c164c005307c10014c1f14005304270014c171c005305490014c1314005300290026c1044009b001b0026c132c009b04d3048d400e600020039826f800e6083200398270800e60d0600398272800e6153600398397800e6135200398271800e6152200398273800e6131a003985f9800e609b600398387800e614d20039838b800e608f6003980d4800e615da003982dd800e60ce600398016800e6132a00398573800e6039e00398575800e61702003985a3800e609ae00398250800e60032003980f2800e60afa00398590800e60dba003983fe800e6083a0039801c80136162e004d81428013604ba004d82f480136045a004d8305801360506004d8128801360dce004d80088013609e2004d83858235a007305f1001cc0004007301e5001cc006c007304eb001cc00c40073042b001cc164c0073093d001cc1adc00730435001cc0c84007308cd001cc2a9c00730107001cc2db4007306af001cc04b40f3d00318000800c603ca003183e2800c60f8600318263800c6021200318241800c60232003183ef81e82005b00010016c135c005b04db0016c1284005b04df0016c0064005b04e50016c1384005b01e50016c00c4005b01c70016c05c4005b0a930016c26ac005b06430016c00b400730089001cc117c00730465001cc026400730409001cc301400730419001cc185c007306b7001cc1f040073041b001cc2a9c00730427001cc2bbc00730429001cc15f400730b21001cc1b7400730423001cc1ff40073041d001cc171400730463001cc12f40073041f001cc24740073066f001cc21cc00730117002b400b60002002d826d800b60062002d80b8800b60d02002d854d800b61526002d84d2800b613fa002d8388800b609c6002d8272800b6135e002d8270800b61356002d81d2800b60756002d80e3800b60742002d800c800b60106002d82eb800b6132a002d826b800b60942002d826f800b603ca002d801c800b60e26002d84fc800b612de002d84e7800b6034a002d84c5800b603c6002d83f8800b60e72002d8016801360a7a004d801b80136018a004d80958013600a2004d80268014e15fe005384438014e0b4e0053821c8014e1642005381788014e0862005382c98014e0f82005382138014e0846005382318014e0d4e005385aa8216a009b004d020d401460002005182508014609be005182178014608ce005182c9801460f820051821380146084600518231801460d4e005185aa822a2009b057d0026c2c84009b07fd0026c1074009b04bd0026c21f4009b04010026c1e84009b00bd0026c2a9c009b01050026c015c082d002d80da800b60002002d8250800b609be002d800c800b609ce002d8270800b608f6002d8308800b61702002d8214800b61662002d800d800b616aa002d82e2800b60d4e002d83c1800b6006e002d80168013616b6004d82b8801360bea004d81ff8013602c6004d80b0801360bee004d833980136087a004d80118300200730001001cc1394007304e1001cc00c400730171001cc2a4c007309ab001cc190c007309a5001cc138c007309af001cc075c007303a5001cc0eac007301c7001cc0e8400730019001cc05ec00730083001cc265400730681001cc135c007304a1001cc137c0073096d001cc079400730961001cc27040073096f001cc1fc4007301cd001cc273c007301b7001cc00e4009b047f0026c0074009b004d0028c2c8400a302f10028c014400a7041b0029c014c00bb0463002ec17a400bb0423002ec17fc00bb04bf002ec109c00bb07c1002ec10ac00bb0593002ec169400bb09e7002ec10c400bb060b002ec2b2c00bb0471002ec0334184d005385908014e05e20053800e8014e08fe005380008014e09ae005382508014e09be005380f28014e16aa0053825d8014e10be005380648014e018a005380668014e01a60053830e8014e14ca005383bf8014e10ba005383c28014e05fe005382138014e155e005385658014e0822005385598014e093e005382d5827c200a300010028c138400a305990028c119c00a30a3f0028c2acc00a300bf0028c12ec00a30acb0028c163c0f09) (ReplayFast.packedGroup 3 0x6385bc8018e0ae20063829b8018e0be6006380d58018e035a006383b38018e0bea006382088018e12f60063839c8018e02c60702802ec13ac00bb0429002ec1f0400bb0593002ec190c00bb0001002ec139400bb01e5002ec106400bb02c3002ec08e400bb02c7002ec10d400bb068b002ec2a9c00bb0107002ec103c00bb06af002ec1e7c00bb012d052f4014609ce005182718014612c2005184b282fca005300010014c136c005304df0014c1c3c00530a910014c00b4005309950014c1a0400530a9b0014c135c005306fd0014c0064005301a90014c139c005304e50014c138c005304e10014c11ec005306830014c29a400530aeb0014c2bb40053072f0014c18bc00530b470014c2b9c0053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d8211801760d4e005d82e280176083e005d8000801760942005d826f801760032005d83088017616aa005d800d801760852005d83218017609ae005d826d8017609ce005d82718017609c2005d823d801761642005d836e801760872005d820e8017609d6005d802e8018e10b6006380648018e018a006385ad8018e0b46006383118018e1042) (ReplayFast.packedGroup 0 0x1760c0e))))
def a17 : List (Nat × Nat) := [(20,0x3c41ac0cf06402bc13c0860170088040011), (22,0xf1067832018e09e0430088040011), (24,0xce40ba05b01fc0fa07902780f8060020), (28,0x18801e80d805902b015009604a014007c030011008002200e), (38,0xf406c02e816c0ac054025812807f03e81e40a0030011008003e011), (40,0x10106d832013a086), (41,0x37718841ac0c805d02d80c205e028008003e00e), (46,0xe060f106c035819e0ae04f027010c0500170088040011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11820f80046088200118213800460022004f83e08013e0b26004f86028013e17f2004f83148013e0a6e004f8027801d602560075859a821f200df04e50037c138c00df09730037c260400df07550037c25bc00df09a10037c0ebc15cd002f8000800be0942002f826f800be0032002f85aa800be000e002f8590800be0872002f825e800be01e2002f826d800be083a002f826b800be0dba002f8548800be00a2002f80e5800be0e1e002f800e800be08fe002f84c8800be09c6002f80f2800be005e006f84ad801be13ee006f8549801be00d6006f804c801be0086006f8213801be00da006f82ff801be093e006f8484801be0bea006f8038801be0cee006f830e801be1846006f80d5801ba00e304a10038c137c00e30b550038c03c400e30a9b0038c135c00e304db0038c139400e304e10038c079400e3012d0038c23e400e30b35043e401be0002006f8250801be09be006f800c801be16aa006f821c801be097a006f8078801be09b6006f820e801be09ca006f8270801be08f6006f8037801c6030e007180ae801c60ea6007183b1801c602c606fe8037c006400df00990037c007400df047f0037c180c00df01a90037c000400df04e70037c079400df047b0037c16ec00df06010037c19cc00df0a810037c123400df043f0037c2dd40a69006d800c801b60132006d8353801b60052006d8296801b610b6006d805a801b6018e05ce8035c2a4c00d701d30035c000400d704a10035c137c00d700190035c2d5400d70b210035c10e400d704bd0035c03c400d704db0035c107400d704d70035c1b7400d70a910035c072c00d701bb0035c190c00d7001d0035c11fc00d701e50035c106400d7006b0036c102400db0c050036c1f0400db04270036c108c00db05c50036c107c00db091d0036c19bc00db08b90036c045400db010705ed401ae0be2006b825e801ae0032006b8078801ae0002006b8548801ae00a2006b800e801ae0086006b8213801ae0f82006b8215801ae0b26006b849e801ae0b4a006b835b801ae086a006b8190801ae0052006b8553801ae020e006b82ff801ae0d12006b845c801ae026207ba8021c00640087001d0021c108c008704110021c1a9c008708a30014400be0002002f8250800be09be002f800c800be16aa002f8590800be0872002f8078800be09b6002f820e800be09ae002f836e800be00a2002f80e5800be003a002f80f2800be0086002f818a800be00c6002f8353800be0052002f8017801ae180a07c28031c12f400c704230031c17fc00c704270031c17cc00c701190493400a6037600298321800a60b8a00298542800a6083e002983458103a000f00010003c135c000f04db0003c1284000f04df0003c0064000f01e50003c00a4000f03a10003c001c00c706430031c184400c706070031c10a400c7001b0031c2d5400c704230031c1f0400c705c50031c10ac00c705930031c301400c7041f0031c185c00c700690031c018c00d702f10035c106c00d705f10035c169400d704310035c24f400d7068b0035c103c00d700030035c2a3400d700c50035c1dec00d705a70035c029c154900698340801a61536006980ee801a609ca00698271801a6091e006985c0801a6084a006984d7801a6138a0a928031c000400c704db0031c2c8400c7041d0031c128400c704390031c135c00c706dd0031c181c00c704230031c171400c7041f0031c006400c704df0031c10a400c707c10031c301400c705930031c2d5400c7001b0031c190c00c700390031c013400c704190031c0b0c00c702390031c0b1c00c705f10031c10c400c7068b0031c2a9c00c7093d0031c045c00c7040f0031c1abc00c700030031c192400c7012b03bf40136129e004d82b3801360b4e004d8053801360bda093c801cc00640073001b001cc0324007300c5001cc2d6c00730623001cc0bfc0efd000780148001e038e000780168001e132a0007854d8001e00020007826b8001e09b60007837e8001e0352000782738001e09ca000782718001e09c2000780f28001e08f6000783418001e14d2000785758001e15da000783178001e168e000785738001e0fca000785c08001e0b76000783808001e0366000781d18001e074e000783398001e0ed2000780268001e0072000782318001e0bde000782118001e16620007821e8001e084e000780038018e0c9a0a7a801cc0bc400730001001cc139c0073047b001cc06a4007304e1001cc2bb4007305bb001cc19cc007304e3001cc139400730b47001cc29a4007307e5001cc135c007304db001cc1bf400730aeb001cc1c0400730769001cc196c007304df001cc00640073001b001cc018c0073041b001cc026400730069001cc00e400d704c50035c145414f90069800c801a60036006982f8801a60c06006983e0801a614ca0069849e801a6006e006985d4801a6172e0a488031c006400c7001b0031c10bc00c706170031c164c00c704090031c1f0400c707c50031c13140071004d80008013609c6004d83f28013609ae004d826d801360dfa004d823d801360e02004d83b4801360cb6004d85c0801360942004d82708013603ca004d8590801360872004d80268018e08c6006382f78018e0bd2006382788018e16620063821e8018e000e0a7a802ec000400bb01e5002ec0a3400bb0291002ec0a2400bb0aa7002ec1abc1211004d80008013609b6004d859080136083a004d8250801360872004d826b801360dba004d837e8013609be004d800c80136009a005d827580176180a00308014c0004005304db0014c1284005304df0014c0064005301a90014c1394005301e50014c2a440053070f0014c00a400bb0643002ec184400bb0607002ec10a400bb001b002ec2d5400bb0423002ec1f0400bb05c5002ec10ac00bb0593002ec301400bb041f002ec185c00bb0051002ec1a9c00bb005d0031c0bc400c7041b0031c17c400c705a50031c10d400c7093d0031c1a2c00c7088f0031c103c00c700c90031c031400c70a5f0031c144411f5) (ReplayFast.packedGroup 3 0x4380008010e09420043826f8010e0032004385aa8010e0af6004383fe8010e0b26004385658010e0f82004382138010a005f04bb0017c0004005f04a10017c137c005f00190017c2d54005f02f10017c0074005f047f0017c0794005f00f10017c010c005f04270017c01c4005f07c10017c1874005f042b0017c164c005f06170017c10d4005f0901020d4004600020011834080046132a00118016800461522001180378004600a200118003800460376001183218004600320011800e8004615360011826b8004609b6001182508004609be001180d48004609ce001182728004609c2001180f28004616420011821c8004601e20011825e80046005e0011858b800460bde00118211800460bfe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f826d800be0e1e002f800e800be08fe002f826b800be0c06002f8273800be03ca002f823d800be005e004385578010e008600758027801d6084e007583e0801d60b260075849e801d6086a00758447801d6117a00758064801d60efe0075830e801d616fe007580d1801d6035606728027c108c009f04110027c1a9c009f05370027c031410b5) (ReplayFast.packedGroup 1 0x2f8003800be0976002f8000800be0942002f826f800be0032002f85aa800be0022002f8178800be0be2002f8340800be132a002f8016800be1522002f8037800be00a2))))
def a18 : List (Nat × Nat) := [(3,0xf1067832013c0860170088040011), (8,0xe060f106b033c19009e0430088040011), (20,0x174010c06e02f014005e022010007c024011), (23,0x3c41ac0cf064027810c050011008003e011), (28,0x16107f02b810c07f02f014006002e011008003e011), (38,0x6730b0036819007f03e81e40c205e028013c040011), (39,0xbf00ac04e01f40c205e028013c02200e), (46,0xe060e005b02780fe079030017809e03e01e00c004001e), (49,0x17441fc0ba05602000fe07d02f013c05e00e), (52,0x5f808083c419e0c804300c405c011), (53,0x70307883a81ac0c805602180c002f011008003e011), (54,0x2e8027010c07d03701840bc02f011008003e011), (55,0x101078836c1a00ca064031815a086), (56,0x2fc847c2020f106782780fe04f01800bc03e00e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d820880076000e001d8321800760852001d811c800760f82001d8345800760b26001d84ef80076081e001d821a800761092001d801380076006e06228008c0004002304df0008c1064002305f10008c128400230b210008c10e4002300190008c006c002300030008c135c002304e70008c1384002301e50008c2a44002309d90008c071c00230011000ec2bac003b0429000ec0b0c003b02c7000ec1f04003b0aa7000ec164c003b09df000ec1abc003b0431000ec155c003b08cf000ec25f4003b09db02f94004609be0011820c800460be20011826b800460dba001182be8004608220011800380046085200118163800460f82001182c98004613be001182188004610920011856480046002a0011804280046016208628003c1a04000f0a9b0003c135c000f04e50003c1384000f06830003c29a4000f0aed0003c26ac000f062f0003c1c64000f09530003c0efc13f9000380008000e09ce000382708000e132a000380018001e15420007834a8001e185e0b228001c0004000704d70001c1284000704df0001c0064000701e50001c001c000701bb0001c11fc0007001d0001c190c000700110001c0e840007002f0001c118c000704230001c109c000707c10001c10ac000705930001c3014000706170001c01f4000702f10001c106c000705f10001c1694000704310001c24f40007060b0001c103c00070003003fc2a3400ff00c5003fc04ac00ff05a7003fc11c400ff0361057f401f60032007d8000801f609be007d8017801f608c6007d8211801f6084e007d83e0801f6180a007d82c9801f60022007d81d0801f6000e007d800e801f608fe007d854d801f609ae007d826d801f60942007d8272801f609c2007d80f2801f61642007d836e801f60872007d820e801f601e2007d825e801f617f2007d803e801fe009a007f8066801fe0272007f842e801fe0a9a007f82ee801fe06fe007f855381b5200fb0019003ec118c00fb0423003ec109c00fb07c1003ec164c00fb0bf9003ec301400fb01bb003ec190c00fb001d003ec11fc00fb0001003ec079400fb0419003ec08b400fb05f1003ec10c400fb060b003ec24f400fb0117003ec103c00fb087d003ec000c00fb012b03bf400be0022002f81d0800be000e002f823f800be132a002f8340800be1536002f8000800be09ae002f826d800be0942002f826f800be03ba002f800c800be09ca002f8271800be03ca002f85aa800be0976002f8017801f605e2007d8021801f600ea007d803d801f60872007d8558801f6155e007d803f801f60f82007d8213801f600fa008184b980206135e008184c0802060eaa008184b7802061526008184bd80206039a008184e2802060f860081842f80206084a0081824180206091a07d8803fc17c400ff04bb003fc007400ff047f003fc000400ff01e5003fc10ac00ff0593003fc24f400ff09e7003fc10c400ff0905003fc176c00ff0acb003fc169c00ff00c90495401f60002007d826d801f60942007d8558801f60872007d826f801f60032007d85aa801f60376007d8321801f6003a007d823f801f60846007d8208801f60b8a007d820f801f600fa007f8565801fe0052007f8542801fe1766007f801b801fe0192007f829e801fe172a077e803ec000400fb01e5003ec2acc00fb09e7003ec0d3400fb042d003ec1a2c00fb00a7003ec250400fb00c503bd401ee0032007b8078801ee00aa007b818a801ee16d6007b8014801ee0862007b8211801ee0b26007b83e08109a00eb0019003ac000400eb04df003ac010c00eb04a1003ac2d5400eb041b003ac10bc00eb09e3003ac164c00eb07c1003ac109c00eb0423003ac00a400eb00f1003ac1ff41595002f8000800be0942002f826f800be0032002f85aa800be0022002f80e3800be000e002f800e800be08fe002f84ca800be0d02002f8272800be09c6002f80f2800be1642002f821c800be00f2002f8017801d600ea007b84b9801ee1302007b83aa801ee12de007b80db801ee039a007b842e801ee019a085e803cc006400f30001003cc128400f30b21003cc10e400f300f1003cc136c00f3041d003cc135c00f306dd003cc12ec00f304df003cc2d5400f301bb003cc190c00f3001d003cc11fc00f301e5003cc026400f30409003cc301400f307c1003cc109c00f30423003cc171400f3041f003cc19bc00f3091d003cc045c00f30115003cc21cc17b500758003801d6003200758000801d6094200758590801d6087200758078801d609b60075820e801d609ae0075836e801d609760075826f801d616aa00758008801d607420075800e801d608fe0075854d801d609ca00758270801d603ca00758017801d600de00758213801d600e2007583e0801d60cee00758026801d6005200758066801d60272007582ff801d60f760075859a8177200df00190037c03c400df04bb0037c007400df047f0037c000400df01e50037c108c00df04110037c00a400df049f0037c0c5400df03130037c2ecc00df05350037c237c00df00c90037c0444129d002f8003800be0032002f8000800be0942002f8590800be0872002f8078800be09ae002f836e800be09be002f85aa800be0022002f81d0800be003a002f823f800be03ca002f820c800be0be2002f8016800be0052002f8211800be084e002f8038800be0f82002f82d0800be0b26002f849e800be0862002f808b800be06c6002f848b821f2005b00f10016c0004005b01e50016c0c54005b034d0016c0c4c005b0bb30016c19ec005b024b0016c237c005b0aa70016c0184125d0011800c80046000e0011800e80046005a001184ca800460d02001180008004609be001182738004609c2001180f2800461522001180288004600de00118008800be05e2002f82f8800be0086002f8017801d6162e007582f7801d60846007582ff801d6088200758213801d60a6e007583e0801d6018a00758215801d60b260075849e801d60c2e0075821a801d6111e041a8021c0264008704090021c106c0c2d) (ReplayFast.packedGroup 3 0x4390017c135c005f06dd0017c137c005f00190017c2d54005f0b810017c001c005f00390017c10a4005f05970017c159c005f05a70017c210c005f07c10017c183413bd001d8270800760c0e001d856d8001a002300010008c137c002304190008c128400230b210008c10e4002304eb0008c136c0023041d0008c006400230b550008c006c002300030008c1384002301e50008c108c002305c50008c107c00230011000ec0e84003b001d0017c2bac005f06430017c10a4005f02c30017c08e4005f02c70017c1f04005f068b0017c2a9c005f05930017c103c005f06af0017c10d4005f00270017c041c005f06230017c04b40f3d001d826f800760832001d82f8800760942001d85aa800760036))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x423003ec006400fb001b003ec000400fb04e7003ec11ec00fb01c7003ec00dc00fb00c9003ec031400fb0b5b003ec188c00fb0859003ec06ac00fb0023003ec109400fb05d9003ec050400fb017d0339400de0b2e003782b3800de0b4e003783068277a005f00010017c000c005f001d0017c0044005f04db0017c2c84005f041d0017c1284005f) (ReplayFast.packedGroup 0 0xfb0429003ec1f0400fb))))
def a19 : List (Nat × Nat) := [(1,0x3c419e0c80430088040011), (3,0x4041e20cf06482bc158086), (8,0x38197e01e20cf04301800a002e011008003e011), (14,0x17e42020f1067832410c02e), (22,0x70307001fc0fa06002f013c06002f010007c02600e), (23,0x1c0c1e20cf05602180a002e011008003e011), (27,0xce616006481f40c205e02b014009e020), (33,0x702070014409e011), (55,0xbf00ac04301fc0fa07903081780a002f011008003e011), (58,0x70207882180c002f011008003e011), (60,0xe060f106401580a202f011008003e011), (61,0x6ee07f036810c07f03081780a002f011008003e011), (62,0x2fc03f81ae0c905702180fe07d03081780a002e011008003e011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4390008c1074002304eb0008c0044002b047f000ac03c4002b00150016c0264005b04090016c03fc005b07c10016c109c005b04230016c1714005b041f0016c19bc005b091d0016c045c005b01150016c22e4005b08730016c041c17b500158000800560942001585908005608720015800c800560022001580788005608fe0015826d80056083a0015826b800560dba0015826f8005616aa0015800d80056000600158003800560c86001584b68005603ca0015800a800b6005a005980dc80166005e0059821180166084e00598038801660f820059833b8016600fe0059806280166019a0059809c8016611ce0059842e8016610fa0059837d801660892005981bf82042005f00190017c03c4005f047f0017c006c005f00010017c1384005f00290017c01b4005f07e10017c2864005f0bb30017c19ec005f09df0017c0184005f01e30017c0464005f085d0017c1f0c005f01b704e6400b6002a002d8000800b60942002d8590800b60872002d800c800b60022002d8078800b608fe002d826d800b6083a002d826b800b60dba002d826f800b616aa002d800d800b60006002d8003800b60c86002d84b6800b600de002d8213800b600e2002d83e0800b60b42002d833b800b600fe002d85b5800b60052002d8062800b6019a002d82ff800b60a6e002d8473800b6114e0b76800ac0004002b04a1000ac2c84002b0439000ac0064002b0011000ac03c4002b047f000ac13ac002b04db000ac1074002b04d7000ac1b74002b04df000ac2d54002b001b000ac000c002b01c3000ac1064002b002d000ac17c4002b0029000ac108c002b0427000ac01c4002b07c1000ac1684002b061d000ac10ac002b0593000ac277c002b01ad000ac1adc002b0aa7000ac0054005f05ff0017c008c005f03a10017c10d4005f01070017c0d7c005f08b90017c04ac005f01370017c29740a79002382f88008e0f82002384ef8008e00020023826b8008e09be002382738008e1522002384ec8008e038e002385328008e0aae002384be81622002b04a1000ac10e4002b00f1000ac137c002b0b55000ac2a6c002b04d7000ac136c002b04e5000ac1384002b01e5000ac127c002b0849000ac0054004700590011c04ac0047086f0011c1b5410f900118000800460006001180038004609be0011800c800460022002382148008e01fe07c08003c1384000f0aeb00034004600020011800180046003a0011821180046094200118590800460872001182758004609b60011820e8004609ae0011836e8004609be0011800c8004616aa0011800d8004609ca001182708004603ca0011823d800460022002380178008e15d6002382148008e0f820023803e8008e1522002380e58008e00fe002380648008e018a0023809c8008e16b6002383118008e0ae20023842c8008e10e6002380138008e0046008182fa80206084a0081834d802060bb2008180a0802060316008184ef802060bc2008183098020602ba0a92803fc210c006d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x158215800560b4a00158211800560b8a0015820f800560d1600158207800560be2001584ef800560b260015800c800560036001582cb8005600fa0015806480056086a001580138188a002300010008c1284002304df0008c006400230b550008c006c002300030008c001c002306430008c135c002304db0008c079400230b210008c1b740023) (ReplayFast.packedGroup 1 0xac0794002b0015000dc10dc00370aa5000dc279c00370ae3000dc232c003703ef000dc02b4003708e30310400560c8600158214800560f82))))
def a20 : List (Nat × Nat) := [(3,0x2020f1067832415e086), (8,0x703078833c13c086011008003e011), (10,0x1bb8d8a69b2fc04041fc0fc07c032415c08603f81840bc050027813405c022010007c02200e), (17,0xddc62108f03c41b40c9056826810c04f011008003e00e), (23,0xba00c904f02180fe07d03081780a002f011008003e011), (63,0xce616006481f40f206102f014009e020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s21 := by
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
  exact h21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1598 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1598 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1598 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1598 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1598 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1598 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1598 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1598 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1598 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1598 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1598 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1598 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1598 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1598 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1598 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1598 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1598 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1598 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1598 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1598 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1598 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1598 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1598 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1598 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1598 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1598 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1598 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1598 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1598 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1598 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 29, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1598 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<1949) : outRef i%2≠0 → outRef i/2<1598 ∧ newAt (outRef i/2)=i := by
  by_cases he0_15 : i<960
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<1949 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<1949 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<1949 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<1949 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<1949 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<1949 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<1949 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<1949 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<1949 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<1949 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<1949 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<1949 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<1949 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<1949 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<1949 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<1949 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<1949 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<1949 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<1949 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<1949 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<1949 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<1949 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<1949 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<1949 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 62, newAt (1536+i.val)<1949 → wantedMask (newAt (1536+i.val))=get4 s21 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1598) : newAt i<1949 → wantedMask (newAt i)=get4 s21 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
