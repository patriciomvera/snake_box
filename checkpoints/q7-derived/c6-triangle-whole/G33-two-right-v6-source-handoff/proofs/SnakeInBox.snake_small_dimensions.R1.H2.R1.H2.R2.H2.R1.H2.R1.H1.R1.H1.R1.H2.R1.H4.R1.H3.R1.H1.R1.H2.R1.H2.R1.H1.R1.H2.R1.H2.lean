import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xc04f623d5cf381d942840a2c28809082411fd424008fc7f31fc823d1fc41bd07841dd1e2876f3d54f453cd82d413882e40b682d609a44c509bc26c07ac232162c4c406cc4fa05f84f713d817a13501a006841a206901480ccc228089c32b0ca82230ab02a50a902a3084020d082c1d1 else 0x29986a42a586ad1a84a9b1aa85fc18145fb2948a5015a056715845662c24fad0e5c41c1058415292c418105ca8d2918a453da033928bc33b279c24828a09e02768f9f3e6cf823d9cf5b3cf4f9a3e04f6615cc57c15e8f803d944e81dd08f73df8f633d60f3922902ff1de03000c30306) else (if page < 3 then 0x258c964251c9492c489482534b143ee4fb33e98fa13e74f8f3e14f793da8f5e3d00aca23788da235c8d622e08b422d48c12a9c8b62308aa92f18844212ca59210484a295c8492958bc41ea07d72878a1c3ec8fa53e80f9c3e38f843da4f5d3d34f3f2b086d51b786db1b5c6d63d4cf33 else 0x33acd9f33a4d9d153854d1530cb935e4c983258c9535b43c50f343ca3420cde3370d063350cd133401f53228c873218fc13efcfbc3ea4fa43e78f923e20f6d3d80f432d189c627089c13ef8fbb3ea0fa33e44f873db0f5f3d08b3826ac9a726989942664b302660b2f2668bc93dac962)) else (if page < 6 then (if page < 5 then 0x3984c2d3968c053004bde2f74bda2f6ce3538d0b7b2dfcb7e2df4dc93b38ef13b34dbc36ecdba3bbcb272b3cacb2b30acd355cd543548ec42a00e9427e0986262093f2430e492230895224088e37c883420c4d1033c8cf033bc7bf1f08dec3284c9e37b467719e067b19e45d933b4da1 else 0x47c11404280fc03c40e803740ca02e40a63a309d931ecc753198c4f3124c32305cbe32e90b892d50b432cd0b252c64ad8273c9b7266c966253891b23ec8ee231084c1fec7941bb06af181c59915a850513744200cf82b609241e70674c6f31b4c6c3c84e763134e6e39b4ef7310cc3d) else (if page < 7 then 0x1eac7a11e707971d707431ce87341c6c66d19a866719906591944645190463c18b4628188c5d317405cc17145c016e45b716d05af16a4548151853b14d852f14b0527148c51f14444bc12ac4a1126448811f446511203bd0ea83a20e203830df43750d983600d64351050813f04dc12a else (if page < 8 then 0x8ac229089820e0828191060417305940e002b0092023c46905e016602acff13fc0fec3140c223078b6e2dacb632bc4a7e29f0a7a29e4a6b299098125f497325b096a24e4937247c907241490223f48fc21fc87a21b48662188859214c82a20a0825209081a205080820108001ee87b0 else 0x333cca33270c9a3250c913238c8c3224c8f23e8c1f1fe8a381fe4a372f1c7f82f14bc31e409f527d07911d44bc82ed8bb314049f227c09ef1370aee2b90ae212d84a42c4c4a32bb4ae10acca4a28aca2907c41e5078c9e127789dc04841172934a151cb07131c3048a112843c10ec234)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xb243172514a0f2ed401d3b2c0930cf4e773760e4313ec6d81b7001a27c4e4105142513034d3534c0a8e34cce5c35900323388d2e3c30aa52a5c82e20b4af53c289a13b78d0437a8f093c1cf053c20f063c10da8369cef23698ef03bb8d843a60e973a58ee22884ebd3a90cec3358cd3 else 0x3fd4fef28089413f988a33f947c83f90fe33f88fe13114b832e10a852a1898e244c8383f9c01c0098ec22a28042280cafb2dcc9a20c1cc830a802a20a7c30a011803026e42dd35d8d3726f40330c2cd23059cdd201101b61b280432a48f0e2a4c75f236c7612c00a9d3a1803d011c38a) else (if page < 12 then 0xa241682a7027b2210028139c2d71b685d72114a8c1088aae185cc042ffc2db3be02870a34a910980c0907d8426016400810c800601f007b005c014003800c1f8c7e81f947e91f904ed13bc4ec0a702990a5029307f41fc080c50d17705de15405520d0843a3064c1a2ea0ba931ccc64 else (if page < 13 then 0x3bf4f223bf8f23265c919245455d246055e1a5855f155055815688a822b06942294db036ccd4236b4e303714b8036bcdc1351ce313cb0f2d39a0eff3718f241b0483f20f883c15707d01f447cb1f38b863118c65263cb87304440a0f984040fd840d3744e623770e5e397ce451a308be else 0x31c40a93468e2d3474d4a1ab00bc36405ef17d45f720d4dfc3804e513cacd4b23988e43534e0038785e117b06e51b986e71bacdfd3864d4c38b89441a5c9cd1ba08e736c8e46387ce203628d8b34fcd45376cddd304cb853710dc33778e4739e099025186992e20de13920e793a2cefc))) else (if page < 16 then (if page < 15 then 0x1af86bf2c5419a3504c841ac48ea32a0c56318c8a9094816b31446f52fc8aab00d8ec615e4c7f19c802c09500450aec9a426fc3091edc07129600703b60a5a38cc258389cc0809f0ef32ff8c5b234c708236404e0a4424e356002a318464e2aa030d0fb86c02d1c24a27386840f7c848 else 0x6b05f9022802932a400117687e011fc68515b82e7211c83015bcd393490d741b3420928481b50f104c30c482de33146a530942e80bc82f30fe4ed12c34d022284e0b220ce1a1d809b83fc82e61d784e3086c56532c455313843fa1aa4570061c1ab1b7419c0170d6b324ca1801a803b) else (if page < 17 then 0x16889a34bc70934d0d6232000fd1fc07ed1e047ec31f8428022428e0f1c4100cb8e372730cff022ca9f1aa0c1520bc5a136607cd1bb86f00b14377230c68e283873c0b107202218c743160cf607dc0af0df03d602344680fec3d71a3490f09fcd401074d89237c46a1ddc78e1de4467 else (if page < 18 then 0x2634fee1858adb1a006443574d6636204ce3578b1c359cb3a2c7c2180bd02f023b041a34042df26a4bfd39740f31f307c4158069f272c6062c309c31b2c4c21a9cb351a1827939c42e50664c900a303c934b469b366cdcd26a867f0adc316115c0ce1b4856b216c6d41850d322a04609 else 0x3fd827e1ae005b297460f0b60ccd01581e82970082085002728ecce40888f0b137cd4835a86c3107c8e5356867506dc63626f00882f90d3e18546121a0804b1844d16015c055290c6741a04610356406410846ed12b48a21c287c720dc7962dc8940)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xbec8330b4ce6c2770b08316467c0abcc4a1aa0c0e336002520dcf023348c9c334c6d834c4bf52b58eab20a40702078682017880720046852f94c4d079c01a000068d20682261a309da09d8d9520fc08f187cc8401248961a188112b0c68b1bec54c38dccd938d07211d88a8a1a3c840 else 0x4005001400500140050011aa500140050014004af7400500140050014005001400432f302cc0833bd00110702d1400484640048674004e661ff900140048ef1a49001400468e4005001106c7d606a87d5400481040049c940046f5093100101087ff152c56b13683c52ca0605047c5e0) else (if page < 3 then 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014004d3340050014005001400500140050011809001296d001400500140050014005001400500140050014005001400500140050011819001400500140050014005001 else 0x4005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050011b9d001078d001400500140050014005001400500140050014005001400500140050014005001400500140050014005001)) else (if page < 6 then (if page < 5 then 0x400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050011a7500140050014005001 else 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001) else (if page < 7 then 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001 else (if page < 8 then 0x34bd0014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001 else 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001 else 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001) else (if page < 12 then 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001 else (if page < 13 then 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001 else 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001))) else (if page < 16 then (if page < 15 then 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001 else 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001) else (if page < 17 then 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001 else (if page < 18 then 0x40050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001 else 0x4005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x9702b80dc03e01780a804c00e96847e5a11d968446580ac03600f006002d0150092580ac03600c005a02a0120032580ac03600f006002d0150032580ac03600f006002d0120033580ec05600bd602f015802f580ec05e02bec05e02b005eb01680ac017ac07602d015eb01780b4057780b405600bec05e02d015ca015006801c00c00520260046901c80a4013c80a404a009d2039014809f501680a404b1f08ec7c2331f088c7813c03e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e01600747813c05e01f007c03401600747013803c010007403401400647013805c01e008003a01a00a47013805c01e008003a01a00647013805c01e008003a01400646813405a01d00700360120057601f00d802fb00f80740371804c016007002000c80580291804c016007002000c80580115c06e01f00bd700f805c00f5c06e01900bd700f806402ff00c805c00fa807403201588024006002000880380180088802400a002000880380180088802400a003000880380180088802400a0030010004401800887023809c02e008003c0140069e02f00f803e7807c01e00bbc03e00f005cf00f804401f7807c02200ff804401e00b9a02d00e8036680b402200d9a01d0088036d00e804401b3403a00d005cd0088034017d008803401748064022009,0xfb80f540f3e0f280f120eae0e4a0de60d820d540d260cf80ccb0c9d0c6f0c410c140be70b830b550b280afa0acd0ab70aa10a8b0a2709c3095f08fb0897083307cf076b070706a30676064905e505810553052504f704c9049d0470040c03a8034402e0027c024e022001f301c50198016c013e011000e200b500870059002d0000) else (0x2bc0de03f01800be05a02b013bf817c09e01ffe05f02b813ff81840be01fc205f027807ff81840be04fc205f02d807fe817409a01dfa06102e80770817409a01dfa06102e8137081740b604df206102c8067c81640ae019b20570248067081640ae019f206102c815ea214ba803400c00510270130090010e206102880478814409a011c20510268047881840a204de205102780470814409e011e2061028813f8814409e04dc205102781369e11fcf027811c01f9e05f027812f3c0a204f007e7814409e047d604f025802f5813c09a04bc7033812408f5c09e049023d042774109bd0425b4108fd0423b41088cec26f3b096cec23f3a05d00f807803b01900a80353a05d01e807c03c01d80c80353a05d01e807c03c01d80a803537096cdc23f3605b01d807c03801b809802dd4072035012f603701a80ce5e12d97847e5e11d978447881bc06202f9702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e,0xc3e0bda0bac0b7e0b500b220af40ac60a980a6a0a3c0a0e09e009b209840956092808fa08e408800852082407f607c8079a076c073e071006e206cc069d066e063f061005e205b4058505570541052b051504ff04e904d304bd04a70491042d03c90365034f033902d502a7027a0264024e0238022201f40190012c00c800640000)) else (if page < 3 then (0xf207703480e7c81dc0ea039ee06702b80dff81dc0ae037fe077033815fc81dc0ae037fe07903b80dff81e40ee057b88586e214fb88506e213bb884dee212fb884b6e2129b8847ee211db88446e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3f81bc09e02fde06702780bf781ac09e02ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813ff81c40de06bfa06d02680b7e81c40da02dfa0710368137681ac09a02dfa06d03580b7e81b40d604de206d03580b7881b40d604dfa07103681aed00e803c01a40cc06402400a3c81c40d2029f20710348127881a40ce049b0853ec2141b084eec2137b084bec212db0847ec211db08466c2111b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020af846ebe10f,0xbe00bb20b840b560b280afa0acc0a9e0a700a5a0a440a2e0a180a0209ec09d609c009aa0994097e091a08b6085207ee078a075c072e070006d206a406760648061a05ec05be059005620534050604d804aa047c044e03ea03bc038e0360034a0334031e030802f202dc02c602b0029a0284022001bc015800f40090002c00160000) else (0xdb04f826c117b60bb04e826f6c13a09b045ed827c13a09bd805c028013209604a0063601700a004c8258110018d805c0280132094044006364132095044d0827c132097b704f825c10f6e09904b821e7c132097043da8274132095b0050024411c08c0440043401600a00488238118010d0058028012208e044004344142091046d7827c11e08baf048823c1175a09d0488236b413a08d045d6824411a08b9d0488234117940aa04d023811808b005548264112087a9048822410f32091044821efe17dbf85c6fe161bf8506fe13bbf84defe12fbf84b6fe11fbf8476fe111bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85c6fa161be8506fa13bbe84befa12dbe847efa11dbe8446f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3d81ac0b603bfe07b03580eff81ec0d605bfa07b03580efe81ec0d605bfe07d03d80eff81f40f606bbc847fc81d40d2039,0xc640c350c060bd70ba80b520afc0aa60a770a480a1909ea09bb098c093608e0088a085b082c07fd07ce079f0770074106eb06bc068d065e06480632061c060605f005da05c405ae05980582056c050804a4044003dc03c603b0039a0384036e03580342032c031602b2024e01ea01860158012a00fc00ce00a000720044002e0000))) else (if page < 6 then (if page < 5 then (0x3e41ee0d905cfc03dc1e40e606b02d80edfe0f907b82de000f107703b01d00b00387883b81d80e806802c00e1fc0f007783a81cc0ce0377f03c01de0ea07302b80dde00ef075039819c0ae0377f03bc1d40e606702b80ddfe0ef06782bfc41de0cf057f083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c0340140060df06d833c13ffe0df06d833ffc1c20df06df0837c1b60cffd070837413bfa0dd06d8277841ba0db04efe83841ba0dbfa06f03701b60ca04d016bc01c00d10670330190050e006883381980c80480143c01a20ce0660320120050f007003441980c80480143c41c20d1048f8834419e091e1068833c123e20e1068833fb81bc0d0067832811c04edf068833c18fae0c7043811ef81780bb05902a813403afa05f02f01760aa04d00ebd817c0b805b82c814c036f405e02e016a0a404a00d2ec16e0b5059df02c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805ddc0be05782a814c08e0177782bc1560a7ec05e02c015a0aa05200b3b01780b0056829011802cbd05682ac11b760af055822eec15a0ab045d782b415608be805802a414c0a404400a3a01700b00548290110028b105782a414f6e0af053821ebc1520a7043db82bc1520a7be050027c134096047007b7814009f04d025811c01ede05f028013e096047007b7817c09f04d025811c01edc05e028013a09a04600736c17609b045ed82ec13e09b,0x10f210c3106d103e0fe70f910f3b0ee50e8f0e390e0a0ddb0d850d2e0cd70c800c510c220bf30bc40b950b660b370b080ab20a5c0a0609b0095a092b08fc08cd089e0848081907ea0794073e06e806920663060d05b70561050b04dc04860430040103d203a30374031e02c80299026a023b020c01b60160010a00b4005e002f0000) else (0xe5067013800bca0ba01d00179416c036002f282b805c005e505600b000bca0a801400179413c01e002f28270038005e504c006000bca09000800178e0c6e3811a02081ff03ffe81f7ec0f7f2079f703bf881c7bc0dfca065e1030ef817f740bbb605bd902ceb815f440a37e03fbd01edd80eee40736e037b501ad980cec40635e02fad016d580ae9c04f420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e0078003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83ec1ee0ef8003f41f40f40760370179fc0fc07d83c81d40ba03d7f83ec1b60bbfd07d836c177fe0fd07d836e000f907b03d01d00d803c4001f20f40740360170078,0x87c084d081e07ef07c0079107620733070406d506a60690067a0664064f063a0625061005fb05e605d105bc05a70592057d05680553053e0529051404ff04ea04d504c004ab04960481046c04570442042d0418040303ee03d903c403af039a03850370035b03460331031c02c5026e021701e80191013b010c00dd00ae00570000)) else (if page < 7 then (0xe506702a009c028e505b02a006c028e505702a005c028e505602a0058028fe07281f8047ca0ce027008f9417403a011f282d806c023e505600b0047fc0e504f01f803df80e504f01f003df00e504f01e003dca09e039807b941c009e030007b9413c05500f7282e813c03a00f7282d813c03600f7282d013c03400f7282b013c02c00f7282a013c02800f72827804601efe07282700fc01cfc07282700f801ce504e01cc039ca0e004e0180039ca09c02a80739417409c01d00739416c09c01b00739415c09c01700739415809c01600739413802300e7f039413007e00c7e039413007c00c72838013006000c7282600aa018e505d0260074018e505b026006c018e5057026005c018e50560260058018e50540260050018e504f026003c018fc07281f0027ca0e0030004f9419c04e009f282e8074013e505700b8027ca0ac016004f9413c01e009f28260030013fc07282400f8010e507002400c0010e50480154021ca0ae04800b8021ca0ac04800b0021ca0a804800a0021ca09001180439413c09000f00439413809000e00439413009000c0043941200130087f03940fc005fc07281f000bca073002f283800c0005,0xd940d580d1c0ce00ca40c750c460c170be80bb90b7d0b410b050ad60a9a0a6b0a2f09f309b7097b093f091008d408980869082d07fe07c20786074a070e06df06a30667062b05fc05c005840548050c04d0049404650436040703d803a9037a034b031c02e002a40275023901fd01c101920156011a00de00af00800051002f0000) else (if page < 8 then (0x9600f005d600f005ec01e00bd8034017e00d005c7013801e3805c00f1c01e0078e009003ca005a8017400b20058c0273003d801e6005e2c703e046efd6069dfe07e03940fc07cfe07281f80e7f00e503c01cff81ca0e003f0183f01ca0e003e0183941c00730307e03940f8055fe07283380fc04efc07283380f804ef807283380f004ee506701cc09dca0e0067018009dca0ce02a813bf01ca0ba03e00eb9417407301d72838017406001d7282e80aa03ae506702e809c03afe07282d80fc036fc07282d80f8036e505d02d8074036fe07282d00fc034fc07282d00f8034e507002d00c0034e505d02d0074034e505b02d006c034fc07282b80f802ee505701cc05dca0e0057018005dca0ae02a80bb9419c0ae02700bb941740ae01d00bb9416c0ae01b00bbf81ca0ac03f00b3f01ca0ac03e00b3e01ca0ac03c00b3941580730167283801580600167282b00aa02ce505d02b007402ce505b02b006c02ce505702b005c02cfc07282a00f8028e507002a00c0028,0xbac0b8b0b6b0b4c0b2d0b0f0aee0acd0aac0a8b0a780a660a550a440a310a1f0a0e09fc09e409cc09b409780949091a08de08a208730844080807cc07900761072506f606ba068b064f062005e405a8056c053004f404b8047c0440040403c80399035d032e02f202b6027a023e020201c60197015b012c00f000b40078003c0000) else (0x11e08d045e3829c10f8e097043d3825c10f8e08f043cb823c10f8e089043d3822410f2e089043c5821f980cfd81cfd81ac057ec0d604bde06b015ef035812fd81bc0d7b40d602bf606d035ef03681af3811c04fdc0ce047de067023e9033809f5808f981af9819f5819eb811c02fdc0ae047be057023d902b811ea8057a8156e8156c81579804eb804f9815ea804f98156b81568813401b740a204dba04d025d1026812e940ca02d013809804b0055902480264811c013a4092047b2049023d1024811ea801668016a8136a81273011d60239c0479804f6013b804ea013ac03600b,0x70906e706c506a30681065f063d061b05f905d705c205ae059a057905580537051604f504d404b3049204710450042f040e03fa03e603d203be039d037c035b033a0326031202fe02ea02d602c202ae029a0286027202510230020f01ee0197017601550134011300f200de00ca00b600a2008f007c006900560044003200200000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x220090024811c060020008803a5c0ae033811c07c030017803afc0fe04001fc0dc05702780f806fc70278127f81bc0cfc703901900b4054026004800e004e3835c19fe005de04f007c001fa0fa07a03b01790007083781b00d00504001e20ec0740340161fc08003f81b80c205e02b814007c02000bd8010006102f01600a0020b002000c205e02e01400415500140060026702b811fc41dc0e506802c34e039400b1002800c00400110070033c01ca070e506782bc12408fe5067824812208fd380e5030814409fca0cf04f824811f0007c83941b00b8e5070837c19e0929702b80e406e03200f807603701800bc0440120070013941600af0568244117ca0af049024411fb101cbc7033813f8e057027df807282f016008b0167282f01600ad04580b34e03940aba70ce60e5be03f010007d03d01c40b604d01e7f03e01ee0f2073035bb01600ad0550290119ca0a5f5072f68397a41cbe60e5eb072f38397ec1b609bdf06d826fec1be0dbdd06d826fec1ba0dbdf06e836f5c18e097f706b831f7c1ae0c7d906b831f6c1afd40ce066032c11404ae5066f28326ac13608bab046822e6c11a08b,0xd3e0cda0c760c050be20bc10b500b2d0b1c0afb0ab10a670a1d0993093c08e508b308920856083107da07b8077c0740070106c50688064c059a0551051504fd04da04b7046b042203fd03d80367031e02d502c002ab02960281026c02570242022001fe01dc01ba0198017601540132011000ee00d90090007b0066004400220000) else (0x3b51d0f761b1739833019004c02464805b00db2418871002b805d880bf37e0150028bf05d1ba05a9b50581b4c57fed60f803c70237683800c1bbc1c0060d6069b067013b4e833809d92017403ac400b401a5f805600b3391926aa021800c004aa808a00500138c0cee3013b2015009e04c024008802401100780134e0394098048d8a0fe07901f80c805a02b4001e40e106e034014009f0490182f80fc04001f40f405501e4b80dc03e01800bc04c00edb067832c190086cc056027011a08a0066602b013809004680333015809004682280192e03f813c07c03001780a801d55009e01f0078012aa04400a0030014808003a0110070012fc08003f81cc09e03e9e04001840bc05702800f804001f00c803bd817c0b805b829812da20cf047df810007f03d01d80ae03eaa814e03701780ae050027807c0360170070013c015c08003881b80d805001f00c005e02a0076f02f814009f04b023a20047018008002200c003c001c20dc06b831c14155009e01100780123005701c00d404001d00c8023f81c008003f81e80dc06102f01700b003e010554017804401e004ce60cc06401c40a204fe7c0ea07369c07281c40a204fe800ea073008f4e05c01e00cc06402000fa07903881b80a0030aa8023ddc6c502d015b7817c09f0007f83e81dc0de05f55409702b80dc03e01800bc05a0290070012aa013c05e00f0025a0240068010,0x100e0ff60fde0f9f0f7a0f620f3d0f250f000ee80ed00eb80ea00e7b0e490e240df20dcd0da80d830d5e0d460d140ce20ccc0cb60c3a0c080baf0b3e0ae70a900a540a0b09c20979091508d60856080c07820739071706c00626058f054604ef04a504660402036b032c02e002bb027c024a01b001980166014500fb006e002f0000)) else (if page < 12 then (0x5601b00b8050026812807803001680a801910028011c040011006001fb583e81e20cf04f81840be04f9601ac09a02f0168074019dc0be05782b411c08b01755403701780a002f010007c02200e00600132404d816c07601f00c804c016ba011e04f017804402000d005801d6003881840bc05c02800837013a09a04a02300397003881b80d806802800b6f814409f740aaa09e00f004a000e506782c00e004fba009e011007a000ee07282c00e10007283401600708f017807c02000f805801d0007e83e81ca0dc9601ac07803001680900192c035813407803001780b4019bc0a204f8003881b80a004901800a40400110064001dc0e506801c36c19e0aa04f823011600ae406a03301900b405602a0088025c80c805a02b01500980480090013901680ac054011004801400600252c0e405a02b0150025900a804c024008802400a0030012a206402a0130090004a581900a804c0240012d2022009002800c004a5808802400a003001236022009002800c00487808802400a00300125a0ea03d01b80d806b02500aafa0ea03d01b80d806b02500aa760ea03d01b80d806b02500aafe0ea03d01b80d806b02500aa5e0ea03d01b80d806b02500aac20d603b01780b0057023005afe0d603b01780b0057023005a3e0d603b01780b0057023005afa0cc03601700a004d0250032c20cc03601700a004d02500323a0cc03601700a004d0250032220cc03601700a004d02500323a08a02500a803400e006002e2208a02500a803400e006002e8208a02500a803400e006002ed4027013001c00c5a82bf827003969813801cb5057f04c0062d302600315f81240900090042bf1554124012ed474107901cba183c80e5d08e2e0ea07301a80cdd001d40e6035019bb583f80fddac1f807c,0x144f13c5136e130812b1125b11ce116810f5109e10550ffe0fdd0f9e0f540f220ee50ea80e510e140dbd0d590d380cbb0c7e0c280bb90b4a0adb0a910a2209d8098e094408fa08b008660802079e073a06d60672060e05aa054604e2047e041a03b6035202ee028a024b021901f401c2019d015e012c00fa00d50089004a00250000) else (if page < 13 then (0x10107c8386020f9078c041fa0e18083f41e37c07e02000fe07d03a01700777c07e02000fa07a03c81b006be4072035e406a019bc03e010007d03c81d80b0035e406e019fc06e01ff203900cc201d00cc201f00ce10108067f01d80bff80fc05ff80bc03fc406202fbd0568276f417609da104e82468413e09dbf05d82befc17609fe106f03601a00b103070828413bc20a104ff08284123fe0bf057c041fe0f98083fc1fbfe0bf05dc041fe0e1ff05f827e020ff078d0010003e01e00e0060020fa03d016fa03b016f101880b790148067901b80a7c80e4053880bc053c40620298103c8186040fa0798103f81f7e80f40770207d030c081f40e3880bc02308074023840420118403e011e2031008c0017c0bc05c02c01410105cdc8286f41737e0b9b9058e1010807fb585f81fc07603701840bc02f,0x9ad098a09670944092108bd08590838081807b40794077407530733071306f206d206b106910670064e062c060a05e805c605a4055b0539051704f504d304b0048d046b04480426040303ac038b036b034a032a030a02e902c902a8028602640242022101ff01dd01bd019d017c015c013b00f100db00c600b1009c008700660000) else (0xff07d03d81dc0de03f4401e00a80480080022005d0056827412208eff07883941600afee05f02bc14c09104777033c17c0af0550246fc07f03b01b80c205e00fc7007602000e806800b720b704cfa02d00efa03b00efd01e8077b01720ad0550290059620ad054dc82d4153f20b905bc041fa0f9b10568247d018f2031f10588247c41620a9f105882b6100f80770808403b880879010fa02181010d882bc153620af056d882bc123e20b1057fe03b01bfe03b00fc080fff010fe031bd05a8276f41637a0b5056de82ec15b4209d04cd0827c13342099048d0827c123620a1bd050c081fc0e302071030df82dc13f7e0af04fdf8286fc1637e0bdfe03f01dff01f80dff80fc03f0207f030c0414301058c0417b0105fc041e20e1,0x8d4088b083407f807bc0773072a06d30689066706470627060605bd059b057905570534051204ff04ec04ca04a80486046604450432041f040c03f703d503b30391036f034f032f031a030702f402d202bd029b027902570235021301f101dc01c701a501830161013f012a0115010000df00be009d007b0065004f003900230000)))) else (if page < 16 then (if page < 15 then (0xe003881840bc05802800f807803801800838010006102f01600a003e01e00e0060020e2e10007903a01cc0d805c01fc0ee057e3815c00fbc0cf05f027c134091e506b033810dc00d6067815809a0220105f8076029013a09103880c78e0cf043f4108003941b609d03e74107e03940f97e01ca0db06782f01740b0057027c13a09104580ec05ff808003e81e80d805c028013409402000880380192e08801fc0a004f017808002200e003f3f07f03f01e407e03e4e015809a02280039419e09103874238b83a81cc071037813ebf058413c092037017806002f010007c01c004ef068833fa083f01ca0ba03d01c40d806102e00f807803b015006b5816c09804b824810dbc0bb050027c12c08b00f55408801c40a004f01000440180048802400e2050010004401c00cb00092048013c03e0120078012e014005a01d00d004401d7c07e01f40f407103601700797e07f02000fe079033817807dfc07f03d01c40dc05e017809801dca0b005302200e6028bf057e07282bc1160710188013b597e02000f4076036c0da06b026df82bf03941600af04581c40620048003f41e80ec07083781b60d0ed65f808003d01d80db03881b409b00078839419e0af9e02f017007602000f807401c00c8003f41e80ec06d82b6000ff072838419e070fa07103701ac0a004d0180074019fe0fd07a03b01c20db80039419e0b00384001fa0f4076036c17807cb803c00f2071037019c0a0030d385a7072808ba085c01e40f004001c80dc06802800c2bf0240020004c9012c05e82740d80300178033601700a004d02500bc0400110070033c41dc0e80708246aa04400a002f0100044018004fd07d03d01d80dc03e7282840c005500f4001ca07f03981c00de04f9701fc0dc03001780a801d1c02a80b403a011fe04001fc0f406e02f00f80780380180082fc0fe03f81e80ec06e02f4000f8078030014808003201100700332402e816c03fde06782bc14009f04d007a3805c0168074028011fc04001f40e807103701a00b802d,0x1714168a16001580155d151414e5148f1436141313c7139512e1123d11bf11731144110710ae10140ff20f3e0ef50e9f0e2c0dc80d620d0d0ca90c450bd50b8c0b260ab30a4009dc0969092c08bc0872082807b90770073306dc0678064605c60594052e04b20476041003c7038b033402dd02a0021601bf0142011000ba00700000) else (0x17e02200dc0500274134050010004401c008b002000c205e028013403b55038e0cf02b8012bf044012007102780c004000e00600138e0d7043e2005d82b405d74013809200e4e80e603e01e00ec0559202740ba01780b4027ae0c705f028013e09a00f4001840b805502800f003a01aba011e04f017807602200e803ae00f004001f40e206e02800b7b015a0aa05202300591e02f013c05e02000f806bbc19e08fff077036c13e0960477f836c13e09d04b5800fa06102f014009a0208a036012807802f016806801c00c005e102881266010006102f014009203700c8058011a00cf066027c1380910470228110010ddc6c5009cb815c06e01d80bc05a00e8f015c07c02000f806401d9809c0480234115bb8d8a05f027807f771b140e7bb8d8a11e02f00f8076037010007c01dfc07f03881840bc057028013c07c01f00744410006102f015c0a003e00f803a000e206e028013c092030014807c023de0df067e102f815f701760a004e8268119760af05680bb941780b005682ab1c17c0b005782a810e02ebf00e505d82bc15bc0c1e4023bf03f80fe07a038817809e03ee807038f02780bc03b00f807401d5f8124023fe04001fc0ec06e02f008003e01a00b4780c205e01f00ec03e00e005d8010006102b814009e019e805c02c01520a40444e02000b803e01e00d406002000e80680333601f00dc06402600c805a2004f02480a403e011be05700fce807c03c01d808c0356106782000e407103701780ae054028008003e0078802400e2061018008002200e00458010006102f0154041c7033801ed3027010e01f00d8013701780a004e82681295e08f043f1c0ae049aa814e03701ac0bc057028013c05e02b00255409782780dc05e02b814009e03e010007c01c004,0x143513a8135113121292126f123d120b11c11175111f10bc10560ff20fa90f520f300ee70eab0e540dd70db60d390cbc0c970c400be90bad0b6e0b490ac90a3f09ce0951092f090e08c50896085a080407c507a0073c072406cd06a8062b05c705700527049d044603fc03db039102ec027b0231020e01c201790157013400a70000)) else (if page < 17 then (0x174038e092043019c024004c400ee06782f81600aa04900bb3c124091047dd02d3808b3c15e092047f902e81680b30494f8274136086ea07302b805c005ea05d02b81580ab0157502e815c0ab04500ab9816c0a8053821804dd40ba05602ac11402a92045021ae804b80fe06e01800bc04c012afc1c706782480ae0049602b00e206b01e00c005e02d00668024411c08c04400431002ec062011aa804f008803ffc1e20e5057dc00e206e036014007fc20cf058024411c08cafc1c7072838019e0920300013941c0071037818009f6003881840bc05c028007fb583d81ca0d804081c7941600ad04e82300595fc1ca0b004600b004401cf907283841337003c81c40d805001800a6aa8394158092016008aaa839415c092017008aaa04400a004d01800a40400110077282c415802c0140043a11c5c1ca07103780bf9404601fddc6c53581a6c09c0498003b81ca0de06d82f815807e03880f8047a702200e5048014006002f01680a40400110074b00fa07101800b4047dc0bb05802bc11c08b01772833c16008103ff4108003941b60bb03e7d036c17c0bc05d82bc117940bb055027412208e045802b94160091014006000bca0b805802601200280085802aa83941240900086ee362955038e0cf0024781fc0e503080f804001f009c4019e0c80540240112061014807c023a701ca09000872838012002100fe2007282f017009401a5701b807c03c01800bc05a0230067282c0152099048e9c07281c40a2011f807283641ac098d3817007282000e206e03400c26c0b601f00e006e026009df807282fc16c0ae014009afc039417e037017809efc04b81ca0bf05b01b806e030017809a3c05e01f008003e013,0x1375131c12b612871262123311f711c8118c114310fa10b1106810460fe00f940f230eda0ea80e760e470dfd0db40d4e0d050cae0c620c190bc00b910b3a0aee0aa20a2f09e6099a0978092c08a1080707bd0767072b06df0689062605dd0587053b04ef048b040d03db039f035302e302a70268022c01c6016f011600ca004a0000) else (if page < 18 then (0x62105d00eb771ac6d3827804401ed620d602b0153c81ac0cf05d828013e08e00f5d027807401ef206f833c13e092ff079037c19e092e106f03701ac0d006402801316809804a8248029e40e106f827c125c00d906b0320130058f206d0358125f80e006e833013805cf807003641ac0c802c5d01f40f406102f014007c03b018007c02200e005d7020007c03c01b80c005e02a014808001d1f04001fc0dc06b02780c005e01f00762005d81c40637007802000e206e036013c023c20cf05802bc12208c8f015c07c01f00c803af807d03d01d00e206c01e7c839419e0b00384001f20f607a03a01712c05601b00780300168017e010007903b01c40dc05802800e0060029bf00e805c02c014c08801458010006102f01400920198003f81e80dc06102f01700a004f00fc001c40dc06c03081780b005001ff6b0be03f00f406c0308077b585f82020fe07082000dc06b02f015fb585f81fc08003d01b80bc03eb002000c205e02b8140092020d62013bf02000fe07a037013c03f7e0be03f81f808003f81f40f406e03601780b9e40cf058827c13401e9602b00d803001680a803a00cff07e83941777409e03d017807c03c01d80c803e01d00771c09200791047821e580ac03600f007603001780b40195a0a004e824411c0880084f824812208fc90101077024811c03f00ffd02f81780bb055026bfc1f40f1067827ef808003e81cc0d803cde05f02dc13e09d047007aaa0440120050018008003a019008803ba815c07a03701b00d604a01d80c005e00e8e017007802000e804e3805c01e008003a005b001c40c205e02e013c0417408003f81f40c205e02800f807803b015008003a01ac9007d01e80bac008003c81840ae0500105d007903c41c20cf05f024804401ecf04f824811fdc0e106f033c194092048813b10036c19e0a004d00b804401e,0x152314fe14e614b41482141f13f013b41378131512d9129d1254122511dc119310ef10650fe70fb50f510f080ebe0e670e2b0de10d8a0d000ca70c500bd30b630b0a0a8a0a2409c009a8095108b90870080c07dd07530730070e069d0647061805bf0576053a04f0049a041a0390034602fc02a501f401c2016b00f800c900660000) else (0x76b31004e81e80ec072837019c0ad035813807c03c01700a80357e02580ac03600a804200cb0839419c06c028013805c020d625540e3815002e004b083941c00ce036014009d7401bc0a004e825811c086011007a3c05e017808003e0160077883941a00ce058028012208c045e9c0e384401ca0d706702400a0022010004800970072838419c06c028013809a00d0055c01ec0e507083781b00ce04e82440d806b028013ba11ac4aa81c7072815009a04b00272833814009d047022009c04d006802ebf03c01ca0db067023811008003e81b00cc06102f016009a04a0058013941ac0ce02701337815e09f04e82681174e03881ac0bc050027811801c00bd340e58c015c092029010006402dc20d006782bc1560a7048c9f001c40dc06102f012408e0300107410b803c80e407103701a00c2011c9007101d00c68413e09504979037819e0be04f827412408e00f6b108c035813005801c007c032008ae04f00b803dac42fc08003f81e80f206e030815007dac4aa81c70678150009d041e40ec06782fc0e40708003c81c20dc06782481237401fe0f206b033c13a02200f5d0079033c17c0a004d024811c02200f79036c19e0be050027c13a09200f70828404401e0080012d3836c19e0be050023811602200f79033c17c09f04b024812208ee506b833815802c011004800901072835c19c02200f0048009ae05a0270137c819e0be050027c134092047007a020f2067827c13409200f5d0079036c19e0be050023811602200f5a027012a092e503501980c80540260120044004aaa09e011007802569c1dc0be05782a811c02e014008b4d83f81e407e032004efc82b805d6a4045744150028ba20ac0165602a00580288003c81c20d006382f814009f04902280c188416c036,0x14471379132012bc1270121911a6114f10df10450fc70f220eaf0e320d4a0d0e0cc50c540c3c0be50b8f0b870b170aa40a720a4309d30960093108b10865080c07b5074f06cf065f061605a3054004dd0479044a03da0383030302d40264022501b2016601410129010400df00b000250000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1208 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4086 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000010102010004000000020000000000000000800000040005000440004000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4087 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4087 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4087 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4087 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4087 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4087 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4087 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4087 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4087 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4087 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4087 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4087 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4087 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4087 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4087 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4087 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4087 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4087 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 56, refAt (1152+i.val)<4087 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1208) : refAt i<4087 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
      · by_cases he16_17 : i<1088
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4087, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1208) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4087, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1208
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8581e1802160b120085817f802160a9e0085825280216094600858042813b6073604ed8200813b6059604ed83fb813b610ce04ed82aa813b610fe04ed8455813b60b0e04ed82a5813b6026e04ed83b0813b6124604ed8361813b6043604ed832c81ed2080309470200c0f0c080304a70200c2534080305610200c23f4080303db0200c1eac0803058b0200c157c080304b70200c155c080305770200c15cc080303dd0200c1624080303bf0200c153c080302e90200c12b4080304ab0200c1294080304a30200c239c080309530200c23e4080304df0200c161c0803073f0200c04bc080301330200c135c0803067902c040216128e008580e2802160236008582af80216096e008582ab802160aee008582b9802160ade008581e180216094e008584a6802160ac20085847e8021607b6008583d5802160b16008581ee802160652008581ba802160e4a008582b4802160b1a008582c48021605fe008581df802160a9e008581748021605d6008582568021609560085825280216094600858042810060476040181058100611ce040184a98100611f2040181e08100609be0401822181006088a040182c3810060e7e0401822c81006025e04018300810060c7204d68042c251c010b02b70042c0ba4010b04a50042c128c010b05550042c21fc010b03f10042c0fd4010b05870042c1174010b0459003fc01fc010b06b5004240116128e004580b7801160222004582af80116096e004582ab801160aee004582b9801160ade004584a6801160ac20045847e8011607b6004581ee801160652004581ba801160e4a004582b4801160b1a00458253801160786004582c48011605fe004582a78011605d600458252801160946004584b380116008a04018200813b6041604ed83ba813b60aaa04ed843f813b6059604ed8247813b6092204ed8249813b612be04ed8455813b60b0e04ed84ad813b60ec2054a8105c251c041704010105c047c0417011b0105c045c0417054f0105c2534041705610105c0efc041702ff0105c0ca4041703750105c157c041707250105c15a40417058d0105c25a4041704b70105c155c041705770105c15cc0417056f0105c23f4041703db0105c0f74041704a70105c0f0c041705890105c0ba4041702eb0105c12a4041704a50105c128c0417046d0105c08ec0417047b0105c11cc0417047d0105c11dc041705530105c23e4041704df0105c110c041705870105c01b40417020b0276c258c09db05e30276c23ac09db06490276c149409db06070276c1a5409db063b0276c232409db03c90276c18a409db014903884082e128e020b81948082e06ea020b82af8082e0e4a020b82b48082e0b1a020b817f8082e08da020b82a98082e094a020b82538082e0786020b82c48082e129a020b82b08082e11fa020b81ed8082e07ba020b82518082e0a9e020b81748082e077e020b81758082e0476020b847c8082e09be020b82c38082e00da020b84738082e08ee020b823d8082e096e020b82ab8082e0aee020b82b98082e0ade020b82568082e0956020b828c8082e002e020b81fd8082e1252020b82f18082e11d6020b82928082e041604ed8341813b6058e04ed8349813b60c9e04ed8250813b609da06c781da81b1e078e06c7830f81b1e0316009e8200c251c080302b70200c07140803011b0200c157c080304b70200c155c080305770200c15cc0803056f0200c2534080305610200c23f4080303db0200c0f74080303290200c0dd4080307250200c15a40803058d0200c129c080303c30200c1624080302ff0200c0efc0803054f0200c0ba4080302eb0200c1294080304a30200c0abc080306b70200c1b1c080306cd0200c0f840803046d0200c08ec0803047b0200c11dc080305530200c239c080308f90200c137c080304430200c1114080305870200c01b4080303fd0200c020c080300170200c178c080308eb0200c14940803063b0200c06b4079103fd82af80ff6096e03fd82ab80ff60aee03fd82b980ff60ade03fd84a680ff60ac203fd847e80ff607b603fd81ee80ff606ea03fd839280ff60ad203fd825380ff6078603fd82c480ff605fe03fd825480ff605b203fd841d80ff6029203fd826b80ff6079203fd838d80ff60fbe03fd839080ff60c2605e281f0c251c07c306cd01f0c1adc07c302b701f0c0ba407c304a501f0c128c07c3055501f0c21fc07c303f101f0c0fd407c3058701f0c150c07c30463004440116128e004584b38011602de00458088801160abe0045825b801160aae004582bb801160ae6004584a6801160ac20045847e8011607b6004581ee801160652004581ba801160e4a004582b4801160b1a00458253801160786004582c48011605fe004581df801160a9e004581748011605d600458252801160946004581cd8011612d6004583668011607fa0045802280f860aa603e1827080f8608da03e183bc80f860f1a03e1845580f8607de03e183ba80f860b0e03e182a580f86091e03e1824880f86092603e183b080f8612ba03e184ad80f86004207208022c1adc008b02af0022c0464008b01170022c25a4008b056f0022c15a4008b02e90022c0bac008b03e10022c1554008b023b0022c11ec008b04730022c11dc008b08f90022c110c008b03ff0022c178c008b00450200c184c0803078b0200c100412df072104b7c229412df03f904b640ffe128e03ff847580ffe0d32052481fec251c07fb096b01fec1b2407fb06b701fec046407fb011f01fec0f0c07fb04a701fec253407fb056101fec23f407fb03db01fec1eac07fb058b01fec157c07fb04b701fec155c07fb057701fec15cc07fb03dd01fec0ca407fb037501fec1c9407fb056901fec163407fb058901fec0bfc07fb03bf01fec153c07fb02e901fec0bac07fb04ad01fec12ac07fb04a501fec128c07fb048901fec0fc407fb04e101fec155407fb03ff01fec0ff412df03f704b7c0fec12df023b04b7c254c12df08f904b7c169412df04df04b7c0b4412df058704b7c25bc12d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x77501e2c0bfc078b037501e2c2484078b02e701e2c1294078b04a701e2c0f0c078b058901e2c2534078b056101e2c23f4078b03db01e2c0f74078b04a301e2c157c078b04b701e2c155c078b057701e2c15cc078b056f01e2c153c078b087f01e2c161c078b02e901e2c0214078b004501e2c1064078b054b01e2c247c078b02c901e2c0714078b03bf01e2c12ac078b04a901e2c0b6c078b068101e2c1be4078b067d01e2c09dc078b03c101e2c0f24078b03c50276c0b6409db068d0276c0634126d008584a3802160abe0085825b802160aae008582bb802160ae6008582b780216129a008582b08021611fa008581ed8021607ba008581948021606ea00858392802160ad2008582c680216094e) (ReplayFast.packedGroup 2 0xf16128e03c581ba80f160abe03c582a780f1605d203c5804280f16008a03c5820c80f160a9603c583ba80f16059603c583b080f1610ce03c5816480f160e4a03c582b480f1605fe03c5834480f16078a04c5826b81316101e04c5839081316098a04ed80e98078a078b094701e2c0ca4078b))))
def a0 : List (Nat × Nat) := [(34,0x2c20e506701b00a004e), (63,0x4b815c06e01780a804c00e), (66,0x16107283380da04e), (261,0x5841ca0e1067021c09c02f), (482,0xb084041ca0ce05802bc10c04e), (496,0x3a11c5cba05540e384b81ca0860178084024004), (510,0x3941c20db067025811c06f035813805e021), (511,0x3c81c20af050027c12c08e), (512,0xe506b03380da04e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8581ba802160abe00858392802160ad2008582c68021605fe008582a78021612a6008582a5802160fee008584558155200c309470030c153c00c3055f0030c253400c305610030c0dd400c303bf0030c0bfc00c303290030c1c9400c305690030c163400c304d70030c1afc00c3039b0030c021400c306d70030c1c8400c305190030c12dc00c305570030c15dc00c305730030c1b4c00c305590030c1a1c00c304a70030c0f0c00c305890030c129400c304a30030c122400c304870030c256400c3000d0030c0184026f03c1009bc0934026f0615009bc1744026f0719009bc0b64026f026f009bc0234026f07cf009bc1574026f08af009bc0f1c026f00eb009bc04f40b41006184a38018606ea006182af801860e4a006182b48018605fe0061826b801860dae0061839080186096e006182ab801860aee006182b9801860da6006182ac80186001a006182a780186129a006182b080186077e00618253801860786006182c4801860652006182c68018612b20061835f80186073600618042801860a320061836a8018606fe0061815c801860d6200618351801860ade0061847e8018607b6006181ee8018605d20061817580186094a006182518018609120061809b8018608da0061811d8018608f60061823b801860aa60061829d8018611ce0061847c801860802006180308082e09be020b82c38082e041603c5816880f16078a03e1838c80f8600f203e182ce80f860bf203e1815480f86040a07f281e2c251c078b055f01e2c12dc078b055701e2c15dc078b057301e2c1564078b039b01e2c0ca4078b037501e2c1c94078b056901e2c1634078b02ff01e2c1adc078b096d01e2c0ff4078b009302824082e001a020b838e8082e0d9205fe809bc251c026f000d009bc0ae4026f06a3009bc1a1c026f02e9009bc0bac026f04a5009bc128c026f0489009bc1dd4026f0555009bc21fc026f0521009bc0fbc026f0587009bc0b44026f0021009bc04dc0b410085825b802160aae008582bb802160ae60085826b802160da6008582ac802160e4a008582b4802160dae00858390802160d7e00858343802160ade0085847e8021605d20085817580216094e00858164802160832008582e8802160a960085816c8021601aa008582b180216010a020b83ba8082e091e020b824881932010b09470042c23f4010b05630042c1464010b02b90042c1a8c010b06950042c1a1c010b09690042c0ba4010b02eb0042c11b4010b023b0042c154c010b09030042c23e4010b00610042c178c010b04430042c1974010b06130042c258c010b009100414011606ea004582af801160e4a004582b48011605fe004582a78011605d20045804280116008a020b820c8082e0a96020b81e28082e07c2020b82148082e09ae020b835f8082e0dae020b81cd8082e0e42020b81058131601aa03c08214c0f84085303c50214c157c0853054f0214c0ba4085300850214c0114085304190214c152c085303750214c1c94085305690214c2534085305610214c23f4085302ff0214c203c085300d30214c1c84085305630214c1b040853020b01cd40f860a9e03e1817580f86078a03e1823b80f8608e603e182af80f8605d203e1804280f86008a03e1820c80f860a9603e1816480f8606ea03e1839280f860ad203e184a680f860ac203e1847e80f8605fe03e181f0810a60bbe04298407810a601a604298390810a60ac6042983238078207c3054f01f0c0bac07c303c501f0c11dc07c3047301f0c021407c3004501f0c0b2407c3037501f0c157c07c3072501f0c15a407c302ff01f0c1a2407c303e10214c203c085301e1039040f8605ce03e1825280f86094e03e181e180f860b1203e184a680f860ac203e1847e80f8607b603e181ee80f86094603e182a780f8605d203e181df80f8605d603e181e280f86047603e1847c80f8609be03e182c380f86088603e1804280f86008a03e182af80f86083203e182a580f86085203e1816480f86035203e180e280f86095603e1825480f8609ae03e1833c80f860c7203e1813b80f86078e03e181e480f8605b203e180c2822d2078b094701e2c0214078b004501e2c157c078b054f01e2c0ba4078b041901e2c152c078b042b01e2c0b24078b011901e2c046c078b04b701e2c155c078b057701e2c15cc078b056f01e2c2534078b056101e2c23f4078b03db01e2c0f74078b032901e2c0dd4078b072501e2c15a4078b058d01e2c129c078b03c301e2c1624078b02ff01e2c12ac078b04a901e2c1294078b04a301e2c219c078b077501e2c1554078b087f01e2c0b2c078b03f101e2c0fd4078b058701e2c1d84078b03c501f0c0e6c07c303e10262c131409db04d70276c177c09db06390276c09dc09db02d90137413160aee04c582b9813160cb604c5841d813160e3e04c5803f8131600c604bc81f0c251c07c3054f01f0c0ca407c302ff01f0c129c07c303c301f0c162407c3037501f0c157c07c3072501f0c15a407c3058d01f0c253407c3056101f0c23f407c303db01f0c0f7407c304b701f0c155c07c3057701f0c15cc07c3056f01f0c046c07c303c501f0c0e6c07c303e10262c0bac098b07750262c1244098b048f0262c1554098b00850262c0114098b02e90262c1064098b054b0262c10ac098b02c90262c0444098b06870262c1a8c098b02b90262c13ac098b05230262c0f04098b07210262c034c098b06d7026b40f160a9e03c5817580f160eea03c5824880f16091e03c5804280f16008a03c5816480f1606ea03c582af80f160e4a03c582b480f1605fe03c581e2813160d0e04c58351813160d8204c5835f8131609d604c583908131609ae04c5806c80f02078b037501e2c157c078b054f01e2c0ba4078b008501e2c0114078b041901e2c152c078b077501e2c0b2c078b076101e2c0bac078b049101e2c123c078b02c901e2c1c94078b056901e2c2534078b056101e2c23f4078b02ff01e2c0f14098b05df0262c203c098b00d30262c1c84098b05630262c195409d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x94d01e0c1584078308fd01e0c0f6c078307ab01e0c1a1c0783076d01e0c186c0783054f01e0c0bac0783077501e0c11dc0783047301e0c0ca40783037501e0c157c0783072501e0c15a40783058d01e0c0bfc0783046d01e0c154c078306a301e0c255c0783056301e0c0954078302ab01e0c1294078303c301e0c1624078303dd01e0c128c078302e901e0c0efc078308f901e0c137c0783058701e0c1004078302db01e0c0ae4078306b101e0c12240783048701e0c0dfc0783039b01e0c1b04078306c301e0c092c0783053b01e0c09940783049f010240dfe05b6037f815b80dfe1076037f832e80dfe00da037f800b8149a02cb094700b2c021402cb006100b2c0b6c02cb02b900b2c1a8c02cb068700b2c011402cb055f00b2c12dc02cb055700b2c15dc02cb057300b2c15bc02cb094d00b2c158402cb08fd00b2c0f6c02cb03dd00b2c0ca402cb037500b2c1c9402cb056900b2c163402cb04a700b2c0f0c02cb058900b2c0bfc02cb054f00b2c0ba402cb02eb00b2c129402cb04a300b2c122402cb048700b2c0b2c02cb07f700b2c123c02cb049100b2c124c02cb091f00b2c1d8402cb055500b2c21fc02cb03f100b2c0fd402cb058700b2c04bc02cb013700b2c082c02cb056300b2c098c02cb02c900b2c092c02cb06c100b2c256c02cb039b00b2c059406ff083b01bfc19740101020b80698082e01d2020b80798213a026f06a3009bc1a54026f05e3009bc21cc0fd9008584a3802160652) (ReplayFast.packedGroup 0 0x783094701e0c02140783006101e0c129c0783016501e0c239c0783))))
def a1 : List (Nat × Nat) := [(34,0xb0839419c04e), (48,0x1ca0ce05881c009c04d), (66,0x72833809c04c), (155,0x2e8035c18e0b104e821804401e), (178,0xe506b833816204e), (261,0x2c0071030816c09a01f), (447,0x3a11c5c1ca08003881b00d605001800bc03e00b), (480,0x72833816209d030014009c01f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd58022803560ac600d5800b8035605a200d5812c80356078e00d583a480356058a00d5831a812f200c309470030c018401ab04a5006ac129c01ab03c3006ac162401ab094d006ac158401ab08fd006ac0f6c01ab03dd006ac128c01ab0329006ac0bfc01ab055f006ac12dc01ab0557006ac15dc01ab0573006ac15bc01ab054f006ac1fdc01ab087f006ac161c01ab02e9006ac0dd401ab0725006ac15a401ab058d006ac155401ab03f1006ac219c01ab029b006ac011401ab0563006ac021401ab02cb006ac1d8401ab064b006ac247c01ab02eb006ac124c01ab0491006ac123c01ab0017006ac0efc01ab0959006ac1eac01ab058b006ac12ac01ab04a9006ac1a0401ab04e9006ac099c01ab006d006ac0b2401ab0247006ac0b4401ab0259006ac1c8401ab03c7006ac184c01ab0133006ac188c01ab0189006ac257c01ab0767006ac056c12b9006184a380186094a00618253801860786006182c480186129a006182b08018611fa006181ed8018607ba006182518018606520061817f801860abe0061825b801860aae006182bb801860ae6006182b7801860a9e006183fb8018610fe006182c38018605d2006181ba801860e4a006182b4801860b1a006182aa8018607e200618022801860ac600618042801860596006183b0801860c960061843380186123e0061817580186092a0061824880186091e0061800b80186077e006184ac8018609560061825480186091200618243801860bc6006184908018612ca006183a98018604ce00618131801861146006180ee80186076a0061812c80186059200618390801860496006181cd801860322006181e3801860c320061816d8018604f2006180998018605b208948022c251c008b00170022c153c008b094d0022c1584008b03bf0022c0bfc008b04a70022c0f0c008b05890022c0ca4008b03750022c157c008b07250022c15a4008b058d0022c0214008b09590022c011400c304b70030c155c00c305770030c15cc00c3056f0030c23f400c303db0030c1eac00c3058b0030c0f7400c302e90030c0bac00c304a50030c128c00c30061006ac219c01ab0775006ac155401ab087f006ac0b2c01ab048f006ac124401ab0493006ac125401ab091f006ac0fc401ab03f5006ac161c01ab0761006ac035401d304d70074c082c01d3012f0074c178c01d306530074c1d4c01d308730074c0ed401d307ed0074c254401d301910074c1a6c01d3039b0074c201c01d306290074c20ec112900d584a38035601d200d583ba80356059600d583b08035610ce00d5816d80356021a00d58173803560d1200d584908035601e600d581648035601aa023b8390808ee03a609608086c251c021b02d50086c1224021b04870086c177c021b02c90086c0934021b06550086c01b4021b06250086c03cc021b05e30086c228c12c900f38301803ce01e604e28036c12b400db04a90036c0a0c0acd006184a38018605aa0061847e8018607b6006183d5801860ad2006181748018605d600618253801860476006182398018608ee006184738018611f20061822080186088600618030801b609ae006d80b2801b60b02006d8036804360cf2010d82ca804360bbe010d83678043601da010d81648043202cb02d500b2c187402cb00eb00b2c043c02cb010b00b2c0b2402cb00d500b2c0abc02cb01e10390401b60b02006d833c81db200c302d50030c122400c304870030c0b6c00c300d30030c1a7400c3024f0030c041c00c302af0030c185400c301e103904005e128e001782a78005e129a001782b08005e077e0017817f8005e094e001781e18005e0b12001781948005e06ea001782af8005e0e4a001782b48005e0b1a001780428005e12b2001780228005e096e001782ab8005e0aee001782b98005e0ade0017847e8005e07b6001783d58005e05d2001781758005e0d0e001780308005e05b6001780b28005e11ce001783ba8005e11f2001782008005e08da001782398005e08ee0017826f8005e0882001782218005e0aa60017800b801b601a6006d834e801b60ffa006d84aa801b60eda07f2800bc251c002f0329000bc0dd4002f055f000bc1c94002f0569000bc1634002f02ff000bc0594002f0775000bc11b4002f0553000bc153c002f02e9000bc2534002f0561000bc0efc002f08f9000bc110c002f02eb000bc11dc002f0473000bc11ec002f0085000bc0184002f02b9000bc1a8c002f0695000bc25a4002f04b7000bc155c002f0577000bc15cc002f056f000bc23f4002f04a7000bc158c002f0149000bc178c002f006d000bc1654002f078b000bc001c002f06d1000bc0f04002f001701e2c1c84078b001101e2c1364078b004f02f84005e128e001781948005e06ea001782af8005e0e4a001782b48005e0b1a0017817f8005e02ca001783ba8005e08da001782a98005e010a0017825b8005e0aae001782bb8005e0ae6001782b78005e094e0017834a8005e0d46001782a78005e05d60017823d8005e08ee001784a68005e0ac20017847e8005e0ac6001780a48005e0bc6001780368005e0b2a001780038005e0f16001782008005e077e001781e18005e0b12001784ac8005e0d820017836e8005e0736001782ac8005e002e03c5837681f620783048901e0c0b240783080f01e0c1c84078306dd01e0c14fc10bd014984a38052611d605248036c251c00db04a70036c059400db08e70036c253400db05610036c23f400db03db0036c1eac00db06870036c1db400db05630036c095400db04a50036c0f0c00db05890036c0f7400db04a30036c153c00db02e90036c0efc00db08f90036c137c00db05870036c0ca400db03750036c157c00db07250036c15a400db058d0036c0bfc00db07750036c11b400db05530036c100400db00850036c018400db02b90036c1a8c00db09590036c0f0400db02c90036c203c00db02650036c1c8400db025d0036c1b0400db03c90036c0e6c00db068d0036c052400db01850036c01b4078b001701e2c16bc0105) (ReplayFast.packedGroup 4 0x2184a3800860356002180cd80086010a0021825280086094e002181e1800860b12002184a6800860ac20021847e8008607b6002181ee800860946002181948008605fe002182af80086096e002182ab800860aee002182b9800860ade002182a7800860fee0021843f800860b0e002180308008609ae002180978008605d2002181ba800860e4a002182b4800860b1a002182aa8008607de002181f88008610ce0021814d800860596002183b08008605d6002182498008609220021824780086008a002182b18008612b6002184ae800860e42002183088008201ab0947006ac153c01ab02eb006ac124c01ab048f006ac0f0c01ab04a7006ac253401ab0561006ac23f401ab03db006ac1eac01ab058b006ac018401ab04d7006ac213401ab0045006ac158c01ab0375006ac021401ab02cb006ac1d8401ab064b006ac1fdc01ab0867006ac247c01ab0017006ac157c01ab04b7006ac155c01ab0577006ac15cc01ab00d50074c148401d306850074c19ec01d304bd0074c0f1c01d30635025a40356128e00d5804280356094a00d5825380356078600d582c480356129a00d582b08035611fa00d581ed8035607ba00d5825180356065200d5817f803560abe00d5825b803560aae00d582bb803560ae600d582b7803560a9e00d583fb8035610fe00d582c38035600c200d5826b80356025e00d584338035606ea00d58165803560ec2))
def a2 : List (Nat × Nat) := [(11,0x72833816204e), (16,0x2fa0e506b83380a004e), (34,0x7283380c204e), (48,0xf1072835c19c04e), (54,0xed610007b03941b0078), (106,0x2f80e506b83380f404e), (121,0x58010006102e016c0a001f), (164,0x3c81c20be050027c12c08e), (178,0x15f82c00b004702200fa06102f016009a004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67816d8019e0c220067809f8019e0d3e006780aa8019e038e01b28008c1294002302a10008c191c002301e10008c0b24002302470008c135c0023013f0008c1a7c002301b30008c071c002305b10008c05540023006f04a040016128e00058003800160a9e00058175800160042000583ba8001608ee00058239800160802000582538001611ce000584a6800160ac20005847e80016008a000582b180016002e000581df8001605fe000581e1800160b12000581948001606ea000582af800160e4a000582b4800160b1a000580428001612b20005825680016095600058244800160c7a000583968001601d2000581e380016000a00118150800460c8e001180f28004603c20011814e80046048e0011826b800460022006782ca8019e01e2006783748019e0b4e07488008c251c002304ab0008c12b40023094d0008c1584002308fd0008c0114002305630008c129c002300210008c239c0023072d0008c0f1c002300050008c0a84002300170008c153c002302eb0008c1dd4002304770008c11cc002306470008c0784002302470008c135c0023061b0008c07940023029d0008c157c002302ff0008c0dd4002307250008c15a40023063d0008c03a4002300070008c1294002303c30008c1624002303db0008c0f74002304a30008c0ba4002303bf0008c23e4002304df0008c161c002303290008c16340023046d0008c154c0023047d0008c11ec002304010008c0214002309590008c12dc002305570008c15dc002305730008c15bc002304af0008c1f74002308a50008c1dc4002305e30008c15640023037f0008c019c002306350008c0e6c002300730008c1914002305b70008c0b640455000584a3800160abe0005817f8001606ea00058392800160ad20005800b80016129a000582b08001611fa00058022800160ac6000582a78001605d600058010800160eea000582398001608ee0005831e8001601d2000582538001611ce0005812e800160652000582c68001608da000582a98001605d2000581df8001611f2000582218001608f60005804280016096e000582ab800160aee000582b9800160ade000582558001609520005824480016090e0005839080016000a0011806a80046021a001183f9800460c96001183ee8004604ca001182f1800460496001183098004600220133816d804ce04f20133842c804ce05b2013382fa80e6a021b09470086c0214021b03290086c0dd4021b055f0086c1c94021b05690086c1634021b02ff0086c0084021b07750086c11b4021b05530086c0014021b04ab0086c12b4021b094d0086c1584021b08fd0086c0114021b05630086c129c021b08e70086c1cb4021b03c70086c005c021b054f0086c0bac021b04730086c11dc021b063d0086c03a4021b00070086c1004021b03bf0086c0f0c021b05890086c2564021b04890086c03c4021b06e90086c185c021b05a70086c1684021b07490086c1c64021b04d70086c2164073500d584a380356010a00d581948035606ea00d582af803560e4a00d582b4803560b1a00d5817f80356004200d583ba8035608da00d582a980356000a00d5825580356095a00d584a6803560ac200d5847e80356008a00d582b180356094e00d58473803560e5a00d581e380356002e00d582a78035605d600d582398035608ee00d5831e8035601d200d5800380356080200d581df80356078600d582c48035612b200d582448035605a200d5812a803560b4e00d582d0803560b2a00d58374803560c2e00d583a4803560e3200d5826b8035610b2039a8003c251c000f04a50003c129c000f03c30003c1624000f094d0003c1584000f08fd0003c0f6c000f03dd0003c128c000f054f0003c0ba4000f03bf0003c0084000f08f90003c137c000f05870003c1224000f02ff0003c0ca4000f03750003c157c000f07250003c15a4000f058d0003c0214000f09590003c1dd4000f046d0003c122c000f05530003c0bac000f04770003c11cc000f04010003c239c000f00450003c158c000f00170003c12dc000f05570003c15dc000f05730003c15bc000f02e10003c119c000f045f0003c0184000f03c70003c0614000f018b0003c0f24000f055d0003c18f4000f025d0003c18fc000f02930003c0354000f02d10003c0954000f05950003c001c021b06e90086c03a4021b05a10086c168c021b010d0099c1c840267085d0099c185c026704d90099c0fec007d010d8252804360946010d8244804360542010d83238043603ca010d80f0804360a7e010d8123804360f6202708074c0b2401d305df0074c203c01d307210074c191c03c100d58167803560ad200d5812880356055200d581008035603fa00d582f1803560b2a00d58003803560da200d58078803560dd200d5801f803560b4600d582cf80356059200d580088035604ca00d5832381c8200c304ad0030c12ac00c302e30030c094c0e2d002184a380086010a002182af80086096e002182ab800860aee002182b9800860ade002181e180086094e002184a6800860ac20021847e8008607b6002183d5800860b16002181ee800860b120021817f800860652002182a780086094a00218251800860fee0021848f8008610fe002182c38008600420061806a801860322006180c480186031a006182ae801860b020061845780f22004309470010c0184004304d70010c1294004304a70010c0f0c004305890010c2534004305610010c23f4004303db0010c0f74004304a30010c0ca4004302ff0010c157c004304b70010c155c004305770010c15cc0043056f0010c153c004307f70010c21fc004305870010c0114004305630010c0dd4004300850010c0b2c004307610010c192c004308670010c0bac004304910010c123c004300170010c1c94004305690010c12bc004304ab0010c0684004300210074c0b2401d3042b0074c203c01d304eb0074c1c8401d306850074c19ec01d301d30074c1dc401d304bd0074c0f1c01d301e30074c18d401d305d70074c076c0735) (ReplayFast.packedGroup 3 0x38a8002c251c000b054f0002c0ba4000b02eb0002c2534000b04a70002c1294000b04a30002c157c000b05610002c0dd4000b03290002c0f0c000b03bf0002c0bfc000b07250002c12dc000b08fd0002c1624000b05690002c155c000b03db0002c1634000b03dd0002c0214000b09590002c005c000b00450002c158c000b00210002c1dd4000b08f90002c1004000b046d0002c11cc000b04770002c137c000b04430002c1114000b05530002c161c000b00070002c0014002303c90008c004400df07210037c01bc01d300d50074c203c00cd00d5826b803560d0205e08037c129400df04a30037c0b6400df026f0037c1c2c00df02b70037c16c400df02b30037c01bc01ab07b3006ac19440ab9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x780028001e0a9e000783b78001e090e000782538001e09e6000784738001e0a820007812d8001e1106000782278001e0ae6000782b78001e10f2000782b48001e0566000784338001e095e000782558001e10c6000783908001e00ce000781648001e101e0007811f8001e07b20007826a8001e08fe0007847c8001e0aea000782588001e00c6) (ReplayFast.packedGroup 0 0x1e128e))))
def a3 : List (Nat × Nat) := [(2,0x39419c04e), (3,0x31003f81dc0e507082c00fe07a03b01c40d806b02f0138056004), (48,0xfd07d03941c20db), (51,0x1fc07f03d01d80e206c03581780a0011), (106,0xee0728384160070)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19184a380646094e019182a780646000a019182798064611ce019181678064605f20191819280646073a019183fd8171a031b094700c6c1134031b044f00c6c153c031b000500c6c1dbc031b086700c6c0a6c031b04a700c6c13cc031b08e700c6c0b3c031b02d700c6c0bdc031b038b00c6c0c8c031b04f502de40626128e018980028062610f6018980e380626038a0189816d806260a9e018983b78062610ce0189826180626082a0189821280626084e018980aa806260d9a01898318806260cb6018982f780626021a0189840f806260ff6018982b1806260ec2018980e982152021b09470086c210c021b04c704204001e128e0007809f8001e0e16000780dc8001e0d3e000782278001e1216000782b58001e05b6000782a78001e000a000783b78001e10ce0007814d8001e09e6000781748001e0912000782438001e000e010d82ab80436096e010d81ec8043611fa010d845c8043601d2010d847c804360f0a010d83bc804360882010d82bd804360266010d80c480436082a010d80108043610c6010d82dc80436021a082080c4c035c00cd010d84a380436089e010d82b48043610f2010d82b7804360ae6010d800280436094e010d82a78043609e6010d84738043604b6010d8485804360ede010d8243804360a82010d843380436094a010d82518043610f6010d84418043610aa010d83238043604e6010d80ea80436120e010d80328043611fe010d832880436124e010d834680432026705630099c034c002d010d84a380436055a010d80028043610f6010d8150804360a9e010d817480436088e010d83bc804360ede010d8433804360536010d824380436094e010d82798043611ce010d82a080436094a010d82518043604b6010d84418043610aa010d81398043603a6010d815b804360b2e010d800e804360da200468074c122401d304870074c104c01d3041102bd40086096e002181ec800860a9e00218002800860ede0021824480086090e002182aa80086126a00218455800860826057a8003c251c000f013f0003c1c2c000f01c70003c06dc000f01b90003c1a7c000f044f0003c0b6c000f054f0003c0014000f076f0003c219c000f04a70003c13cc000f08e70003c0ba4000f02d70003c1294000f04a30003c15dc000f05730003c15bc000f08790003c15a4000f00070010c1f84004307590010c09cc004302b70010c008401d302d50074c011401d308630074c1d0401d301550074c106401d300850074c1c8401d308550074c191c01d304c70074c0a7401d301d30074c120401d305590074c165401d307610074c220401d306ed0074c036c01d306d10074c170c01d3043f0074c10ec0079008584a380216000a0085843c802160ad2008582a78021610c6008583b78021610ce008582538021609e6008584738021605d2008584078021607b20085845c8021611f2008582c6802160aaa008581f88021607e600858037802160bc60085838a802160d3209188037c184c00df068d02ee40116128e0045815b801160ae6004582b7801160376004580da80116089e00458253801160a9e004580028011609e6004584738011607d2004581f38011609e200458022801be05da006f8308801be004a006f8157801be0c26006f830b801be0bc6006f8440801be03f207f28022c251c008b03ed0022c0fa4008b044f0022c15bc008b08790022c153c008b00050022c1dbc008b08670022c2154008b04c70022c074c008b05590022c1654008b06310022c1bb40bb1002184a38008609460021809f8008605b600218252800860aee002180038008604e600218002800860fc200218227800860ae6002182b78008610f2002182b480086056600218385800860376002182a7800860ede002184338008605360021824380086094e002182798008611ce002182a0800860042004581f48011607be004581f680116060200458008801160b1e00458263801160ab2004583188011600ca004582ec801160aba0045837680116104e07f28010c251c004304a30010c04fc004302db0010c1294004305770010c001c004302730010c0014004307e10010c113c004305730010c15bc004308790010c15a4004302b30010c1c2c004301c70010c07140043069f0010c153c0043076f0010c219c0043029b0010c121c004304a70010c13cc004308e70010c1504004302e90010c214c004308630010c1d04004300110010c0554004307210010c1064004300d30010c131c0043054b0010c1564004303d90010c0194004308f90010c15740043078f0010c209c004306cf02ca4001e128e000782278001e0ae6000782b78001e10f2000782b48001e027e000783858001e038e000780e28001e0d3e0007816d8001e0a9e000780028001e0ede000784338001e000e002180108011610a600458431801160022004583908011610f600458022801be02aa006f83a0801be0cb605748022c251c008b00050022c153c008b076f0022c121c008b04a70022c13cc008b08e70022c1504008b02e90022c0b24008b04190022c034c008b023f0022c152c008b02610022c0f64008b05e30022c23e4008b060303c740086128e002182278008610f2002182b480086027e002183858008603720021834f80086000a002182a7800860ede0021824380086094e002182798008611ce002182a08008605d2002181ef80086082e002182788008609b6002181808008607b20021847c80086088200218223800860022002182c78008610f60021800b8008605920021811f8008604c2002182f1800860c06002183468011a002f01c7000bc0714002f02db000bc0554002f06cd00834004601b200668003c251c000f05730003c15bc000f013f0003c1c2c000f01b50003c113c000f00050003c153c000f076f0003c121c000f04a70003c13cc000f08e70003c1504000f025b0003c220c000f00070008c0fa4002303e70008c13c4002302ed0008c1844002300670008c0094002302c90008c184c0023023f0008c133c0bc5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d5006ec12ec01bb010d006ec1a8401bb065b006ec078c01bb02c900aa4036e128e00db806e8036e000a00db843d8036e054200db80e38036e038a00db80dd8036e05b600db82a78036e05d200db816b8036e091200db82438036e056a00db83188036e02aa00db81648036e083200db82bd8036e01b601db82ab8076e0aee01db82b98076e036e01db83c78076e0b8201db81f48076e07da007480dbc0a84036f02af00dbc25b4036f029d00f1406ce09e201b381f8816f20323094700c8c00140323087b00c8c0a840323069f00c8c04fc0323044d00c8c0b6c0323054f00c8c1dbc0323086700c8c0634032301d500c8c131c032304bb00c8c1a840323019100d9c078c0367065b00d9c0b2402a9) (ReplayFast.packedGroup 2 0x1b70947006dc071c01b7069f006dc04fc01b7044f006dc0b6c01b7054f006dc001401b7076f006dc219c01b7029b006dc121c01b704a7006dc13cc01b708e7006dc150401b702cf006dc0a8401b7087b006dc062401b70423006dc036c01bb018d006ec064401bb))))
def a4 : List (Nat × Nat) := [(3,0x7f039416007f03d01d80e206c035817809c02b), (8,0x1fc07f03d01d80e206c03581840bc011), (11,0x2fe0e004001c40dc06c03081780b0050), (16,0x6732aa039409c004), (34,0x18802fe0e507082c015e08e03881ac09c005), (55,0x4780fe05e00f805802200e), (66,0xba011e07282bc11c07f03881800bc0510270088022004), (109,0xbf839416009103f81c40d806b02f013809602a), (116,0x19cc1ca055), (134,0x2aa839416009104580b8058022), (153,0xdde17f07002000e206e03601780b004d), (217,0x296047011004801e00a), (219,0xbf012c06802c015809104701b0054021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56f048c405ce128e017380c6805ce0c2201738226805ce094e01738227805ce008a017381ed805ce0f56017382c5805ce0b060173834f805ce027e0173816d805ce0a9e01738002805ce09e601738473805ce095a01738255805ce02e60191817080646030a019182c08064600c20191838b806460ac6019181688064601b20191830a8064602aa019180b780422031b044d00c6c129c031b044f00c6c0114031b03db00c6c1eac031b058b00c6c153c031b000500c6c13cc031b048900c6c121c031b013100c6c04bc031b012d00c6c1604031b018900c6c15cc031b057700c6c155c031b00e900c6c15ec031b0785047c40626128e018982a780626000a018983b78062610ce018982538062609e60189847380626095a01898255806260ade018982ac806260bc6018983998062603fe091a80b9c251c02e7044d00b9c129c02e7044f00b9c011402e703db00b9c1eac02e7058b00b9c160c02e7069f00b9c04fc02e708b900b9c153c02e7000500b9c1dbc02e7086700b9c0a6c02e704f300b9c239c02e702e900b9c004402e7044500b9c23e402e7043b00b9c105c02e7043900b9c03a402e7036300b9c155c02e701ff00b9c15dc02e7057300b9c15bc02e7087900b9c15a402e7058d00b9c138402e703f100b9c0fd402e7074500b9c220402e702af00b9c192402e7071500b9c146c02e700d904614036e128e00db834f8036e027e00db82278036e121600db82b58036e05b600db82a78036e000a00db83b78036e10ce00db814d8036e090e00db82538036e09e600db84738036e0a8200db82448036e096e00db82ab8036e0aee00db82b98036e0ade00db806d805ce01ba01738308805ce101e017380aa805ce038e017380d7805ce058e01738346805ce0d2201738347805ce0cbe017382f1805ce0aba017382bc805ce0aea01738479805ce110a017380ff805ce043e017383fa805ce1132017380e8805ce053a053c806dc251c01b704b7006dc155c01b70577006dc15cc01b7044f006dc1c9401b70569006dc136c01b7054f006dc0ba401b70045006dc004401b70445006dc1a7c01b7013f006dc113401b704a7006dc0f6c01b707ab006dc162c01b702db006dc001401b7076f006dc121c01b704f3006dc239c01b70541006dc219c01b704a5006dc128c01b7087b006dc05cc01b7068d006dc036c031308bd00c4c158c031301c700c4c096c0313088300c4c09cc031306c100c4c1d040313085500c4c0554031301d300c4c10640313076102a5405ce128e017382bb805ce0ae6017382b7805ce05ba01738226805ce094e01738227805ce008a017381ed805ce0f56017382c5805ce0a9e01738002805ce0ede01738433805ce09e601738473805ce095a01738254805ce0bc601738042805ce03fe0173848d805ce0c0e0173834d805ce119e017382bc805ce02e60566806dc113401b704a7006dc113c01b70045006dc0f6c01b707ab006dc162c01b7068d006dc019c01b701b9045e40216128e0085843d802160bc6008583528246200cf09470033c0b5400cf04db0033c12e400cf044d0033c113c00cf054f0033c001400cf076f0033c219c00cf029b0033c129c00cf04f30033c239c00cf02cf0033c0b5c00cf06030033c1dcc00cf081d0033c13d40b91004584a380116094e004582a780116000a004582798011611ce004581678011609860045847e801160a16004581ec801160e4a0045826d801160ad208628008c251c002300450008c0acc0023013f0008c1c2c002301c70008c1a7c002302db0008c001c002302b90008c0554002302c90008c1ac4002306950008c1a1c002301c90008c06ec0023044f0008c242c0023056b0008c11340023054f0008c00140023076f0008c219c0023029b0008c121c002304a70008c13cc002308e70008c1504002304ad0008c12ac002304a50008c128c002303db0008c1eac0023058b0008c004400cf00dd0033c21ec00cf06c10033c1b7400cf02730033c08fc00cf049d0033c132c00cf049f0033c125c00cf089f0033c0a3400cf05630033c074400cf076b0033c230400cf029d0033c074c00cf034b0033c0d1c00cf03450033c187c114d001184a38004607b6001183d580046008a00118159800460a9e0011817480046027e0011838580046038e0011834f8004605b600118003800460572001180aa80046083200118164800460d6200118351800460d2a001183438004603920011825380046000a001182798004611ce001182568004609560011824480046090e001180088019e01ae006782b18019e0af60067812d8019e04ca006782ab8019e0e76006781688019e09320067824d8019e0ed60067844f8019e0e920067830f81572008b09470022c153c008b02e90022c04fc008b070b0022c071c008b069f0022c0b6c008b00070022c0ae4008b01550022c1064008b06a30022c1a54008b01bd0022c06d4008b01b90022c113c008b00050022c1dbc008b08670022c0a6c008b04870022c129c008b04f30022c239c008b05410022c0b3c008b04a50022c1224008b05b10022c1094008b04230022c15ec008b054b0022c155c008b03d90022c15dc008b08b90022c15cc008b01b30022c15bc008b07110022c21e4008b05750022c15a4008b08770022c1b04008b06c50022c163c008b09190022c0044008b00850022c184c0df9000784a38001e027e000783858001e037a000780dc8001e089e000784858001e0ad6000782a78001e000a000783b78001e10ce0007814d8001e090e000782538001e09e6000784738001e0a82000781678001e05d2000782528001e091200078003801160b620045806d8011601ba004583088011600ce004580088011601ae00458407801160832004582118011607b2004582bd8011611fa0045845c801160aae004582b1801160366004582bb801160e22004582b9801160aea004582b78011610ee004580228021201bb0947006ec001401bb054f006ec206401bb0319006ec0bb401bb0821006ec24d407b1) (ReplayFast.packedGroup 3 0x2e900b9c12b402e704ab00b9c122402e7048700b9c22e402e708f900b9c1e1402e7044300b9c111402e7017300edc004403b700dd00edc0b8403b7018f00edc1c5c03b7049b00edc076c03bb056f00eec15cc03bb057700eec23fc03bb055700eec20ac03bb057b00eec246c03bb041500eec244c0ff501db84a38076e0a9e01db80028076e0ede01db84338076e094e01db82798076e11ce01db82568076e095601db82f18076e010a01db848d8076e0d26072880c8c251c0323054f00c8c00140323076f00c8c219c032304a700c8c13cc032308e700c8c12b4032304ab00c8c03a40323036300c8c155c0323088500c8c07fc0323091b00c8c15dc0323072900c8c15cc0323069300c8c1a840323))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1db83b78076e10ce01db82538076e09e601db84738076e095a01db82558076e0bc601db84428076e03fe01db848d8076e0e5201db83498076e0d42091880b9c251c02e7044d00b9c129c02e7044f00b9c011402e703db00b9c1eac02e7058b00b9c160c02e7058100b9c064402e7090b00b9c15ac02e7054f00b9c001402e704f300b9c239c02e7) (ReplayFast.packedGroup 0 0x76e128e01db82a78076e000a))))
def a5 : List (Nat × Nat) := [(3,0x3f81ca0b003f81e80ec07103601ac0bc04e), (8,0x1bbc1fc0e503f81e80ec07103601ac0bc04e), (34,0x377039409c022), (51,0xd3811e07f03940d606102b013807c01f), (66,0x5d0079036c19e0be048822c04401e), (109,0xd380fe07281fc0f407103601ac0bc04e), (110,0x580072824009c010), (185,0x6b107f03940f807103601ac09c01e), (196,0x17e01fa0e502700b004401e), (198,0x1ac41ca07103681ac09c01e), (200,0x3f41ca07c02a813804401e), (237,0x17401fa0e503e013804401e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b0044c1a04011305630044c03e4011306030044c1a34011302e70044c153c011300050044c13cc011302e90044c23e4011307730044c0f640113054b0044c019c0113041b0044c10640113011700834018e128e006380028018e01ae006382268018e094e006382278018e008a006381ed8018e0f56006382c58018e00f60063826b8018e00d6006381568018e1216006382b58018e0a9e006383b78018e10ce0063814d8018e09e6006384738018e059e006381748018e05ae006383958018e0ebe0063839b8018e0d460063815c8018e0da60063836a8018e01ba006383098018e02e6006382b78018e0ab2006382b88018e10f20063809a8018e0c6a006382b48018e0312006382ab8018e0aee006382ba8018e00260063832e8018e00c6008980128022610c6008980478022607b20089825c802260112019182e480646080e0191820280646009a019180278064600fa0191827f80646106601918039806460856054a8044c0ba4011303e30044c0fd4011304f50044c02240323000d00c8c024c00e5008f84a38023e0cba008f80098023e0c6a008f83098023e05c6008f81568023e0ede008f81748023e1172008f82c68023e126a008f82aa8023e0876008f821e8023e07e6008f81fa8023e0112008f80488023e011a008f804780646034601918026806460a46019183878064603260191815480646053a019183f980646040a0191830e8064604aa05628012c0fa4004b03e70012c2334004b0079001240636082a018d8209824d20313094700c4c153c0313000500c4c13cc0313048900c4c121c031304b700c4c03a4031303d900c4c23e40313078500c4c218c0313041502bd405ce128e01738035805ce0c2601738156805ce089e017382a7805ce000a01738279805ce05d201738244805ce090e017382b9805ce121a017382bb805ce00260173832e805ce0aae0173825b805ce01d2017381ec805ce11f2017383c2805ce088601738223805ce0af601738023805ce082a0173803e805ce004201738421805ce0c6a017380068175a00d709470035c113c00d700450035c0f6c00d707ab0035c113400d7054f0035c001400d7076f0035c219c00d704a70035c13cc00d708e70035c12ac00d704890035c121c00d7006b00b9c24cc02e7017300c4c1cac031306a300c4c043c0313056f00c4c15cc0313057700c4c155c031304b700c4c03a4031303d900c4c22e4031308f900c4c1e140313057b00c4c10540313002100c4c244c031301ff0459405ce128e017382a7805ce000a017383b7805ce10ce01738253805ce09e601738473805ce091201738243805ce0d1201738087805ce0ade017382b9805ce0aee017382ab805ce096e01738074805ce07b20173845c805ce11f2017383c2805ce0af60173820a805ce004201738489805ce03fe091a8087c251c021f05e30087c2214123100d783428035e0d62072a803dc251c00f704d7003dc129c00f7054f003dc001400f704f3003dc239c00f704ad003dc12ac00f70581003dc19e400f70729003dc1ac40e55006b8226801ae094e006b8227801ae008a006b81ed801ae0f56006b82c5801ae00d6007b8098801ee025a007b80c6801ee0b02007b81ec801ee0312007b825b801ee0ae6007b82ab815da00d709470035c113c00d7090b0035c15ac00d700450035c153c00d700050035c1dbc00d708670035c0a6c00d704a70035c13cc00d708e70035c122400d701730035c035c00d705570035c15dc00d705730035c15bc00d708790035c178c00d708f30035c221400d701ff0035c22cc00d7006b003dc021400f70919003dc24f400f700dd003dc182c00f706a1003dc192400f706a9003dc24fc00f707f3003dc184400f704bd003dc158c00f70591003dc205400f706e9003dc0ad400f70009003dc03bc00f70027003dc14f400f70703003dc173c00f7007b0087c0acc00e5006b84a3801ae094e006b8002801ae0a9e006b83b7801ae10ce006b8279801ae11ce006b8227801ae01ae006b82ab801ae0aee006b82b9801ae0ade006b82f1801ae03fe006b8459801ae110a006b80b9801ae008a006b81ed801ae07ba006b8226801ae0b12006b814d801ae090e006b82a0801ae094a006b8349801ae0d2e006b8327801ae0d32006b834d801ae097a006b8440801ae0aba006b82bc801ae056a006b8318801ae0c6a006b841d801ae00d6010f84028043e1006010f84378043e0126010f80e88043e053a0072806bc05cc01af044d006bc129c01af044f006bc011401af03db006bc1eac01af058b006bc153c01af0005006bc13cc01af02e9006bc122401af0487006bc12dc01af00e9006bc0f6401af08b9006bc23e401af0785006bc110c01af0445006bc15ec01af0415006bc24d401af0913006bc035c021f063b0087c160c021f018500084035e128e00d782a78035e000a00d783b78035e10ce00d782538035e09e600d784738035e089e00d7825b8035e07b200d7845c8035e01d200d782448035e090e00d7847c8035e0f0a00d782bd8035e082a00d7849a8035e122600d780ff8035e110a00d784798035e10c600d782b48035e05d200d782218035e088200d780b98035e0c3600d784858035e0ad600d780228035e127a00d783bb8035e124e00d782cb8035e01ba00d783248035e01e200d783088035e001600d7806b8043e0ac6010f83978043e021e019182308169202e7094700b9c0b6c02e7044d00b9c129c02e7044f00b9c011402e703db00b9c1eac02e7058b00b9c153c02e7000500b9c13cc02e708e700b9c0ba402e704ad00b9c12ac02e7048900b9c121c02e7058100b9c064402e701db00b9c15bc02e7057300b9c15dc02e7055700b9c12dc02e703d900b9c05cc03bb08f900eec0b9403bb064100eec23c403bb072d00eec0a1403bb078500eec110403bb044300eec1ca403bb073300eec158c03bb071700eec15ec03bb069300eec241c03bb069d00eec0b4403bb00d300eec0a4c03bb063100eec043c03bb02d900eec05bc02a9) (ReplayFast.packedGroup 3 0x6030044c03e4011300890047c10ec011f04390047c10f4011f078f0047c146c011f01a90047c11640331008984a380226089a0089825380226089e008980228022607b6008983d5802260b160089826b8022600c60089831c802260b0600898035802260d02008982b18022601f200898301802260d1a0089803d80226030a00898173802260a9e00898002802260ede00898433802260536008981748022605ae008980448023e086a008f83c28023e0ef2008f82208023e088a008f82238023e0a56008f80dc8023e038a008f82ee8023e0216008f82788023e01d605c48044c1134011304a70044c113c011300450044c0f6c011307ab0044c162c011304d70044c018c011306390044c160c0113))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a90044c046c011302e30044c04b4011301930044c0664011306db0044c222c0113045f0044c0adc0101007b83c7801ee022e05dc8031c01ac00c7044d0031c129c00c7044f0031c011400c703db0031c1eac00c7058b0031c135c00c7007b0031c0b8c00c700630044c0b9c011306390044c1a04011305830044c158c011301850044c1a340113) (ReplayFast.packedGroup 0 0x113))))
def a6 : List (Nat × Nat) := [(18,0x15809003600f006002d010004401c005), (49,0x7281c00d604e), (53,0x7281ac09c01e), (61,0x8003081780aa03e010007c02c00e), (68,0x19202c208003e81d00e206b02e00f804c00e), (107,0x72833c17a070), (135,0x5d0079036c19e0be050022c04401e), (185,0x5f907282b815807d0358138060011), (196,0x33995f81ca04e), (198,0x6b12aa071c19e04d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b0081c153c020700050081c13cc020705970081c1654020702f10081c1c94020708630081c23e407b1008f84a38023e0102008f80358023e089e008f84858023e0ad6008f80228023e0a9e008f80028023e0ede008f84338023e094e008f82798023e11ce008f81578023e0c06008f83098023e0da2008f82b18023e01ba008f80448023e0b2e008f82ca8023e05e2008f83928023e10c6008f847c80f62011309470044c090c0113087b0044c0954011301d30044c24c40113068700f140206128e0081803580206089e00818485802060ad600818022802060a9e00818002802060ede0081843380206094e008182798020611ce00818074802060aae008182bb802060ae6008182b7802060112008180408023e055e008f83018023e0c26008f83328023e0da2008f82b18023e01ba008f819d8023e0fe6008f812d8023e10f6008f81218023e03a6008f842f8023e03f6008f812a8023e04d2008f80f8817b2011309470044c03a4011305570044c15dc0113042d0044c129c0113054f0044c0014011304f30044c239c011302cf0044c130c011302d70044c0b1c0113068d0044c1974011306bb0044c1524011305750044c0edc011308f10044c21dc0113026d0044c0a24011308a1014940206128e008182a78020605d200818002802060ede0081820b802060862008182278020601d2008182ab802060aee008182b9802060ade0081843c802060ad2008182c6802060aaa008181f88020608760081803580206089a0081825380206008a008181ed802060f56008182c5802061216008182b58020609e60081847380206095a00818255802060102008982b18022604b6008980448023e0b02008f833d8023e04a6008f839d8023e0eda008f84158023e0e66008f84988023e0592008f83f98023e076e008f81c58023e01ba008f801b81d2a011309470044c153c011302e90044c00140113076f0044c105c011304310044c113c011300e90044c155c011305770044c15cc0113056f0044c21e4011305690044c1634011305550044c0fd4011303f10044c10f40113043b0044c018c011302e30044c04b40113061b0044c0224011f00910047c067c011f01930047c0664011f06db0047c222c011f045f02a140226128e00898031802260c36008980968022605c60089800280226094e008982a78022609e60089847380226089e00898022802260102008982b18022604b600898174802260ede0089820b80226086200898074802260aae008982bb802260ae6008982b78022610f2008982b4802260b1a008982aa8022607de008981f98022607e20089821e8022608760089803580226055a008982268022607b6008983d5802260b1600898485802260ad600898243802260a82008981678022610ce0089825280226009a0089815480226011e008982c180226027e008980c2802260332008980d3802260336008980e480226036200898081802260fe60089812a80226011201358128804d60d0a01358343804d60cfe01358145804d6097a013582b3804d611b60135831a804d60e02013580bf818da020709470081c10ec020700630081c186c020702e30081c04b40207043d0081c0614020701990081c0674020701a30081c04fc020702a90081c153c020702e90081c00140207076f0081c105c020704310081c113c020700e90081c155c020705770081c15cc0207056f0081c21e4020705690081c1634020705550081c0fd40207043f0081c01ac020708670081c0a6c020704870081c129c020704f30081c239c020705410081c0aac020700370081c1ba40207003d0081c0edc020709410081c0a74020708650081c15d4020708770081c087c03a1008f84a38023e0a9e008f81748023e000a008f83b78023e082e008f82188023e089e008f80748023e0aae008f82bb8023e0ae6008f82b78023e10f2008f82b48023e0b1a008f82aa8023e07e6008f80358023e055a008f81f88023e009a008f81548023e008e008f80318023e0c36008f80968023e05c6008f82538023e09e6008f84738023e008a008f80408023e0ac6008f812d8023e07de008f81fa8023e087a008f82168023e0876008f84858023e0ad6008f84338023e0536008f81678023e05ca008f831e8023e01fe008f80818023e0076008f80c98023e0336008f80d18023e0112008f83f98023e006e008f81db8023e1282008f831f8023e0512008f81498023e05b2008f81368023e0a8605748044c251c011300050044c129c0113054f0044c13cc011308e70044c096c0113064b0044c0954011309310044c0994011300dd0044c0b240ffd003b8154800ee0dd2003b830f800ea010309470040c153c010302e90040c00140103076f0040c105c010304310040c113c010300e90040c155c010305770040c15cc0103056f0040c21e4010305690040c1634010305550040c0fd4010303f30040c0fc40103043d0040c10b4010304390040c10ec010300630040c01ac010302ad0040c1134010304a70040c0114010303db0040c1eac0103058b0040c242c0103056b0040c121c010304f30040c239c010305410040c0b3c010308670040c130c010302d70040c0b540103069d0040c01ec010302d30040c03e4010305490040c0224010301050040c0b24010300d90040c03740103087b0040c08fc010302d90040c09b4010305750040c196c010300810047c0244011f01a30047c0134011f008f009ac0b8c026b012d009ac064c026b02c5009ac18d4026b04bd009ac1b740ab1008f84a38023e01d2008f82ab8023e0aee008f82b98023e0ade008f82c08023e0c82008f84578023e0eda008f81db8023e006e07f28044c251c011302d70044c10b4011304c30044c129c011302cf0044c1a740113007b0044c03e4011305490044c03a4011305570044c15dc011305730044c15bc0113043d0044c10ec011302ad0044c11340113058b0044c045c0113004d0044c0224011f05810047c1904011f08af0047c1db4011f03b70047c00dc0fe5) (ReplayFast.packedGroup 3 0x191809f8064610fa019180aa8064602c6086080bfc251c02ff000500bfc129c02ff054f00bfc13cc02ff08e700bfc113c02ff004500bfc158c02ff025b00bfc1dbc02ff086700bfc07ec02ff048700bfc150402ff02cf00bfc095402ff025100bfc0b8402ff064b00bfc15cc02ff006300bfc0b6c02ff044d00bfc0f6c02ff07ab00bfc162c02ff023f00bfc099402ff08ef00bfc0b6402ff02e700bfc1a1402ff068700bfc19fc02ff067b00bfc1e2402ff04bd00bfc159c02ff076b00bfc079c02ff013100bfc1f9c02ff055b00bfc06ac0ce9013584a3804d60c96013582a7804d6000a013583b7804d610ce01358253804d609e601358473804d6011200dc8081c251c020700810081c113c0207))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1918253806460a9e019180028064609e6019184738064604aa01918325806460ae6019183b78064610ce019180fd8064605b60191822680646008a019181ed806460f56019182c58064605ce01918341806460d0a01918343806460cf60191831e80646040a0191825e806460ed6019182c180646053a019182418064603ae01918098806460c6a) (ReplayFast.packedGroup 0 0x19184a38064600c601918227806461216019182b58064602060191809a806460c22))))
def a7 : List (Nat × Nat) := [(29,0x4680fa05a01e806c02400a), (64,0x7281ac0aa04e), (68,0xf2070836c19e0a004e8244116010), (71,0x7281ac09c021), (129,0xe504e01ac09c01c), (154,0xb000e5070827409c010), (191,0x620072834013a08e03581800a004e), (200,0x62008083b81ca0e1035814009c01c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f00c8c05a40323006700c8c0a140323028900c8c1dac0323055d00c8c187c014100a780318029e0d3a00a7816d8029e089e00a780228029e07b600a783d58029e121600a782b58029e089a00a782578029e095600a782538029e02a600a784a18029e0ee200dc802dc1a7400b702d5002dc0b6c00b702d1002dc095c00b70105002dc1dac00b7016f002dc04b402b1005984a3801660102005982a780166000a005982798016611f2005981ec80166096e005982ab801660aee0059800f8016605d20059804780166089e0059816a801660ee6005982a580166083e005982538016611ce00598167801660ede005984338016605360059826d80166089a00598455801660b920059820380166080a0059802c8016e0832005b820d8016e083a005b80318016e0d3a005b82b98016e0206005b816d8016e008a005b81ed8016e0f56005b84858016e0ad6005b82578016e0956005b802d8029e01ba00a783b88029e014e019181688064604ae01918082806460ed6019180b780646025a01508053c251c014f00050053c153c014f02eb0053c129c014f04f30053c239c014f076f0053c121c014f05410053c040c014f00810053c23e4014f03d90053c12dc014f05570053c15dc014f001f0053c0ba4014f008f0053c113c014f02d50053c1dcc014f054b0053c107c014f02cf0053c219c014f029b0053c136c014f044d0053c22ac014f05c90053c101c014f04050053c0164014f005b0053c242c014f056b0053c0374014f00790053c08f4014f01fb0053c074c014f01d10053c0acc014f06550053c12ac014f04af0053c15cc014f00630053c1dc4014f04190053c1074014f069d0053c0b6c014f00450053c0f6c014f07ab0053c0944014f02050053c1ee4014f02e10053c1a14014f02c50053c1574014f076d0053c027c014f012d0053c05a402a1007984a3801e60a9e007983b7801e610ce007980e9801e60caa007980fd801e6047e007980f1801e6092e007983588081200b70947002dc153c00b702e9002dc106400b702d5002dc023c00b70063002dc0b6c00b7044d002dc129c00b7044f002dc011400b703db002dc1eac00b7058b002dc001400b7076f002dc121c00b704f3002dc239c00b70541002dc122400b702a1002dc184400b70249002dc08fc00b702d3002dc097c00b70945002dc04fc0b05005984a380166011e005980318016600d60059815680166089e00598485801660ad60059800280166053e0059826a8016609a600598026801660aea0059806e80166009e0059832d81e42003f0947000fc0204003f054f000fc0014003f04f3000fc23e4003f03d9000fc12dc003f0557000fc15dc003f0103000fc018c003f044f000fc242c003f056b000fc0114003f04a7000fc239c003f0563000fc096c003f064b000fc0954003f0135000fc203c003f001f002cc1f8400b3052d002cc064404c9001f84a38007e0102001f82a78007e000a001f82798007e11f2001f81ec8007e00c6001f82278007e1216001f82b58007e0206001f80228007e0ac6001f809a8007e101e001f83088007e0542001f82538007e11ce001f812a8007e0c96001f825b8007e0aae001f82bb8007e0ae6001f83b78007e10ce001f80fd8007e011e001f81ed8007e0f56001f81ee8007e02fe001f83ac8007e0322001f83b68007e0c36001f80538007e0d62001f81028007e053a001f80eb8007e0ab2001f831a8007e00b6001f80b58007e02b6001f80b18007e0c6e001f800f8016610c2005982ec801660aea0059802c801e60d8a0570802dc15cc00b70559002dc18d400b7061b002dc04b400b70611002dc0a8400b702db002dc129c00b7044d002dc162400b707e7002dc054400b7083b002dc118c00b70575002dc01cc00b706c5002dc02c400b70079002dc15c400b70637002dc016c003d00a784a38029e010200a782a78029e000a00a782798029e11f200a781ec8029e096e00a782ab8029e0aee00a782b98029e020600a783b78029e10ce00a7805380666097a0199832c81562014f09470053c018c014f04a70053c153c014f00050053c13cc014f08e70053c113c014f00450053c0f6c014f07ab0053c040c014f00810053c23e4014f03d90053c12dc014f05570053c15dc014f090b0053c15ac014f01350053c203c014f01910053c1db4014f061b0053c04b4014f06110053c096c014f076f0053c219c014f01fb0053c121c014f05410053c0b3c014f02550053c0944014f02e10053c136c014f008f0053c0b6c014f03dd0053c1134014f05890053c0a6c014f02e90053c0ad4014f06350053c0664014f07e70053c0544014f083b0053c118c014f041d0053c15d4014f054b0053c20bc014f000d0053c1574014f00730053c01e4014f00a700d1c17f40347009f00d1c101c0b91019984a380666094e019982a780666000a019982798066611ce0199822780666008a019981ed806660f5601998081806660eda0199831a80666056a01998031806660c36019980968066605c601998485806660ad60199809a806660c220199812d806660ede019984338066603f601998243806660a82019981678066604aa019981288066605c2019980408066611f2019981ec80666096e019982ab806660aee019980478066602d6019980ad806660356019980b1806660c6e019980cb806660582019980cc8068e0cae01a383598068e0aba01a382ad8068e00ca01a3804b801da0333094700ccc129c0333054f00ccc0014033304f300ccc239c0333044f00ccc0114033303db00ccc1eac0333010300ccc1db40333063500ccc0ad40333006300ccc04b40333008100ccc23e4033303d900ccc242c0333056b00ccc04d40333080f00ccc18440333025500ccc192c033304b700ccc155c0333057700ccc136c0333076f00ccc219c033301fb00ccc023c0333044d00ccc0a6c033302cf00ccc0ba40333020500ccc183c0333029d00ccc17f40333086100ccc01cc033305c900ccc15d40333006500ccc1944064d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa781738029e02aa00a78097815ea00b701c7002dc05bc00b70059002dc158c00b7064b002dc095400b70265002dc0b9c00b7063d045f401660d3a04e4800fc251c003f054f000fc0014003f076f000fc219c003f04a7000fc13cc003f08e7000fc040c003f01fb000fc023c003f0081000fc018c003f006b000fc113c003f0045000fc0f6c003f07ab000fc1134003f029b000fc121c003f0541000fc0b3c003f02e9000fc23e4003f03d9000fc12dc003f04db000fc155c003f0577000fc15cc003f001f002cc0b5400b30773002cc152c00b308ab002cc107400b3041b002cc106400b305c9002cc101c00b30409002cc016400b702d9002dc1ef400b7005b0053c0944014f02e10053c029c0323) (ReplayFast.packedGroup 2 0x29e128e00a780028029e0eb200a783f08029e0f7a00a7816c8029e00c600a7816d8029e089e00a784858029e0ad600a780228029e094e00a782a78029e09e600a784738029e091200a782438029e0ac600a780bf8029e0c9600a7812a8029e026a00a782bb8029e04ca00a783088029e0aae))))
def a8 : List (Nat × Nat) := [(15,0x1ca06b02b013807c01c), (44,0x5800e206102f01600a0020), (45,0x1dacdde17106f036c1a009d03881b80d605e02c015c0a0020), (60,0x3b81b60d0067832813a0910470138038010), (83,0x170077839413a06b030014009c048)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8af002dc1ca400b70733002dc0e2400b702c5002dc00dc013d001f84a38007e011e001f80408007e00c6001f80358007e089e001f82a78007e000a001f83b78007e10ce001f814d8007e090e001f82538007e09e6001f84738007e0a82001f81748007e05ae001f80818007e003e005b821a8016e0f0a005b83bc8016e0882005b82218016e088e005b802d8019600ca00738039801d605420075843d801d600ea0079803c8029e025e00a781648029e0b8a00a7802c8029e09e200a7808b8177200e709470039c007c00e7005b0039c019400e7054f0039c0ba400e704450039c110c00e704410039c023c00e700630039c01ac00e7044d0039c129c00e7044f0039c011400e703db0039c1eac00e7058b0039c242c00e7056b0039c001400e704f30039c239c00e700dd0039c01cc014f00d90053c097c014f00590053c160c014f01c50053c04fc0de5007584a3801d600c60075800f801d600b600758032801d60d3a007582a7801d605d200758223801d6088600758220801d60ef20075821a801d6020600758047801d605b600758035801d6055a00758227801d6008a007581ed801d607ba00758253801d6089a007582c4801d6000a007583b7801d610ce0075814d801d6090e00758279801d611ce007582a0801d605420075843d801d600f200758164801d600b20075808b801d602de00758023801d609e2007582dc801d6003a0075832d801d6107601548039c251c00e7001f0039c016c00e700650039c0b5400e7054f0039c0ba400e704470039c110c00e704410039c023c00e700630039c0b6c00e7006b0039c0ab400e7044f0039c242c00e7056b0039c001400e7076f0039c121c00e704a70039c13cc00e708e70039c150400e704890039c037400e700d90039c092400e700590039c08fc00e701170039c0a7c008d006584a3801960a9e00658002801960ede0065843380196094e006582798019611ce006580818019603f6006580478019600c60065822680196089e006580228019607b6006583d5801960b1600658485801960ad600658243801960a8200658167801960946006582b18019604b6006583258019604aa0065809a80196110600658128801960c22006581708019600ea00658164801960a5a00658003801960eda006580968019600220065817280196051200658053801960d2a006583588019605220065810280196053a006582418019603ae0065803e8019610c6006583fd801960ad2006584218019610f20065831a801960ade006582b98019602e60065847f80196056e0065836280196045200658032801ce122200738158801ce00e6017f8435805fe02c6017f813d805fe108a05668053c251c014f04a70053c153c014f00050053c13cc014f08e70053c113c014f00450053c158c014f025b0053c1dbc014f08670053c040c014f01fb0053c121c014f05410053c0b3c014f02550053c0944014f02e10053c018c014f03db0053c1eac014f00070053c1db4014f012d0053c0044014f02890053c192c014f02670053c01d4014f052d0053c0b24014f090b0053c15ac014f01350053c1844014f08830053c1de4014f07850053c10d4014f008f0053c0204014f044d0053c162c014f029b0053c0b5c014f04af0053c12a4014f00a700bfc074402ff05ed00bfc081402ff02b300bfc0a8c02ff060900bfc0b1402ff065900bfc1acc02ff007d00bfc23b402ff086300bfc171402ff084700bfc07c402ff056900bfc212402ff056700bfc1e7c02ff087900bfc003402ff090900bfc01cc02ff016304224029e128e00a780318029e025a00a783088029e011e00a782278029e0a9e00a780028029e0ede00a784338029e090600a780eb8029e00fa00a784318029e0ad200a7843c8029e0ade00a780b98029e056e00a78322808b200fb04f1003ec0bf400fb02f7003ec18cc0049001182a78004605d2001182228004608860011803180046089a0011825380046089e001180228004607b6001183d5800460b16001180088160a000f054f0003c0ba4000f04450003c110c000f00630003c1134000f04a70003c113c000f00450003c0f6c000f07ab0003c162c000f06870003c19ec000f063d0003c1dac000f05830003c04b4000d007584a3801d60c96007582a7801d60ede00758433801d6047e00758132801d608fe007583428081200b70947002dc153c00b702e9002dc007c00b70445002dc110c00b70005002dc1dbc00b70867002dc129c00b704f3002dc239c00b70103002dc07ec00b70063002dc113400b7044f002dc011400b703db002dc1eac00b7058b002dc121c00b70541002dc0b3c00b707bd002dc1d6400b7005b003ac158c00eb064b003ac095400eb0251003ac099400eb02e1003ac1a1c00eb067b003ac18f400eb076b003ac160c00eb012d00034016e128e005b802d801d6000a007583ac801d60fc2007582a7801d605d20075800f801d6088e00758221801d60ef2007583c2801d6086a007583b7801d610ce00758253801d609e600758473801d60206007580fd801d6011e00758040801d600c600758035801d6089e00758485801d60ad60075814d801d6090e007582a0801d605ae00758069801d601b2007582e2801d601ba007581f4801d607da00758278801d60caa007580e9801d60df6007582ee801d603a2007580f1801d605ee0075803e801d605660075815c801d602620074802dc251c00b70005002dc1d6400b707bd002dc0b6400b7054f002dc0ba400b7001f002dc111c00b70445002dc110c00b70441002dc1de400b70785002dc10d400b70103002dc023c00b70081002dc018c00b702db002dc01ac00b702ad002dc113400b704a7002dc113c00b70045002dc0f6c00b707ab002dc162c00b7076f002dc219c00b7029b002dc13cc00b708e7002dc0b5c00b7005b0053c029c02ff069d00bfc016402ff011700bfc071402ff004700bfc1bcc02ff04f100bfc160c02ff07fb00bfc171402ff026d00bfc04bc02ff084100bfc196c02a9) (ReplayFast.packedGroup 4 0x7384a3801ce094e007382a7801ce000a00738279801ce11ce00738226801ce089e00738022801ce07b6007383d5801ce0b1600738035801ce00c60073800f801ce0d3a0073802d801ce011e0073808b801ce1002007380d4801ce022a0073816a801ce055600738040801ce055a007383b7801ce10ce0073814d801ce090e007382a0801ce059e00738174801ce091200738478801ce00e600758171801d60dd200758077801d6118200758448801d611ca00758170801d604a200758154801d6009600758223801d607e605c88039c251c00e704a70039c001400e708f10039c046400e701150039c045c00e702d50039c007c00e7008f0039c020400e700630039c01ac00e7044d0039c113c00e700450039c0f6c00e707ab0039c162c00e7054f0039c1dbc00e708670039c0a6c00e704f30039c239c00e702cf0039c0ba400e704ad0039c12ac00e704890039c121c00e705810039c190400e708af0039c0a1400e707290039c1ccc00e707170039c1a4c00e702c50039c0b4400e705070039c224400e7026d0039c019400e7055d0039c0e6400e703890039c155c00e7065b0039c218400e7000f0039c25140af50065840080196055a0065801b801960f52006580258019607e2006582238172200b7011f002dc071400b704ad002dc12ac00b70131002dc117400b7045b002dc04b400b70459002dc160400b708bd002dc190400b7))
def a9 : List (Nat × Nat) := [(3,0x4041ca0e103d01ac0ae04e), (8,0x3f81ca07a03601ac0ae04e), (15,0xe5035813807c01c), (45,0x3b585841ca0db04001c40da06b02f00f803e01d), (50,0x23c07202f01680a804701f00ec04402000f8074014004), (57,0x16107f83940dc06b030817809c03e), (62,0xe505d02b012006c0180080022005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6780408019e00c6006780358019e089a006782538019e07b6006783d58019e0b16006782a78019e000a006783b78019e10ce0067814d8019e09e6006784738019e059e0067847c8019e0ec2006781ec8019e096e0067826d8019e0a96006782ab8019e1156006782e48019e080e006782048019e1002006780298019e014a0067803a8019e00ce008b82c18022e025a008b80c28036a003b0947000ec113c003b0045000ec016c003b0563000ec007c003b02ab000ec023c003b0081000ec018c003b02db000ec01ac003b044d000ec129c003b03db000ec1eac003b058b000ec153c003b0005000ec1dbc003b0867000ec0a6c003b04f3000ec239c003b02cf000ec0ba4003b0797000ec23e4003b0761000ec0f64003b0725000ec12dc003b04db000ec152c003b0569000ec155c003b08ab000ec1074003b0419000ec15dc003b05c9000ec101c003b0409000ec0074011705830045c04fc0117069f0045c0134011701530045c05ac011701c70045c05a4011701ab0045c019c011701850045c1ba4011701b10045c18dc011702dd0045c0b04011700790045c04b4011708d30045c05f40acd00798256801e609520079833f8233a00cf04ad0033c12ac00cf05810033c19ec00cf00610033c20ac00cf07290033c0b8400cf055d0033c0b140141004d82b9801360572004d832d801360e7a0574800ec251c003b006b000ec1e5c003b044f000ec129c003b054f000ec0014003b04f3000ec239c003b02cf000ec1dbc003b0867000ec0a6c003b0081000ec23e4003b03d9000ec136c003b044d000ec007c003b02ab000ec1d84003b054b000ec22ac003b05c9000ec1014003b0407000ec0ba4003b0419000ec1074003b04b7000ec155c003b0045000ec016c003b0563000ec096c003b008f000ec018c003b02db000ec0ab4003b02e5000ec019c003b00ff000ec04b4003b061b000ec0404003b0075000ec014c003b015d000ec0134003b0151000ec0564003b029f000ec1844003b008b000e401d6128e0075800f801d6000a00758253801d60a9e00758279801d611ce00758227801d6008a0075802d801d60ac60075812d801d605ca00758167801d60ede00758433801d6053600758040801d611f2007581ec801d609b600758226801d60556007583b0801d60a9600758455801d60b920075825b801d60aae00758174801d6083a0075820c801d600ce00758374801d600c60075830d801d6025a0075831e801d6080a00758203801d6080600758047801d605b600758035801d6055a00758485801d60ad600758257801d6095600758449801d6008600758168801d6053a00758498801d601ba00758308801d60012007580a8801d60646007580af801d60fca0075810d801d6009a0075800980c9200b70947002dc007c00b702ab002dc023c00b70081002dc018c00b7006b002dc113400b7044f002dc153c00b70005002dc1dbc00b70867002dc0a6c00b704a7002dc13cc00b708e7002dc0b3c00b702e9002dc130c00b702d7002dc0b5400b7069d002dc016c00eb02d3003ac1e5c00eb00f9003ac23e400eb0761003ac152400eb03d9003ac12dc00eb04db003ac152c00eb0557003ac22ac00eb041d003ac106c00eb0419003ac172400eb0067003ac1ba400eb00ef003ac041400eb011504494019e128e006780318019e089a006782538019e089e006780228019e07b6006783d58019e0b16006782a78019e000a006782798019e11ce006782568019e0956006782c08019e00e6006783208019e115e0067816c8019e04da006783998019e064a006781918019e0262006783f78019e02d205ea802dc251c00b70063002dc1a7400b7001f002dc023c00b70081002dc01ac00b702ad002dc113400b704a7002dc113c00b70045002dc0f6c00b707ab002dc162c00b7054f002dc001400b7076f002dc219c00b7029b002dc13cc00b708e7002dc0ba400b702d7002dc12b400b704ab002dc016c00cf00750033c01e400cf02d10033c03bc00cf00ed0033c160400cf07170033c0b8400cf02850033c22f400cf01b90033c200400cf00670053c1e14014f07790053c111c014f05c50053c13c4008d006784a38019e095a0067802d8019e00f2006781688019e003e006780778019e0956006782268019e094e006782278019e008a006781ed8019e0f56006782c58019e0b020067838b8019e05c2006780318019e0d3a0067803a8019e0a9e006780028019e09e6006784738019e050a0067845e8019e0372006780408019e00d60067847c8019e07b20066803cc018c00f3069d003cc0b5400f3008f003cc020400f3006b003cc153c00f30005003cc13cc00f302e9003cc042c00f3084f003cc106c00f30441003cc034c00f3054b003cc23e407b1007584a3801d600b600758031801d60d3a0075816a801d6003e00758047801d6010200758035801d6089a00758253801d6089e00758022801d607b6007583d5801d60b16007582a7801d6000a00758279801d611ce00758167801d605d20075816b801d605b20075822c801d6027e0075822f801d60b0600758478801d600e600758171801d60dd200758077801d6118200758085801d6109e007580cf801d6033a0075820d801d6088200758069801d61002007584488172a00e705830039c12b400e704ab0039c160400e706410039c0a1400e707290039c1a4c0525005b84a38016e00c6005b834e8016e003e005b80358016e089a005b82538016e089e005b80228016e07b6005b83d58016e0b16005b82a78016e000a005b82798016e11ce005b82568016e0956005b80d48016e00b600738039801d605b20075809f801d608be007582c1801d6118200758478801d605c600758320801d6050a00758394801d60d2602928039c071400e701170039c020400e7006b0039c113400e704a70039c113c00e700450039c0f6c00e707ab0039c162c00e7054f0039c001400e704f30039c0ba400e70073003ac160c00eb06f3003ac111400eb08f9003ac0f6400cd) (ReplayFast.packedGroup 4 0x784a38001e003e000782448001e090e000782a78001e00ce000783c28001e00ea000782ab8001e0af6000780788001e000a0007825b8001e07b2000780c68001e0dd2000780318001e0c36000780968001e05c6000781748001e088e0007800e8001e094e000782798001e11ce000782278001e008a0007802d8001e0ac60007812d8001e011e0007816d8001e00d6000781568001e1216000782b58001e0ede000784338001e095e000782558001e094a00078003802060022008183a48020605120081831f80206033e008180d08020603560081828380206008e0081816c8020604da00818420802060cb6008180098020602aa0081806e80206085600818212802060bf2008182da802061086008181598020603aa07e4803ac251c00eb001f003ac1ba400eb0063003ac04b400eb054f003ac0ba400eb0067003ac111c00eb001d003ac001400eb04a7003ac13cc00eb08e7003ac113c00eb0045003ac016c00eb0563003ac096c00eb02ab003ac023c00eb006b003ac1dbc00eb0487003ac150400eb02cf003ac15dc00eb0573003ac15bc00eb0879003ac15a400eb0863003ac0fa400eb03eb003ac13c400eb05dd003ac014c00eb0891003ac010c00eb02d1003ac0aa400eb0037003ac094400eb055d003ac0b8400eb028900084019e128e0067800e8019e089e006780228019e00b6006782b18019e003e006781558019e011e))
def a10 : List (Nat × Nat) := [(3,0x39417607d03d01ac09c03e), (14,0xe5035817c09c03e), (38,0x1880afc0e504581c4062004), (45,0xe5035818409c03e), (51,0xe5035815809c03e), (57,0x1dac1dc0e506f036c0fc07c), (58,0xc900e503e81ac09c03e), (60,0xf907b03941c20b8)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5780ff8015e0e0a005784a88015e0a160057848d8015e1166005783058015e055e005783508015e0c92005783548015e0d4a0057849f8015e0686005782208015e0886005783958015e097a005782b28015e0b26005781888015e102a005783768015e0c620057806c8015e0ce2077e8010c251c004305730010c15bc004300050010c21dc0043054f0010c1dbc004304870010c129c004304f30010c239c004305410010c219c004304890010c23c4004308590010c09b4004306450010c08fc004302c90010c008400af03e5002bc143400af0839002bc179c00af01ff002bc1ddc00af0705002bc192404910021800380086094e00218252800860946002180228008607b6002181ee800860f56002180108015e0afe005782c58015e089605868010c251c004305730010c15bc004300110010c0014004308770010c2164004306450010c153c0043076f0010c121c004304a70010c13cc004308e70010c1504004308f10010c09b40043023f0010c007c004306bb0010c219c004305f70010c1564004306330010c135c004306310010c0b24004302e50010c15b40043056b0010c128c004300730010c186c0043013b0010c008400af063d002bc220c00af0507002bc0a4400af00dd002bc0b8400af0613002bc01f400af0055002bc0acc00af0229002bc08b400af02b1002bc085400af0571002bc21ac00af027b002bc159c00af062b002bc211400af016b031b40156128e005580028015610f2005582b4801560a9e005584318015609ae0055809d801560c36005580228015607b6005581ee8015600220055831980156000e005582538015609e60055847380156059e005583b78015605d20055816b80156094a005582518015600aa005783f38015e08a6005782c38015e0b12005783f88015e034a089a802ac251c00ab02e3002ac05a400ab01ab002ac1fc400ab009f002ac151400ab0407002ac21fc0b99002184a3800860ae6002182ac8008610b20021826b80086094e002182a780086000a002182798008611ce002181368008605ca002184788008600e60021809d8008610ee002182b7800860c8a002183b780086090e002182a080086047e0021800f80086008a002181ed800860f5600218008800860c66002183188008605920021843380086094600218244800860ac6002181248008605420021837a800860d820021837b8008605660021824180086090a00218158800860042005580f28015605320055802a8015e0dfe005781498015e05ba005783218015e0ace0057813e8015e041e005782b88015e0c56005784228015e0252005780b08017200ab0947002ac15cc00ab0559002ac04ec00ab0633002ac18c400ab056f002ac0b8400ab0499002ac015c00ab07f3002ac081400ab05ed002ac182400ab0685002ac1acc00ab02a3002ac23b400ab055b002ac204400ab01f1002ac15c400ab04cd002ac015400b70567002dc01dc00b7016304224015e05c60057835d8015e006e0057807781d5a004309470010c0b8c004306bb0010c1a24004306550010c141c004307f30010c0b84004300370010c03bc0ead001f84a38007e0592001f82a78007e000a001f83b78007e10ce001f82538007e09e6001f84738007e0912001f82438007e1232001f82f18007e010a001f832480922002303730008c1574002308790008c155c0023056900c44001e128e000782a78001e000a000783b78001e10ce000782538001e09e6000784738001e089e000782268001e008a000781ed8001e0f56000782c58001e00d60007800380046058e00118346800460cba0011835d800460b06001180088007e10ee001f81368007e003a001f82ae8007e11fe001f82ab8007e0ae6001f80c48007e0ade001f843c815a2003b0289000ec20bc003b06b1041440046128e0011803580046000e0011832e80046089e0011825280046094600118438800460aea00118420800460aee001180108155a000f09470003c023c000f00630003c01ac000f044d0003c129c000f044f0003c0114000f03db0003c1eac000f058b0003c153c000f00050003c13cc000f08e70003c0ba4000f04ad0003c12ac000f001f0003c016c000f05630003c0074000f00670003c1114000f04470003c001c002305810008c19ec002300610008c1cb40023082b0008c1ccc002302e10008c160c00230011002bc04fc00af069f002bc1e9400af0131002bc00dc0711000784a38001e0a9e000781748001e00ce000782238001e0f0a0007800e8001e003e000781558001e011e000780318001e00d6000781568001e089e000780028001e0ede000784338001e095e000782558001e0912000782438001e05c6000780968001e0c36000783748001e00ea000782ab8001e096e000780c48001e0af6000781ec8001e0ad2000780c68001e01e20007843c8001e0ade000782b98001e000e005780258015e00a6005780cf8015e007e005780ca8015e053a005780078015e0316005784218015e11fe0057810e81f92000f09470003c113c000f00750003c155c000f01890003c15a4000f08790003c15bc000f05730003c019c000f04350003c153c000f07790003c0014000f076f0003c219c000f029b0003c1224000f04870003c1e14000f057b0003c1054000f05bf0003c007c000f00f10003c12dc000f03d90003c0634000f06e90003c018c000f012d0003c129c000f04f30003c239c000f00450003c016c000f05630003c096c000f008f0003c01ac000f044d0003c0f6c000f07ab0003c162c000f04490003c0aa4000f00370003c23fc000f0007002bc0b8400af0467002bc117c00af0185002bc160c00af063d002bc18fc00af0507002bc09b400af0841002bc196c00af00570043c0204010f08430043c0874010f06ad011b40206056a00818007822c200af065b002bc186c00af02e3002bc0b6c00af02d7002bc12a400af00b1002bc024c00af01a1002bc058c00af0637002bc021c00af0193002bc055c00af00570040c06040255) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4a90004c128c001304890004c178c001308f30004c07fc001307050004c1a64001309510004c246c001308b30004c182c001306a10004c1924001306a90004c1a940013093f0004c081c001307f30004c1cdc001304bd0004c1d54001300dd0004c205400130009000fc007c00b702b5002dc0afc00b702bd002dc14f400b7023f002dc21d400b705cf002dc089c00b70235002dc12cc00b702df002dc0a0400b702cd04744015e128e005782b98015e0ade005782b68015e094e005782a78015e000a005782798015e11ce005781678015e0ede005784338015e05d2005782618015e0afa005781f28015e0a1a005781bb8015e0f4e0057841c8015e0f5e005782f38015e0d22005781ed8015e11e6) (ReplayFast.packedGroup 2 0x7e000e001f82a78007e05d2001f82538007e094a001f82518007e0866001f826f8007e0b1205868004c251c001305730004c15bc001300110004c015c0013056d0004c15ac001300050004c21dc0013054f0004c1dbc001308670004c0a6c001304870004c129c001304f30004c239c001305410004c12b40013))))
def a11 : List (Nat × Nat) := [(3,0x3940d604e), (4,0x18801fc0e505d02bc09c01e), (8,0x5d007282e809c03a), (14,0xff077036c17c0bb057823811602e), (15,0x38b83940ae04e), (16,0x18801fe0e505d02bc09c02e), (42,0x5d0078039417407d03d014009c03e01680a8044004), (43,0x18801fc0e50578138076023), (64,0x4b00d804d01800b405401d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1182078004608160011817480046059e0011828580046088e0011822280046056e00118409800460be60011816c8004602860011834d820d2001b09470006c0024001b054f0006c0014001b076f0006c219c001b04a70006c13cc001b08e70006c001c001b00450006c20e4001b03570006c07fc001b091b0006c22cc001b072b0006c196c001b08850006c23cc001b04a30006c1294001b05110006c103c001b040b0006c0ba4001b04c30006c0b3c001b050b0006c111c001b04450006c015c001b05570006c15dc001b05730006c24f4001b076d0006c0b1c001b06930006c1a6c001b04bd0006c17cc001b009d04184001e128e0007802b8001e0aae000782bb8001e0ae6000782b78001e0ada000782b58001e00120007815b8001e094e000782a78001e000a000782798001e11ce000781678001e0ede000784338001e09860007816b8001e07b6000781ee8001e0f56000783d78001e003e0007802d8001e10f2000781ec8001e0ad20007826d8001e00c6000782a58001e0ec2000780fd8001e000e000d82f180036125e000d847980036110a000d848d800361166000d8329800360a92000d849e800360eda000d83958003611ee000d832f800360d26000d816d800360022000d825e800360ed2000d802f80036030e000d806e80036101e00548003c251c000f054f0003c0014000f076f0003c219c000f04a70003c13cc000f08e70003c0f6c000f07af0003c0f74000f001f0003c015c000f05570003c15dc000f05730003c15bc000f005b0003c0f64000f08790003c15a4000f04db0003c018c000f054b0003c1d84000f01fb0003c0aac000f056d0003c15ac000f00090003c1974000f00670003c1dcc000f02550003c192c000f01350003c004c000f00070006c1564001b06590006c075c0409000784a38001e000a000782538001e0a9e000782798001e11ce0007802b8001e0aae000782bb8001e0ae6000782b78001e07ba0007802d8001e07b2000783d78001e10f2000782b48001e09b6000780318001e0a960007800f8001e0ee60007812d8001e0ede000784338001e0ec2000780fd8001e090e000782a08001e059e0007812a8001e04a2000781708001e0c960007816a8001e0f56000780048001e000e000d80088003600ba000d802f80036050a000d831e800360ed6000d8132800360592000d812080152000f09470003c015c000f05570003c15dc000f05730003c15bc000f03dd0003c016c000f03d90003c129c000f07af0003c21e4000f05690003c136c000f00630003c152c000f056d0003c15ac000f001f0003c1d84000f054f0003c0014000f04f30003c1dcc000f01350003c0034000f08e70003c096c000f076f0003c219c000f01fb0003c121c000f05410003c0b3c000f02550003c0944000f02e10003c0024000f06190003c1eac000f02b70003c001c004302e90010c130c004302d70010c1294004304a30010c0a1c004302890010c1dac004305490010c04f4004306350010c1884004300210035c162400d705870035c114c00d704550035c13f400d701bd00d84002600ae000982ab800260aee00098004815d200af054f002bc001400af04f3002bc12dc00af00e9002bc0f6400af08fd002bc23e400af03db002bc007c07b9000984a380026000a0009843b800260a9e000983b78002610ce0009814d80026090e000982538002609e600098473800260a82000982b9800260ade000980048015e04060057810f8015e0f6e005783288015e03a2005780358015e00e20057841c8015e008a0057843c8015e07b6005782b48015e07ba0057800f8015e00b60057802b801d607b2007582a5801d609b600628038c0d5c0bc5006b84a3801ae053a006b82a7801ae000a006b83b7801ae10ce006b8253801ae0912006b8479801ae0eee006b84a8814f200af0947002bc104c00af0415002bc001400af0877002bc153c00af076f002bc121c00af04a7002bc13cc00af08e7002bc150400af0867002bc002400af0203002bc0a6c00af021f002bc074400af029d002bc15cc00af07b7002bc156400af0651002bc0b0c00af056f002bc15b400af056b002bc001c00af02cf002bc0ba400af04c3002bc0b5c00af04a5002bc128c00af050b002bc23e400af03db002bc0f6400af03dd002bc1eac00af07af002bc1c9400af04b7002bc1d8400af0569002bc155c00af0657002bc209c00af0829002bc08e400af00dd002bc0b8400af049d002bc0a1c00af0289002bc0aec00af085d002bc254400af076b002bc152400af05e3002bc222c00af013d002bc188400af068d002bc019c00af0021002bc162400af0587002bc114c00af0455002bc115c00af087f002bc06c400af0405002bc070c00af01bb002bc06fc00af01c9002bc18dc00af0071002bc17cc00af0197002bc08c400af009702ad40086128e0021821b800861136002182c68008603360021829181552001309470004c15cc0013056f0004c15b40013056b0004c153c001300050004c13cc001300110004c0084001300570004c0114001308790004c0f6c001305690004c0f74001300090035c007c00d7005b0035c0f6400d704db0035c018c00d7054b0035c1d8400d700670035c017400d704cb03b94019e0c06006783098019e026a05628031c251c00c700070031c153c00c700050031c1dbc00c708670031c0a6c00c702e90031c0bac00c704a70031c129400c704a30031c22ac00c700b90031c138400c705870031c163400c7043702c440176128e005d80228017607b6005d81ee80176003e005d83d580176000a005d82a7801760ede005d824380176094e005d82798017611ce005d82a080176059e005d843380176094a005d83b0801760ee6005d80fd8017604aa005d81288017605c2005d81458017605c6005d833d81db200b70947002dc007c00b70007002dc153c00b70005002dc1dbc00b704f3002dc129c00b704a5002dc128c00b708b9002dc23e400b70417002dc10bc00b7087f002dc16240b0d) (ReplayFast.packedGroup 3 0x2e90007c0b3c001f050b0007c110c001f04410007c15f4001f00810007c0464001f000f0008c0b1c002306b70008c1ae4002306610008c2474002303730008c19240023082b0008c1594002300ef00854003e128e000f80038003e11fa000f81ec8003e129a000f82618003e106e000f82a58003e0f8e000f82538003e0946000f82528003e008a000f82888003e0b16000f82558003e00ae000f82ab8003e0aee000f82b98003e095a000f82a78003e000a000f83b78003e10ce000f82798003e11ce000f841c8003e06ae000f80ff8003e1236000f84598003e0e56000f839c8003e081a000f80068003e0686000f80048003e0cb6000f80408003e013a000f83768003e001e0011815a8004611e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8670007c129c001f04f30007c239c001f08390007c0d5c001f01ff0007c246c001f08b30007c1cac001f065b0007c130c001f07c70007c128c001f04a50007c1444001f058b0007c12ac001f00570007c155c001f05770007c15cc001f04ad0007c23f4001f03d90007c2534001f08370007c152c001f07390007c2214001f07af0007c1034001f) (ReplayFast.packedGroup 1 0x4c251c001300070004c01140013000d0004c0d0c001300090007c153c001f00050007c1dbc001f))))
def a12 : List (Nat × Nat) := [(3,0x1bbc1ca04e), (4,0x39409c02d), (43,0x19cc1ca04e), (56,0x2e8039413c01e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5002ac129c00ab0489002ac23cc00ab0885002ac179400ab093d002ac1a2400ab07cb002ac082400ab02a1002ac091400ab046f00f04004e128e001380088004e10ce001382468004e0012001380078004e055a001380028004e094e001384838004e0ab2001381c58004e071e0013843c8004e0ae6001382b48004e0aee001382ab8004e096e001381ec8004e11fa0013847c8004e07b60013825f8004e0f56001382a88004e0b16001384798004e110a0013849e8004e068a001380108004e00260055835a801560d9a005580228015609ae005582f28015611a200558443801560d120055833c801560c720055848d801560722005581c68015611ee005581c980156072a005582508015601be005580b8801560bf600558077801560712005580c3801560216005580e2814aa008b02f70022c1564008b04af0022c12a4008b06110022c189c008b065b0022c1c84008b03790022c2434008b02110022c073404310021825680086095600218173800860e560021830d800860e52076a8009c251c0027048d0009c00240027000f0009c0044002702f70009c210c002709070009c21e4002705690009c00140027038b0009c1564002705730009c15dc002705570009c12dc002703d90009c23e4002704bf0009c15440027001f0009c2214002704a70009c23cc002702ad0009c12ac002704a90009c1224002704870009c004c004302c90010c17a4004305d50010c02fc004305170010c135c004305e50010c2344004308870010c09dc004306890010c18e4004303910010c0e340043026b0010c0824004303950010c037c004301710010c2434004302a50010c197c004305ab00d64007e128e001f81568007e094e001f84428007e11e6001f849e8007e10ce001f814b8007e09c2001f80028007e0912001f81fb8007e0a3e001f829f8007e0e42001f83528007e03ca001f823782492002709470009c00140027038b0009c1234002705590009c15cc002705770009c155c002704b70009c0f64002708f90009c12fc002705510009c0ab4002700090009c003c002704a70009c2214002708f30009c24f4002703450009c23f4002709070009c21e4002705690009c210c002702f70009c0044002708670009c12bc002704a90009c121c00270013000fc24b4003f0209000fc23dc003f049b000fc11bc003f01e9000fc07b4003f0389000fc0ccc003f0387000fc1bac003f0667000fc1af4003f001f0010c19b4004306370010c1834004300ab0010c04840043079f0010c1e84004309050010c158c004305350010c23bc0043024303904007e128e001f80028007e097e001f82a88007e055a001f82538007e110a001f84798007e127a001f81a28007e0cce001f80098007e0ab2001f82b98007e0aee001f82ab8007e096e001f81ec8007e11fa001f83078007e0582001f831b8007e0156001f80908007e0f42001f82b18007e0a8e001f81218007e112e03148009c0014002702af0009c1924002706a90009c1a940027038d0009c0ccc002703150009c225c0027011103d040046128e001182468004600120011800780046055a0011800280046094e001182368004603fe001183ba800461236001184598004611e600118442800460e560011849e80046040e001183bb80046123a001180f780046055e00118350800460c920011825e800460976001181c6800460ae600118421800460716001181a280046062a001181998004601b20011834e800460aee0011842d800460c220011844b800460aae0011808880046096e001183d08004611f203d88007c251c001f00050007c0b5c001f06830007c0b1c001f06930007c1a54001f063b0007c193c001f06990007c1a6c001f000f0008c11b4002304bd0008c12ec002307750008c15cc0023090d0008c0bdc002308430008c0e2c002303230008c0e3c002303950008c0e1c002303890008c1cac0023082d0008c15dc002305030008c053c0023065b0008c155c002304c90008c12dc002301bd0008c0f64002304fb047c4003e128e000f834a8003e0d26000f81638003e000a000f82578003e0956000f82538003e094a000f84338003e052e000f80068003e044a000f82ac8003e05ee000f81c28003e1086000f81c58003e071e000f81ca8003e070e000f81c48003e0ae6000f82818003e09c2000f80a78003e0aee000f80348003e0aae000f825b8003e07b2000f847e8003e11f2000f81ed8003e097e000f807d8003e02f2000f83d58003e0aa2000f84998003e105a000f832d8003e035a000f80de814e2001b02b3043640026094e0009825280026081a0009841c800260f5e000981b78002606ae000981ed8002611fa000981ec80026096e000982ab800260aee000982b9800260012000d8349800360d2a000d8327800360d32000d83da80036097a086c8004c251c001304a70004c1ebc001303db0004c23f4001303d90004c12dc001305570004c15dc001305730004c20e4001303570004c0014001304c30004c0b3c0013050b0004c12fc001305510004c2214001308f30004c0dbc001304af0004c12ac001304890004c24f4001300070004c1a84001306a30004c1a94001302230004c12f40f95000784a38001e000a000782618001e059e000782538001e0f5e000781ed8001e0a160007825f8001e0aa20007841c8001e06ae000784798001e110a0007849e8001e06860007847e8001e07b20007825b8001e0aae000782bb8001e0ae6000782b78001e0ada000783d38001e081e000782058001e091a000781048001e11ee0007848e8001e054a000782ae8001e0552000780ff8001e0dd6000784338001e03da000780f48001e06e2000783838001e0b26000783ca8001e0152079a8002c251c000b04a70002c153c000b00050003c13cc000f076f0003c239c000f08670003c015c000f05570003c15dc000f05730003c001c001300450004c20e4001303570004c2214001301ff0004c22cc001300090006c12f4001b06930006c1a841239) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6c10035c1b1400d704d70035c0c5400d709050035c186c00d700030035c216c0e1100678159821a200c704af0031c12ac00c704a50031c1b0c00c7000d03f24017e053a005f83e58017e0dba053e8009c251c002700110009c219c0027005d0009c1234002700090009c003c002702ad0009c12bc002704ab0009c129c002704a50009c122400270013002fc088c00bf07b5002fc016c00bf0057002fc11ec00bf046f002fc11e400bf02eb002fc154400bf092b002fc23dc00bf07cb002fc003400bf02a1002fc1f4c00bf0759037b40176128e005d82678017608ee005d81758154200b70653002dc1a940f95005781568015e04120057824f8083200ab0947002ac135c00ab0867002ac0ab400ab) (ReplayFast.packedGroup 2 0x1d6000a00758281801d6096e007581ec801d611fa007581ed801d607ba0075835e801d6094e007582c4801d605ae00758252801d6094600758244801d6090e0075828b801d60eba007583a8801d6011a04c88035c199c00d702b90035c1a1c00d700050035c1cdc00d7))))
def a13 : List (Nat × Nat) := [(2,0x1ca04e), (3,0xe506d82f8140023), (4,0x72836c058023), (6,0xea05d02b815608a), (7,0x1ca0d605f827c058022), (8,0xe506d827c11602c), (9,0x1ca0db05e02c013e02c), (15,0x15f8aa80e506782f81600ac04f822801e004), (16,0x1d041ca0db06782f0160081), (34,0x2bf03941600ac04381c406202c), (42,0x72833c17c0b004f8234114070), (43,0x1b60be050027c12c08e), (45,0xcc050827c11a08a), (46,0x72827c11e087), (47,0xcc058827011a08a), (49,0x3941740b1056823011402c), (51,0xea05d02b015608a), (53,0x554072833c1620af05601f407c03c016007403200b), (58,0x33995501ca0ae03901c407603701800bc0440200090044018004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110009c152c002700f10009c00fc002700410009c0a74002702a30009c088c0027060501194004600a200118002800460952001182538004609460011824380046016e001184a58004601c6001182d4800460ae200118474800460dc6077a8007c009c001f06710007c1474001f00350007c0104001f04210007c03c40a95000b83458002e0c4203ce8001c251c000700010001c0024000702cf0001c0014000704a30001c1294000705150001c2534000704c30001c0b5c000704ad0001c12ac000704a70001c160c0007090f0001c0f540007036d0001c0d04000703070001c0f44000705490001c0e540007058b0001c03dc000706650001c1eac000703db0001c23f4000703d90001c1c94000704d10001c15a40007058d0001c14dc000705310001c0b9c0007061d0001c1ccc0ec5000184a38000600120001848580006059e0001824680006000a000182578000609560001825480006094e000182528000609120001824380006055a000180078000600220001843380006052e0001802e80006002600018304800060d0a0001835080006058a000183588000600ae000181528000608f6000182378000608f2000180f48000603da00018175800060f3e000182a88000611e6000184958000611ee0001848e800060e560001815480006093600018250800060bb600018034800060d5e00018035800060f96000182588000605660001800680006056e000181158000605b2000183ac8000604da000184778000600ee0001803a800060086000183088000601a2000180008000e07ae000381a08000e075a000381aa8000e07a20003830d8000e0cce0003807781e72000303e90000c0b5c0003082d0000c01f4000300870000c022c0003008d0000c061c000303530000c0ec40003032d0000c0cfc000303830000c000c0003000b0000c0004011f07d50047c0f2c0b89008d804f80236038201ae8045c0f3c0117034f0045c0e040117033d0045c061c011706170045c18bc0e19008780028021e09860087807d8021e01ea008782b18142a00fb03bd003ec0ce400fb03b9003ec0d2c00fb03a7003ec199c00fb00ef03ce401de094e00778383801de0aae0077825b801de01d2007781ec801de11fa0077847c801de07b600778219801de0f56007782c5801de0b0600778348801de0d1e03ae8021c0014008700750021c0344008706110021c242c008704a30021c1294008705150021c129c00870043003bc0d4c00ef0763003bc0f2c00ef032d003bc0c1400ef033f003bc0f3c00ef03ab003bc185c00ef082d003bc1e7400ef00ed003bc0e0c00ef0611003bc001400ef02d7003bc1c2400ef05d302a64010e0c22004380028010e0c3600438021801de0696007781aa801de0692007782cc801de069e0077807a801de030e00778336801de0cc6070c8021c0014008706170021c010c00ef033d003bc0ce400ef0341003bc03d411190075818e801d6061a00758185801d6104600758280801d606360075830d801d601de00758333801d60c4e079c8035c251c00d706af0035c1a8400d702ad0035c129c00d708670035c017400d700570035c11ec00d702eb0035c154400d7091d0035c126c00d706850035c128400d705db0035c0aa400d706b10035c1cac00d7048d0035c23dc00d7092b0035c23cc00d706090035c12a400d704af0035c11bc00d7079f0035c07b400d701e90035c0b1400d702cf0035c122400d702a10035c079400d707d30035c24c400d7029d0035c088400d702c90035c1d6400d705070035c1bd400d700750035c01ac00ef0627003bc196c06f5006b8002801ae0946006b8252801ae0a2a006b8261801ae094e006b8035801de0ed6007781a9801de0762007783b1801de067e007781e7801de0f5600778336801de01ea00778333801de0efe007781ed801de01c2050a803ac129c00eb0707003ac155c00eb04b7003ac03a400eb03d9003ac23f400eb08f9003ac0f6c00eb0433003ac1eac00eb058b003ac160c00eb065f003ac1a3c072d006b830d801ae000a006b8035801d6068e007581a5801d606aa007581a4801d60b32007581a7801d6028a0075807a801d6030e00758336801d60cc6070c8035c01ac00eb06cf003ac199c0679006b830d801ae000a006b8021801ae067a006b819a801ae0662006b81a0801ae066e006b80a2801ae0c5a006b807a801ae0672006b80c381c32008700430035c02b400d706370035c19b400d7067101d24010e007e00438021801ae01de006b801380ea200d309470034c1cac00d3000f0034c001400d304a70034c122400d304870034c241c00d305590034c0bdc00d308430034c0e2c00d303330034c0e1c00d303450034c0e2400d303930034c241400d308790034c15cc00d306670034c1af400d3066d0034c186c00d306270034c15a400d305770034c18dc00d3001f0034c155c00d300ab0034c048400d304b70034c145c00d303d90034c14d400d308fd0034c23e400d307210034c1e8400d3093102b14004e128e001380088004e10ce0013802e8004e052e001382468004e0012001380078004e055a001380028004e095a001382558004e094e001382448004e002600698343801a60d460069815c801a600ae0069823d801a603d2006980f6801a605d6006982a8801a612560069847b801a6123a0069824d801a6094200698146801a600be00698031801a6120e0069817b801a6108600698199801a6070e006981a2801a60712006981c9801a610f200698270801a60cce0069835e801a60dd6006982b4801a600d6006981c2801a60a060069803a801a60e420069841e801a60ebe0069830d801a600d208de803ac251c00eb0843003ac0bdc00eb0005003ac0e1400eb0503003ac156400eb0573003ac15dc00eb0557003ac1bac00eb06bd003ac199c00eb038f003ac0c8c00eb0907003ac0ae400eb02ad003ac129c00eb0003003ac01d400ef04d7003bc1b5400ef089d003bc221c00ef0905003bc0e5400ef038d003bc1a2c0e11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13814e8004e03b2001383a782062002302b90008c1b94002306370008c18bc0ae1000f84a38003e0122000f80278003e0602000f80028003e0656000f82b48003e0b1a000f829b8003e0ac6000f847e8003e07b2000f825b8003e0aae000f82bb8003e067a000f80158003e0cca000f81c68003e095e000f82558003e0b2a000f8007800460f160011801b8004610ce001182aa800460aba001183fa80046043a00118356800460eca00118112800460dba08188007c014c001f00510007c158c001f08fd0007c0f64001f04b70007c155c001f05770007c15cc001f04c30007c15f4001f05650007c0f74001f033d0007c0e34001f04af0007c12b4001f04ab0007c003c002303a90008c1abc0023) (ReplayFast.packedGroup 2 0x3e128e000f819e8003e0cca000f81808003e000a000f81958003e0ad2000f82c68003e0a6e000f83e68003e015e000f80278003e0ac6000f847e8003e07b2000f825b8003e0aae000f82bb8003e0ae6000f825f8003e0aa2000f81c68003e095e000f82558003e001e0013832c8004e0022001383958004e0446))))
def a14 : List (Nat × Nat) := [(0,0x72836c13e02c), (1,0x7f03941c00db04c01f807c02c), (5,0xfc072838010207f), (7,0x5a608003941c00d604c02000fe07d03001780ae05001f00f005801f), (8,0x5f80a002c415a08001f00f0040019), (59,0x1fc0e506b02e816c03f), (67,0xe507001fc0be05a), (70,0x7f02e810007f03d01b80bc03e01e00ec05401a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7580c7801d608b600758232801d60e2e00758168801d6111e007582d2801d602de007580aa801d602b2007584a0801d6024e007582bd8155a00d706030035c222400d701710035c07140de5004f84a38013e0006004f80058013e0086004f81678013e010e004f80008013e0012004f80028013e0986004f82568013e0956004f82b18013e06ca004f81c68013e0602004f81958013e067a004f847e8013e0a16004f83998013e0cca004f81ec8013e0dbe004f83928013e0ace004f82b48013e02e2004f82c68013e035a004f829b8013e037207cc8021c12b4008704ab0021c0b9c0087068b0021c1ccc0719000f80058003e0006000f80028003e0982000f82a88003e00d2000f834f8003e0016000f81678003e0006000f80438003e0002000f82468003e0986000f82568003e0956000f80078010e0ac6004381b28010e071a0043819e8010e0a16004383998010e00560043826f8010e02ee0043836f8010e035a004382b38010e01ca05aa8007c002c001f00050007c1304001f05510007c01a4001f02cf0007c000c001f00870007c003c008700cd0021c010c009d00698171801a6095a00698255801a609ae0069806b801a60cf207288027c251c009f02cf0027c000c009f00870027c180c009f078f0027c002c009f00090027c242c009f048d0027c0014009f04ad0027c12ac009f004f0034c164400d303330034c0c7c00d305930034c0bbc00d307250034c1ccc00d3058d0034c0f6400d306790034c14dc00d308f90034c1f0c09ad004f83c78013e000a004f84638013e0f42004f847c8013e0ee6004f81ec8152a008700010021c00240087048d0021c12b4008704ab0021c045c008701c50021c0104008701ad0021c1d1c008703d90021c05dc008705670021c23e4008706df0021c1ccc0715000f80058003e059e000f80018003e010e000f80008003e000a000f82568003e0956000f81ad8003e065e000f83998003e0cc6000f833c8003e0dbe000f826b8003e06d2000f80668003e01ce000f83a38003e038a01068005c0b3c001700030005c021c001700010005c00240017048d0005c0014001704a70005c1294001704a30005c002c001f000f0021c178c008703670021c0d8c008703650021c0cbc0087036b0021c15bc008705890021c15cc008705770021c155c008704b70021c014c008703d90021c23f4008708f90021c0f6c008707a10021c0f74008707ab0021c07140087058b0021c00fc008701ad0021c22f4008701770021c06140b0d003f8002800fe094a003f8251800fe09ee003f80a38161a001f09470007c000c001f000b0007c0b3c001f00870007c0004001f00090007c242c001f00050007c129c001f04a50007c128c001f000f001fc180c007f003f0021c2004008700410021c0f64008700430027c23f4009f04330027c0f6c009f05890027c0f74009f07ab0027c1dac009f004f0034c164400d305930034c0bbc00d308790034c163400d3056f0034c14dc00d305730034c177400d305770034c155c00d300530034c139c00d304f70034c051c0b0d005380028014e0912005382438014e0192005383eb815ea009f00050027c12fc009f05510027c129c009f04330027c1624009f08d50027c0304009f04ef0027c1e84009f01c5001a4010e128e004380048010e00020043801f8010e0082004381ec8010e0c06004384008010e059e004382468010e000a004382618010e095e004382558010e0a16004381ed8010e0f56004383b58010e11f20043821d8010e082e0043821e8010e01d2004383c78010e07160043819d8010e0aae004380d48010e0aee0043833b8010e0ae6004381db8010e0ade004383fa8010e0d5a0043843c8010e0036004380a78010e0fc6004382b48010e0bba004383ad8010e0b1a004380148010e05720043842e8010e0aaa004381118010e0632004380ec81e2a008309470020c180c008308010020c0014008307250020c12dc008304db0020c1344008305690020c1644008305570020c1634008305770020c14dc008305730020c1774008300490020c1564008300290020c1554008304e10020c1e2c008307a30020c0fe40083055d0020c1fd40083014f0020c17d4008308190020c0764008306dd0425400fe0c06003f8167800fe091a003f8002800fe0986003f8253800fe022e003f80dc800fe0f1e003f8299800fe0b12003f801f801060a160041847c8010607b6004181ec801060f56004183928010609a2004183b5801060b22004183ed80106118e054a801fc0014007f04a5001fc128c007f0013001fc0f64007f08fd001fc0f6c007f03dd001fc1eac007f076b001fc00d4007f04f7001fc051c0b0d00358002800d6094a00358251800d6116e00358379800d6030a003580bb8161a002700050009c1c94002704d10009c1e840b21000f84a38003e0006000f80058003e059e000f80438003e0012000f82468003e000a000f82618003e0afa000f82538003e094a000f82518003e0ac6000f81c68003e079e000f81808003e0656000f82b28003e067a000f81e68003e11fa000f82858003e07ba000f83d58003e0cca000f80158003e0b12000f81ec8003e097e000f82c58003e0e4a000f825b8003e0aa2000f82b48003e0aae000f82c68003e0aee000f829b8003e0ae6000f83e68003e00a2000f80578003e0306000f80dc8003e0026000f80088003e001e00358306800d60d0a0035801a800fe11a2003f80a0800fe0f5a003f80d6800fe030a003f80bb8161a006b0567001ac0394006b0171001ac19a4006b066f001ac00d4007f02a3040a4003e128e000f81c68003e067a000f83328003e0ac6000f847e8003e07b2000f825b8003e0aae000f82bb8003e0ae6000f81808003e000a000f81958003e0ad2000f82c68003e0a6e000f83e68003e015e000f80088003e097e000f82a88003e001e003f828981caa002701b90009c0014002704a50009c128c002706db0009c222c0027014f0009c2374002701ad0009c05dc0b0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d817b801f61086007d81ad801f6068a007d81c4801f60a6e007d80c7801f60fd2007d80dc806ba00eb0005003ac12bc00eb04ab003ac1a1400eb0687003ac19e400eb06df003ac135c00eb0567003ac033400eb0075003ec0a7400fb0223003ec156400fb035b003ec0e2c00fb0573003ec01ac00fb0577003ec23e400fb0557003ec0f64096d00758002801d609ae00758066801d600fa00758197801d60cc600758073801d600ea008b80838022e038a01ae803ec001400fb04d7003ec033400fb0603003ec01ac00fb0075003ec231400fb01af003ec10ec00fb01b9003ec23e400fb03d90020401d6000a0075826b801d6019a00758171801d6095a00758255801d6091200758243801d605c2) (ReplayFast.packedGroup 2 0x3e128e000f83d58003e07ba000f80018003e0016000f80218003e05c6000f81678003e010e000f80008003e0012000f82468003e000a000f82568003e0956000f82528003e0946000f8007801d60b0e00758027801d600ea007d8399801f60eda007d8415801f6120e))))
def a15 : List (Nat × Nat) := [(5,0x7f03f01ca0e006d826007c02c), (7,0x1dace8470307f03941c00db04c01b807c02c), (9,0x34e05801ca09804001840ae022), (26,0x3a11c5c2fc0e504001fc0fa06e03081780ae01f), (31,0x74238b83940fe06f), (32,0x34e04781ca09e04c01fc0c205e01f00b004401f), (33,0x3f41ca0e006d82040fe02c), (39,0xed60fe07283801b6098037018007c02c), (41,0x33983940c2051), (52,0xfd072836c19e070), (53,0x8003f81e40dc06102f015c0a001f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9780088025e0772009783228025e04da0097843b8025e045a009782fb8025e0a0e009781598025e0aa6009781708025e0072009e8049c135c012700050049c1294012704a30049c0adc0127065b0049c150c012700830049c054c012707830049c11440b0d002d84a3800b609ae002d830d800b6000a002d8066800b6005a009381ec8024e0e4a0093825b8024e09b6009382b48024e0b22009382ab8024e0cc6009382bb8024e0ae6009382b78024e00e20093807b8024e01220093808b8024e1002009382c6800a6128e0029808b800a601ee002982bb800a60cc60029829b800a6008e002980148024e09c2009383d18024e0aba009384a08024e0eb607f48048c198c012307db0048c231c0a95002d84a3800b6000a002d826b800b6019a002d830d800b61216002d8244800b6090e002d845c800b60116002d847c800b6097e002d83dd800b60aa2002d80168024610f20091847d802460ade00918301802460ae6009182bb802460aae009180488024e0b26009381778024e0b1a0093829b8024e01260097832d8025e0eb6009783ed8025e1176057a8049c251c012700050049c0bbc012705370049c129c012708f10049c2434012707b70049c1b0c012706450049c09b4012708770049c08b4012703390049c141c012705f70049c0acc0127061f0049c0b84012705530049c1e8c012700390049c0294013d009184a3802460c060091825380246000a0091825f802460aa200918478802460f76009181728024601c2009183d08024600560091829880246011e00918062802460036009182d68024610820091816e802460c8a0091813680a42005b09470016c0014005b04bf0016c1544005b07bb0016c135c005b00cd0016c186c005b04a50016c128c005b05690016c1644005b058d0016c1e84005b011b0016c047c005b011d0016c048c005b016f0016c023c005b05e30016c0bcc005b056f0016c0244005b002d0049c0adc0127065b0049c150c012700830049c054c012707830049c11440b0d002d84a3800b6094e002d8002800b6097e002d82a8800b611e2002d8172800b6121a002d8361800b60c8a002d8136800b610ee002d8148800b60456002d82fb800b605ba002d8158800b610ce002d8109800b606be002d8336800b6005a00988048c251c012302f30048c129c012308f10048c00140123029f0048c147c012305030048c0c3c0123090d0048c1b74012304c70048c1edc012306450048c09b40123022d0048c154c012303610048c141c012302b30048c0fec0123061f0048c0b84013d008f83318023e0f76008f82988023e09e205368045c251c011700050045c105c011700e90045c0d8c0117033b0045c155c011700f70045c180c011705770045c1e3c011705730045c045c0117056f0045c21e4011705690045c1634011705370045c01ec011700290045c1384011707a30045c1574011709410045c1d6c0fe9007d8000801f60012007d8167801f6091a007d8002801f60986007d8244801f6090e007d816d801f60c72007d8369801f60bbe007d8395801f60592007d82a8801f60eea007d8126801f605d6007d825f801f609f2007d8150801f61152007d8239801f60a16007d8452801f60ac6007d83b0801f60c3a007d82a5801f60af6007d81ec801f60aae007d847c801f60aee007d821d801f6082e007d81b1801f6069a007d82b9801f60dd2007d83f5801f60ade007d843c81e2a00eb0947003ac001400eb04c3003ac15f400eb03db003ac159400eb08fd003ac142c00eb07d1003ac0f6400eb04bf003ac1eec00eb0725003ac12dc00eb04db003ac134400eb0551003ac15a400eb0591003ac155c00eb058d003ac198c00eb0577003ac15cc00eb056f003ac156400eb0071003ac14dc00eb0531003ac0b9c00eb069d003ac135c00eb06d302f2401060006004180008010600120041816780106000a00418261801060afa0041816c801060baa00418277801060a1200418020801d6009e007581ee801d607b6007582b2801d611fa00758285801d607b200758392801d6096e007582c8801d60aae00758331801d60aee007582b9801d60ade007582ac801d600e200758298801d605ce0075834e801d6001e04d68027c0b64009f00050027c1294009f04a30027c1d74009f04d70027c2164009f06390027c003c009f03850027c052c009f014d02c34010e0986004382528010e0946004382258010e089a004383e38010e0b0e004381ee80f6a008309470020c0b64008300010020c00240083048d0020c129c0083057f0020c16240083042f0020c10cc008304370020c0e3c008303cd0020c23e4008303d90020c1c94008305690020c16340083000b0020c1604008300410021c135c00870639000740106096e004182ab801060aee004181b380106071e004181818010608d60041823480106000a004182848010609de004182ea80106028a004181d0801061116004183fa801060d86004181dd80106115a004181a8801060cb200418425801060976004180ec801060aa60041840c801060c2208e08007c12ac001f04a90007c0b6c001f06d3013c4002e095a000b82558002e0c8207328001c0004000700090001c0b3c000700050001c129c000700030005c002c001f00430007c0104001f03dd0007c003c009f01410027c00fc009f04d70027c1624009f067903894003e059e000f80048003e0002000f80018003e0016000f80218003e0082000f80278003a008300870020c130c0083057d0020c0f6c008305650020c23f40083050b0020c0f64008304b70020c004c008305570020c045c008305770020c010400eb0573003ac15bc0bc5004f80018013e0016004f80218013e059e004f80438013e0002004f80048013e091a004f80028013e094e004f82bf8013e0b12004f8027801d6085e00758219801d606ce00758299801d611f2007580dc801d607b200408007c1eac001f03dd0007c129c001f04a50007c128c001f000f003ac162c00eb044b003ac11340b0d) (ReplayFast.packedGroup 3 0xe50019c1c94006705130019c15a40067058d0019c14dc006707cd0019c01440067015f0019c00cc012f050f004bc0a64012f0627004bc1e7c0701002d84a3800b6059e002d8004800b60002002d803a800b60f56002d8001800b60016002d83b5800b609ae002d830d800b607ba002d8020800b6091a002d8002800b60986002d8253800b6005a009782b18025e06ca009781808025e06560097819e8025e11fa009782858025e0f92009783328025e07b20097825f8025e0e4a0097825b8025e0a26009782a88025e0ad2009782ab8025e11e2009782c68025e0aee0097829b8025e0ae6009783e68025e0f02009780528025e015e009780638025e02be009780498025e1116009783fa8025e0aea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298066800a60c3600298392800a6096e0029826d800a60b22002982ab800a601220029801480146022e0051840081632006709470019c135c0067061b0019c0014006704c30019c12bc006704a90019c1224006704870019c158c006703650019c0c040067032b0019c0cf4006708fd0019c142c006706650019c00ac006706690019c0f640067) (ReplayFast.packedGroup 0 0x2984a3800a60c0600298002800a601ee))))
def a16 : List (Nat × Nat) := [(1,0x3f81ca0e006d826007c02c), (5,0xff07e83941b60ad), (7,0x10007883b81ca0ad), (20,0x69c2bf039415a09e04c01f40e206e03080f804401f), (22,0xe8410007803941c00db056826007c02c), (25,0x1e00e507002e016009e04c01f40f206e030016807c022), (32,0x3941c00db04c01bc07c02c), (33,0x1d081ca073), (39,0xe8471707f83940de02c), (58,0x702072838013c09802d00f8058022), (62,0xff07883941c00db05682800fa02c), (69,0x7282b413c09804001c40dc06102a80f8044012), (71,0xaa809e04001840ae05002780f803e019), (73,0x74238b95502e014e09703c01ca08003701780ae05001f00bc01c004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97840b8025e069e0097843d82292006b04af001ac12a4006b02b9001ac189c006b079f01c04006e128e001b81528006e1216001b82b58006e000a001b82538006e094a001b82518006e0c4a001b807b8006e0c06001b80458006e0866001b821a8006e097e001b82c48006e0aa2001b80488006e07b2001b847e8006e07b6001b81ee8006e0f56001b82c58006e006a001b83ae8006e019a001b802c8006e00d6001b808b8006e0b06001b80238006e053e001b82788006e00360097829b8025e0e9a009784218025e10820097836e8025e021a009783228025e04da009784338025e08f206f6801ac10cc006b04a7001ac162c006b0005001ac12fc006b0551001ac1624006b00f7001ac1894006b04d7001ac0104006b0679001ac18e4006b076b001ac160c006b0171001ac00fc006b0035004bc01ac012f00bf02d540246128e0091821a802460c06009180028024601ee00918312802460e4a0091826d8024609a2009182b4802461112009182c680246022e0091829b8011a011709470045c180c011700050045c03dc011700750045c155c011705770045c15cc0117056f0045c21e4011705690045c022c012303d90048c136c012304d10048c041c012301170048c2004012300470048c16340a6d008b84a38022e0c06008b807b8022e1172008b847c8022e0b1a008b820b8022e0a6e007a803ac12dc00eb00e9003ac23e407b1005181668238a009705590025c0e2c009705730025c23e4009705770025c0f64009704b702ab40106128e0041826b801060c06004180028010601ee0041824480106090e0041825f801060aa200418395801060ebe0041815c801060da60041836a80106062a004182ac8010610860041848280106002a00418067801060ae6004183e0801060aee0041841f801060f32004182bd8155a006702df0019c0064006700010019c00240067048d0019c0014006704ad0019c12ac006704870019c178c006703630019c23ec006703210019c0d6c006709130019c15bc006707330019c15cc0067036b0019c15dc006705570019c12dc006703d90019c23e4006704bf0019c037c006705510019c238c006700330020c135c008306d30395400ce0ae6003382bb800ce0aae0033825b800ce07b20033847e800ce07b6003383d5800ce07ba00338029800ce094e003381b3800ce0b12003381ad800ce0c4a00338002800ce094a00338251800ce05b6003383ae800ce00660041815c801060dba0041837280106061e004181ac801060c2a00418094801061112004180b781c8a006709470019c0d6c006700270019c037c006707bb0019c15cc006705770019c155c006700530019c0a9c006704af0019c12ac0067002d0019c088c006704b10019c212c006702c50019c1abc006705950019c245c0067035d0019c1b3c006701f70019c07cc006706730019c11bc0067077f0019c219c0067065b0019c086c1219002d806f800b60f76002d82b4800b60c4a002d814e800b60056002d80ec800b61022002d82ca800b606b2002d8367800b60dd2002d8313800b60c56077c8015c0bcc005706250015c00140057030f0015c1844005706150015c216c005707f90015c04441111002782578009e0956002782448009e0d42002783518009e0d4e002783558009e0976002783e58088a00330947000cc000400330009000cc0b3c0033048d000cc12bc003304ab000cc129c00330487000cc000c00330041000cc01d4003307ab000cc00ac0033000b000cc1dac00330027000cc182c00330689000cc1a84003306a3000cc12ec00330223000cc219c00330297000cc00a4003304cd000cc00f40033004b000cc0b6c0033002d000cc162400330033000cc006406cd004b83518012e0d12004b82448012e090e004b82ef8012e0e56004b81648012e03be024c801ec129c007b0567001ec0f4c0b1500298166823a2004f02cf0013c0024004f00010013c01d4004f07ab0013c000c004f002b0013c002c004f076b0013c0104004f048d0013c129c004f00270014c16240053007d0014c10bc005304330014c0f34005303670014c135c005308f90014c0f64005307250014c15a40051002b84a3800ae059e002b8004800ae0002002b803a800ae0f56002b8246800ae000a002b82ac800ae1086002b81ad800ae0716002b8199800ae071a002b82b9800ae0aee002b82ab800ae096e002b8029800ae07b2002b847c800ae097e002b8047800ae0aa2002b834e800ae0c3a002b803481daa004f09470013c010c004f04a70013c0b3c004f00090013c0004004f00750013c1eac004f058b0013c0104004f00030013c1234004f00050013c12bc004f04ad0013c12ac004f000b0013c1dac004f007d0013c135c004f061b0013c00b4004f060d0013c1a14004f06870013c190c004f04bb0013c088c004f05670013c219c004f029d0013c0a5c004f00330013c0334004f00190013c178c004f03630013c23ec004f02f30013c0c84004f032f0013c244c004f056f0013c198c004f05730013c15dc004f05570013c12dc004f03d90013c23e4004f08890013c0444004f01150013c1d44004f030f0013c0764004f05950013c03bc004f06e90013c00f4004f02a30013c009c0057023301ae40066000a0019806680066059e001980048006600020019803a800660f5600198001800660016001983b5800660c36001980208006612160019824680066095e001982548006601ee001983018006600a2001982b4800660b26001983928006610f2001983348006601ce001981ec8006600b20019845c80066022e001980898006601160019849d8006611f2001981f380066053200198015800660a62001983cf8006600960019800c802461212009182dd8024600760091831381df200a309470028c180c00a300050028c03dc00a300cd0028c186c00a300290028c0f6400a308b90028c022c00a3058d0028c23e400a308890028c023c00a301170028c048c00a302ef0028c14dc00a300490028c14a4008d) (ReplayFast.packedGroup 3 0x2df001ac0144006b0019001ac0a9c006b01f5001ac0a94006b038d001ac0b3c006b050b001ac12fc006b0551001ac025c006b05dd001ac06e4006b015f001ac031c006b03cd001ac129c006b057d001ac1594006b07ab001ac162c006b0589001ac0f74006b0001001ac0274006b000b001ac1dac006b007d001ac135c006b0513001a402760b06009d80b880276007e01ac801ac0c04006b0005001ac14dc006b0563001ac23f4006b03d9001ac129c006b03cd001ac1624006b04c3001ac15f4006b0565001ac0f74006b07c9001ac12bc006b04a9001ac0b6c006b0851001ac00d4013b0781004ec024c013b080b004ec0e7c013b0129004ec1b0c013b021701c04025e128e009783098025e0da2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa180fa80286000200a1800480286098600a182be80286095a00a1825580286003600a181c6802860aca00a183d580286006a00a18173802860c4600a1839981daa006b0947001ac0c04006b0005001ac0cac006b0009001ac158c006b08fd001ac0f64006b0725001ac15a4006b058d001ac14dc006b04c3001ac1f24006b0487001ac1234006b) (ReplayFast.packedGroup 0 0xa1824380286091a00a1816f8028600a200a1800c80286054e))))
def a17 : List (Nat × Nat) := [(12,0x1ca0e006d826007c02c), (13,0x7283801ac09e04b81e40c205801f00b004401f), (19,0xe5056828413202c), (20,0xe006c8358190098), (21,0x2bf15501ca09e04801e40e206102b814003c00c), (22,0x5a62aa03941c00b0056827813208d03e81e40e206102b814007c01e), (25,0x2000e5070036c17007903080f805801e), (26,0x7283801b60b8050022010007903000f805801f), (30,0x3a083e01ca078), (32,0x2000e504001c00c205701f00b004401f), (37,0xe506b02b00ac02c), (40,0xf807003641ac0c8), (58,0x33983941ac056), (69,0x7283801ac09e04001840b005601f008803e016), (72,0xd380e504f01e40c205701f008803e016), (75,0xe5070033c15a0a0044018004201f), (78,0x1dace847170bf03f81ca08003c81780ae03e), (80,0x3941c00db05c028011007902c00f805801f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7835a802de095a00b78255802de094a00b78251802de091200b78243802de0e5a00b78398802de0ed600b7816d802de0a2e00b78391802de10ae00b78096802de027200b782c3802de024a057a8058c1234016300750058c10cc016304a70058c12dc016303d90058c23f4016303db0058c1eac0163058b0058c160c016300050058c12fc016305510058c1624016306b90058c1224016304870058c02c4016f063d005bc1cc4016f05170016402c6094e00b18246802c600ea00b18219802c60b1200b1825b802c607b200b1847e802c60d7200b182b1802c6010600b18029800b2010700050041c1234010700750041c12fc010705510041c020c016306890058c1a8c0bc9009182bb802460aba009182b9802460fea05588041c135c0107048d0041c0014010704a70041c12dc010700750041c0f64010704330041c12fc010708fd0041c1544010703db0041c01a4010707ab0041c1dac0107058b0041c160c0107007d0041c21640709002380008008e0012002382468008e000a002382538008e0bc6002381b38008e06ca002381ad8008e0ade002382c48008e0c4a002382b98008e0aee002382ab8008e00ea0023825f8008e0f760023806f8008e0aa2002380118020e0d6e008380838020e02de008380168020e09ae008380348020e06d60083803e8020e06da0083832f8020e0d220083849c8020e0f6e08f48016c1ad4005b04b70016c0f64005b08fd0016c0f6c005b03dd0016c0014005b04a50016c128c005b04890016c121c005b02db0016c1d74005b08570016c054c005b07270016c049c005b05870016c04bc0af5002380008008e06ca002382468008e0012002382f18008e0ade002382b98008e0aee002382ab8008e00ea0023806f8008e005a0023801180282005b00190016c0014005b048d0016c0024005b00010016c178c005b056f0016c15cc005b05770016c155c005b00750016c12fc005b05510016c0c84005b09130016c0d6c005b03650016c23ec005b04af0016c12b4005b04ab0016c1814005b06090016c1834005b02230016c1ccc005b05e50016c00b406d500338000800ce0012003380198020e0bc6008381b28020e0ade008380298020e0ae6008382ab815da006709470019c0014006705d50019c17a4006702c90019c0b7c006702cf0019c130c006700030019c158c0067038d0019c23f40067050b0019c0f64006704bf0019c144c006705510019c135c006700c10019c01a4006700d70019c1b4c006703cf0019c1ed4006704bb0019c177c006704dd0019c01f4006702b30019c219c0067060d0019c09ac006703d10019c0e7c0067068d0019c05c4006701ad0019c0064006700350019c06f4006701cb0019c020c00670619040c4000e128e000381648000e0012000382468000e000a000382538000e0946000382688000e019e000380668000e00a6000381ec8000e09ae000382ab8000e1172000382bb8000e0ae6000382b78000e0ab20003843c8000e0da6000382b48000e0bbe000382c78000e0c1a000383418000e0d0a0003831c8000e0976000382598000e10ce000384548000e03c2000380e58000e08de000382388000e000600338297800ce0d1a0033833580eca005f09470017c0064005f00090017c0014005f04350017c12fc005f05510017c00bc006700cf0019c0334006700530019c0104006700d70019c155c006706870019c15dc006705730019c15bc006704bd0019c21e4006708670019c15a4006701cb02c7400be128e002f8002800be097e002f82a8800be086a002f8301800be01ee002f800c800be0002002f8004800be090e002f8083800be0222002f8058800be07b6002f847e800be07b2002f8392800be096e002f826d800be0122002f82b4800be0aae002f8017800ce0b1a003382bb800ce0aaa003382b9800ce039e003380e5800ca016309470058c048c016301c50058c045c016304a70058c10cc016305890058c180c016300050058c03dc016300190058c0004016300090058c0f74016307ab0058c162c0163009d0058c013c016300b1005bc0bdc016f0843005bc14dc016f0047005bc14a4009100b184a3802c602de00b18088802c6000a00b1825f802c60aa200b18216802c6086a00b18219802c60c0600b1807b802c6054e00b18004802c6121600b182b5802c6001600b183b5802c600fa00b1826b802c60f2600b18054802c6016200b7836e802de102200b780e5802de104a00b78484802de0aaa00b7843c802de0ad2058c8058c251c016302990058c0014016300a70058c2084016303130058c0bb4016301cf02aa402a60c4e00a980948054a014f06030053c1844014f001503c8400ce128e003382b7800ce0ae20033843c800ce1036003382b48163a004709470011c0a64004700190011c0004004700090011c1234004700050011c12bc004704ab0011c178c004703650011c0c840047035b0011c244c0047056f0011c1894004700330011c15cc004706850011c1a1c004705770011c12ec004702230011c155c004708670011c0a74004700530011c01d4004701cb0011c1eec0047030f0011c18540047085b0011c008c014f0111008340286128e00a1824380286091a00a1816f8028600a200a1800c80286054e00a1800080286001200a1800280286095e00a1825480286094e00a182448028603ea00a1815280286014200a782f18029e06ce00a7847d8029e06ca00a781798029e06b600a782b78029e0b1200a782b48029e0c4a00a780198029e0ae600a783428029e0d0e00a782bb8029e097600a783cf8029e0aae00a784338029e06b200a7825b8029e00a600a7803a8029e08ea00a780f58029e07b200a7825f8029e0f7600a781af8029e11fa00a782a88029e02ea00a781ed8029e07ba00a783d58029e0b1600a780528029e09ae00a780348029e0c7200a781b58029e013a00a780e28029e0b5600a780b28029e016e057a8052c18ac014b02df0052c0014014b04a50052c128c014b075d0052c189c1195) (ReplayFast.packedGroup 3 0xb18048802c60aae00b1825b802c607b200b1847e802c607b600b181ee802c6094e00b18246802c600ea00b18219802c60b1200b183d5802c60b1600b182c1802c6009e00b1835c802c60d6a00b18002802c6095a00b18255802c6016200b782b3802de0c8600b7805b802fe010600bf82b1802fe05b600bf8066802fe0e4600bf842b802fe017200bf83b5802fe105600bf839980e22017304b7005cc0f64017308fd005cc0f6c017303dd005cc1294017304a3005cc122401730487005cc04b401730139005cc161c0173012502bd402de096e00b781ec802de11fa00b781ed802de0f5600b781ee802de000a00b78246802de00ea00b7825f802de0aa200b78253802de086600b782c4802de0d72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d9005bc23f4016f03db005bc1eac016f058b005bc160c016f08f1005bc1e5c016f06b9005bc1adc016f04ad005bc12ac016f04a9005bc1224016f0487005bc020c016f0563005bc0334016f084f005bc041c016f0889005bc22ec016f02d1005bc0b34016f0567005bc15ec016f0643005bc03ac016f0283005bc1dac016f0073005bc0a3c0e2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x947005bc1a34016f065d005bc1aec016f00b1005bc05bc016f04a7005bc0014016f048d005bc0244016f0557005bc01d4016f04bf005bc1544016f0433005bc12dc016f) (ReplayFast.packedGroup 0 0x16f))))))
def a18 : List (Nat × Nat) := [(1,0xf807283801b60a0030814405801f), (17,0x7283801b60a003c814005801e), (22,0x74233985c01ca08003c81c40a003f), (23,0xe5070036c14008904001e40c205802b80f805801f), (25,0x7283801b60a004001e40a202c), (65,0x33983941c00db03f01c005c02c), (72,0x32400e805c02c), (80,0x1ca0e006d82e014008803c816007c02c), (82,0xe8471707282000f207603881600a0029), (83,0x8802400e2061027807c022008), (84,0xb803c010007903881b80a0029), (88,0xb803941b607e01f80e805c02c), (91,0x1ca0e006d80fc05801f), (92,0x1d08ce60e503e81c40da069)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d0023c011c0093052900244025e0c06009783098025e0ac60097818a8025e04860948800ac251c002b04a7000ac10cc002b0589000ac12dc002b03d9000ac23f4002b03db000ac0f74002b004f000ac1e5c002b0435000ac2164002b04d7000ac186c002b0645000ac21dc002b026d000ac08ac002b02b1000ac242c002b056b000ac0014002b07b7000ac17dc002b0867000ac084c002b0471000ac0844002b00db000ac1634002b0569000ac21e4002b056f000ac2424002b0573000ac189c002b08ff000ac2404002b00b9000ac187c002b0031000ac18b4002b016b000ac025c002b0637000ac13c4002b0015006ec1d3401bb02af006ec1b4401bb08a502cb4036e128e00db82538036e086600db82c48036e096e00db81ec8036e11fa00db81ed8036e07ba00db80278036e0f2e00db826b8036e000a00db806c8036e01ba00db805f8036e120200db81be8036e0ae600db83138036e0ade00db806d8037e017200df84258037e02be00df83d481fca01bb0005006ec036401bb04b7006ec0f6401bb08fd006ec0f6c01bb03dd006ec129c01bb0433006ec162401bb0797006ec135c01bb0487006ec122401bb0517006ec129401bb04a3006ec00c401bb0097006ec02e401bb06cd006ec1b6401bb0627006ec011c01bb02f5006ec026c01bb00c7006ec154c01bb0099006ec111401bb017b006ec253c0b0d009784a38025e094e009784788025e05ca009780af8025e02ce009782ee8025e055e009783658025e0c060097804b80376013200dd831e8037605ba0290806dc001401b700d9006dc1e5c01b70435006dc10cc01b704d7006dc121c01b70489006dc145c01b7056f006dc15c401b70879006dc189c01b70569006dc033c01b700b9006dc057c01b7016d006dc177401b70049006dc00c401b702fb0294402e6096e00b981ec802e611fa00b981ed802e60f5600b98253802e60b1200b98002802e609ae00b98243802e6091200b9828b802e60c3600b98391802e601720154806cc13c40a6d00cf84a38033e0c2600cf83688033e0b1e00cf80ec81fca019b06370066c02bc008d008384a38020e0012008382538020e094a008381d08020e070a008384868020e0aea008384208020e0b12008380058020e0aee008381d18020e0aae0083825b8020e07b20083847e8020e07b6008381ee8020e009e0083805b8020e010600cd8349803360c7e00cd825e80336001a07b4805bc15d4016f0577005bc155c016f04a5005bc128c016f0871005bc0014016f0537005bc1224016f0487005bc0ae4016f06dd005bc1b4c016f06e5005bc0c5c016f04d7005bc0dec016f0613005bc0344016f061b005bc1efc016f057b005bc04e4016f083f005bc056c02a9008384a38020e0aea008382bb8020e0aae0083825b8020e07b20083847e8020e091a0083803a8020e0f2e008380048020e121a008382b78020e10f2008382b48020e070a008380058020e0746008382528020e0946008384388020e000a008384208020e0a6e008381928020e05ca008380588020e0002008382578020e09560083805b8020e010600cd82b1803360c3600cd80668033e0c0600cf83e08033e019e00d9825e80366044600d9843380366053a00d983a8803660b1e00d980ec803660fe600d983c58036601de00d9802480366022e01088067c251c019f05750067c15dc019f05570067c12dc019f03d90067c23f4019f05630067c2434019f056f0067c1964019f06ad0067c1fcc019f03990067c03bc019f07e90067c045c021100b784a3802de094e00b781d0802de0b1200b782ba802de0aee00b782ab802de096e00b781ec802de11fa00b781ed802de07ba00b78027802de0f5600b78246802de00ea00b783cb802de070a00b78005802de074600b78252802de094600b78438802de000a00b78004802de108200b7829b802de121a00b782b7802de000200b78244802de090e00b7831e802de0e6200b7816d802de0c3600b7828b802de016e00cf80648033e0d4200cf832c8033e0d5a00cf83f98033e073200cf83f48033e02be00cf80678036601a600d9818b803660c2200d9846c80366017207228069c251c01a702a10069c21ec01a702430069c075403c500cf84a38033e0da200cf82578033e095600cf82538033e094a00cf82448033e001a00cf83f28033e053a00cf83e58033e0e6a00cf8168824c2019304af0064c12ac019304890064c12f4019302230064c183c0193064b0064c191c0f9500b784a3802de0c7a00b7816a802de121a00b781c2802de094e00b78478802de05ca00b78246802de095e00b78255802de094a00b78251802de0c1200b78305802de0dce00b7825e802de056600b78436802de058600b78144802de018a00b78149802de05ba00b783ac802de04c600b7813f802de04fa00b7837782032016309470058c00240163048d0058c0014016304a70058c1294016304a30058c1224016304870058c0b1c016306b50058c1adc016306b90058c1a340163065d0058c1aec0163066b0058c0244016305570058c12dc016300750058c0f64016304330058c12fc016308fd0058c1624016305510058c0f6c016303dd0058c1eac0163058b0058c160c016308f10058c02c4016f015b005bc02dc019302d50064c18f4019307310064c145c019300bf0064c03040193003d0064c0314019302dd0064c0324019f02890067c0a4c019f07590067c09b4019f03850067c2434019f08410067c21c4019f06ad0067c15bc019f05370067c21e4019f05690067c034c019f00cf006cc182c01b306ef006cc203404c500d3816a8034e0dca00d383268034e06f600d3816680292019f00050067c12bc019f04ab0067c088c019f060f0067c0a74019f064703fc40326128e00c981c480326073200c983618032610ee00c9813680326045600c982fb80326042608668062c251c018b04a70062c23c4018b02950062c0a44018b02890062c09b4073100c1813d803060dc20078805fc0ebc017f0901005fc1fd4070d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1583228005610ee001581368005604560015815880056045a001581598005610b20015826b800560162001580008005600120015800280056095e00158255800560c360015800a802560aae009582bb80256012200958445802560ae600958161802560ade009582ac8025610f2009582fb802560ad20095843380256042600958238802560422009582bc802560ae200958313802560c5a00958024802560c6e0095805980256016a009584048025601560095811180256109600958357802560fe6009582ad80256006e0095804a8028a015709470055c21e4015705690055c1634015700d90055c02b4015700ab0057c02bc0187029d0061c025c018701d90061c1fcc018707e90061c00dc018700c3006dc1bc401b7059b02a94025e128e009782c78025e0dfa07f88024c251c009302af0024c184c009306d10024c1fcc0093084b0024c229400930309006740056128e00158041800560c8a0015843b8005604da0015811580056045a0015842c8005609ae001580588005600020015800480056091a0015800280056094e0015824480056090e0015825b8005600ea0015828b8005607b2001582198005611fa001582c48005607b6001581ee80056009e0015800a80126120e0049817b8012610860049843c801260ad20049804b80126008e0049805c80126008a00498313801260c22004984338012606f20049818a801260906004984088012611ae00188023c14dc008f07970023c057c008f) (ReplayFast.packedGroup 0 0x1584a3800560106))))
def a19 : List (Nat × Nat) := [(10,0xff072836c19e0b003e80b805801f), (35,0x15502e209e037015c0a004f01f008003e004), (36,0xba057e07282c015a08e04400b004201f), (65,0x7f83941b60cf05700b805801f), (75,0x2bf04401e00a804801c409e030010004801c00c), (85,0xba0141078033c15a0a804f023411407102780ec06002a011008003e012), (88,0xe506d80fc05801f), (91,0x55407282c415c0ad03e81b805c01f), (92,0x33985c01e00e503e81c80dc030), (95,0x1ca0b601d00d805c02c), (96,0xff07c83941c20b7), (98,0x2000ff07b03941b60cf05f01f807402e), (100,0xbf0100072838417c0bc05c02c015a02c), (102,0x27810005e01f00f0070030010007c02c00e), (103,0x1740afc0ad046808403e012), (105,0x38419e0b0056828012208b), (108,0x2aa013c03e00f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x187004ac21e4012b01af004ac0234012b056f004ac06d4012b0037004ac15cc012b0849004ac165c012b0577004ac0a74012b01d9004ac155c012b074d004ac2084012b0517004ac184c0e9d004384a38010e10ce004383c38010e0d86004382578010e0956004382528010e0946004382448010e0fca004381128010e0d26004383508010e0cb2004381168010e045e004383e58010e04ea004382388010e0542004383ac807820073061f001cc0b8c00730005001cc130c007302d7001cc129c00730549001cc03f400730187001cc06bc0073008d001cc0704007301c9001cc101c007300390021c1fc40087054502e440056128e001580588005600120015816780056091a001580028005609860015825380056094a0015825180056002a004382a88010e0eea004381758010e09820043825f8010e09f2004382368010e08e60043823e8010e08ee004382858010e00960043803a8010e07b6004380058010e0aae004381ee8010e0f56004382bb8010e0122004383b58010e0ae6004382ba8010e0fea0043830f8010e0ade0043842c8010e0c8a004383618010e10f20043826b8010e0f66004381158010e0ad2004381598010e05b2004380418010e0086009582c680256080e0095821b8025608120095845c802560b12009580518025607b2009582c3802560a96009580968025603160095805d816ca010704170041c136c010708f901ec4010e09ae0043830d8010e0c3e004380028010e05ae004382538010e094a004382518010e0aa60043801c8010e0062004382c38010e0b12004382178010e0e86004383f88010e122a004383138010e02d2004380658010e027201548018c187c006300050018c12940063012d0018c02f40063018b0018c16cc013d001584a3800560162001580008005600120015824680056000a001582538005611e2001580418005610b2001583228005604da0015826b80056002a00318343800c6057200318361800c60d8200318283800c60ab20031817b800c61086003181c7800c600960031818a800c6050a003182b9800c60b1200318309800c601a2003181c9800c60aee003182ab800c6096e003181ec800c611fa003181ed800c607ba00318027800c6008e00b8800ac251c002b0083000ac2164002b04d7000ac09b4002b0645000ac21dc002b04a7000ac23c4002b02e5000ac02c4002b0009000ac0b3c002b0005000ac130c002b04a5000ac128c002b022b000ac0ac4002b00150018c01cc0063057f0018c010c0063058b0018c1eac006303db0018c23f40063050b0018c1f44006307c90018c0f64006307250018c12dc006304db0018c144c006305690018c155c0063058d0018c15dc006300910018c0364006305730018c15bc006305590018c002c006305f70018c219c006305530018c084c006304710018c0844006303b10018c0124006303830018c00c4012b07c5004ac18b4012b009b004ac031c012b0099004ac1114012b017b004ac253c0b09) (ReplayFast.packedGroup 2 0x4bb001bc160c006f0659001bc061c006f0597001bc00dc0119009984a38026611fe00998193802660ae6009982c6802660ade0099843c815a2012b0947004ac186c012b0843004ac242c012b056b004ac0014012b04a7004ac1224012b0487004ac187c012b0039004ac10cc012b0435004ac1e5c012b058b004ac1634012b0583004ac15a4012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x879001bc0f64006f056f001bc23f4006f0573001bc0f6c006f0577001bc1eac006f0557001bc0254006f0075001bc0a5c006f0433001bc1e5c006f0867001bc162c006f) (ReplayFast.packedGroup 0 0x6f0569001bc1c94006f))))
def a20 : List (Nat × Nat) := [(10,0x1fe0e506d80b805801f), (24,0x39417407d03881b80d603e01d80a803400b), (27,0x2d415fcaaa0fe07903941ac0ba05802b412408003e81c40dc05a01f00f007602c015008803e004), (28,0x3f81ca0ba04001f40dc05a02b00f807602a011007c00c004), (33,0x1fc0f007282bc15a0aa04501b805c02c), (65,0x7283580ac005), (76,0x55507282e8074022)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1208 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1208 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1208 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1208 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1208 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1208 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1208 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1208 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1208 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1208 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1208 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1208 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1208 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1208 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1208 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1208 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1208 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1208 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1208 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1208 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1208 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1208 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1208 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1208 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1208 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1208 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1208 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1208 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1208 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1208 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1208 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1208 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1208 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1208 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1208 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1208 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1208 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1208 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1208 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1208 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1208 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1208 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1208 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1208 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1208 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1208 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1208 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1208 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1208 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1208 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1208 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1208 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1208 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1208 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1208 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1208 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1208 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1208 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1208 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1208 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1208 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1208 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1208 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1208 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 1, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1208 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4097) : outRef i%2≠0 → outRef i/2<1208 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4097 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4097 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4097 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4097 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4097 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4097 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4097 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4097 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4097 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4097 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4097 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4097 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4097 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4097 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4097 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4097 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4097 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4097 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 56, newAt (1152+i.val)<4097 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1208) : newAt i<4097 → wantedMask (newAt i)=get4 s21 i := by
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
      · by_cases he16_17 : i<1088
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
