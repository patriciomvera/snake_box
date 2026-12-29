import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1bbc6ec1bc81130444110043c10e2ddcb6f2d50b6e2d98b612d4cb382d746602d94b602d48b4a2cdc58e2d7cb512cd819406445c12d40b3515fcb2e043010b0428109042058b2d1cb412cd0b33077c188061c43810dcb3205080fd03f00f90f14141076c1da076416603800de03740dc else 0x23d88ad22a8b752d6cb3f1ac86b51ea47ab1ffcb6b1a7068a1a3079d1e7cb862e0cb7c2dccb582d18b3d18c062c18b462e1d945eb17d45f316cc5b716d8b822d5cb452cf04d913904d71d6847c11e87a61cc8421106870f107c70e0cc03330cc87550cb832f1cb472c2dc4b562cec6f1) else (if page < 3 then 0x18f05f617245b8164c52d13a047e110c4220f983c80d041e805441142aa8b102a90b112a44a8d2a40a922c1ca85299ca652998a5628d8a3528d09d527509ab26a8ae41c088e02b1c7012b08a212658a7d246ca202350a1e234ca1d285091926e89b923dc8c826448c4230c9902308980 else (if page < 4 then 0x17e45f817685d817545d317305ca168c5a1168059b166859711504531014404100c4010fec3f80fdc3f60fd42ed0ba42e80b9c2e50b882e10b802d70b502d20b182c40ac82b10ab484e20e482f207c807200c8001fe87db1eec7b21eb07a31e807781c546dd1b1c6b71a38671198c65d else 0x79873507941e41c6c71a057414e1c247871cd8711065c18905b0169043410003f80e403880df041c0f703940722e9cba61fb07eb1fa07e71f007be1ef47861d287441cf873d1cf06aa1aa067b19e067719d867419946641848610183c60e183460c1824607181860518105fd17f05fa))) else (if page < 7 then (if page < 6 then 0x1e3c33409406c926306d5074c92b27c47ee1e4475d0b4470c194c18f26349fc147c0132bb8b222888a242b38acd288cacc2c70b1d2c3099a2b2c9982c0c8fe23f4ae6231c8af20945c517207231fcc5831fa87e61f9056f1f8c44210fc72211044401c8479a0f1c7821e0079e1e6c77f else 0x1f5c3250c0031e0bdc30d0ca89ed2a60a062a5ca771314511083c24d17bc7921d507f0084c76618cc7570d1805b14f453b01443510d3c06f01ac3ec1170408202c80c20808211fc483221188402ea47961e90ba51c18b9e1878b9c1698b9b2e5c83b20d47d31f5075019a05e10058703) else (if page < 8 then 0x29e4aaf20dc4cf1f60a0c29e8ab02af8b152c58b252c5c72019b466b179046e19b041619a44171328419103440f104c62118886251320620271c9ca2554a8929749df27189da258ca8a2978b2c2a78b182788b2717985e20c885e5178c41516c05af0c845b116ac5a816b47d620d8841 else (if page < 9 then 0xd0c76714d85e9298c90e194004606c064700d430804a0974213092425949a32a049a411a446f1b186961a7ca282688a2c28b4964259c656195465c25aca2b118c52728a49692970a5b132c6db195c6971b049c92a0ca782930a4d2730a9d26809a1253c95b2814a0720747d5206ca08 else 0x1de80ec1dd821a05e0101169021520d06d30fe84dd1a841021b7c76803c49e91454054150488e0c3092913484e013940cc1db861b24985b914483b908944260c2882b142c5101c28b9f08cc8e6136882a1e70ba81f2041d23bc310138410403b87730448521145805325e4812084824e)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2c648792c00a0b1354a0a0b0804514bc8ec14c403414c853321347262ca097f284c13300e44dc275c4870458634046411d21ec4b009089ef24f025f090404e009451b07a84df134c210212c1831a603112e846eb20287ef1de473b187466715085a517805951df867317dc67d1aacba4 else 0x1f4027808dc640204440c212075809dc6581dd4420202078b20a084427fc2f41f68ae212b89591d8495025447d925889fd080c7422064001294c92111787e029c429625c45371d809d8187032b25289e62a2ca9f27d09480d587de1f744a427a094b2bd4af62bdcaf32988af225ccaf8) else (if page < 13 then 0x29d46e02c4c9a921e0856215098b241c8e32234890267488f21e8928291c28c2bbc97e29ec9832848a162ca84781ad033b1f342491dc8121053403300dc79320f47d220b002c1a0474b1f1083f20c4519081c9e128b8299180cabd0b40914111465b16b859929602ae08d822d169c4f0 else (if page < 14 then 0x15f01ca04c857807343d30f5412c04b864e193c6520928254045c1a1048c5181470522083421f088c9401928ab325089f525f0977286898a2ab09fe2be49fa24409112838a952a508ff26d4a1b26d897b25f4909241890c23a88f123b48eb229ca3726c89b4092c1182ae4aba2504a76 else 0x20389e3280c8bf203c9c82a84ab626c0a3324109d228a8a4a204033f0bac83a1f2496d240c9b12808a731ed8a842a88988228ca9c29808e925489682584a4929f0a7e29fc829140c4ff13f84fc13e04fb1b84abf1d3067e1ab0b9d192025e04d042c1a443d10ef81bc1b443c20f003c1))) else (if page < 17 then (if page < 16 then 0x3e06c81ac49f0189c1b11b3ca6f1f3843503600d9035c3d603583290cd49f703a468809c40f204d433927e041e2b205941f2c5f217c43122bd0a042a9841b145c25d16d08332ad492525b02f22984a2f2ac88ee29c84d813087b703cc4e7056034b1c100c725140cf056c9e724c0a59 else 0x4140f4007068409d803600ec21103a84c61910645009002a00f426008ec30f007c0db03d423808e44f10c0830407b493408c8585085017b07ec1fa08f494414ac1250948a5a06cc45f0c187cf07ac33c24e05b518546d00f387d109c847309cc50e04dc5f00be0918130c17704983d4) else (if page < 18 then 0x247cadf21c08a0228473a22108612290893218885e2248891217486d217c8942254857244c19c2704add247887f220086327389cf246888322088a52474ad82b5896e07fc659257013607f818025582dd0cd853400ac2971c1401b0350641133810600f004c00c45a909a426e03ac234 else (if page < 19 then 0x11c40a13bc63118c850f010422114b804f29b8afd01544e610a0a6427447951d1c7401fb490d24e474d21f488a267c3282794ba22ca401900b8230242cbaa2e6878c1ca088b21689ad077086021d088921d49f3223080121dc482216c0201ca4a6c2268a44227497a27c88662260864 else 0xbab23041b606e88d106a07cc12ec461060843906348b905948b6242017f23c061f0c8066a039c0e825609662bc00f61d4cba00c047e225a8313273499e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x554b76215c0e503c01e100a412b12d0a44132c3cb0c845f4038496223c841503f01002dd80e92dd80e41d300d51660311131886f166c9aa0340a082204b76040865f2dd89611ca820c2dd874508c884d1cf40fd2dd89ab2dd460e18980002dd0583198872f21d0b7303f801c040c104 else 0x2dd886d2dd8b762dd801b2dd8b762dd81d12dd812e2dd87c32dd8b7607b4b762dd89c62dd8b762dd8b762dd8b762dd8b762dd8b7603b45012dd8b76087894e2dd8b762dd8b762dd8b7603bcb7620ccb7613f02272dd81382dd84c71cd0b760c5812d2dd81212dd821f2dd8b760c14b76) else (if page < 3 then 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b7608988562dd8b762dd8b762dd81301a68b760ee4b7621acb7620ec6e92dd8b761cac3cc297842e16183201bc07b321b8a82 else (if page < 4 then 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76 else 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76))) else (if page < 7 then (if page < 6 then 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76 else 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76) else (if page < 8 then 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76 else (if page < 9 then 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76 else 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76 else 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76) else (if page < 13 then 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76 else (if page < 14 then 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76 else 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76))) else (if page < 17 then (if page < 16 then 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76 else 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76) else (if page < 18 then 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76 else (if page < 19 then 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76 else 0x2dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b762dd8b76)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x19e05f027811f3c0a204f023e7831c09e047c7033811c00f8e04f023801f3813c08e007c7024811c00f3c092047003cec26b37097cdc23f35097cd425b35094cd423f35088ccc24fd80dc06a0339784b65e12997847e5e11d978447780bc0560279684a65a11f968447b01780ac017780b405600bec05e02d015ca423f29088e9014809c04b27084e701b809c00f9c05e027003ee02f013801f7014809c00f780a404e007dc05e029013c7c23b1f08cc7c2231d088dd00e805401b6c03e01b005f601f00d802ed807c03a01bec03e01d00dc6422364032015004d700f805c00fb807c02e007f806402e007d403a01900ad101880440133405a011006cd00e804401b6807402200de804401a00ba4032009003c9008802400f48044012007c8044012007,0x91908ea08bb088c085d082e080007d107a3078d07770761074b0735071f070906f306dd06b0069a0684066e06580642061405fe05e805d205a50578054b0535051f04f104db04ad047f0452042503f803cb03b5039f038903730345031702ea02bc028f0279024b021d01f001c401970169013b010d00e000b400870059002c0000) else (0xc9054824411352099044821ea4122089043dfc25f7f08fdfc223fc0f605b01dff03d81ac077fc0f606b02dff03e81ec0b7fc0fa07b035de425be40ee06901cff03b815c06ffc0ee06701bff03b819c0affc0f207702bdc42c3710a7dc426f71097dc423f7108cdc4223fc0de04f017ef033813c05fbc0d604f017f1037813c05ffc0e206f027f1036813405bf40e206d016f103681ac05bc40d2049014f903881a4053c40d2067014d8429f6108fd8423361088ff02f813c03ffc0c205f00fe102f813c03f840be05b027fd030817403b840ba05b00efd03081740b7840ba05b026f90308164033840b204900cf90308164093840b205700ce102c815c093840a204d008f1028813c023840a204f008f1030814409f4409e049008d10278134023c40a204f026e1028813c09b4f097d3c23f4f088e781bc09e047,0x9d409a5097609470931091b090508d708a9087b084d081f080907db07ad077f07510723070d06f706e106cb06b5069f0689065b062d05ff05d105a305750547051904eb04bd048f04790463044d0437040903db03ad037f0351032302f502c70299026b023d020f01e101b301850157012900fb00cd009f0071005b0045002f0000)) else (if page < 3 then (0xaf017d680b6ac05752029a7013d080867c03f3a01d9b00dcc80665c02f2a01591008c68036240130e007ff07d83ac177fe0fb075836ff41f60db05dff83f41f60dbff07b839c16ff20f706b82dfe41ee0e705bff83e41ee0b7ff07c83dc1affa0f907a82d7fc1de0eb057f883bc1ce0aff107783ac15ffa0ed07582b7e41e20e9054fc83a41ce0a9f1074839c153fa0dd06d8277841ba0db04efc83641ae099e106c835c133c20d906b83279c1ae0c7023eb833c18e087e706b833c18fce0c9063811f9c19e0c9063fb82dc1660a7b7059829c12f760b705a82ceb41560a5046f382dc15e0a7e7054829c10fce0b7054829edc1520a7043f382bc1520a7b505682a414bba09d04a82376c17609d04ded827c13a09b9904b8254113ae0b704b821f5c16e09904beb826412e087b704c825c10fae09f04c825e7c132097043da8274132095,0xa200a0b09f609e109cc09b709a2098d09780963094e09390924090f08fa08e508d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 4 then (0x7802d815c07001b00bb8016c0ae03000d805dfc0e005601f80c002cf007002b00e00600167002b00c005501678033815807002700b3f815c0ac03f00b8059c00ae056018005c02cfe05401f80e6028fe07002a00fc06001478038015007003000a3801740a803000e8051c00b6054018006c028fe05702a00fc02e0147f02b813807e0170073c015c09c03800b8039fc09803f01cc031e009803981c0031fc09803f0194031e00e004c01c00c0018f805b02600f003600c7802b81300700170063f815809803f00b0031e00ac04c01c0058018fe05402600fc02800c7f02400fc0730087c03c01200780380043c01200730380043f812007e0328043f81c009003f0180021c00900398180021e00e004801c00c0010e004801940c0010fe05d02400fc03a0087f02d812007e01b00438016c09003000d8021fc0a804801f8050010e005402400c002800878027012007000e0043801380900300070021fc09804801f8030010808207ec0f7ee077f1038f781bfb40dbd606be9034f081877c0bfba05ddb02dec81675c0afa2051c9024df80fef407b7603bb701bda80d6cc06762031,0xd130cca0c810c380bef0bb30b6a0b210ad80a9c0a530a0a09c10978092f08e6089d0861082507e907a00757070e06c5067c063305f705ae0572053604ed04b10468042c03e3039a0351030802bf0276022d01e401ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x2e813401bb40ba04da204d006cd0258037681340977409a04ba503280d405a026012c01544092009b2051024e502ae5026e5024cb015802eb00d802eb006802f600d005c7013801e3805c00f3805c00f1c0120079c012007b802400f1801e6007b003f002f16381f02377ff03f00fc07c032ff03e00fc078032fe03c00f8070032fc03c00f0070032f803800e60700307e03800f80650307803800e00650307f03800fc06002aff03380fc0730277f038019c07e030013bf819c07e02a813bc019c07002a813b8019c06002a813bf817407e03980ebf017407c03280ebc016c07303800db8016c07303000dbc01c00b6038018006dc00b6032818006dc00b6030015406de00e005a01c00c0034e005a01800aa034fe07c02b80fc0780177f02b80fc0730177e03c015c07c03800bbe01e00ae03c01c005de00ae03981c005dfc0ae03f019405dfc0e005701f80c002ee005701cc0c002ef007002b80e00600177002b80ca0600177f02b80fc0550177f02e815c07e01d00bbc01740ae03800e805dfc0b605701f806c02e,0xc520c310c100bef0bce0bad0b8c0b350b140af30adf0acb0ab70a960a760a560a370a1609f509d509b40994097509620950093f092f091708ff08c30887084b080f07d30797075b071f06e3069a065e062205e605aa056e053204f604ad0471043503ec03b00367032b02e20299025d022101d8019c0153011700db009200490000)))) else (if page < 7 then (if page < 6 then (0x36283f81e407e03201680ada680a204f008cb80dc03e01800bc04c00ebf02000fe07302780fbd817c0b805b829812d7e04001fc0e605e01f4b00ca03c01800b4019bc0be050027c12c08e8003841b80d706382834d0197771b140b4056de05f027da0240068010e2051024dc010007103701940612c03600f006002d012002fd817c0b805b82c812d0007083781b00d005058010006102f01700a0020aa800a0030013b41d60cbfb07683af9c18e0a7f7073829fdc1ce0c7ef073831fa41ce0a7e9073831fdc1d20e7eb073fd83741b7ee0d704bfb835c18fb20d704bfb83641afd20c9044ec8324113d20d9064d3825c10f4e089043fb039eb02580afd81ac057b40d604bee069033e5012f5032ed032e9032e5011e7032fb02d806ed812c037ec0b604bbe05b00ddd02d806ee816c097dc0b2057aa015ba055b2055e6057b6057ae055,0xa1e09c50993093c08f208a9085f081507cc0782076a0738071706e806c7067d062605dd0593053c050a04e804c604a404820460043e041c03fa03d803c303a1037f035d033b031902f702d502b30291026f025b023a021901f801d701c301af019b01870173015f013e011d00fc00db00ba0099007800640050003c002800140000) else (0x8103e818710178046100e804708084023080640230807c023c40620118002f81780b80580282020b9b9050df82e6e41638404201fb002000c205c02d814009e020ba011e04f017804402000d005801d2e01d80bc05a0260075c00e206e03601a00a002ddd805a02b5f028813fa01c5c0d40668f017807c02000f805801dd00e2e071037813fa01c5c0de04f017ef028813f901a80cc06402d01580a80220097203501980c80540260120044004a581c80d4066032008a5607203501980c8022e406402d01580a804c02400480094b03901680ac05400946c0e405a02b015002569032015009804800252c0c805402601200096a013809800e0062d415fc13801cb5057f04c0063b51cfc1e40f003901c3a083c81e007203876a3a083c80e5d0c1e4072e80717073019bb483f81f007e03c76b07f01fbb583f00f9cf8e2fbb8d8a0d602b6ee36283680b5bb0d8ba68190048d34673c400ae0176202fcdf805400a2fc1746d315ffb483f81f807e03e76b07c01e3811bb41c0060dde0e00306b034d833809d880168034bf00ac0165540430018009a68098048,0xcc40ca20c820c620c410c210c010be00b960b800b6b0b560b410b200abc0a4909ff09a809830962093008d9089a085b083a07cb075c071206c80659060f05c5057b053104f204c0048e0442040303d103ac037a033b031602f102d902a70275025d0238022001fb01e301be01a6018e014f012a00f800d300a1007c005700250000)) else (if page < 8 then (0x17e0b1bf05ec081fc0f3fc07e01f8103f8186020a18082c6020bd8082fe020f1070c041f20e18083e41e30107e83873c19604f025fd01e80d7c80e406be80d405be80d403be80ec06bc80d4033c80dc06bc80dc033f80dc03fe40720198403a0198403e019c202100cfe037017fe03b017ff01f80bff017807f880c405f7a0ad04ede82ec13b4209d048df82ec16f7e0bb057df82ec13fc20a104ef0828413fc20a1048ff82fc16ffe0bf057c041fe0f9ff05f82ee020ff070ff82fc13f0107f83c7e80f405b880bc05b880b4023e80ec05bc406202de4052019e406e029e406a029c4052011f2039014e202f014e202d014f101880a6040f20618103e81e6040fe07d,0x815080007eb07c907a807860770075a0744072e070b06e806c506a2067306520631061105f105d105b10591057105510530051004f004cf04af048f046e044e042d040b03e903c703a503830361033f031d02fb02d902b702940272024f022d020a01e901c901a90189016801480128010800e800c700a700870066004400220000) else (if page < 9 then (0x2e8027803c012e8071703f81bc09f38056026808ae007f038813c09a02d8003c41dc0e806802bef01600ad0550290119da8e7e17007903c010007203701a00a0030afc09000800122005002780bc0400110065c00fe071032813c06155025c11e037017806002f010007c01c0048e015405a01d008c400a004f014807c0220088003841bc0d80678247b583f81f0081ee05f02bc14c09104777033c17c0af0550246e416a099b905b82d6e416e099f405a01df407601d8101efa0398101cd882b4153720a904cdc82d4153720b7054d882a4123620ad048fa031e406302031f10588247c41620a9c202100ee2021b105782a6c415e091bf05b82bfc41620affc07601f8101ffe031fc073f80f6f416a09dbd05d82d6f41637a0b5056de82ec15bfa0bd04efe82f41774209d04cd0827c13342099048d0827c123620a1bd050c081fc0e302071030c081e40e37e0a1,0xa720a400a0109d20988093e08f50868083607df0795070806cb0674062a05f805af056605440522050004e004c004ab049804830461043f041d03fb03d903b703a40391037c035a03380317030402e202c0029e027c025c024702340221020e01ec01ca01b501930171014f012d010b00e900c700a50090007b0059003700150000) else (0xd620d602b01537017806e030017808003e00e003ec434d01c40a31e02b80f803e01900762009702b80dc03e01d809801c00b94047815009e034017807c03801800a404001f003df807402e01600a604400a31084781740b601f008003e01d00c803bb584001ec0e806c02e00f1dac2fc0fe04001e80dc05e01f5d0057026005c018bf02000fe07a037013c03f7406602d015809c04c02400ea8813c06e030017808003e007f7064031c10c046e606b033c1900c7043013e3003801a8074032016008801e000ff07b03b819e09fb001c40c205e02e013c0417e02000fe07902b014009002780c004401d0025d02d3808b9815c0a8053821afc03f81e40b1057813c03a011bb04f827412c08eb002440e206102b014009e04d00fd800e206102f01700a001fddc6c503f817c03f74025c06e01f00c005e026009001ac008003081780aa050c400bb05680bb2418e0bf048823a5806501e00c005a02ab001f40c205b028013c041bb8d36013ba011e04f017807602200e803a3c05e02780bc04001f00d5800fa06102f013c03a011dd80738f83f810007f03701840ae05001f0082c007d03081780a004d0106102881276219ce5e06e02f016c0a004f02300f804001f0076802fc12208e0446ee362817c09e01fddc6c5039e102f815fa01c0f6283f81c007e03058010006102b814009e019e805c02c01520a404444009e049014807c0237c0ae01f8f017806e02000f801fe00f003dc010007103701940a15c08e007b002000c205e02a8082c006102f01540a0020b4c09c043807c036004dc05e028013a09a04a7f03c00fc070dd811e02780f804001f00b003b9f04b809e03e01800bc04c00e,0x1334130212931261121711a410ff10a610260fcd0f670f280ed10e6e0e0c0dd00d7a0d160ccc0c750bdb0bb60b7a0b140ad80a670a1009d1095e091408e208a6085c080507e0077a072306cc06b4063605df05be05a6051b04df04a0047b045a0442040303ac0363031902f802ae028f0245022401da0190014400fb00cc00660000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x3c81d40e6d605b026012e086f206d035bfc1fa0f20678287b585c02c00f005082000f607703881b80c205e028013c03ffe0f2078833c143e40cf05f028012202e0140042bf034011c08c0440040009ae0ce05682a810c02c0116c02e014009904b02233812202c01157e07f02000fe07a037017806002f010007c01c004ce06402b0058022f106700b0045dac1fc0fc040eee06b033809c04ced47030795a026012b680a8052ca006a02d0148098011bb8d8a55408f02780bc03e01b808003e00e0025f80fe07d03d01b809e01ff206782dc14009fba00f206782ec14002200f44005e0200088038018008ed617e07f01cc0e204f017d7e08802400600200090038018008afc110048013c0600200090030011c20d6068033c1920a004f826810de40e1068033c1620a004f818003d7107002000dc06102d814009e046010003a000e106b834018e0a0ee05f02c015e0a60475f909702b80dc03b016803a000e206e030815c09e04d016808001d74022009c048014009e0300168088024004afc090037014007c02f015008001c00c0025800e206102f01600a00208f01fc0bc01f00b004401d6004001840b805b028007ec0071030816c09a01f8f017805e02000f805801de00dd06d827410388019e0ae02780bc05a02000f80680177003881b80d005001cc001c40dc050027813405a01f008eec34dec402c813008fd041e40ec06782fc0e4070d88065d6205a02b01536203380a804ebf20ae0175f905a00d2d4808ae882a005174415802cac05400b0051b10d36054ba05b00e806d680ae01a00bb1082d806d88417403addc6b1,0x127e125c122011fe11c2110110c5106210090fb30f6a0f3b0e940e580e290df70db80d930d710d4f0d050c6b0c140bd80b7f0b280acf0a5c09e909790909087e083407eb07920715068805fb05a4054d04f604ac045504190399034f02df02c70295023c022401f201c0019b0176015e0139011400e500c000910062003d00180000) else (0xaa80df06782840c1d08e060fe07903b81c00d0067828413c08e03f81c00c005e027803b771b1423c09e03d81dc0bc03e010007c01dd08e0611f07f01fc0e206402f014009e03e0187f03c819e0a905081f80e1bb82c00e004e02000c205e028008804001d00cf6907e03e010207fd34071028813f4d83f81e40ee070034019e0a104f02380e006e030017809e00ee005702b0150060018ef833c142061028eee34d81840b405900cf41079034019e0a103e01c80e1bb8d8a055ddc69b039f6b07303781ac0cf05081fbf41e40e106f03401410007903c41dc0cf0580280122010ed6100079036c19e0be0408187841a20c9f2070833c14009f04e818003d9e0b004e8247a11c0c0fe06f032013f3c152099048e782c0132091ed6703079033c160081030f9033c17c0af0500246000e907083781b60d005074238185380e206402f013c094046008803bac1c00ce033018009dc0c1e40f0038716002c001e40f106782b7fc1e40cf05f02ec13a0910475d004e00738183c81e00700324001e40f1074033c1615f819e0bf046004802100070835c19e0c9048eb033c0ac04d01174238181c40de064027c001fe0d7067828013f7e41e40cf05f02b405d7441e40cf05f02c0062011cf04f823e000e106b832413f0007f835c19e0b78003fc1ae0cf05dc001c20d706783241419e091047d7e2aa804ba11c0c1d406a03274238183980cc0648003c81c20dc06782800e0060027807bc81be0cf04fe782bc11fe40e106f833ffc1e40df067f903c41de0cff1068833fc81de0cf057f0834419fa20cf048ff83c81de0cf,0x12441205112a109d10030fad0f130ed40ea20dd40d8b0d4f0d030c9d0c780c530bfa0bb10b400ada0ab80a550a2609da09ab097c092308da088307f607ad077b0763072606c3069e065f061505c9057f054304f704ad0461040803e603a9036c032f02e502c3029e025f022001a201730151012200f300c400a200730051002f0000)) else (if page < 13 then (0x2000f107703a01a00b0e606c831c10c046ff07d03d81dc0de8003841ae0cf04ceb02781300970436402a01300890436402601200890437b02dc1640a604b6e027413409404668024411c08c0445b02b81500a70437302d815c0a70437c03641ac0c804c7302d81500a70436b02d813c0970436f027c1340960477e03c01da0ea05655402780bc01ffe0fb07b832e70130095b605a02ced0138095ac0540296d01580a5fc07c03d6c007f03081700a004f00ef6b0bf03f00fe06e02f00eec008003081780b0050008c001d20e106f034019e09d0305f805601b007602f013009001d7003881b80ca06102848015405a02000e804401c008aa80860238027a01c5caa814e09702b813c05e028013c07c030017808003e00e002716377155023c09e02f00f806e02f010007c01c004e2c6ee02d015bf01e40bf05781f3811bb41e40dc06782fc0c1c580e77e0aa811007903c419e0bf04801400400110070013a01c5c2fc0fe04001fc0bc04f01f00ec06ff80f203e013b3984001f80f205001f00f0060e060fc03e76b07e83c81dc0de06b82fc15209903f01e3811bb42c00e002f01700b00500105f82aa04bc1e40bf05701fc09e030017807c0300120077903c419e0bf04ff903c419e0bf054dd007903c419e0bf0090043c81e00ae03f81c80e006f02780bbf41e40e106f033c17fbb41fc090037813c05e010d0054828012208e046dd0079033c17c02200f0072e883c819e0be03880c6e883c819e0be01880a6e883c819e0be01700a3c81ce0cf05b82c015f6981420180084f02000fe06e02f01740b604f01f008003e00ece617007f03c81c009e03f81c40c205e028013c07c030010007c01d9cc1fc08003f81cc0e206e02f014006002d014eee36284bc1fc0e003f81840bc05002780f805e020,0x1482143813fc13c013831347130b12cf12931257121b11df11a31167112b10ef10b31077104510160ff40fd20fb00f8e0f6c0f4a0ef30e9a0e430ddf0d790d2f0ccc0c9a0bbf0b180ae60aaa0a510a390992090508d60870084b07be074b0697065b061f05c60556050d04b4046b041203c6037a032e02e502b3021c014100a70000) else (if page < 14 then (0x26807401e00e006a0320124b00d803001680a804800c9401a007003001480900112803400e006002901300925806c01e00c005a0240064d80ec03e01c00dc04c0169b01d807c03801b80c802d1802c008003201600a00223005801c00800320160045c010007103601a00a0030b802000e206e03401400617004001c40dc06c02800c25c03e01800bc0540260074b80dc03e01800bc05400e8800c004001100700300111002800c0040011007003220050018008002200e0045800c205e02e01600a0020b002000c205e02c01400416004001840bc05c02c00823c05e010007c0340160074780bc03e010007c03400e8f017807601f00e803bc81dc0be05782a411d7003881b80ca0500184001fe0eb06d833c17dce0c705f02c015e08e8003841bc0dc0678283d01780b805a8290129b00b8050026412c094f605f02e016e0b20535f02e016e0b2053025a000fd07a03b01b80bc8003841bc0dc0680282000e106f03701b00d0e106f03701b00d00507602f01600ad0520233b01780b005682a8119d00b805802a414c0a48003e41ec0f406c02e2000f907b03a01b00b8d0058028012208e0467d02f81780bb059026bd81dc0e8073831814df40de06e036c19409abc05c02d41640a404a7a02f01700b50590253701780a004e8250119780a004e826812808cdc05e028013a09a0465c028013209604a0223a01700b00548298111700b00548298148088d805c028013209404463029812c08e044021fe817c0bc05d82c81557c0bc05d82c815409afa05f02f01760aa04d4b80dc02f015009801d10028004401c00c0044001fe0f6077037817d0007f83e81dc0de05f7702f81600af055023a000f107703b01a00b0,0x1382132b12d4127d122611cf1178112110ca1073101c0fc50f6e0f170ec00e690e120dbb0d640d0d0cb60c5f0c080bbe0b750b2b0ae10a980a4e0a0509bc0973092a08e00896084c080307ba0771072806de0694064b060205b90570052704de0495044c040303ba0371032802df0296024d020401bb0171012700dd0093004a0000) else (0x1bb41f00f003c01c3c81e20ca063027fc81e20cf0548287401520a0048821f9f83e01e007803879038419e0b104ec001fe0fb06782ee000ff07d033c17de40cf058827c135f20f1077033c153c20cf058024411900070836c19e09df206782f815e0a9f206782f815e0ade7e0fc07801f00e17003881940c2011e820f004801c0021cfc1fc0fc03f01f3a083f81c007e0307703781940c6048e782c01400910464041e40cf04f826bb815e0aa0530287f41e40f106782c2fc07f03981b80bdfa0f9076037016b0007f83b81ae0bbe1067827c134096e606b0338190086fe07e03ec1d40baff078833815f010678244111e20cf04c8246020cf05682473c15a0a0048dd82bc15b740b4059dd02d8167f00f505a6b1039dc410003e01e00e00600209a820007c03c01c00c00412f04000f807803801800825208001f00f007003001044410003e01e00e00600208f820007c03c01c00c00419c046ce06363013b3902d806d9c817403ace4621b8033c100071032813c0612e03701ac07c02f016803a5006801c00c00520260044e807c03c01d80c805401abc02000f207403401600713601f00e006e032013005a3805c01e008003a01a00a4700b803c010007403400cbf02000fe076037017807d3403a00f007003501200526807401c00d406402400a4d00e803c01a80c8048014,0xf6d0f2e0ef20eb60e7a0e3b0dff0dc20d850d490d0d0cd10c940c580c1c0bdd0ba00b610b220ae30aa70a6b0a2e09f209b60979093d090008c40888084c081d07ed07be078e075f073d071b06f906d706bf0668061105ba0563050c04b504a0048b04760451042c041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 17 then (if page < 16 then (0x23c06102780f803e016003df80fe07a038817809e03ebf02000fe06e02f016c0770007083781b60d00638282fc08003f81e80bc04f017d54088014005e0200088032fc08003f81e40ce05e01f4001fa0f2078834019e0b0fd07903841bc0d005001823e07a02f01700b604a00d4a408c02600b003801000797811804c016007002000f1f023009802c00e004001e3e07602f01600ae04600b44408c02600b0038010007b801fc0e206802780c00236004001840bc05c0278047ec1ee0f1070837819e0a0880140052020008803800f7e04001fc0dc05702780de9c06e02f01400940460074600b003800f80640220079401940600290130022c0079030815c0a00118003e41e40e10678282c0071030815c09e0198003841b80d7068031f3c1920a004880b005100079038419e0990305c00fa07103701a005b7003e81c40dc050016c4009e04d016807c023fe0fd07883781ae0cff2078837819e0af050c001fa0ec07583701776004001840bc04900cd800f206102b81400412e03700ec05e02d0075c00f20710360140053fa0f9074036016a0788003fc1ec0de06782fb841920c7058024411d0007f835c18c0be048eb833c1600990488042000f1076034019e0af8003c81e20cf06482a6000ff075035c19e0bee705c02c01520a40444001e20ee076033c161b141fc06402f813c03fe40cf05d828013e01ebf01fc0f4076037017a200500168074022007bf01fc0ec06e030807e3405a01d007003600a9902c8074036019804ad007803801a40cc048840120050018004801bb81bc0d0065031811d2603300d80500270034a80d403a01600ac01500070837019e09fde05b827c13a08ef206782ec1600af,0x136e131712c01269121211bb1162110b10b4105e10070fb00f590f020eab0e540dfd0da60d500cf90ca20c4b0bf40baa0b600b160acc0a820a3909ef09a5095b091108c8087f083507eb07a10757070d06c4067a063105e7059e0554050a04c00477042d03e10398034e030402ba0270022601dc0192014900ff00b50078003c0000) else (0xe206e03081780b604f025012404001f003e802f014009e03e01c00a404001f008801f901900b4054026012004401f00b8028009bb8d8a17e07f02000fe06e02780ec06fbb8d8a14e03f81ec0ee067028013c01d5f82fe06e02f00c005e02000f8038009bb8d8a55408f017806e02000f80380090005e01f00f0070030010007c02c00e8f813c07c03001780a8040011007001eb810007f03b01b809e030017809803fc0c2e00fe04001c40d8064028013c061d08e0617004001c40d8064028013c0615500dc05e02800bc03e011007003000955022009002800b4052020008803800955025c0ae03700f805e02d014803800955025c0ae03700ec06e030017803a3e08003f81ac09e030017807c01d00071037014009e049014807c02355025c06702780f806002f0050012f016009e03e01c007c032008003cb822007f028013c05e020008801ec20fe04001fc0dc05b010007c01d7107f02000fe06e02d808003e00ee206c03081700b605002780bc0410007f03c814006002780b403a0118003f81e407f039013c05a01d008d54088014006002d010006402200ef207083741b20cf05f028013e08e8003f81b80b603b010007c01d7103b01c40dc06702300a404d0006102f015407c01f00b003a5c0ae03700ec06002f007002f881b80c205e024808002200efe071030813c092020008803a22080030815c0a003e00f803a000ff06d834019e0c905f023ad3033c1600a004882380c20218802400e2061018004401c008fe07a03881b80bc02f013003bc81ce0de068033c17c0b0057d54088014009e03001000440191e02f016c09e02f010007c03b0007f03c814004f01680740230007e83c81c20de06802800c155022005001800740320110075800fa06102f016c0a0011f207883b819e0af050823ae008003c81c40dc050014f702ec16e0af048823805d7e03f81d80e206e02f00fa3c04f01f008003e01a00b7f83c81c20d706782c40c14e03d81b80b6050023003ac0080030816c09e04900ed380f606b02f014008c00eb002000c205702801240412805401a006a02d0148022e008003e81c40dc050016d54088013c09a03000c8046000f2070835c19e091046d800e206102e013c04001f8f01840bc03b00f803801700071032818402200e0044d80fe07901f00dc04c016,0x1a6419db195218c9184917c9174916c9164c15ce155114d1145113d1135112d1125e11ed117d110a109b102a0fb90f480ed90e680df70d840d140cb10c4d0bea0b860b240ac20a5e09fa0994093008ce086b080507a1073d06d90673061c05c6056f051904c2046b041503be0367031002b90262020b01b2015b010400ad00570000)) else (if page < 18 then (0xed0640237c41da0eb06455823c10d9e0cb064021b6c1960c8043640136ac1360869b046821b6c19e0cb0437582b4156086ad04e823410d5a091046821aec15a0ab0435782b41560869d048823410d5e091047821b2012208d0435d82bc156086eb05782ac10d940aa04d0238118086ec06e03401940c804643002ff01ba0da0648273b41ba0c8dd0640236ec13a09b0436d8274136086c804e823410dba0db0640277841ba0c804ee402b413a08ddb04f826c10d7609f04d821bac19e0cb04368832011bda0d10646e8344191c20d106402465c07f02780bc0540110075602a00e2031cf056827c1237442500b405600a404c0089701fc0dc02f013004401d2e03700f805e026008802f3c15a09d048f8838419e0910278042c008003f81840b804f008d7f0540260072022d3457e2aa04400a002d010004401c004b505550480048021ac0ce60c802458419408003901c40dc05e02d01500a0046018008801c00a00240011807c03c01c00c004c02000b0038010007e847030bf05c00fe07103201780a004f01f00c3771b142fc0fe04001fc0dc06102e816407c01fb0833c10007203881b80ae054028008003e007aa812f03701780ae05002780f804001f00700139f155025c0ae04801780a004f017807c022004b4c55408f02700bc03e010007c03200e0027030b803c81e008003901b80c805001680a7a11c0c25c07f03d81dc0dc06401800bc01d7104001fc0dc06b02f014009e04601f003ac206e02f014009e04a018008002200e003d3823c06e02d814009e04601f008003e00e,0x11f811d611a7118511561127111210f010ce109f1070104110120fe30fb40f850f560f270ef80ec90e800e370e220de60dc40da20d730d440d150ce60cb70c880c590c2a0bfb0bd90bb70b950b660b0f0ae00ab10a580a0109aa097b093208db089c081c07dd07ab06df064805ae0514047c03e2034802bb022e01a10116008b0000) else (if page < 19 then (0xbf011e08882b00c205e02e81680ae050027813009201f0090044009740b5009800c47c1fc0f003801840ae05002780f805e020e106b833c1920a0037813c05ffc0f0037813c05f6007f03c00c205b028013c09a020bf0554097033c15c0a004881b807c02f00700138b1bb8aa811e02f013c05e02000f807401dcfc1fc0fd05801f80e4070016008ae8047c138090036014009e03001680480090007883641920b0f10708346fc03f81620ac04801f809e03000e801376017c03f1e067013807c02000f806a000ff07b03ac1bc0afdd067027758833819206602b6b133983380cc04ee840da06701980b404efe06701f80cbb80db05d828013a08cee05782a814c08ecf063813bfc1f40cf05f02ec16e09a0437f836c1760af04e821bfc19e09f04d0266e0071037019409e030008c001c20db067832013fda8e8269bf3aa812e03700f806002f0070034012004ba012e08f01b80bc03e01800bc04001f00900380091e02d813c07602000f803b841900bc050027413408ced073fe2c5a9e2c055d606730648133b01c20d0065032013a086dc05d828013a08c04376832017e09d04d55404380b402200dde04f825811a086e106782b41400910437d02f81760aa04e821bb81c20cf05f02bc122086ff070836c1a00c805075833c15e0a10434001e40f106f036c19e0c905802380d90106f027c12c086ba00db06782f814008e043008803db60cf055027c118086aa808700500134d03240990007883b81d00c80587583201780b0056821bc01da0ea06482b3ac19e0be05802bc10d900b104e82681290007083781b60d006402832c11a086cb055821aac11a086,0x12dc120111cf114410e110a510340f9a0f0d0e9a0e0d0dd00dae0d2e0d090cb20c680c460c070bc80b7c0b4d0b040ac80aa60a4309fa09be0967091d08f808f0087007c90772071c070406ec06d406a2064c060305c70588054c050304ba0464041b03df0361032402b102680236021101c7017e014200f900bd0066004400220000) else (0x1c58c400b404380d403a011a904f8264128087ca03801a808003a01a00a0033280d404001d00d0064019c5816a0a6043f16014808003201100671608002640c1c5817609900f71608f008003e01de2c12804600f8052019005f16056821c04001d00df16056027004000be2c0b5056027411a087e2c09d016806401800be2c0bc0560274132094046821f6c1780a004e8250119c5807c02900c80440177e0b505682a414c088e2c02e94019406e02901300466806501d80dc06bc5823e051013005802200d003ca023c06502f00c005201f008803800f9e0af04e82473c15e0ad048f160674a00ca029013004400fc5809dc58ce7c58ba005002780b403a011e2c06480038419e0c8058024776047819e0ad017007c02300070833c19009ddc05a8274134099,0x92d08d40898083607e107af0763073106ff06c00667061b05dc0590054404de04950449040003e8039e036102fb027d024e021f020701bd01a5018d0134011c00d20079003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1251 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<2987 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000008000000000000000000020000020020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<2988 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<2988 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<2988 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<2988 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<2988 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<2988 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<2988 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<2988 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<2988 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<2988 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<2988 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<2988 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<2988 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<2988 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<2988 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<2988 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<2988 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<2988 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<2988 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 35, refAt (1216+i.val)<2988 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1251) : refAt i<2988 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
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
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
  · by_cases he10_15 : i<960
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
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
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<2988, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1251) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<2988, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1251
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x413001ec0dd4007b09a1001ec0df4007b0307001ec1704007b024b001ec0924007b0989001ec0bb4007b04bd001ec0a74007b04d7001ec0c4c007b059b001ec2454007b098f001ec1974007b051d001ec0a94007b02a3001ec05cc007b04a7001ec0f0c007b003d0084c2724021305570084c14b4021302610084c008c0213071d0084c05ac0213071b0084c0ee4021306c10084c060c021301230084c0184021300690084c1fd4021303510235400f61286003d84d0800f60786003d84c7800f61312003d828e800f60496003d8124800f6094e003d849b800f6131a003d838c800f60632003d818a800f612fa003d818b800f601fa003d8225800f606f2003d80b4800f6137a003d84e2800f60b76003d8209800f606ea003d8183800f60b82003d8176800f6097a003d814e800f609ae003d8189800f60b36003d848a800f602c2003d8152800f60546003d8015800f6009a003d8031800f6016e003d8084800f60ada003d801e804560e36011580918045603060115809e80456060a011580c580456077a0115808a815ea0317098900c5c0a8c031702a500c5c048c0317018300c5c06540317098f00c5c2634031702ed00c5c148c0317024b00c5c0aec0317013700c5c19c40317030d00c5c1c740317009300c5c0f5c031706db00c5c114c0e09013d84d0804f606fa013d82e0804f60496013d8124804f61312013d8176804f6097a013d814e804f6131a013d838c804f60632013d818a804f609ae013d8189804f60b36013d848a804f6054a013d8150804f6008e013d849581bf2022b0113008ac2634022b0719008ac0c64022b0317008ac0dd4022b044d008ac13cc022b0697008ac0ad4022b0115009ec231c12a9012383808048e08a20702801ec018c007b0057001ec00ac007b09a1001ec0df4007b017f001ec263c007b024b001ec0924007b0989001ec0bb4007b04bd001ec0a74007b098d001ec1c64007b0319001ec0c54007b04d7001ec0c4c007b059b001ec1974007b029b001ec09a4007b0049001ec2104007b099d001ec1b9c007b0351001ec1e24007b06df001ec00f40f19010984a180426016e010980318042600560109807e804260896010981bc8042602d2010984c6804260e320109818c80426062a010984de80426138a010982dd804260826010981ba80426060e010984c780426131201098152804260546010980838042602120123838e8048e0cae012382bd8048e07ae012384ce8048e0e0a0123838d8048e0316012382298048e07c6012381ef8048e0226012381828048e089a0123834b8048e022a012384aa8048e03320123809e8048e0276012383ef808f2022b0943008ac2684022b0993008ac263c022b024b008ac0924022b0989008ac0bb4022b04bd008ac0a74022b098d008ac1c64022b0319008ac0c54022b04d7008ac0c4c022b059b008ac148c022b0165008ac045402470123031ac1fd40c6b068f031ac024c0c69037984a180de6131a0379838c80de606320379818a80de6137a037984e280de60b760379820980de606ea0379818380de6131e037984d080de604960379812480de613120379817680de6097a0379814e80de609ae0379818980de60b360379832e80de60a3a037981bc81bee062e06fb84e181bee089606fb807e81bee08fe06fb834a81bee0d3606fb825381bee057a06fb80b581bee020e06fb82bd81bee0a5a06fb838e81bee00c606fb84ce81bee0e3606fb81de81bee022606fb824381bee134e06fb846781bee135206fb815a81bee089a069881bcc263406f3071901bcc0c6406f3031501bcc16ec06f3041301bcc0dd406f30391037d40dd61286037584c980dd6131a0375838c80dd606320375818a80dd604960375812480dd613120375817680dd6097a0375829180dd606f2037581ba8271e061a09c782eb811fa0df70943037dc26340df70719037dc0c640df70315037dc16ec0df70413037dc26840df7037d037dc17040df7024b037dc09240df70989037dc0bb40df704bd037dc0a740df704d7037dc0c4c0df7059b037dc24540df7098f037dc19740df70993037dc271c0df70165037dc24ac0df70263037dc09840df70305037dc0efc0df709a7037dc15ec0df70109037dc1bec1397004304e5c0164139709c904e5c11fc1397061304e5c0634139703a304e5c188413970977037241bee134206fb84c681bee131206fb815281bee053e06fb837c81bee0df609cb80188272e02c609cb838e8272e08b2069a84e3c2634138f071904e3c0c64138f031504e3c16ec138f041304e3c1704138f024b04e3c0924138f098904e3c0bb4138f04bd04e3c0a74138f04d704e3c0c4c138f059b04e3c2454138f098f04e3c2684138f065d04e3c1474138f09c704e5c14dc1397017304e5c129c139703c304e5c155c1397052d04e5c27241397071d04e5c05ac1397016f04e5c008c1397002504e5c1164139706c504e5c1c6c1397032304e5c1a6c139702b704e5c0ef4139708c70243414de1286053780b3814de131e053784d0814de049605378124814de131205378176814de097a0537814e814de131a0537838c814de06320537818a814de09ae05378189814de0b360537832e814de1326053782e0814de08fe05378309814de136e053781f7814de031a053781d1814de0c420537838d814de1372053784bb814de009205378049814da1393098f04e4c26841393024b04e4c09241393098904e4c0bb4139304bd04e4c0a741393098d04e4c1c641393031904e4c0c54139304d704e4c0c4c1393059b04e4c19741393051d04e4c129c139303c3036a4271e134209c781be8271e02ce09c784c78271e049609c781248271e131209c781768271e097a09c7814e8271e131a09c7838c8271e063209c7818a8271e09ae09c781898271e0b3609c781528271e053e09c780158271e008609c783fa8271e0a9209c7837c8271e012609c780b18271e006209c784dc8271e0e3a09c781b78271e020e069a84e2c2634138b071904e2c2714060d) (ReplayFast.packedGroup 3 0x9930037c092c00df02490037c262400df02ed0037c12f400df029d0037c11fc00df06130037c26dc00df05370037c164c00df05a70037c1e0c00df018d0037c1c6c00df02630037c098400df071d0037c0f6c00df005d0037c267400df006f0388400f61286003d849b800f6131a003d838c800f60632003d818a800f612fa003d84de800f6138a003d82dd800f61326003d8125800f60492003d84c4800f605da003d825e800f6062e003d807e800f6007a0103823f8040e0b26010382d38040e020601098330804260d2601098088804260262057a801ec24dc007b098d001ec1c64007b0319001ec0c54007b097d001ec0c5c007b044b001ec0de4007b0169001ec26f4007b09c5001ec16ec007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfd8124803f6094e00fd84d0803f606fa00fd8176803f6097a00fd814e803f6131a00fd838c803f6063200fd818a803f609ae00fd8189803f60b3600fd832e803f60b8200fd8031803f600c200fd8034803f6139200fd8235803f604c200fd81a881fd200df09430037c263400df07190037c0c6400df03150037c16ec00df04130037c0dd400df) (ReplayFast.packedGroup 0 0xfd84c7803f6131200fd828e803f60496))))
def a0 : List (Nat × Nat) := [(30,0xe2c0a604380a0030011), (55,0x1c5813203500f007002200b), (126,0xe2c135010007c02200b), (145,0x26807401a80c8048014), (158,0x716096021c05a011), (442,0x7160500274042011), (444,0xe2c0a604c825010e011), (1250,0x71605a021c03a011), (1252,0x71608f008003e01a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b80648006e08de001b836f8006e02ca001b80838006e061a001b800d804260332010983508042607ea010982fb804260ee60770800dc0ddc003703d9000dc263c00370989000dc0a94003702a3000dc1f7c003706dd000dc114c0037001b03824041e1286010784d08041e1326010784c78041e0766010784d38041e0d42010782bd8041e12f208c48081c250c020703bd0081c00ac020709a10081c264c0207098f0081c092c020702490081c2624020702ed0081c12f40207029d0081c2634020707190081c0c64020703150081c135c020703130081c166c020705230081c14740207017b0081c098c020702670081c09940207068f0081c1a44020707f50081c044c020701ab0081c0644020700930081c15ec020703230081c0c34020707ed0081c163c020703b30081c0664020706a10081c1ae4020701350461401be1286006f84c6801be0e32006f818c801be062e006f84d0801be06fa006f80b3801be131e006f8125801be0492006f84c4801be05da006f825e801be053a006f818a801be09ae006f8189801be0b36006f832e801be1326006f8291801be06d6006f81f7801be0c3e006f81d3801be12ee006f8372801be04c6006f83fa801be0a92006f80c8801be0126006f80b1801be061a006f8279801be0b1e0646802fc250c00bf09a1002fc05fc00bf098f002fc092c00bf0249002fc262400bf02ed002fc12f400bf029d002fc263400bf0719002fc0c6400bf0315002fc135c00bf0313002fc166c00bf065d002fc264c00bf047f002fc184c00bf03a3002fc188400bf03b5002fc25dc00bf071b002fc218400bf006904ce4008e1286002384c68008e0e320023818c8008e062a002384de8008e138a002382dd8008e1326002381258008e0492002384c48008e05da0023825e8008e0e3a002380118017e08fe005f82c98017e0b4e07828011c250c0047098d0011c1c740047003d0011c0ddc004707190011c0c64004703150011c26f4004709c50011c16ec004709a10011c0df4004701670011c17040047024b0011c0924004709890011c0bb4004704bd0011c0a74004704d70011c0c4c0047059b0011c24540047017f0011c263c0047065d0011c264c004705230011c1474004706330011c129c004703c30011c2694004703170011c00940047002b0011c015c004700d50011c008c00bf03f5002fc100400bf03b3002fc1dec00bf030d002fc024c00bf0761002fc11bc00bf06df002fc223400bf0263002fc250400bf0337002fc22cc00bf0977002fc163400bf05a3002fc1ebc00bf015702f04008e131a0023838c8008e0632002382e08008e0496002381248008e1312002381768008e097a0023814e8008e062a0023826b8008e0626002382cd8008e122a0023801e8008e1342002381e18008e134a0023818b8008e06ee002380128008e009a0023809e8008e060a002382268008e137a002384e28008e0b76002381df8008e0e3a002382238008e01fa002380b68008e0aba002381838008e07b2002381be8008e054a002381518008e0046005f838d8017e0772005f802f801be06e2006f8091801be0dfe006f80d6801be07c6006e8012c2684004b03c30012c263c004b024b0012c0924004b09890012c0bb4004b04bd0012c0a74004b098d0012c1c64004b03190012c0c54004b04d70012c0c4c004b059b0012c1974004b051d0012c2724004b04f90012c009405d5006f84d0801be0786006f84c7801be1312006f828e801be0496006f8124801be094e006f81bb801be06fa006f8176801be097a006f814e801be131a006f838c801be0632006f818a801be09ae006f8189801be0b36006f832e801be1326006f8291801be0056006f802b801be01aa006f838b801be00de010383728040e04c6010383fa8040e0126010381868040e07da010381f38090a00df09430037c02dc00df002b0037c0ddc00df09a10037c0df400df098f0037c092c00df02490037c262400df02ed0037c12f400df029d0037c263400df07190037c0c6400df03150037c135c00df03130037c166c00df065d0037c264c00df05230037c0d4400df046f0037c1b7c00df01650037c006c00df09a70037c1a8400df06db0037c15ec00df030d0037c25e41189002384a18008e088e002384d08008e0786002380bf8008e131e002381258008e0492002384c48008e05da0023825e8008e053a002384c68008e0e320023818c8008e062a0023826b8008e0626002382cd8008e0cba002384c98008e0046006f81ed801be0a52006f84e4801be0e4a006f8182801be00ae006f80d6801be077e006f8226801be1082006f82df801be06e2006f81d6825da00bf0943002fc060c00bf098d002fc1c7400bf0719002fc0c6400bf05c1002fc092c00bf0249002fc262400bf02ed002fc12f400bf029d002fc0c5400bf04d7002fc0c4c00bf059b002fc245400bf003d002fc268400bf03c3002fc269400bf0317002fc111c00bf098f002fc147400bf04a7002fc0ddc00bf09bd002fc271400bf05bb002fc0df400bf0161002fc197400bf029b002fc062400bf03bd002fc0ee400bf0791002fc1b0400bf005f0037c05ac00df010d0037c1e2400df052d0037c15ec00df00570037c044c00df06e70037c05ec0d1d003d84c6800f60e32003d818c800f6062a003d84de800f6138a003d82dd800f6060e003d82e0800f60496003d8124800f61312003d8176800f6097a003d814e800f609ae003d8189800f60b36003d848a800f6054a003d8151800f6126e003d84be800f60826003d81ba800f606f2003d80b4800f6007a006f81c8801be00de0103807e8040e0246010383828040e0306010381ed8040e0e36010380188040e0e3a010380838040e08b2010381dc81b020063098f0018c26240063051d0018c092c006302490018c129c006309a10018c0bb4006304bd0018c0a740063098d0018c1c64006303190018c0c54006304d70018c0c4c0063059b0018c1974006305c10018c21cc006300310081c010c133d) (ReplayFast.packedGroup 3 0x98d0011c1c64004703190011c0c54004704d70011c1704004705bb0011c1224137d001b84a18006e131a001b838c8006e137a001b81838006e0b82001b81258006e0492001b84c48006e05da001b825e8006e053a001b818c8006e062a001b826b8006e0626001b82cd8006e122a001b84c78006e1342001b832e8006e1326001b82918006e0a3a001b81be8006e138a001b82dd8006e007a001b80b68006e06ee001b82ae8006e0046001b80c38006e0792001b832b8006e134a001b818b8006e00be001b82538006e01fa001b80128006e133a001b80158006e009a001b802b8006e016e001b838d8006e027a001b81de8006e060a001b82268006e00de001b80818006e0dca001b84598006e06a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4bd0011c166c004709150011c2684004703c30011c008c007b0165001ec15c4007b09b3001ec03ec062d002382e08008e0496002381248008e1312002381768008e097a0023814e8008e131a0023838c8008e06320023818a8008e09ae002381898008e0b360023848a8008e132600238011800f6114e003d84d580c12004709890011c0a740047) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9930011c1704004709890011c0a740047098d0011c1c64004703190011c0c54004704d70011c0c4c004704710011c160c0047059d0011c092c004702490011c0bb40047) (ReplayFast.packedGroup 0 0x47))))))
def a1 : List (Nat × Nat) := [(13,0x38b029810e011), (17,0x38b04a010e035010007c032010), (18,0xe2c11e010007c03200b), (24,0xe2c037014808003e011), (47,0xe2c03701a80c003c01c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bb0033c170400cf029d0033c135c00cf03130033c011400cf04710033c019400cf003d0033c061400cf02ed0033c12f400cf059b0033c0c0c00cf065d0033c264c00cf071d0033c195c00cf04950033c00c400cf04fd0033c018c00cf086f0033c0c5c00cf099d0033c05ec00cf071b0033c0ef400cf08cd0033c1a3c00cf061f0033c0e9c12ed005f84a18017e131a005f838c8017e0632005f818a8017e0b76005f801e8017e1326005f81258017e0492005f84c48017e05da005f825e8017e08fe005f802f8019e0b26006782d38019e0f06071c8032c263400cb07190032c0c6400cb03150032c05d400cb037b0032c0dd40b75004584a1801161326004584c6801160e320045818c80116062a00458125801160492004584c48011605da0045825e801160a460045849b80116008a006580ba80196009e006584be801960796006581e780196079a00658186801960b76006582eb811fa009f09430027c264c009f098d0027c1c64009f03190027c0c54009f09890027c0a74009f05cf0027c0fcc009f03ff0027c26e4009f04370027c0d9c0c25004584a18011602ce0045801e801160496004581248011613120045817680116097a0045814e80116131a0045838c8011606320045818a8011609ae00458189801160b36004582e0801160606004584c78011613420045832e801161326004581528011605460045815080116053e0045849b80116008a004f84be8013e0c12004f82e78013e0ba2004f839d8013e083a004f818b8013e060a004f81c88013e0066004f81ef8013e0c8a004f837c8013e0e36004f80218013e009e006580328019e0aa2006781798019e0e0a006784da8019e1392006780b28019e02d2006782dd8019e02de069e8022c250c008b09930022c160c008b059d0022c059c008b01850022c2624008b029d0022c2634008b07190022c0c64008b03150022c135c008b03130022c0a7c008b05c10022c05b4008b055d0022c03a4008b03050022c011400cf05bb0033c175400cf03bb0033c238c00cf03ff0033c107400cf04450033c15c400cf069f0033c184c00cf03170033c058c00cf016f0033c272400cf00430407401161286004584c6801160e320045818c8011601d2004581828011607be004581ec80116007a004584d08011613260045818a801160496004581248011613120045817680116097a0045815280116054600458009801160e0a004580318011600ce004584da8011609820045823f80116008a00fb8206803ee0f36071a8074c0f6401d309930074c263401d307190074c0c6401d303150074c092c01d302490074c262401d302ed0074c12f401d302a50074c0a8c01d308a70074c22bc01d305bb0074c11fc01d303dd0074c004c01d309b50074c018c0e09003d84d0800f61326003d84c4800f6053a003d84c6800f60e32003d818c800f6062a003d826b800f60626003d8125800f60492003d8176800f6097a003d8152800f60546003d849b800f60b82003d821a800f60302003d821f800f60882003d81be800f6073a003d8238800f6060a003d82e7800f60baa003d8457800f612fa003d82dd800f608fe003d8009800f6136a003d803181c12003709a1000dc264c00370989000dc0a740037098d000dc1c6400370319000dc0c54003704d7000dc0c4c00370937000dc1704003709bd000dc0c1c0037001b001ec11c4007b059d001ec160c007b0023001ec10d4007b0181001ec10fc007b038b001ec0e74007b05cf001ec1754007b0317001ec0c14007b097d001ec16ec007b00fb001ec004c007b09b1001ec19b4007b016504e04008e0b82002384c48008e053a002384c68008e0e320023818c8008e062a0023826b8008e0626002382388008e0496002381248008e05da0023825e8008e0b360023848a8008e01d20023801e8008e02ea002382068008e0c1200238011803f6004a047e801ec250c007b09a1001ec05fc007b098f001ec092c007b0249001ec2624007b02ed001ec12f4007b029d001ec2634007b0719001ec0c64007b0315001ec135c007b0313001ec166c007b065d001ec264c007b073b001ec0c14007b0047001ec00f401fb005b007ec210401fb06e5007ec1c6c01fb03c302a8403a6128600e984c9803a60b8200e984c4803a6053a00e984c6803a60e3200e9818c803a6062a00e9826b803a6062600e98238803a60b0600e98125803a6049200e98176803a6097a00e982cd803a6122a00e984d0803a6131e00e98291803a6054600e9814f803a6019200e9807e803a6061a00e982c7803a6114a00e981d7803a60fde00e984bb803a60e7600e983bc803a6048600e981d2803a6060a00e9818b803a60f9e00e9816e803a6007a00e981c8803a6048200e980ca803a601d2010381c181c3a01fb0943007ec264c01fb05c1007ec262401fb029d007ec263401fb0719007ec0c6401fb0315007ec135c01fb0313007ec11c401fb059d007ec03f4020701750081c10dc020703670081c20dc020703ff0309403f6128600fd84c7803f605d200fd84c9803f60b8200fd84c4803f6053a00fd84c6803f60e3200fd818c803f6062a00fd826b803f6062600fd8238803f60b3a00fd8125803f6049200fd8176803f6097a00fd82cd803f6122a00fd84d0803f60cba00fd8011803f600de00fd84d7803f602e200fd82ea803f607fe00fd821d803f60c2600fd84bb803f6100a00fd82de81c6a00df098f0037c268400df024b0037c092400df09890037c0bb400df04bd0037c0a7400df098d0037c1c6400df03190037c0c5400df04d70037c0c4c00df059b0037c197400df09930037c229c00df08af0037c16ec00df0971023f4008e0b82002384c48008e053a002384c68008e0e320023818c8008e062a0023826b8008e0626002382388008e0496002381248008e05da0023825e8008e0b360023848a8008e1326002380218008e009a0023801e8008e060a0023839d8008e115e002383048008e0046047e801ec0a94007b02a1001ec0f7c05c1) (ReplayFast.packedGroup 3 0x3150074c135c01d303130074c11c401d300650074c263c01d3024b0074c092401d302ed0074c12f401d3059b0074c197401d303ef0074c0ee401d303ad0074c26e401d3071b0074c03a401f707ff007dc24f401f70019031c403a6128600e984c7803a60b8200e984c4803a6053a00e984c6803a60e3200e9818c803a6062a00e9826b803a6062600e98238803a6012600e98032803a6134200e98125803a6049200e98176803a6097a00e982cd803a60cba00e984c9803a6005600e9802b803a601aa00e9842b803a60c6200e983b08121200cf09430033c268400cf005f0033c0f0c00cf098f0033c262400cf051d0033c092c00cf02490033c129c00cf098d0033c1c6400cf03190033c0c5400cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6182388018600ca0061801e8018613420061832e80186054a00618151801860a5a006180b58018604aa0061800c801860d820061817b80186064a006180c1801860576006183628018602d2006180918018600c200698034803ee0dbe00fb81a8811aa01d309a10074c0f0c01d305c10074c262401d3029d0074c263401d307190074c0c6401d3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x61818c80186062a0061826b801860626006182cd801860b820061800d801860606006180228018600be006180338018601d20061822c80186131e0061828e80186094e) (ReplayFast.packedGroup 0 0x618125801860492006184c48018605da0061825e80186053a006184c6801860e32))))))
def a2 : List (Nat × Nat) := [(13,0x1c5814c087), (17,0x71604380d4060010), (30,0x1c5806a031), (34,0x38b024410c035), (39,0x38b0264122021), (47,0x38b00d403c01c), (48,0x1c5823c0a6050026406a01c), (50,0x1c58042011), (51,0x71605b021806a01c), (55,0xe2c11e05682440bc020), (116,0x1c5817e0b704c824003e007)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3150013c0bb4004f04bd0013c11fc004f05930013c1704004f029d0013c135c004f03130013c11c4004f059b0013c0c0c004f098f0013c148c004f0027007dc0c3401f70093007dc02ac01f700a7007dc262c01f70305007dc16fc01f70069007dc160401f703a3007dc137401f707a3007dc1a1401f705ad007dc0b0401f708ed007dc0b5401f70409007dc102c01f70929035a401a6131e00698125801a6131200698176801a60a4600698186801a6012600698032801a613420069828e801a6049200698242801a6078a00698326801a60c02006980598215a004f09430013c264c004f098d0013c1c64004f03190013c0c54004f024b0013c0924004f09890013c0bb4004f04bd0013c11fc004f05a70013c164c004f098f0013c0a74004f05c10013c0674004f05850013c0ec4004f05950013c1694004f05450013c0b74004f05ad0013c2344004f08490013c233c004f02bd0013c1364004f03fd0013c1d24004f08f3035a4004e00be001381ee8004e0b82001384c48004e053a001384c68004e0e320013818c8004e062a0013826b8004e06260013800d8004e008a001382388004e00ca001384c78004e05da001382918004e054a001381518004e126e001381258004e00c6001380138004e01260013804a8004e061a001380348004e1372001384be8004e07b20013800981c1200d3003d0034c268400d309890034c06b400d303a50034c0fb400d303eb0034c121400d302410034c0f1400d303e103924009e00ae002780158009e00be002782e08009e13120027814e8009e131a0027838c8009e06320027818a8009e09ae002781898009e0036002780228009e08e2002780328009e007a002781258009e0492002781768009e097a002782cd8009e0606002784c78009e13420027832e8009e0a3a0027849b8009e0f2e0027836f8009e0fb60027842b8009e104e002781828009e02c60027812b8009e062e002784be8009e089a002782258009e09e600278013801a605d200698253801a605f6006984db801a6078e071a8013c250c004f09370013c2634004f07190013c0c64004f03150013c092c004f02490013c2624004f02ed0013c12f4004f029d0013c135c004f03130013c166c004f003d0013c00ac004f098f0013c2684004f065d0013c209c004f097d0013c112c004f00650013c1b7c004f01630013c11bc004f00d50013c0614004f01710013c1954004f09930013c148c004f00610013c1a54004f069b0013c0654004f02b50013c0af4004f057b0013c009c00d3030d0034c26e400d305850034c248400d301ad0034c0fb400d309770034c124409090027805b8009e00c6002781ee8009e054a002781518009e0db60027836e8009e089e0027801381c1200c309430030c035400c300b70030c264c00c3098f0030c262400c303f50030c1dec00c309b90030c12dc00c307610030c17dc00c3057901214017e0b82005f84c48017e053a005f84c68017e0e32005f818c8017e062a005f826b8017e0626005f800d8017e008a005f82388017e00ca005f801e8017e0496005f81248017e05da005f825e8017e0b36005f81818017e131e005f84d08017e0cba005f82918017e0a3a005f849b8017e0b76005f802f80186094e00618030801a6076600698209801a6061a006984be801a6012600698000801a6002a0069836f801a60056052c8030c250c00c309a10030c017c00c303c30030c263c00c309890030c147400c3024b0030c092400c304a70030c170400c3029d0030c263400c307190030c0c6400c303150030c135c00c303130030c006c00c300450030c11c400c300650030c00f400c302ed0030c12f400c3059b0030c0c0c00c3065d0030c264c00c305230030c24dc00c300610034c25f400d300010034c0f6400d300150034c216400d3052d0034c065400d3002b0034c1b7c00d301910034c024c00d300950034c0c3400d3058f0034c1fbc00d302dd0034c06b400d303ed0034c1c9400d303e301214018612860061800d8018600ce006184d08018600be006181e180186131e006184c4801860a3a006181258018604920061825380186131a0061838c8018606320061818a801860b76006182e080186053a0061826b801860626006180228018608e20061803280186007a0061817680186097a006182cd8018606060061832e801861326006182918018608b2006180748018600c200698015801a600c60069805b801a610de006980bd801a600d200fb82bd803ee064a00fb8465803ee003200fb8247803ee01f600fd8360803f60d8600fd80d4803f60fca00fd80ca803f601fa010380878040e0206010780838042603220109804980426061a010982c781ae2020f05c10083c2624020f029d0083c2634020f07190083c0c64020f03150083c135c020f03130083c006c020f00450083c11c4020f00650083c0614020f024b0083c0924020f02ed0083c12f4020f059b0083c0c0c020f098f0083c2684020f065d0083c11bc020f07db0083c0594020f03170083c1a74020f041d0083c0efc020f0651034b4040e1286010380328040e131e010384d08040e0496010381248040e1312010381768040e097a0103814e8040e131a0103838c8040e06320103818a8040e09ae010381898040e0b360103832e8040e1326010382918040e03320103809d8040e118e010381868040e0126010383ef8040e0fb6010380d68040e0a56010383d280c5a01fb0065007ec263c01fb09a1007ec092c01fb0249007ec262401fb02ed007ec12f401fb029d007ec263401fb0719007ec0c6401fb0315007ec135c01fb0313007ec166c01fb065d007ec148c01fb0695007ec058c01fb06df007ec1b8c01fb0093007ec059401fb030d007ec04ec0cdd00fb8465803ee030a00fb8152803ee054600fb80c1803ee0e6e00fb8091803ee077a00fb8492803ee02d200fb81618121a00d304590034c0a9400d302a30034c042c00d306c10034c0bdc00d301830034c0aec00d301230034c05a40d89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x27007dc06b401f703f5007dc246c01f70551007dc154c01f70105007dc1c6c01f7071d007dc25f401f703c7007dc0f5401f7072d04ce4009e13120027828e8009e0496002781248009e05d6002781928009e0b820027814e8009e131a0027838c8009e06320027818a8009e09ae002781898009e08e2002780328009e131e002784d08009e05da0027825e8009e0b360027832e8009e13260027849b8009e004e00fb8064803ee012a00fb8367803ee01a200fb806b803ee104e00fb836f803ee08de00fb84be803ee0c7e00fb84a0803ee137200fb833c803ee085205428013c250c004f09890013c1474004f024b0013c0924004f02eb0013c0c94004f09930013c2634004f07190013c0c64004f) (ReplayFast.packedGroup 2 0x1f70943007dc264c01f7098d007dc1c6401f70319007dc0c5401f7024b007dc092401f70989007dc0bb401f704bd007dc11fc01f70593007dc0f7401f705c1007dc0a7401f704d7007dc0c4c01f70045007dc11c401f70065007dc00f401f709a1007dc147401f70937007dc0c9401f7))))
def a3 : List (Nat × Nat) := [(9,0x38b047c14c035), (19,0x38b040012008602b00c003c01d), (47,0x38b029806a01c), (48,0x71608f82a414209903f017803a011), (52,0xe2c0fe07803800e005e02e0074022007), (125,0xe2c08602b00d403c01d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f825e8043e0b36010f832e8043e1326010f849b8043e0b16010f839f8043e0876010f82df8043e12fa010f82ea8043e0bba010f81828043e1116010f83bd8043e073a010f80218043e062e010f80038043e006607d28018c250c0063024b0018c2624006302ed0018c148c006301070018c0c340063098f0018c1474006302490018c129c006302eb0018c0c940063098d0018c1c64006300130018c0c1c006304bd0018c0a74006303190018c0c54006304d70018c0c4c0063059b0018c17040063001b0018c0c0c006309a10018c1974006309930018c0a94006302a10018c0df4006300930018c04340063010f0018c0444006305810018c168c0063074b0018c1c740063071b0018c1254006300370018c00c40227002b0089c1914022703170089c1b7c022701170089c1134022704490089c058c0d2d011184d0804460786011184c78044613120111828e8044604960111812480446094e011180b98044605da0111825e80446053a011184c6804460e320111818c80446062a0111826b804460626011182cd804460cba011184bb80446090a011181fb804460c0e08a28087c250c021f024b0087c2624021f02ed0087c148c021f01070087c0c34021f098f0087c024c021f051d0087c0924021f02eb0087c129c021f04bd0087c0a74021f098d0087c1c64021f03190087c0c54021f04d70087c0c4c021f059b0087c1704021f001b0087c0c0c021f010d0087c2094021f03250087c2684021f065d0087c264c021f02a50087c0a84021f058b0087c16fc021f03050087c043c0223058d0088c1efc022305a30088c1d2c0223022b0088c1c740223003703224043e0496010f84c48043e05da010f82918043e061a010f84c78043e0126010f828e8043e0492010f82538043e097a010f814e8043e131a010f838c8043e0632010f818a8043e09ae010f81898043e0b36010f82e08043e0036010f81818043e021a010f84128043e1342010f81e18043e0026010f81838043e053e010f80878044605b60111831280446089e011181fb80446070a011180ca8044610fa0111812380446048a0111818b80446028607b08087c250c021f098d0087c1c64021f00130087c0c1c021f03190087c0c54021f098f0087c262c021f05bb0087c1084021f09a10087c0df4021f03c30087c2624021f051d0087c092c021f02490087c129c021f02ed0087c12f4021f029d0087c135c021f03130087c166c021f05c10087c006c021f03030087c1974021f09930087c24dc021f01990087c0a44021f06d50087c00ac021f00570087c11bc021f07db0087c212c021f08570087c0594021f03170087c25f4021f05f70087c04040d41010d84d08043606fa010d84c7804361312010d828e804360496010d812480436094e010d817680436097a010d814e80436131a010d838c804360632010d818a8043609ae010d8189804360b36010d832e80436016e010d8059804360a5a010d812a81b7a020f09430083c2684020f03c30083c263c020f09890083c1474020f024b0083c0924020f04a70083c0c94020f02ed0083c12f4020f029d0083c2634020f07190083c0c64020f03150083c135c020f03130083c166c020f05c10083c006c020f03030083c1974020f09930083c24dc020f019d0083c1f1c020f097d0083c0054020f052d0083c00ac020f00570083c0424020f037d0083c0004020f01070086c02540dbd010984a180426033a010984d08042602fe010984c7804260496010981248042613120109817680426097a0109814e80426131a0109838c8042606320109818a8042609ae01098189804260b360109832e804261326010982e08042608e20109840480426114a010981d7804260ed6010984b980426103209768083c250c020f09a10083c263c020f09890083c1474020f024b0083c0924020f04a70083c0bb4020f04bd0083c0a74020f098d0083c1c64020f03190083c0c54020f04d70083c0c4c020f059b0083c1974020f05c10083c006c020f03030083c24dc020f019d0083c264c020f07c70083c25f4020f00150083c14b4020f00f70083c00b4020f002b0083c0f0c020f02eb0083c0c94020f00130083c0c1c020f05230083c0df4020f00010083c1b7c020f06e30083c0d44020f099b0083c1394020f00330083c1c74020f03170083c116c020f05a30083c00f4020f04850083c017c020f044f0083c0e04020f03fb0083c1bbc020f02430083c1dfc020f01950083c0554020f014d03584017e08b6005f83fd8017e0e0e005f838d8017e0352005f81dc8017e024a06c2801ec250c007b0585001ec163c007b058b001ec1e94007b0439001ec1dec007b079f001ec23440d79001384a18004e0496001381248004e1312001381768004e097a0013814e8004e131a0013838c8004e06320013818a8004e09ae001381898004e0b36001382e08004e0036001381818004e11aa001384c78004e13420013832e8004e1326001382918004e126e0013849a8004e0c66001380c28004e007a001380228004e08e2001380328004e00be001380b88004e0caa001380098041e136a0107823f8041e0b260107807d8041e0326010781418041e091e010782bd8041e11de010784608041e0eaa0107807e8041e061a010780498041e0946010784c58041e060a010782df8041e0206010784bb8041e00d2010782028041e10060107844c8041e02c6010780018041e0002010783248041e062e010784be8041e032a010782258041e082206948034c263c00d3024b0034c262400d302ed0034c148c00d3030d0034c024c00d300650034c268400d3051d0034c092400d304850034c01a4020f03c50083c0fdc020f06010083c0664020f08570083c1a9c020f00f50083c06ac0fed010384a18040e0b26010382d38040e0af6010384608040e0cc2010383aa8040e0b02010381d18040e09ba010383668040e1296010382bf8040e02ae057c807ec250c01fb057b007ec230401fb0755007ec161401fb03b1007ec151c128d) (ReplayFast.packedGroup 4 0x6309430018c092c006309890018c0bb4006305230018c041c0063030d0018c1474006302490018c0bac006303250018c12f40063029d0018c2634006307190018c0c64006303150018c135c006303130018c166c006305c10018c006c006303030018c263c006309a10018c1974006309930018c0a94006302a10018c00c4022704710089c043c02270113008ac1634022b0581008ac168c022b074b008ac1c74022b071b008ac00dc022b0645008ac1cec022b0401008ac1eac022b02bf03d74044e131a0113838c8044e0026011381838044e0036011384c78044e1342011381258044e0492011384c48044e05da0113825e8044e053a0113818c8044e062a0113826b8044e0626011382cd8044e0cba011384bb8044e090a011381fb8044e108e0113838d8044e083e0113802f8044e0302011381c58044e073a0113818b8044e060a011384748044e022e01138473811d200bf09a1002fc0f0c00bf098f002fc262400bf051d002fc092c00bf0249002fc129c00bf098d002fc1c6400bf0013002fc0c1c00bf02ed002fc12f400bf029d002fc0c6400bf0315002fc135c00bf0313002fc166c00bf05c1002fc006c00bf0303002fc197400bf0875002fc13f400bf005f038e4043e1286010f82e08043e1312010f814e8043e131a010f838c8043e0632010f818a8043e09ae010f81898043e08e2010f84d08043e0786010f84c78043e0a3a010f81258043e0492010f82538043e05da))
def a4 : List (Nat × Nat) := [(9,0x1c5814c035), (24,0x1c582000a6038015804001f), (30,0x100078838419e0a9), (47,0x71605302000fe06e02d80c004001f), (52,0x71607f03c01c00de06d832813407002f0074022007), (126,0xe106b033c13e086), (129,0xff06b033c13e086), (131,0x1c582000e1053015804001f), (132,0x1c5825c100070835c07c010), (134,0x1c582c2050010007c022007), (135,0x1c582000f1010007c020007), (136,0xe2c16007f03c00e006102d808003e011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x663009fc15b4027f069b009fc0654027f0101009fc1b6c027f096d009fc176c027f09a30182404ee1286013b84c6804ee0e32013b818c804ee131e013b84d0804ee0496013b8124804ee1312013b8176804ee097a013b814e804ee062a013b826b804ee0626013b82cd804ee0cba013b82e0804ee0036013b8181804ee022a013b83ed804ee062e013b8237804ee02ca013b80b3804ee1326013b8018804ee0326013b82bd804ee11de013b83b6804ee0c62013b8082804ee065a013b816181dc200c3098d0030c1c6400c303190030c0c5400c304130030c01840b75013584a1804d61326013582c6804d601d2013580a881eba020b09430082c1624020b07a50082c10e4020b08d70082c23f4020b09110082c04fc0afd005f84a18017e131e005f84d08017e0786005f81258017e0492005f84c48017e05da005f825e8017e053a005f84c68017e0e32005f818c8017e062a005f826b8017e0626005f82cd8017e0b82005f800d8017e0606005f808a8017e0a3a005f82538017e0cba005f80188017e0032005f82968017e06fa005f84378017e02f6005f80158017e0326005f82bd8017e091e005f80098017e060e005f84c98017e126e005f80ce8017e0f8e005f83b48017e12fa005f82dd8017e0002005f83f38017e0dc6005f80198017e02ca005f80058017e062e005f81828017e022e005f820d8017e089a04748018c250c0063024b0018c0924006309890018c0bb4006304bd0018c0a740063098d0018c1c64006303190018c0c54006304d70018c0c4c0063059b0018c17040063001b0018c0c0c006301150018c263c006309a10018c1974006309930018c1474006309370018c0c9400630031002fc06b400bf03ef002fc0fd400bf005f0082c11fc020b01130082c1544020b06130082c164c020b05530082c246c020b04710082c1c6c020b04550082c1c74020b016b0082c0414026b037d009ac0f1c026b0037009ac25f4026b0001009ac0f54026b0727009ac225c026b007d04134017e0496005f81248017e1312005f81768017e097a005f814e8017e131a005f838c8017e0632005f818a8017e09ae005f81898017e0b36005f82e08017e0036005f81818017e022a005f80188017e07ea005f81f98017e035a005f828e8017e064a005f84c78017e1342005f832e8017e1326005f82538017e0262005f81be8017e00be01358064804d60e2e0135806a804d601ae046a8098c2684026303c30098c263c026309890098c14740263024b0098c0924026304a70098c0bb4026304bd0098c0a740263098d0098c1c64026303190098c0c54026304d70098c0c4c0263059b0098c1974026309930098c0a94026302a10098c24dc026305c10098c11c4026307a90098c1cec026305d50098c1d5c0263097d0098c0c14026305bb0098c222c026301650098c0e74026304570098c01340ded005f84d08017e0786005f84c78017e1312005f828e8017e0496005f81248017e094e005f81768017e097a005f814e8017e131a005f838c8017e0632005f818a8017e09ae005f81898017e0b36005f82e08017e0036005f81818017e022a005f80188017e07ea005f81f88017e035a005f81758017e0026005f81838017e0cba005f82918017e126e005f81be8017e00be01318186804c6012601318086804c60a62013180cc804c6014e01318148804c60b760131836a804c600560131836f804c608de01318000804c602ca013184be804c6020206a0802fc092c00bf0249002fc262400bf02ed002fc12f400bf029d002fc263400bf0719002fc0c6400bf0315002fc135c00bf0313002fc166c00bf05c1002fc006c00bf0303002fc045400bf0031002fc06b400bf051d002fc0bac00bf09a1002fc263c00bf03a5002fc0fb400bf0485002fc25dc00bd011584c480456053a011584c6804560e320115818c80456062a0115826b8045606260115849b804560b82011580328045608e20115808980456009e011581e6825f2006309890018c14740063024b0018c0924006302eb0018c2634006307190018c004c006303070018c0bb4006304bd0018c0a74006303190018c0c54006304d70018c0c4c0063059b0018c17040063001b0018c0c0c0063098f0018c26840063065d0018c148c00630031008ac041c022b030d008ac044c022b0471008ac024c022b00ab008ac0324022b0405008ac190c022b0803008ac18fc0a85011384a18044e131a0113838c8044e06320113818a8044e0496011381248044e1312011381768044e097a0113823f8044e131e011384d08044e053a0113826b8044e0626011382cd8044e0cba011384c98044e054a011381508044e115e011382068044e0aa2011382a98044e0e360113838e8044e006e06448055c250c015709890055c14740157024b0055c0924015702eb0055c263c015702ed0055c148c0157030d0055c02ac022709930089c2634022707190089c0c64022703150089c12f40227047f0089c169c022705930089c26840227017f0089c0a74022704d70089c0c4c0227059b0089c1974022701670089c0df4022700930089c009c022705bb0089c184c022707830089c0634022703a30089c1884022703b50089c1c74022709770089c12140227071b0089c180410c1010784a18041e1326010784c68041e0e320107818c8041e062a010781258041e0492010784c48041e05da0107825e8041e08fe010782d38041e0b260107814e8041e033a010782c28041e0762010783e38041e0f0a0107816e8041e0f9e010784148041e0aa2010782a98041e0bae0107832c8041e1092010783278041e0e6a010781b58041e07fa06a28018c26240063051d0018c092c006302490018c0bac0063098f0018c2684006302ed0018c12f40063029d0018c2634006307190018c0c64006303150018c135c006303130018c166c0063065d0018c148c006302a10018c129c006303c30018c041c0063030d0018c00c4022700c90089c0244022708510089c190c022702910089c03540da9) (ReplayFast.packedGroup 3 0x98f009dc26240277051d009dc092c02770249009dc129c027702ed009dc12f40277029d009dc263402770719009dc0c6402770315009dc135c02770313009dc166c0277065d009dc17040277001b009dc0c0c02770115009dc00c402770019009dc14b40277002b009dc148c0277005f009dc0c3402770093009dc02dc027707b7009dc015c02770857009dc05fc02770167009dc223402770939009dc0df4027703c3009dc1b7c0277046f009dc2504027701a5009dc04ec027f07db009fc0c5c027f0937009fc0004027f097d009fc0184027f0013009fc0c1c027f0449009fc058c027f0173009fc064c027f057b009fc264c027f02a1009fc18cc027f097b009fc1dfc027f0337009fc04d4027f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9a1002fc263c00bf0989002fc147400bf024b002fc092400bf04a7002fc0bb400bf04bd002fc0a7400bf098d002fc1c6400bf0319002fc0c5400bf04d7002fc0c4c00bf059b002fc197400bf05c1002fc006c00bf0303002fc045400bf0031002fc006400bf052d002fc035400bf0523002fc017c0277030d009dc1d8402770943009dc26840277) (ReplayFast.packedGroup 0 0xbf))))
def a5 : List (Nat × Nat) := [(24,0x1c5814c056), (47,0x716080029803e011), (48,0x38b047c1520a104c81f80bc011), (85,0x716080038010c07002b008003c011), (130,0x8003c41dc0dc067832815208c), (131,0x716080038416a01e), (137,0x38b024403c007), (138,0x1c58042007), (152,0x1c581ae0b0050008003e010), (154,0x71608003fc1f20b704c824003e007)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3182df800c60c8a0031838d800c60b42003180188017e0056005f802b8017e0fb6005f82408017e10ae005f818b8017e0eba005f821c81d42006309430018c24dc0063098d0018c1c64006303190018c0c540063001b0018c25f40063098f0018c26e4006300930018c264c006305bf0018c0c140063098b0018c16ec006304130018c2624006302a50018c0a84006309a10018c004c006301770018c092c006302490018c0bb4006304bd0018c0a74006304d70018c0c4c0063059b0018c1974006306450018c1c6c006303bd0018c01940063010d0018c0df4006301670018c0f0c0063051d0018c129c006301730018c0a7c006305c10018c27240063052d0018c18ec006302910018c09540063071d0018c0b6c006306df0018c03a4006304590018c113c006300410018c0dc4006306f90018c10e4062d001b80328006e1342001b81be8006e0786001b80098006e02ee001b84c78006e0496001b81248006e1312001b81768006e097a001b814e8006e131a001b838c8006e0632001b818a8006e09ae001b81898006e0b36001b832e8006e0b82001b800d800c605b200318012800c600560031802b800c6115200318373800c606a200318131811ba00370065000dc26840037037d000dc0f0c0037098f000dc26240037051d000dc092c00370249000dc129c00370013000dc05dc003702ed000dc12f40037029d000dc263400370719000dc0c6400370315000dc135c00370313000dc166c0037065d000dc264c00370015000dc00040037052d000dc015c003707e7000dc020405f5001384a18004e131e001384d08004e0496001381248004e1312001381768004e097a0013814e8004e131a0013838c8004e06320013818a8004e09ae001381898004e0b360013832e8004e1326001382918004e0b820013800d8004e06060013808a8004e0062001380c98004e0af6001380098017e08fe005f80898017e01fa005f80818017e08e2005f81868017e0126005f802f801a612ee00698034804ee080a013b8248804ee1006013b8068804ee01ae013b812b804ee08de013b8345804ee02ca013b80bd8245a00d309430034c263c00d309930034c006c00d300310034c064c00d3098d0034c1c6400d303190034c0c5400d3024b0034c092400d309890034c0bb400d304bd0034c004c00d3047f0034c040c00d309a10034c017c00d309770034c170400d3029d0034c135c00d303130034c166c00d303030034c044c00d304710034c148c00d300fd0034c0c3400d300930034c128c00d3057b0034c230400d305a70034c164c00d308ef0034c045400d3065d0034c147400d304850034c01a4027703c5009dc1804027708ab009dc16ec02770037009dc1e0c0e39005f84a18017e1326005f84c68017e0e32005f818c8017e062a005f81258017e0492005f84c48017e05da005f825e8017e0026005f823f8017e0062005f80c98017e0af6005f800d8017e1182005f83aa8017e0ede005f82d38017e0b26005f84778017e131e005f81508017e0efa005f848e8017e0b6e005f816481382002700310009c092c002702490009c2624002702ed0009c12f40027029d0009c2634002707190009c0c64002703150009c135c002703130009c166c002705c10009c006c002703030009c04540027098f0009c26840027065d0009c264c0027051d0009c0a94002702a10009c129c002700190009c14b40027004d0009c017c002703f30009c0fd400270013009dc11c40277073d009dc175402770757009dc0c14027705bb009dc05940277039d009dc115c0ded0013802f8004e07ea001381f98004e035a001381b78004e1342001384c78004e13120013828e8004e0496001381248004e094e001381768004e097a0013814e8004e131a0013838c8004e06320013818a8004e09ae001381898004e0b360013832e8004e0b820013800d8004e06060013808a8004e00620013800c8004e0a5a0013807b8004e01aa0013805b8004e0056001381e18004e0026013b8183804ee1326013b8291804ee126e013b80b3804ee06fa013b838b804ee01be013b8186804ee0126013b8324804ee0dbe013b83ed804ee093a013b80ca804ee02c6013b818b804ee12fa013b834a804ee0d2e013b8080804ee022e013b829c80c1201bf01ad006fc268401bf098f006fc262401bf03a5006fc0fb401bf03eb006fc25dc01bf0485006fc090401bf00df03834017e1342005f84c78017e1312005f828e8017e0496005f81248017e094e005f81768017e097a005f814e8017e131a005f838c8017e0632005f818a8017e09ae005f81898017e0b36005f832e8017e0b82005f800d8017e0606005f808a8017e0062005f800c8017e0a5a005f807b8017e016e005f802b8017e0786005f80b98017e091e005f80c98017e02fe005f84c98017e0a46005f802f804ee08e2013b8087804ee0276014381868050e0286014d84bb8053612e6014d81b6805360802014d8207805360c12014d833b805360f9a014d804d80536090a014d83f28053607ee014d83ec805360352014d817b81c720287094300a1c264c028705c100a1c26240287029d00a1c26340287071900a1c0c640287031500a1c135c0287031300a1c11c40287058300a1c16740287001b00a1c00c40287019300a1c15ec028708ef00a1c092c0287024900a1c0bb4028704bd00a1c166c0287030300a1c123c0287058d00a1c16040287075900a1c04fc028705b500a1c130c11bd013f84a1804fe0b1a013f83d7804fe107204e2809dc250c02770993009dc170402770989009dc0a740277098d009dc1c6402770319009dc0c54027704d7009dc0c4c0277005f009dc11c402770583009dc26840277098f009dc14740277024b009dc0924027704a7009dc0bb4027704bd009dc166c0277065d009dc006c02770303009dc045402770031009dc00640277052d009dc015c027703c3009dc064c0277057b009dc23bc0277017f009dc163c027703af009dc1fe402770973009dc06940eb1) (ReplayFast.packedGroup 4 0xc6131e0031849b800c6131a0031838c800c606320031818a800c60036003184be800c6137200318049800c600ca00318086800c61342003181be800c6078600318009800c602ee00318125800c60492003184c4800c605da0031825e800c6053a0031826b800c60626003182cd800c60cba0031828e800c6064a00318175800c60062005f802f8018e0222006384bb8018e080a006382488018e01ae02fa802fc250c00bf0161002fc263c00bf0937002fc263400bf0719002fc0c6400bf0315002fc006c00bf097d002fc26e400bf0093002fc019400bf09a1002fc0df400bf0989002fc147400bf024b002fc092400bf04a7002fc004c00bf0177002fc05fc00bf02ed002fc12f400bf029d002fc135c00bf0313002fc166c00bf065d002fc264c00bf02a5002fc0a8400bf0581002fc168c00bf074b002fc1c7400bf066b002fc19a400bf071b002fc125400bf044b002fc191400bf002b002fc018c00bf044d002fc1b7c00bf099d002fc058c00bf0307002fc045c0f41003184a1800c6131e0031849b800c6131a0031838c800c606320031818a800c60036003184be800c6137200318049800c600ca00318086800c613120031828e800c6049600318124800c6094e00318175800c6104a00318192800c61342003181be800c6078600318009800c602ee00318176800c6097a0031814e800c609ae00318189800c60b360031832e800c6132600318152800c60542))
def a6 : List (Nat × Nat) := [(9,0xe2c0a6), (13,0x38b007c032011), (24,0xe2c10002b007c022007), (111,0x38b05f82020e103801780ae03e), (159,0x2000ff06d834019e0c705f023810c046)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6184bb801860192006180098018602ee00618125801860492006184c48018605da0061825e80186053a006184c6801860e320061818c80186062a0061826b801860626006182cd801860cba006184c9801860a3a00618152801860542006181928018605d6006182d080186097e0061838d80186048600618322801860af2073a8018c2634006307190018c1704006309890018c0a74006303190018c0c54006304d70018c0c4c0063001b0018c11c4006301610018c0114006303070018c263c0063051d0018c092c006302490018c129c006309a10018c0bb4006304bd0018c166c0063065d0018c24dc006309b50018c27240063052d0018c16ec0063016f0018c0054006304210018c0eec006308e30018c25f400630101034f40096131e002584c4800960a3a00258125800960492002582538009613420025817680096097a0025814e80096131a0025838c8009606320025818a8009609ae00258189800960b360025832e80096126e002582e0800961372002584be8009600620025802b80096004a0061829680186002a02d88018c250c0063098d0018c2624006302a50018c0a84006309a10018c1c64006303190018c004c006301770018c263c0063024b0018c0924006302ed0018c12f40063029d0018c0c54006304d70018c0c4c0063059b0018c1974006309930018c17040063001b0018c11c4006305230018c0c34006303af0018c1cec006306450018c1c6c006303050018c0e74006307cf0018c22940063058f0018c1194006309b90018c160c0063059d0018c0f0c006302fb0018c0424006309770018c15ec006306670018c0e9c1071001b84d08006e0786001b84c78006e1312001b828e8006e0496001b81248006e094e001b80098006e05da001b825e8006e053a001b84c68006e0e32001b818c8006e062a001b826b8006e0626001b82cd8006e0a46001b849b8006e0b82001b80328006e0036003184be800c60062006181b780186035a006181fa8018600c60061816c80186060600618158801860566006182b680186032a0061803380186061a00618049801860c9200618030801a60166006984e4801a604c2046e8033c24dc00cf098d0033c1c6400cf03190033c0c5400cf001b0033c25f400cf00130033c092c00cf02490033c262400cf02ed0033c12f400cf029d0033c135c00cf03130033c166c00cf05c10033c018c00cf03030033c0ac400cf00310033c0fd400cf036f0033c0acc00cf056d0033c019400cf09a10033c0df400cf03c30033c263c00cf051d0033c129c00cf01770033c197400cf03a50033c0fb400cf01370033c25dc00cf03250033c21d400cf02fb0033c037c00cf009504474018e0062006380d68018e00ca006384d08018e06fa006381e18018e131e006384c48018e0a3a006381258018e0492006382538018e0026006380bb8018e05da0063825e8018e053a006384c68018e0e320063818c8018e062a0063826b8018e0626006382cd8018e0cba006382918018e0b82006380318019e061a006780498019e021a00678033801a60032006983e8801a6107600698296801a60dbe00698237801a600ae0069806a801a6128200698240801a610ae006983b0801a600d200a784bb8029e075207768034c0e8400d303e901224019e00ca006784c78019e0496006784c48019e05da006782918019e00c6006781868019e0126006780868019e0062006780d68019e0a3a006781248019e094e006783248019e032a0067816d8019e02c2006781fa8019e06de0067849b8019e131a0067838c8019e06320067818a8019e0036006784be8019e1342006781be8019e07860067825e8019e053a0067826b8019e0626006782cd8019e0cba006781928019e05d6006781488019e014e0067836a8019e0b76006780158019e0dbe006780b18019e0ada0067834a8019e0216006780808019e00ce03068031c00c400c701ad0031c019400c709a10031c0df400c703c30031c263c00c709890031c147400c7024b0031c092400c704a70031c004c00c701770031c0bb400c704bd0031c0a7400c7098d0031c1c6400c703190031c0c5400c704d70031c0c4c00c7059b0031c197400c705c10031c0e9400c703ed0031c0f9c00c709770031c0bec00c700570031c035c00c7052d0031c252400c700190031c121400c702430031c0bac00c700ed02b4400c6126e003184c6800c60e320031818c800c6062a0031800d800c612fa00318032800c61342003181be800c6078600318009800c602ee003184c7800c6049600318124800c6131200318176800c6097a0031814e800c609ae00318189800c60b360031832e800c60b82003184dc800c60126003180188018e05b2006380308018e1392006381308018e04ca006383fa8018e00a606e68030c019400c309a10030c0df400c300130030c05dc00c3098f0030c092c00c302490030c262400c302ed0030c12f400c3029d0030c263400c307190030c0c6400c303150030c135c00c303130030c166c00c3065d0030c00ac00c300570030c11bc00c302630373400c61286003184c7800c6126e003184c6800c60e320031818c800c6062a0031800d800c612fa003184dc800c6012600318032800c61342003181be800c602ce003181e1800c613120031828e800c6049600318124800c6094e003180b9800c60026003180bb800c602fe00318176800c6097a0031814e800c609ae00318189800c60b360031832e800c6132600318291800c602c200318086800c60062006180c980186091e0061800c801860fa2006182bd801860a5a006184778018600560061802b8018601aa006183f3801860fb6006182378018605f60061842b801860ec2006180b180186062e006180b280186034a006182258018600c20063802f8018e0efe006384bb8018e0b1a0063809a8018e0cd2006383318018e05a2006382b68018e0cf6006380ca8018e02b20063836d8018e06fe0242802fc250c00bf07a5002fc10e400bf0105002fc23440f3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5c10018c26240063029d0018c2634006307190018c0c64006303150018c135c006303130018c006c006304710018c2684006303c30018c004c006301770018c05fc0063098f0018c092c006302490018c0bb4006304bd0018c166c0063065d0018c264c006301610018c0114006303070018c00c400c300570030c018400c703510031c25cc00c702fb0031c1a2c00c704090031c102c00c7038b0031c0e7400c7017b0031c0c5c00c703050031c23a400c70117023a4018600620061805b8018600ae0061801280186033a006182e08018613120061814e80186131a0061838c8018606320061818a8018609ae0061818980186003600618238801861342006181e180186131e0061828e8018604960061812480186094e006180098018602ee006180bf8018605da0061825e801860b360061832e801861326006180308018e12e60063817d8018e0776006383048018e087a006382fa816ea00c309430030c00c400c300b70030c006c00c3010f0030c058400c300250030c264c00c305c10030c262400c3029d0030c263400c307190030c0c6400c303150030c135c00c303130030c11c400c305830030c167400c300130030c05dc00c3098f0030c268400c3024b0030c092400c302ed0030c12f400c3059b0030c197400c301a50030c020400c309770030c163400c300610031c064c00c700190031c15ec00c707e70031c23bc00c701630031c1e2c00c704a9009f401861286006184c7801861342) (ReplayFast.packedGroup 0 0x63))))
def a7 : List (Nat × Nat) := [(13,0x1c5803e011), (18,0x716080018004001f), (24,0x716080008003e007), (47,0x4001e20ee067832815208c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9818a800260496000981248002613120009817680026097a0009800d8002608fe000984c980026053a0009826b800260626000982e080026004a000980048008e08e2002384578008a001309430004c004c0013024b0004c0924001309890004c0bb4001304bd0004c0a740013098d0004c1c64001303190004c0c54001304d70004c0c4c0013059b0004c1704001300250004c0c0c001302b30004c0b64001309930004c006c0013047f0004c169c001305930004c2684001309370004c0df4001300270004c00c40013018d0004c0f24001306130004c0bc40013071d0004c0024008b04110022c046c008b097d0022c26ec062d002784a18009e131e002781258009e0492002784c48009e05da0027825e8009e053a002784c68009e0e320027818c8009e062a0027826b8009e0626002782cd8009e0b82002780128009e060600278013801160126004580098011605660045816c8011613260045800d8011608fe004582d3801160b26004584d0801160a3a004580298011600b60045806b8011601f20045823780116027a004583b080116001200458182801160b7600458309801160b7e004583c18011609a2004581d1801160e3a0045838d8011612ee004582428011607ee08788018c250c006305c10018c092c006302490018c2624006302ed0018c12f40063029d0018c2634006307190018c0c64006303150018c135c006303130018c166c006302d90018c006c0063047f0018c004c006301770018c263c006309a10018c1974006309930018c1b9c006300470018c0124006303050018c1c6c006305bf0018c0ed40089002784a18009e131a0027838c8009e06320027818a8009e0496002781248009e1312002781768009e097a0027800d8009e08fe002784c98009e0a46002781868009e0762002780838009e0bae002784e2816ea004b09430012c264c004b098d0012c1c64004b03190012c0c54004b024b0012c0924004b09890012c0bb4004b04bd0012c006c004b047f0012c169c004b05930012c004c004b09a10012c263c004b029d0012c135c004b03130012c1704004b01610012c044c004b04710012c0094004f00930013c009c0063018d0018c0f1c006303c90018c184c0063071b0018c1c740063098b0018c1544006308bf0018c0c14006304090018c1984006308e70018c049c0d1d002784a18009e004e003184c7800c60b82003184c4800c6053a003184c6800c60e320031818c800c6062a0031826b800c606260031800d800c6022600318238800c6004a00318049800c6033a003184d0800c606fa003180b0800c6132600318125800c6049200318176800c6097a0031823f800c60b4e00318009800c602ee003182cd800c60cba0031828e800c6126e0031817d800c600a60031806b800c60dbe003183b0800c6000200318055800c612fa003180c9800c6094600318208800c60af600318081800c60c020031848c800c60c4204848013c250c004f00250013c0674004f05c10013c2624004f029d0013c2634004f07190013c0c64004f03150013c135c004f03130013c006c004f01130013c11c4004f01610013c264c004f024b0013c0924004f02ed0013c12f4004f047f0013c169c004f05930013c004c004f09a10013c263c004f02a10013c0324004f00ab0013c064c004f057b0013c040c004f08ef0013c2304004f09770013c1dbc004f077d0013c2474004f02d30270400961286002584d0800960b82002584c480096053a002584c6800960e320025818c80096062a0025826b8009606260025800d800960226002582388009606fa002580b0800960496002581248009605da0025825e8009608fe002584c9800960a46002581868009607620025807e800960bae002580c980096004e05ba800dc26240037029d000dc263400370719000dc0c6400370315000dc135c00370313000dc24dc003705c1000dc006c004b04710012c0094006303cd0018c013c12f9002584c9800960b82002584c480096053a002584c6800960e320025818c80096062a0025826b8009606260025800d8009608e2002582c1800960b3a002584d0800960786002580098009602ee002584c7800960496002581248009605da0025825e800960b360025832e800960a3a0025849b80096004a003180d6800c607e6003181fa800c60e820031839e800c60b9e003182ea800c60eae00318098800c60c2a003180b1800c6060a00318011800c612fa003182dd800c6064a0031818b800c6073a0031800a800c608ae00318247800c6072a08968012c250c004b09930012c1704004b09890012c0a74004b098d0012c1c64004b03190012c0c54004b04d70012c0c4c004b001b0012c11c4004b05830012c1674004b09a10012c0f0c004b098f0012c1474004b024b0012c0924004b04a70012c004c004b01770012c05fc004b02ed0012c12f4004b059b0012c1974004b00250018c0674006300310030c0b6400c303030030c0ac400c3066d0030c12a400c301650030c008c00c308a70030c1cec00c3006f0030c16fc00c305bb0030c122400c306090030c00bc00c300570030c02dc00c300450030c10f400c304410030c0e2c00c303c10030c17d400c307090030c0c5c00c303510030c066400c300a90030c047c00c304f70030c090c00c3057f0030c1c6c00c3014503dd401160b8200458125801160492004584c48011605da0045825e80116053a004584c6801160e320045818c80116062a0045826b801160626004582cd8011605b2004580098011602ee004584c78011613420045832e80116132600458373801160992004580248011612ee0045838d801160ee607708011c264c004705c10011c26240047029d0011c2634004707190011c0c64004703150011c135c004703130011c11c40047059d0011c160c004700130011c092c004702490011c0bb4004704bd0011c166c004703030011c0ac40047066d0011c0b64004709a10011c0c14004709af0011c0e74004709ad0011c008c060d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x980098002602ee0009800d8002608fe00098011800260012002580ba8009600ca002582a88009608e20025838d80096115e06448011c250c004709930011c2634004707190011c0c64004703150011c092c004702490011c2624004702ed0011c12f40047001b0011c11fc004705a70011c164c004700130011c05dc004709a10011c05fc0047098f0011c0a74004704d70011c0c4c0047059b0011c1974004702a50011c0a84004703ef0011c0fc4004703f30011c0fd4004707550011c184c004705510011c154c004702f10011c1c6c004702b30011c1914004709190011c23c4004708f30011c19ac0047057b0011c11d4004701930011c045c004700fb018340026131a0009838c800260632) (ReplayFast.packedGroup 2 0x470951038f4006e12720013819380026128600098125800260b82000981248002613120009814e800260542000981528002605da0009825e80026131a0009838c8002606320009818a8002609ae00098189800260b36000984c7800261326000984d0800260cba))))
def a8 : List (Nat × Nat) := [(4,0x716), (9,0x73e), (13,0x768), (17,0x19e04e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x103f3403a6128600e98129803a60a2600e98249803a602c200e981ab803a6092a00e9800a803a612fa00e983e3803a6061600e98186803a60a0200e982e1803a6008a00e984998226a008b07190022c1c74008b031b0022c10bc008b059100124009e1286002781288009e04a60027826b8009e0626002782cd8009e0046002782898009e0926002781268009e02c2002780b98009e008a00278013803a6032600e98142803a6050200e98247803a6003200e9824b803a6066200e981ab803a6005600e98035803a6010a00e9806a803a60fce00e983ed803a6105e00e980b1803a6000a00e98000803a6062e00e984be803a60f8e00e98185803a601d200fb83eb803ee01da00fb813c803ee0e3200fb8180803ee063600fb8291803ee0a1600fb83b3803ee061a00fb81d5803ee0b8600fb824f803ee129205f88074c250c01d3044b0074c008c01d300650074c1d9c01d304330074c10bc01d303b70074c0eac01d306630074c019c01d3056d0074c12b401d3050b0074c1c6401d3071d0074c1c6c01d3089f0074c0c7c01d300690074c0c1401d302b50074c0c1c01d30117024d4009e1286002780228009e04a2002781298009e09ae002781898009e0b36002780118009e0a26002782498009e02c2002780b98009e004e00e98074803ee005600fb8017803ee00d600fb8042803ee01ee00fb83ed803ee0dbe00fb8417803ee062e00fb80b1803ee000a00fb831f803ee04aa00fb8000803ee12fa00fb83e3803ee089600fb8185803ee01da00fb838c803ee063600fb83b3803ee085e00fb81db803ee075600fb838e803ee014e00fb838d803ee00d200fb8183803ee00de00fb8190803ee05d600fb8253803ee093e00fb8186803ee102e00fb83fe8170a01db05010076c12b401db089b0076c129c01db09330076c09e40fad00e984a1803a6004e00e98022803a6004600e98129803a60a2600e98055803a612fa00e983e3803a6061600e98024803a6095a00e9838c803a601d200ed818d803b6085e00ed81d5803b60e3a00ed824a803b612ca00ed8058803b6061a00ed83ad81282009300230024c124c009304a70024c012401db03570076c09540dbd00e984a1803a60f8e00e98128803a604a600e9826b803a6062600e982cd803a6004600e980b3803a6092600e98126803a60e3200e9818d803a60ece00e983b2803a6062e00e98182803a6000600e98432803a6008200e98041803a601a200e982ac803a601be00e980b5803a6002e00e9812e803a60e3a00e98440803a606ba00e98186803a60abe00e982e1803a60f8600e98314803a600c600e98058803a6065600e983b8803a60b4600e980ac815ea00c706d50031c05bc00c500df80118037e092600df81ab8037e00fe07e28024c008c009304930024c012401bf04a701ab402ae004600ab8249802ae002a00ab8000802ae06ae00ab836f802ae00fe07e28013c250c004f00450013c008c004f02530013c144c004f04930013c0584004f01730013c009c0157002b0055c00bc0157006b0055c0354015707db0055c1b7c015703170055c058c015700050055c0954015700010055c25f4015707c70055c112c015700650055c1d9c0157042f0055c0edc015703ab0055c019c015700a70055c12b4015707190055c1c740157071b0055c01a40157006f01834029e0d3600a7834a8029e057a06628037c05a400df01010037c16ec00df047b0037c007c00df04550037c0c0400df070b0037c0a240a15006981eb801a600ba070c8033c013c00cf049f0033c0a7c00cf07e1011d40196063600658104801960e3200658027812b2004f09430013c008c004f02e90013c0114004f02530013c144c004f04930013c0d5c004f04950013c1b54004f016b0013c0954004f00150013c05bc004f06df0013c25f4004f00410013c1f1c004f00270032c019400cf042f0033c1c7400cf02230033c013c0959006584a1801960b22006583e38019600460065817480196034a00658249801960eca0065836880196060a0065818b801961332006582ac80196009e006582568018e1286006380118018e0e320063838e8018e060e0063822c8018e00c2006382dd8018e0da6006384278018e0e36006383b981dc200c304210030c040400c303710030c1a6c00c306c50030c0adc1211004f84a18013e0616004f81908013e094a004f81868013e0662004f82d78170a008b02510022c094c008b04d70022c0c4c008b059b0022c124c008b00470022c00ac008b00450027c0064009f049701ab401160926004581288011604a60045826b801160626004582cd80116008e004580208011600b600458256801160056004580b380116008a004e802dc250c00b70589002dc162c00b70161002dc1c6400b7031b002dc11dc00b7019f002dc016c00c3059100124016e1286005b82178016e0c3e005b838e8016e062e005b80018016e072607128027c00ac009f00230027c124c009f00490027c0d5c009f007f0027c129c009f07e30027c0c2c009f00030027c00f4062d004984a18012601060049801580126004600498129801260a260049824980126002a0049812e8012612fa00498440801260f8e0049818580baa008f09430023c162c008f00230023c0584008f07db0023c20bc008f03170023c0594008f07a50023c23e400bd004584a180116004600458174801160b7e004582c4801160b1600458129801160a260045824980116049a004580b08011606ae0045824a801160daa004580b580116002a004580b78011612fa004583e380116004e0045823b80116085a004583d3801160b2200458012801160756004580188011609b205ba8018c24b40063036b0018c25ac006302b902b64009e1286002781858009e00460027818d8009e0412002780fe8009e041a0027838c8009e06620027818e8009e095a002782918009e064a002781868009e0b46002782e98083a004b09430012c1624004b058b0012c11dc004b042d0012c14fc004b090b0012c0b2c0afd) (ReplayFast.packedGroup 3 0x1058200804160046010582898041602c2010580558041612fa010583e380416082601058185804160b760105802d8041612ca010582538041601620105818680416095a01058250804160e32010583ad804160636010582c0804160f5e010582c880416123e0105829f8041605a2057e802dc250c00b70493002dc0d5c00b706d5002dc1b4c00b70019002dc008400b702eb002dc12b400b70719002dc1c6c00b70781018d4010e1286004380118010e04a6004382898010e06b6004380468010e011e0043817e8010e00fa0043804a8010e0a46004380748010e0086005b807d8016e12fa005b83e38016e0616005b81868016e0a02005b82e18016e00b6010584998226a01f70493007dc005401f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1610013c010c004f00270082c1004020b01050083c00ac020f00850083c1f6c020f06df0083c20bc020f00470083c0c5c020f00050083c18fc020f00010083c1d9c020f097d0083c0c6c020f07c70083c1c64020f030b0083c019401d9010584a18041604a2010581298041609ae01058189804160b360105802180416004e010582ff804160816) (ReplayFast.packedGroup 1 0x13c250c004f02510013c094c004f04d70013c0c4c004f059b0013c008c004f05130013c124c004f))))
def a9 : List (Nat × Nat) := [(18,0x4001e20cf05f02bc11c086), (19,0x5f82e8040019e06001f00c005c026010007c022007), (24,0x4001e20ed07482fc1600a004e8268132096), (34,0x19c82000f1067821806c02e), (35,0x2fc1550220100078833c0a0030010004401c007), (36,0x3771b14ba011e080033c0dc06002b014007c030010007c022007), (39,0x1b141e00e003781900c004f), (45,0x1bb823c0cf058017807c02e010007c03a007), (48,0x10005f02e016a0a004e8268132096), (49,0x19c8ba011e080033c17c0a004c82580c005e01f00d806802d010007c02200e), (50,0x3c01c00ae037818009e02e), (51,0xd8a17007f03c01c006f030013c060011), (52,0x4d807c03b01b80d404c016), (55,0x36217402380b504c82540ac04801d808804001f), (83,0x5c02d814009e04c8250110086), (85,0x47819e05001f00c004c02000f8064022007), (111,0x23c11106780f804c02000f8058010007), (116,0x1bb4ba011e080033c0e006002f013009003e017008003e007), (118,0x1bb8ce614e037014009e048023007c01c00d), (125,0x47c08c02600f8064022007)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x230013c009c009303150024c0c64009307190024c012401bf030b006fc140401bf00df0084c02340213008f00834037e128600df80138037e062a00df818c8037e0e3200df818e8037e009200df81858037e0bc600df81988037e004600df82568037e094e00df82808037e0a4600df81868037e0a2e00df82498037e01be0109836f804260fb60109837080426000a0109812a8042604b201098306804260a22010980838042606ae0109830f8042604d60109813c80426010a010982e38170a01bf0023006fc1c6401bf04ad006fc0c2c01bf04a7006fc164401bf0493006fc058401bf002b006fc020c01bf00d1006fc0d5c01bf0495006fc006401bf025d006fc141401bf0325006fc0bac01bf042f006fc168c01bf0881006fc009400cd004984a180126004e0049818a8012606320049838c801260a2e004980118012602c20049808280126009200df80468037e011e00df804a8037e020e00df82e18037e049205008024c250c009305850024c163c009300270024c0c54009303190024c1c64009304ad0024c145c009305870024c1644009300230024c124c009301610024c037c009301770024c095c0093025b0024c254c009300490084c1b7c0213017b0084c2374021308e50084c00ac0213004b0084c140c0213050f0084c0d5c021303990084c13040f39010584a1804160b0a010582c7804160b0e010582c880416004a0105823b804160f4e01058411804160c32010582e4804160c8e0105835e8041611a608d0806fc250c01bf07c7006fc163c01bf0027006fc0c5401bf0517006fc0c6401bf0493006fc037c020b002b0082c01ac020b00d50082c1f6c020b01050084c18340213036b0084c0ff4021304010084c10bc021303b70084c1864021307cf0084c1414021305030084c1cd40213064f0084c01a4021305150084c1a8c021306590084c260c021307690084c167c0af500df84a18037e0f8e00df80138037e062a00df818c8037e0e3200df82568037e0a2e00df80118037e092600df80558037e01be0109836f804260fb60109812a804260c1a010981ab804260756010980588042603b6079c806fc250c01bf0315006fc0c6401bf0719006fc12b401bf0517006fc008c01bf0493006fc034401bf0105006fc037c021303570084c000c021300b10084c129c0213060d0084c0924021303ab0084c0cac0abd010584a1804160b0a010582c780416062a0105818c804160e3201058256804160a2e010582c3804160b22010580b080416002e0105800c804160a0a01058217804160b5601058012804160c1a0105828780416008a0105806180416049201058192804160a82010582cf8041611f2078a8061c250c0187055f0061c010c0b85004584a1801160b0a004582c78011608160045848f801161062057e8021c250c008705850021c163c008707cf0021c1fbc0087030f0021c0ca4008700c303d94009e1286002780118009e0926002780b08009e004e004380bb8010e04ae0043812d8010e00860045801580116005a0045836f801160dc6004580c880116011a004580478011605fa0045804a801160a460045808280116061600458186801160a02004582e180116020e00458022804260e320109801a8042606320109818d80426062e010982c8804260c3e00248082c250c020b02530082c144c020b01610082c163c020b07c70082c25f4020b01050084c1c64021301070084c1404021302490084c157c021305c30084c03a4021305bf0084c0ecc021305bb0084c002c021307bd0084c145c0609010784998226a020b09430082c163c020b03190082c0c6c020b05910082c161c020b09530082c2394020b08db0082c240c020b03050082c15fc020b078b0082c002c020b012b0082c260c0b75004384a18010e004e0043812d8010e04ae004380bb8010e0046004381298010e0a26004382498010e02c2004381ab8010e09060043840d8010e06b60043836f8010e003a004380828010e0f8e00438021825f2020b09430082c008c020b00b10082c066c020b01770082c0584020b030b0082c0c34020b04a70082c1284020b04ad0082c1d6c020b07190082c1604020b03190082c0c6c020b05910082c254c020b03ab0082c1b44020b08db0082c1ebc020b03170082c15fc020b00350082c055c0e39004384a18010e0046004380588010e0336004382c28010e00860105825680416094e01058124804160abe010581958041600920105818d8041601d201058200804160766010583b8804160b76010583b980416003e05028074c250c01d305850074c0b7401d307cf0074c065401d3030f0074c0f440ddd004984a1801260b02004982c88012612a6004981d58012611b600498481801260f5e004982bf80126059e078a8021c250c008705850021c1c640087031b0021c1644008705870021c254c008708dd0021c236c008709030021c1c6c0087057f0021c1e2c0087001f0021c04ac0087098302dd4009e1286002780118009e04a6002782898009e004e0043818c8010e0e32004380218012600560049804280126009200e98046803a6011e00e9803e803a601f600e984be803a60f8e00e98185803a60a0200e984998226a009309430024c12b4009302510024c094c009304d70024c0c4c0093059b0024c008c009305130024c124c009301610024c1f6c009306df0024c20bc009300050024c18fc009300010024c25f4009307c70024c0c2c009305010024c03b40093089b0024c24cc0093026b0024c003c0093004f0024c16fc009307a502864010e004e0043818c8010e0e320043818e8010e0a460043828b8010e0046004380218012606b60049804680126011e0049804a803a2008709430021c1c64008704ad0021c1644008700230021c094c008705130021c124c008701610021c02ac0087097d0021c1f1c0087030b0021c129c008703570021c1254008702550021c0064008705050021c1b7c008703250021c01240087042f0021c0344008705a30021c009400cd) (ReplayFast.packedGroup 4 0x10984a18042604a60109828980426004601098015804260ffe0109800a8042612fa010980568042609260109836a8042602de0109800c8042602d60109824a8042601ea01098068804260b0e010980ce8042602e6010981ff8042608020109821780426076e010981d5804260e3a0109828480426095a0109849e80426097601098175804260b7601098124804260942010982af804260b9a01098195804260c0a0109817c804260b860109828f804260b1201098018811da01bf0943006fc0c6401bf0253006fc144c01bf0023006fc00ac01bf07ff006fc005401bf097d006fc02b401bf0493006fc1b5401bf016f006fc096c01bf0019006fc095401bf016b006fc125401bf0041006fc164401bf0161006fc009401bf0767006fc1d9401bf0317006fc0c1401bf0559006fc0c1c01bf045d006fc012401bf0249006fc037c021304ad0084c0bac021300210084c16ec0213041300304037e128600df80b08037e0e3a00df806f8042608160109848f804260c16057e806fc250c01bf045d006fc008c01bf0493006fc058401bf0061006fc16ec01bf06d3006fc20ac01bf071b006fc1dcc129d004984a18012601a200498059801260126004982af801260b86004982028012609b60049829a801260332004980ca801261302004982dd80126096e0049822b801260c520049839380126071a00498187801260f62004983a680126033e004980d181bb2004f))
def a10 : List (Nat × Nat) := [(19,0x2000cf03000f806002e010007c022007), (33,0x1dac2e0100070833c140071030014005a029), (34,0x1c20cf05f02bc142086), (36,0x38197402220f005a826813206102f013c07c03001680a4040011), (97,0x1c0c2e0100078038419e0a0030014005a029), (111,0xc405d0088840019e0be057818407c030010007c022007), (116,0x1dac230100070837819e0a0010006402c008), (130,0x4001e20e106782bc10c060), (131,0x35819cc098048), (132,0x5d0088840019e0bf05781840a003e018008003e007)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4930041c09440107024d0041c05840107024f0041c05cc010704d70041c0c4c0107059b0041c037c010705170041c0c6c010707190041c0c74010700830080c1b7c020307db0080c1b84020300470080c058c020300050080c0954020300010080c0964020303170080c1ffc0203097d0080c112c020300850080c02dc020300d50080c03d4020302490080c1404020305e30080c03b4020301070080c06940203000f0080c12c40203027f0080c0034020303050080c1334020302db0080c1b74020305bb0080c1134020303370080c085c0203061b0080c0e14020301950080c104c020303bf0080c0dc40203032b0080c15b40203058d0080c0eb4020306270331403d6128600f58011803d6012600f58245803d60b8600f58202803d60ec200f5826d803d604fe00f58083803d6067e00f58398803d6066200f582e3803d610d200f581f2803d6051e00f58154809ca010709430041c009c010700df0041c0c6c010707190041c12b4010700230041c024c010700ad0041c0674010702530041c144c010704930041c05cc0107002b0041c0344010700f50041c1ffc010704950041c1b540107016b0041c0054010700190041c14140107016f0041c25f4010700830080c0ffc020304010080c0eb4020303b90080c140c0203093d0080c12ec020302eb0080c16ec020302490080c12840203055f0080c17340203032b0080c0be4020306050080c170c0203051f0080c00c40b6d008384a18020e0012008381298020e0a26008380138020e0046008380158020e0ffe0083800a8020e12fa0083806f8020e0636008380568020e092a008382828020e08b2008382498020e0daa008380b78020e04ba0083812d8020e00320083812a8020e02d6008380498020e0166008382458020e010601018020804060e320101825680406063a0101828b80406021e01018089804060492010180868040605d6010182df8040602020115849e8045611020115801080456060a011584a2804560a06011582dd8045608fa011581de804560826011580308045606e201158283804560872011582ac80792022709430089c009c022700df0089c0c6c022700230089c02b40227002b0089c1254022705050089c043c022702530089c144c022707ff0089c00540227097d0089c11640227025b0089c0064022702550089c05ac022700930089c02cc0227048b0089c124c022706d50089c0344022707190089c0674022701730089c157c0227032b0089c04040227060502e14043e1286010f82c68043e0b46010f83d78043e0af6010f80ab8043e0d9a057e8080c250c020305170080c16fc020303050080c162c0203016f0080c03d4020300b30080c0104020300230080c09440203024f0080c0cac020303f70080c228c020302f90080c0a44020303430080c2134020307930080c16ec020303990080c104c020300610080c1c9c020305070080c0f84020305590080c0c3c0203076d018b4037e004600df80498037e015a00df81298037e0a2600df82498037e02c200df80b98037e01be0101836f804060dc2010180b180406000a0101812a8040600020101812b804060ffe010184be8040600d60101804280406016e0101806a80406021e0101838c804060226010181b58040607fe0101820080406085e010181db8040607560101828280406014e010182818040600d20101808080456021201158124804560a02011580838045604fe011582668045605b6011581fb81212020309430080c094c020305130080c1b7c020300010080c25f4020307db0080c0944020304d70080c0c4c0203059b0080c008c020301670080c0934020305890080c16fc020300470080c1e9c0203061f0080c1454020301a30080c14340203010104b64044e1286011380118044e0126011380568044e0916011382498044e0dbe0113812c8044e000a011383ed8044e0b22011381268044e02c2011381278044e004a011383b38044e0eca011382868044e0f82011380838044e0a02011383988044e0492011381988044e0b86011382028044e0ec20113826d8044e10d20113819f8044e0b8e011380608044e07ca01138147809ca021f09430087c008c021f04930087c024c021f00df0087c1b7c021f02550087c1ffc021f00b70087c01ac021f02530087c144c021f00010087c25f4021f06e10087c0594021f02570087c0014021f01630087c1f6c021f02510087c135c021f03130087c166c021f00ad0087c059c021f01610087c05cc021f03190087c011c021f03170087c112c021f07670087c10cc021f03fd0087c1004021f042f0087c0edc021f03ab0087c029c021f01090087c0924021f05010087c043c022703070089c0444022701070089c09fc022704cd0089c0b6c022703f70242404460e3a0111803481c6a021f09430087c10cc021f02530087c0934021f01610087c0404021f05bb0087c1364021f08e50087c045c08e9010984a18042601ee0109806a80426004601098049804260abe010982e1804260b9a01098195804260ec20109817c8042606620894806fc250c01bf0591006fc008c01bf0093006fc02b401bf0493006fc094c01bf0161006fc00ac01bf00b3006fc034401bf07ff006fc125401bf06d5006fc122c01bf0255006fc006401bf0109006fc009401bf00df0087c1c64021f05050087c12b4021f010d0087c0924021f055f0087c170c021f04050087c200c021f04db0087c14d4021f02910087c146c021f010f0088c041c0223083d0088c02740223032b0088c0c3c0223058d0088c05440f5d010f80118043e0b62010f813e8043e0b46086a8086c008c021b00ad0086c0c94021b02eb0086c168c021b02910086c1334021b02db0086c0fdc0909010b84a18042e0046010b80498042e0916010b82af8042e0b86010b82028042e09b6010b829a8042e0522010b828d8042e0216010d808380436107a010d804e804360656010d8187804360b1a010d80a881eba021700230085c0314021705b10085c168c10d5) (ReplayFast.packedGroup 3 0x7db0007c1b84001f00050007c0954001f060d0007c1444001f07ff0007c0ffc001f03ab0007c187c001f00b70007c0424001f02490007c1404001f05e30007c041c001f000f0080c12c40203027f0080c18dc020304cd0080c0b6c020303f704b74037e128600df80418037e062a00df818c8037e0e3200df82568037e0a2e00df82c88037e004600df80138037e012600df80568037e092600df81298037e02c200df80158037e008200df80598037e01a200df83ff8037e092a00df836a8037e003200df82828037e085e00df80128037e0eca00df83068037e021a00df82878037e133200df808580922010700130041c250c010700230041c009c010700930041c02b4010702530041c144c0107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2780118009e04a6002782898009e0926002784c28009e0eca002782df8009e0756002782e18009e090a002781868009e0162002782998009e0f8e0027800a825f2001f09430007c004c001f00230007c124c001f02530007c009c001f00ad0007c024c001f00830007c0c54001f03190007c145c001f07190007c0c74001f00df0007c1b7c001f) (ReplayFast.packedGroup 0 0x9e1286))))
def a11 : List (Nat × Nat) := [(7,0x10006780f806002e010007c022007), (19,0x2e804782000cf05782b40e0060017007c022007), (122,0xe066730b8058029c0f006781840bc04802300c00400110070034014004), (132,0x1c0c23e0fe078033c16006102f00f8060011), (134,0x6ee36285802000f006782dc0c2056028008003e01b), (135,0x10007f833c17c0b7), (136,0x33904d81740b601f00d404c016)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf841f8037e0a4a0106804ec2374013b08cd004ec254c013b068f004ec05dc013b0125004ec1564060d009984a1802660012009982c3802660b2200998007802660656009980118026602c20099804c802760632009d838c802760a0a009d828180276063a009d8256802760076009d846e80276128a009d824f802760816009d84a9802760b1e009d82c28027605ba009d8090802760afe009d819780276117a009d803a802760cfa078a804cc250c01330023004cc058401330591004cc009401330485004cc025401330765004cc1d9c01330253004cc144c01330315004cc0c1401330317004cc000c01330467004cc007401330083004cc163c01330585004cc1f1c01330045004cc0b740133097d004cc06540fa9008384a18020e00120083804a8020e0656008382af8020e0eb6008381868020e06aa008382918020e0a4a0083842e80c0200770943001dc242c0077060b02bf4003e0ee2000f80878003e0ee605088006c250c001b00230006c124c001b000f0006c0604001b043d0006c10fc001b039b0006c0e3c001b03730006c0034007700ad001dc024c00770083001dc145c0077031b001dc0c1400770317001dc1c64007705bf001dc12b4007705c3001dc092400770501001dc037c0077006b001dc02dc007700f7001dc0b6c00770649001dc04040077003b004cc0ff4013303ad004cc07fc01330017004cc0264013b0005004ec095c013b0107004ec1bd4013b00a3004ec0a3405d5009984a1802660b0200998015802660b8600998124802660a020099818d802660e3200998256802660046009980498026602c2009983448026604fe0099808380266126600998038802660132009d804e8044e121e011383f38044e064a0113810a8044e0afe011380bb8044e025e011380a78044e028206a8802ec140400bb031d002ec1ee400bb05e9002ec028c020d003b84a1800ee0012003b82c6800ee0b7e003b8109800ee066a003b83d7800ee0ee2003b8087800ee0352003b83b9800ee03fe003b8101800ee002e003b837a800ee0de6003b80bb800ee0076005d802e8044e065e011382838044e058e011382248044e022e06b28080c250c020305c30080c0924020302130080c0c6c020307190080c12b4020304850080c186c112500df84a18037e0b7e00df82e18037e049200df818d8037e004600df80568037e092600df83ff8037e092a00df802d8037e002a00df800c8037e03fe00df80f08037e03aa00df80138037e08b200df82098037e077e00df81dc80dc2010709430041c0024010700230041c02b4010701610041c1e04010700df0041c170c010702490041c0404010700f70041c020c022703190089c1c64022705030089c0c74022705e30089c0cd40227010b0089c10bc022703ab0089c14140227062f02424042e1286010b83b38042e0eca050c8080c250c020307810080c161c020305910080c008c020300ad0080c124c020301610080c1ffc020306d50080c016c020300190080c05bc020300270080c0c64020303150080c00440b750027838c8009e0a06002782568009e127a02ea8008c250c002303050008c0c5c002308e50008c0efc002308eb0008c254c002308d90008c1ad4002301190008c0b5c0afd000d84a180036001e000d81b980036071e000d81cd800360046000d801380036005a000d807b800360202000d800680046011a001180478004605fa001180088042e02160113828b8044e0636011381828044e0e32011382df8044e020e011382e18044e049205008085c004c021709430085c148c021702530085c144c021701610085c037c021705c30085c09240217030d0085c178c0217058f0085c1f1c021703370085c25f4021700150085c03a4021704010022404060012010184a18040606e6010181cd80406087a010180c08040600460101818a804060b52010182878040606320101828b80406085e010181db804060756010182df804060a0a0101828180406090a010180588040605f20101819a818ba001b00130006c250c001b00270006c00b4001b002b0006c003c001b03730006c0e3c001b039b0006c10fc001b043d0006c0604001b02530006c144c001b04930006c0404001b05170006c0c6c001b03050006c0c5c001b07190006c16fc001b020b0006c170c001b02130006c163c001b05850006c1f1c001b02490006c0cdc001b097d0006c1404001b00150006c0004001b00e90006c1f54001b06890006c1024001b03b30006c0654001b01650006c16ec001b06bb0006c0034021704df0085c24cc021705070085c234402170117035b404060026010184a180406005a01018129804060a26010180b08040601060101818c804060e320101818e804060a460101806f804060b860101812480406061a010182f1804060b1e010183e380406066e010184be80406002a010180008040601d2010182008011201bf0943006fc164401bf05bf006fc009401bf061f02864020e1286008380048020e0b0e008382c88020e01ee008380428020e0046008382498020e02c2008381828020e062e008383b28020e11ca008382df8020e085e008381d58020e12a6008382e18020e090a0083808c8020e0492008380588020e05f20083819a8020e08fa008381978020e09d2008383838020e10ee008380718020e095a071c8013c250c004f000f0013c0dcc004f038f0013c0604004f00230013c009c010703150041c16a4010705110041c0c64010705170041c10bc010703ab0041c187c010705050041c1214010700b1024a4009e1286002780078009e06e6002781cd8009e0046002781298009e0a26002782498009e004e0083828b8020e0636008381828020e0e32008382df8020e095a008381058020e0b86008383e38020e0492008384be8020e094e0083800a80d5a004f09430013c0dcc004f038f0013c0e6c004f00230013c009c010703050041c1434010703190041c1d9c0107042f0041c0eac0107061f0041c1414010704850041c02c40929) (ReplayFast.packedGroup 3 0x41804a801060eca004183b3801060b0e00418195801060abe004181248010609260041818a80106060a0041818b80106000600418233801060082010180598040605b60101829a80406032a0101806f804060f020101846e8040606d20101820e8040609a6010184a9804060b76010180bb80406119a01018389804060d1e010180cf80406017a010180808044e065a011382828044e025206ae8080c2374020309530080c05dc020305590080c2334020301950080c06640203009d0080c1c74020306650080c0c1c0203005d0080c0b44020309810080c1abc03ad00df84a18037e001200df80568037e012a00df81958037e0abe00df81248037e0a0200df838d8037e045a00df81998037e06aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x990020c02b4008300410080c0c64020307190080c1414020305030080c0c74020308dd0080c2514020309530080c0d54020301210080c20fc0203032f0080c041c020305250080c042c020300030080c119c020300bb0080c03440dd5004184a180106003600418011801060132004180568010602c2004182c880106004a0041800780106090a) (ReplayFast.packedGroup 1 0x20c250c008300090020c003c0083032b0020c157c008302490020c1404008300230020c124c008301610020c1644008305870020c0094008304850020c02540083))))
def a12 : List (Nat × Nat) := [(6,0x80033c07c02e010007c022007), (7,0x2000ff06782f8074036), (8,0xbf00ee05802bc13a09a0470218058028), (19,0x6ee3108478174056027808003e00e), (29,0x19e0be05b82c015e086), (32,0x2000cf05f02bc10007e01d00e006c030010007c022007), (46,0x6ee339858010006102f01740b2019), (65,0x3f81c008003f01c40c004f01680a403e011), (78,0xc4012807702f81780bb05b82bc13a08e04300b4052008), (111,0xfe05d02000fc071030813c07402d010007c02200e), (133,0xcf05f02bc058028)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11f81248047e0662011f80998047e05e60596808cc250c023308dd008cc24940233094d008cc057c0233057b008cc04cc0afd011380048044e1286011383918044e0e42011381958044e046e011380178044e0666011380cb8044e065e01138099815ea012f031d004bc256c0611002984a1800a60e4200298391800a600f20029812e800a604b200298039800a6091e0029803b800a602ce00298249800a6022a002980148025e0166009780158025e0dbe0097841a8025e03220097804b8044e0602011381848044e0a02011384ae8044e0492011382af8044e0b86011382168044e0e86011381958044e015e011381fb8044e10860113827f8044e0266011382bf8044e028e0113847e81a02016709430059c1c84016709630059c0d5c016702930059c066c016700af0059c00bc016703ab0059c04040167057f0059c25840167014b0059c0afc016706850059c05740af5002f84a1800be0466002f84ab800be05fe05188014c250c005301150014c1c84005307230014c01e40053025d0014c0964005300730014c123c005300770014c124c005301610014c00bc005309630014c0d5c005302930014c066c005300290059c1b7c016706e30059c06440167027b0059c0c04016703090059c1404016707310059c25740167051b0059c09240167030b0059c0cc40167026d0059c2564016705970059c241c016702d30059c0b34016704010059c102c016707530059c23ec0a7d00298249800a60e460029812e800a6005e002981ab800a60e420029803b800a612c600298149800a602de0029803c800a600e600298247800a604a6002980b0800a6005200b38089802ce0166011981d580262005f01150017c1c84005f07230017c01e4005f02590017c01cc005f048f0017c01dc005f04930017c094c005f01610017c00ac005f002f008cc1b7c023306e3008cc064402330165008cc09ec02330301008cc0c2402330501008cc256c0233095d008cc0c2c02330719008cc0c6402330315008cc0464023f011b008fc16ec023f000b008fc159c023f0739008fc2394023f056f008fc1c6c023f04ff008fc007c023f0455008fc0a2c023f028903854046e1286011b83908046e12be011b81d98046e0f96011b82bd8046e0e8e011b84658046e11ee011b81628046e0d3a011b84988046e082e011b81df8197a02330721008cc094c02330161008cc15940233042d008cc002c023305bb008cc257c023307cb008cc1d1c02330149008cc0b240cfd011584a1804560e4601158247804560e420115803b8045604a6011580b0804560736011581b9804560aca011580fa804560462011582e18045611ca011582b7804560a320115812480c92022709430089c1c84022707230089c01e40227025d0089c01cc0227048f0089c01dc022704930089c094c022701610089c00ac022700290089c258c022703570089c05bc022702930089c066c022700b30089c0264022701010089c15fc022709610089c052c022702bf0089c1a140227015d02bd40406059e0101816681a1a01330943004cc257c0133019b004cc1c84013300990080c0ecc020306bd0080c0bbc020305d90080c22ec0203057b0080c1d1c020308f70080c24ec0203092f0080c1a9c020302c50080c105c0e8900b3823d802ce060200b38184802ce0166010184ad804060e3203188059c11ec016703150059c16ec016700930059c007c016703050059c1ce409cd00998023808d2012705bb0049c11ec012704690049c0c040127051b01844010612be00408023c0c2c008f022f0023c132c0a31004184b480106076606bc8006c250c001b00090006c124c001b00230006c00340083018d0020c1094008304270020c10a4008303f90020c0f4c0083042b0020c003c0083032b0020c157c008302490020c1404008300410023c0844008f02190023c0814008f05170023c0c6c008f03330023c1c64008f04ad0023c129c008f00990023c024c008f00470059c0c14016705bf0059c1214016703550059c20fc016701070059c028c016706e10059c09fc016702790059c220c099900a380598028e01a200a3816d8028e04fa06e88023c250c008f00090023c008c008f00930023c0cac008f055f0023c0924008f04ad0023c129c008f05010023c124c008f017d0023c011c014704850051c0d540147083f0051c1494020d004780098011e1286004780118011e0126004781288011e04a60047818a8011e09ae004781898011e0b36004781958011e0abe004781248011e095a004782538011e0a02004780b38011e0926004781268011e02c2004780238028e016600a3816d8028e033200a380808028e0eba00a383a88028e082a00a382058028e12ce00a382dd8028e119a00a384978028e120200a384648028e0d1a00a384998028e02b600a3805180c8a020309430080c02cc0203002b0080c024c0203032b0080c157c020302490080c12b4020304a70080c1404020302510080c0934020304b10080c0294020301070080c25fc05fd009984a18026604a20099812980266001a009980c680266084a00998213802660852009981fc8026607a6009982158026600820099828b80266062a0099826b802660626009982cd8026606360099838c80266001e00998195802660abe00998124802660a020099801180266092600998107802660f8e009982758026600020099804c804060dbe010180478040610160106804cc250c0133000d004cc063401330425004cc109c01330429004cc0fe4013303d3004cc10ac01330041004cc145c01330315004cc003c0133020f004cc1f1c013304eb004cc005401330585004cc163c01330023004cc0cac0133055f004cc09240133031b004cc1c64013304ad004cc129c01330205004cc080401330493004cc094c01330173004cc00ac0133001d004cc0d8c013307d5004cc05bc01330195004cc0b74013306bb004cc1024013303b3004cc078c01330021004cc137c01330323004cc141c013302c3004cc04940d55) (ReplayFast.packedGroup 3 0x2980b0800a6001a0029826b800a6062a0029818c800a60e3200298282800a6095a0029801d800a6086200298238800a606720029819d800a60f8e00298010800a6061602ea8006c250c001b03130006c1824001b05cb02384002e1286000b82498002e04a6000b81288002e02c2000b80b38002e001a000b83908002e0e46000b803b8002e091e000b80398002e04b2000b803c8002e012e000b838c8002e0632000b818d8002e062a000b808a8002e0052000b826b8002e031a000b82118002e07f2000b82158002e0626000b838d8002e098a000b81828002e0226000b808c8002e08f6000b82dd8002e0602000b80058012e0c82004b81848012e0a96004b82808012e0e62004b827f8012e0096))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9430025c161c009705910025c008c009702530025c0934009701610025c066c009709650025c02c40097032b0025c157c009702490025c0c34009704a70025c1614009704ad0025c1c64009703190025c0c54009704d70025c0c4c009704710025c10c4009709230025c12a4009709870025c0adc08c9002984a1800a604a600298289800a6049a) (ReplayFast.packedGroup 0 0x97))))
def a13 : List (Nat × Nat) := [(5,0x20002e010007c022007), (6,0x169819e0be0578060020004), (20,0x10006782f815e09c030015806c01f00d8060020007), (23,0x1fc0ce03f01680ac04e), (32,0x2000f1070837819c09d), (35,0x38019c07f030017c09c01f), (37,0x10007f033c15e06002f807c020007), (73,0x17402380ce04e01680ac04e02400b4044011), (75,0x33983380cc04e), (76,0x2000fe0670274134086030017c09c01f), (81,0x22208003881b80c205e0280134060020), (89,0x8f040019c0af030815809c03e010007c02c00e), (128,0x2000ff073837818e0be), (137,0x1fc0ce03f01980ac04e), (140,0x7f831c17c0bb057827410c047), (141,0x10007803841a00ce0640274118086)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa182e58028608be00a1801d802860b7600a1833280286059600a181b680286120200a1816880286106200a182b8802860bd600a1833a802860db600a182fa80286056e00a18050804c60492013182778157a025f09430097c1d94025f00230097c00a4025f00ad0097c002c025f02530097c144c025f04930097c0934025f01610097c1ffc025f06d50097c1254025f016b0097c0954025f00150097c096c025f016f0097c0034025f04d70097c0c54025f060d0097c0c64025f060f0097c1414025f003b0097c0da4025f040b0097c1074025f04310097c11c4025f03390097c04a4025f00610097c0cec025f06d30097c140c025f08dd0097c04940d1d01298287804a6062a0129828a804a6115a012981ef804a6072207288072c0fdc01cb04050242400a6128600298005800a6092600298129800a602c20029801480396032600e5814280396091e00e5800c80396092e00e582bd80396066200e581ab8039611de00e580358039601aa00e5807b80396018600e581ff80396080200e5821780396076e00e581d58039601b200e58185803960a0200e5807980396062600e5826b80396062a00e5818c803960e3200e58282803960a0600e5818e80396095a00e5829180396093e00e581868039601ca01298093804a604d2012981358041a024f09430093c157c024f00230093c174c024f081d0093c192c024f075102dc403ce128600f382c3803ce0b2200f38128803ce049a00f380b0803ce08e200f382da803ce0b0600f38254803ce120200f380b1803ce12a600f380bb81f9a01b30943006cc161c01b30591006cc163c01b30585006cc1fe40f1500c384a18030e0b2200c380118030e04a600c380b08030e004a00c383b28030e022a00c381898030e09ae00c3818a8030e0c1a00c382878030e063200c383078030e025200c3838c8030e061600c3818e8030e0a0200c382918030e061a00c382af8030e009600c381958030e0b1a00c383d78030e021e00c380d48030e0a0a00c3801a8030e072606f48025c250c009705c30025c031c009704070025c11e40097046d0025c041c009702e50444400a61286002982c8800a6004600298005800a6092600298129800a602c2002980148012e0b1a004b81d58012e0f5e004b83b88012e021e004b80128012e0eca004b808a8012e0352004b83b98012e0626004b826b8012e062a004b83068012e0a1e004b818c8012e0a0a004b800b8012e006a004b81c98012e0dea004b80358012e01b2004b81ab8012e004e004b81ad8012e0492004b81858012e008a00c28014c250c005300230014c002c005302530014c012c005300290079c0ffc01e704010079c10bc01e703b70079c049c01e703150079c0c6401e707190079c141401e705030079c0c7401e704ad0079c125401e705230079c01ac01e700f70079c04bc01e7047b0079c04c401e7030b0079c0c3401e7049f0079c140401e705e30079c0bac01e7055f0079c041c01e703310079c03cc026b0269009ac174c026b07fd009ac192c026b075102dc404c6128601318217804c6063201318282804c6002e013181db804c60a060131839a804c60802013181fe804c606d6013182c3804c60b2201318011804c604a601318289804c604a2013180b0804c60b1e013182c2804c60f8e0131830c804c60f9e0131816e804c60cb201318327804c6032a01318351804c60a2a013181eb804c600d2013180bb804c604ae013184a9804c610b201318480804c6067205b48097c250c025f00230097c265c025f012b0097c0c2c025f030d0097c0714025f01bf0097c070c025f02eb0097c157c025f03310097c03cc025f05d30097c1ff4025f064b0097c1d440b71012b84a1804ae0ed2012b84c1804ae0b3e057a8093c250c024f042f0093c1004024f03ff0093c0dac024f004b0093c161c024f05910093c094c024f05130093c124c024f02510093c0934024f01610093c135c024f03130093c166c024f04710093c16d4024f05830093c265c024f05cf0093c12a4024f08df0093c2404024f09050093c1854024f047b0093c25f4024f02b70093c0ae4024f018f0093c130c024f09130093c254c024f00150093c222c024f07590093c148c024f01770093c1994024f006b0093c163c024f02d10093c0c2c024f030d0093c1abc024f05010093c1284024f055f0093c0c3c024f01070093c1d6c024f0801038e400a6128600298005800a60096002982c8800a6004600298129800a602c200298012800a60eca0029808a800a606260029826b800a6062a00298306800a60a1e0029818c800a60c1e0029838c800a6063a00298256800a60a46002980148049e01aa0127807b8049e024e012b823d804ae0252012b8185804ae093e012b8186804ae0a02012b8252804ae0b86012b8083804ae0662012b8236804ae05ca08948094c250c025307670094c008c025302530094c144c025301610094c163c025305850094c1f1c025300450094c0ce4025308a10094c0b74025300070094c065410b1012784a18049e063a012782918049e095a012782c88049e004a012780118049e132e0127808f8049e037e012781858049e0386012780e08049e093e012781868049e0a02012781988049e08f20127844a8049e05ca0106808fc250c023f0045008fc1da4023f0983008fc167c0af5002984a1800a604a60029808a800a606260029826b800a6062a0029818c800a60e3200298256800a60c1e002983b2800a60a1e002980b0800a60b2200298012800a6009600298289800a60926002981ab800a60daa0029824a800a602d60029812a800a6002a0029812d800a602de00298282800a60672002980148047e08b2011f83e38047e0826011f84cb8047e0382011f824f8047e00c2011f82038047e05ce011f84568047e0722011f81ef81ca2022b0943008ac1d9c022b0587008ac1644022b0251008ac0934022b0161008ac166c022b0471008ac160c022b0431008ac1184022b05cb008ac00ec022b0665008ac17fc1061) (ReplayFast.packedGroup 3 0x1378280804de05d60137840a8041a026b0009009ac250c026b04ad009ac0c74026b00e5009ac0cac026b0485009ac071c026b055f009ac2514026b0091009ac0d54026b06eb009ac0bfc026b0249009ac25d4026b00bf009ac1404020d013184a1804c600120131838c804c6095a01318072804c60926013180b0804c605f201318050804c60b860131819a804c604920131823e804c605d601318274804c6108e013180d5804c60a060131846e82492014309430050c02b40143019d0050c05cc014300910302400361286000d83b380036033a000d82c3800360b22000d812980036049a000d80b08003609ae000d818980036001a00a182388028602da00a182c180286086200a184cb8028608c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe50098c04bc026300b70098c0354026300f70098c0034026303150098c18340263050f0098c0c640263060f0098c04c4026b0431009ac1e04026b003b009ac140c026b0505009ac0e64026b03930392404c612860131838c804c6095a01318072804c6092601318129804c6026a01318050804c60262013782e1804de03660137823d804de0492) (ReplayFast.packedGroup 1 0x98c250c026307650098c0584026305910098c0094026300230098c00a4026300ad0098c002c0263))))
def a14 : List (Nat × Nat) := [(6,0x2e805802000cf05f02bc10006102f0080020007), (20,0x10006782bc0c003e017008003e007), (37,0x1c0cd606730b803c00fe07202780c005a029), (80,0x33985c01fc07f038818409e03e018008003e00e), (97,0x5c026c10006782f815e072030017807c02e00f8058020007), (108,0x4001c20db067832815e0a0), (114,0x7f03c0102061), (121,0xafc11f06782fc15e04600b004001c007), (138,0x15f819e0be0578180020007), (143,0x4001c20cf05f02bc13a086), (147,0x1d08e0617e06782c00fe076032017807c03b), (148,0xba20b4056020007c0300148098040008), (149,0x100070833c14009d), (151,0x4782000cf05f02bc10003e017008003e007), (152,0x4001fc0cf05f02bc0ac03e017008003e007)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7fd0038c03cc00e305730038c0eec00e303af0038c11ec00e3030b0038c140400e302eb0038c041c00e302950038c01c4022b02e503eb403ce128600f382c1803ce0b3a00f3818d803ce0e3200f3818e803ce0a4600f38256803ce02c200f380bc803ce01c600f38124803ce061a00f38192803ce0f8e00f382d9803ce101200f3833a819b201c709430071c008c01c700d50071c0e1c01c7046d0071c00b401c7031b0071c1c6401c705170071c0c5401c7055f0071c17e401c702e50071c022c01c701070071c140401c7030b0071c163c01c707c70071c0ebc01c704eb0071c001c01d100bb8009802ee128600bb8126802ee04a600bb828b802ee062a00bb826b802ee062600bb8238802ee041600bb819b802ee0b1e00bb83e3802ee075e00bb8275802ee0ae600bb8003803a200eb0943003ac160c00eb059d003ac0c6c00eb0719003ac0c7400eb0523003ac12b400eb0023003ac069c00eb058b003ac229400eb043b003ac127c00eb030d003ac083400eb05dd003ac0cc40bf9002984a1800a6049a00298005800a604a600298006800a60a2e0029818a800a609ae00298189800a608e20029818d800a60e320029818e800a60a4600298256800a6004600298249800a6002a0029800c800a609d600298304800a60e7e002982e8800a60f8e0029839d800a60ae600298032800a6041600298185800a60bda002980f8800a6093e00298186800a6041a00298203800a60a0200298175800a610a6004a8006c250c001b00090006c008c001b000b0006c124c001b02530006c0934001b01610006c1644001b05870006c00340053018d0014c109c005304290014c0fe4005303d30014c10ac005300250014c1d9c0053000f0014c0cac005304850014c157c005302490014c00a400eb019d003ac02b400eb0091003ac00d400eb0431003ac11c400eb01b7003ac073400eb01bb003ac06f400eb0313003ac0ccc00eb08dd003ac135c00eb0355003ac254c00eb0315003ac05dc00eb0121003ac0c6400eb032f003ac1c6400eb0075005dc02ec01c704ad0071c1bac01c700dd0071c150c01c708450071c14d401c7028d0175400d61286003583c0800d6007605088014c250c005300090014c003c0053032b0014c1d9c005307650014c194c005305870014c1644005300230014c124c005302530014c0584005301150014c0c4c005304d70014c0c540053060d0014c0c64005307190014c1414005305030014c0c74005304ad0014c00ec005308dd0014c207c005309450014c127c005303690014c102c0053041d0014c254c0053058f0014c1614005307c70014c1dd4005307cf0014c1fbc005301770014c0484005306590014c06bc0053064f0014c0cbc005300150014c001c005306c70014c01d4005307eb0456400361286000d8004800360046000d8005800360926000d801480036015a000d8006800d6085e003581db800d607560035801a8038e062a00e3818c8038e0e3200e382828038e0a0600e3818e8038e092a00e380428038e016e00e3807b8038e018200e380728038e01c600f38247803ce01e6012f8195804be090a012f82af804be128a012f8048804be099a012f81aa804be0492012f8408804be0fae012f8280804be04ea01068079c002401e709430079c0a1401e707d90079c18bc01e700c7019a4038e001200e384a18038e01ca00e380568038e092a00e3806a8038e016e00e382568038e063a00e38071803ce065600f38242803ce0abe00f384a2803ce012200f38266803ce06aa00f38248803ce049200f3817f803ce0a0200f38297803ce051e00f3843f8041a01c700090071c250c01c700170071c02b401c704930071c039401c708430071c125401c700f70071c035401c700b70071c094c01c702510071c05cc01c702f90071c18bc01c703350071c024401c704cd0071c1ff401c700c70071c124401c706070071c03c401c707950071c038c069d00c184a180306076e00c1818a80306063200c1828180306085e00c182828030607fe00c182c4803060b7e00c183f8803060c3e00c18287803060c6e00c1828880306071200c181cc8030606fe00c181c981c92006b0943001ac0edc006b042f001ac1cd4006b03ab001ac1004006b03ff001ac0ff4006b036b001ac008c006b00ad001ac0674006b0587001ac1644006b0253001ac144c006b0493001ac0944006b024d001ac0584006b04d7001ac1874006b0313001ac0394006b059b001ac11c4006b05b5001ac160c006b0995001ac265c006b05cf001ac12a4006b08df001ac2404006b0615001ac16ec006b097d001ac1964006b02b9001ac0adc006b0953001ac194c006b0015001ac222c006b06a5001ac1994006b00b7001ac03cc006b02c5001ac0b44006b007d001ac2434006b06af001ac0b6c006b05f5001ac1ccc006b0199001ac02a4006b0249001ac1afc0c51000d84a1800360012000d8011800360052000d8056800360b22000d8005800360926000d81268003602c2000d812780036004a000d83b280036006a000d8072800360262000d8097800360326000d8141800360502000d824780036010a000d805b8003601aa000d82bd80036001a00c1847780306062a00c18306803060a1e00c1818c803060c1e00c1838c80306063a00c1809b80306065600c1824280306128a00c180488030606aa00c18374803060fae00c18408803060a7600c18060804ee04e6013b832180cfa026f0943009bc0024026f00d5009bc0a14026f00e5009bc0284026f05c3009bc0cd4026f0249009bc11f4026f0501009bc12cc026f04af009bc0224020d003584a1800d6004600358014800d6015a00358005800d604a600358126800d602c2003582c6800d60f5e00358087800d603520035809a800d608e200358189800d609ae0035818a800d60c1a0035818c800d60a0a0035800b800d6092a0035801a804de07260137803581bd2026b0943009ac1d9c026b0587009ac1644026b0583009ac10c4026b0461009ac20c40cc9) (ReplayFast.packedGroup 3 0x71818e801c60a4600718011801c602c200718079801c606620071805d801c600e200e380638038e080e00e380c98038e0fb200e3840e8038e0a0a00e380d48038e01c200e381468038e01c6011582b980456062e011581b680456081e011581d7804560cee011581868045604120115817b80456023a05968071c250c01c7002d0071c0c6c01c707190071c0c7401c705230071c145c01c703150071c038c022b030d008ac1f1c022b04eb008ac0e54022b00070377403ce055e00f383fe8084a00e309430038c03dc00e300850038c00b400e3024d0038c094c00e305170038c0c5400e304d70038c0c4c00e304710038c0c6c00e307190038c12b400e300230038c0cc400e300bb0038c031c00e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3150038c135c00e303130038c11c400e300230038c124c00e301730038c0d5c00e30071005dc083c0177058f005dc1f1c017703af005dc1194017704eb005dc15cc01770195005dc0e5401770007042c401c6128600718126801c604a60071828b801c6062a0071826b801c6062600718238801c600ea0071807b801c6005a0071818d801c60e32) (ReplayFast.packedGroup 0 0x38c250c00e300290038c093400e3000b0038c094c00e3000d0038c145c00e3))))
def a15 : List (Nat × Nat) := [(6,0x40019e0af017008003e007), (20,0x2000fe06782f80c002e010007c02e007), (26,0x33c17c0b00578218074036), (56,0x4001fc0cf05f01800bc03e017008003e007), (58,0x8003f81e20cf057027812206002f00b802000e), (96,0xba211f08003c419e0bf057818407c020), (154,0x37819e0be05b02bc122086), (155,0x67308f83f81e007f030815c09e03e018008003e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7004dc00a40137000d004dc0c6c0137004d004dc10ac01370503004dc0f4c01370505004dc05840137024d004dc002c01370253004dc145c01370315004dc135c01370313004dc11c40137018d004dc01ec013703f9004dc086401370207004dc084401370429004dc109c01370719004dc05bc0137009b004fc07cc013f0443004fc23a4013f0419004fc239c013f0475004fc1a3c013f012502ad4026e1286009b80048026e063a009b81958026e128a009b80118026e090a009b81aa8026e0122009b82af8026e0492009b82808026e0926009b804d8027e1122009f829d8027e10220106804dc002401370943004dc0c740137032b004dc251401370023004dc121401370355004dc02440137055f004dc092401370501004dc12b40137079d004dc0bfc0137010d004dc0a5c013700dd004dc21fc013706e9004dc0314020d0007800d8001e1286000780148001e009a000781fc8001e02c2000781268001e0016000781298001e001a0007828b8001e062a0007826b8001e0626000782388001e031a0007803d8001e0656000782af8001e0492000782808001e06360007838c8001e095a000780118001e0422000783ce8001e0852000782128001e0b06000780d38001e0b160007821d8001e0fe20007839f8001e0bba000782ea8001e0622000782758001e0bee000782dd8001e01520007800a8001e062e000780038026e00e2009b804d8027e013e00ad823d8041a00e306d90038c02d40ddd002984a1800a600120029800d800a6001a0029818d800a60e320029818e800a6009a002981fc800a602c200298126800a6001600298129800a60a2e0029818a800a609ae00298189800a608e2002980c6800a600f600298195800a6128a00298256800a6004600298108800a60f3a00298212800a60b0600298249800a602e600298014801c6093e0071803a801c60b1e007183e3801c6075e00718493801c60f9e0071805c801c6090a007182ef801c609d6007182b9801c6060a0071810d801c6032a007181aa801c6062200718003801c6017a00718377801c601a607c48026c250c009b024d0026c002c009b02530026c0034009b05170026c0c54009b04d70026c0c4c009b04710026c160c009b059d0026c008c009b04930026c0944009b01610026c01c4009b03ff0026c1004009b061d0026c16d4009b04a90026c173c009b05d50026c1cec009b01650026c237c009b09050026c1854009b01630026c13ac009b05bb0026c0c14009b04c30026c0adc009b03170026c0054009b04570026c0e24009b03950026c02e4009b003f0026c02b4009b08710026c0394009b058d0026c16040eb1003f81c4800fe0a2e003f818a800fe0b76003f822b800fe0636003f838c800fe095a003f8011800fe0926003f8129800fe0616003f8032800fe0416003f8280800fe094e003f802d800fe1266003f8026800fe01aa003f8045800fe018a003f823d800fe06be003f837b800fe091e003f801f81f9a01730943005cc163c08c900718004801c6128600718009801c6049a00718005801c604a600718006801c60a2e0071818a801c609ae00718189801c608e20071818d801c60e320071818e801c60046007180b0801c600f600718038802e6015a00b98063802e6042200b9810c802e6065600b982af802e6128a00b98124802e60a0200b9806d802e601ca00b98242802e6012200b981aa802e6017200e3805b8038e01aa00e3829a8038e100e00e3802e8038e09d600e383048038e0ba200e3839d8038e0ae600e384588038e08e600e383748038e017e00e3813e8041a01730009005cc250c01730719005cc0c740173032b005cc251401730023005cc121401730355005cc02440173055f005cc0924017300ad005cc12b401730493005cc1ffc017306d5005cc125401730019005cc097401730505005cc0bfc0173010d005cc02e4110100db84a18036e003600db80638036e004600db80b08036e049a00db80058036e04a600db80068036e0a2e00db818a8036e09ae00db81898036e08e200db803d8036e00e200db80568036e0b0600db82498036e087600db83f88036e0e7e00db81888036e09d600db81bf8036e002a00e28063c250c018f00230063c0584018f024d0063c002c018f02530063c0034018f05170063c0c54018f04d70063c0c4c018f04710063c01ec018f00710063c02b4018f031b0063c1c64018f04ad0063c124c018f03f70063c036c018f07ff0063c02dc018f00d50063c03dc018f00e30063c0224018f00c70079c024401e700a10079c14d401e708070079c1ff401e707950079c0e1c01e708930079c15cc01e702490079c15dc0abd008984a18022607ee0089807b8022605f20089818d802260e32008982e1802260c360089805d80226049200898259802260a020089825780226011201068071c250c01c705170071c0c5401c7058b0071c10ec01c705bf0071c1cfc01c705dd0071c175401c703050071c13ac01c7077b0071c16ec01c703170071c115c01c703890071c0e5410e100db84a18036e07ee00db80118036e015a00db81268036e04a600db828b8036e062a00db826b8036e062600db82388036e063600db838c8036e092600db81288036e049e00db800a8036e003200db812e8036e09d600db83048036e0e7e00db82e78036e0e7600db82b98036e030200db81828036e017600db80638036e012200db80508036e0c0600db806d8038e01ba00e384428038e10a600e383eb8038e098e00e382678038e068a00e381f2809ca01770943005dc0fdc017700ad005dc0c6c01770719005dc12b401770173005dc170c01770213005dc186c01770249005dc1404017702eb005dc181c01770855005dc0d94017704af005dc0224020d007b84a1801ee0b06007b82ce801ee0046007b82c6801ee0b02007b83d7801ee0ee2007b832d801ee0eb2007b803d802ee057e00bb809f815ea00e3000d0038c0c6c00e307190038c12b400e300230038c01c4017700b1005dc08440f39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2110010c1e74004302190010c081c004304290010c124c004301730010c026c004305730010c0eec004306090010c16ec004305f50010c02dc004308910010c0d8c00430021017f4026e1286009b80048026e001a009b818d8026e0e32009b818e8026e009a009b81fc8026e02c2009b81268026e0016009b81298026e0a2e009b818a8026e09ae009b81898026e08e2009b80c68026e00f6009b81958026e128a009b80118026e000e009b82428026e06aa009b80148026e0122009b82af8026e0492009b82808026e095a009b81088026e0f3a009b82148026e084e009b82498026e02f2009b804d8027e0dae009f805b8027e01aa009f84038027e0dd6009f83748027e017e009f813e8041a0137) (ReplayFast.packedGroup 2 0x10c0024004309430010c00340043031b0010c1c640043031d0010c0134004303f90010c05840043024d0010c002c004302530010c145c004303150010c135c004303130010c11c40043018d0010c01ec0043032b0010c2514004300230010c001c004304850010c0d54004300290010c02440043019d0010c157c004302490010c12b40043))))
def a16 : List (Nat × Nat) := [(3,0x4001e20cf017008003e007), (16,0x40019e02e010007c02c007), (20,0x40019e060017008003e007), (31,0x1e00e006783241600ae04e018007c02e01680a404001f00b0030010007), (38,0x40019e03e017008003e007), (56,0x10006102f01700b0038010006402c008), (61,0x2000ff06782f8122086), (68,0x11f07f03c015c07f038018409e03e017008003e00e), (92,0x100070836019e091), (93,0xfe07802b80fe070030815809e03e017008003e00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d80478013605fa004d804a801360a46004d80268018e0b86006381248018e061a006382808018e0f8e006380838018e12fa0063838c8018e063203148026c250c009b00230026c124c009b00070026c0df4009b00290026c14b4009b02550026c033c009b025b0026c22ac009b00530026c1b7c009b008f0026c153c009b027b0026c0594009b00150026c094c009b05130026c0584009b000b0026c013400c703170031c144400c703190031c25f400c707190031c1f1c00c701070031c0c2c0a01004d84a18013600c6004d81fd801360702004d82278013602c2004d8003801360926004d8014801360a5a004d812a801360046004d80678013604b6004d84558013600a6004d82a78013602ca004d8005801360b7e004d81be801360dbe004d804a80136011e004d80c88013604f6004d807c8013600b2004d825c801360786004d80b9801361322004d827a80136033e004d82db801360816004d803980136009a0077818a801de06320077838c801de095a00778315801de0bca00778185801de0b1e05de8039c1d3c00e702530039c093400e7024f0039c0d0400e7087b0039c1e3c00e702990039c0a9c0f31006384a18018e02c2006380038018e0926006380148018e0a5a0063812a8018e0046006380678018e04b6006384558018e00a6006382a78018e02ca006380058018e01f20063800a8018e06fa006381e18018e02fe006381298018e0a26006380b98018e10da006383fb8018e00c60073818b801ce0a220073818c801ce12fa0073838c801ce0f8e00738256801ce061605fa8031c250c00c700070031c008c00c700290031c12e400c704930031c033c00c7052d0031c096c00c708ab0031c03e400c707f70031c0a6400c7017f0031c0df400c7086d0031c06a400c701610031c095400c700530031c153c00c701650031c002c00c705bf0031c1d3c00c703310031c1b7c00c7008f0031c09ec00c700590031c006400c7016b0031c13f400c703c30031c094400c7024d0031c264400c703470031c013400c703150031c04a400c703190031c1c6400c705050031c12b400c7045b0031c179400c702f70031c0b7c00c702490031c135400c701250031c0b1400c705030031c03c40b31004d84a1801360046004d824980136000e004d81be801360052004d82968013604aa004d80678013604b6004d84558013600a6004d836f80136011e004d82a78013604f6004d807c801360e9e004d802c80136002a004d80b58013609fa004d81e18013604a6004d82898013612fa004d83e3801360616004d80fb801360a02004d8426801360ab2004d8083801360b76004d82098018a005300090014c250c005300070014c0df4005304930014c008c005300cf0014c13f4005303c30014c0584005301730014c00ac005300570014c03dc0053086f0014c215c005302fb0014c1d3c0053017b0014c06440053008d0014c023c005302fd0014c0254005301770014c095c005300390014c00cc005305230014c153c005301650014c00a4009b03810026c0fec009b004d0039c170c00e703350039c1dfc00e702490039c0c3400e703590039c0cbc00e705010039c1f1c00e707cf0039c0aac00e701070039c0db400e707990039c1c6400e7071d0039c06a400e703190039c0bdc00e703170039c19dc00e702bd0039c05040d5d004d8004801361286004d801180136019e004d82df801360016004d818b801360a22004d8286801360632004d838a80136109a004d838c8013606b2004d82dd80136020e004d82f3801360a02004d809580c2a005300090014c250c005300230014c033c005300f70014c1d3c005300570014c0df40053017f0014c217c005307f70014c0d64005301ab0014c0cd4005305bf0014c002c005303170014c1434005303190014c14f40053084d0014c140c005309250014c14440b75000b84a18002e0b16000b83d28002e11f2005e8003c250c000f04930003c094c000f024d0003c0584000f000b0003c001c005307210014c1c8c005300770014c123c005300730014c097c0053025d0014c01e4005300970014c1c64005303190014c0c6c005303150014c135c005303130014c11c40053056b0014c2384005304310014c0034005300210014c0634005304010014c10bc005303b70014c0eac005304c30014c02cc0053071d0014c1c6c005301130014c0c7c005308df0014c01ac005300b70014c2004005300690014c02bc005303f70014c0c24005306ad0014c1234005303070014c14040053051b0014c0644005308b90014c22dc005302490014c0b6c0053055f0014c02940053030f0014c1d340c590021800480086128600218390800860e460021803c8008604ba0021803980086091e0021803b800860926002181298008604a2002181268008602c200218365800860afe002181978008603420021846d800860d06002180d280086028e002180a58008601ca0021808980086015e002181fc8008606ae0021842180086016e0021806a8008601ee0021817a80086066a002181cb8008605c6002181a7800860a5e034c8006c10c4001b08e10006c1c8c001b07210006c00340043012d0010c1b2c004301330010c23d4004308df0010c1004004305610010c1ab4004308b50185400361286000d8390800360afe000d82e280036075e000d83d6800360e8e000d845a81502000f00090003c250c000f000b0003c124c000f02530003c0934000f01610003c008c000f000d0003c145c000f031b0003c0c54000f07190003c135c000f031d0003c12b4000f03130003c11c4000f004d0003c0634000f04270003c10a4000f03f90003c0f4c000f007b0003c0844000f05050003c0cac000f055f0003c2514000f02490003c00a4000f019d0003c001c004304850010c0244004303550010c008401370015004dc00640137025d004dc13ac01370609004dc0bfc01370325004dc150c01370459004dc15cc01370821004dc1bac0137021b004dc067c01370139004dc05540d5d) (ReplayFast.packedGroup 3 0x9430005c162c001704390005c1e940017000b0039c23fc0f3d006384a18018e0012006381288018e04a60063826b8018e0626006382cd8018e0656006382af8018e000e006381be8018e0046006381e18018e02fe006382898018e0926006381268018e0006006380198018e009a0063800a8018e00320063812e8018e12fa006383e38018e061a006383ad8018e0a46006381ae8018e06a60063817e8018e095608628026c008c009b03c30026c124c009b052d0026c015c009b07e70026c020405f5002984a1800a6000e002981be800a6004600298129800a60a2600298249800a6019e00298014801360a5a004d812a80136002a004d812d801361156004d8029801360a9e004d836f8013604f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70031c0df400c700230031c0f0c00c704930031c143400c701ed0031c07bc00c707c70031c0ccc00c701cf0031c0d4c00c700150031c000400c7052d0031c013400c700570031c00e400c7071501ac4000e1286000380038000e06fa000381298000e0a26000380018018e006600638031801ce009a007380fd801ce002a007383e3825f20017) (ReplayFast.packedGroup 0 0xc709430031c002400c701610031c002c00c705bf0031c0cac00c7))))
def a17 : List (Nat × Nat) := [(1,0x5d008003f819e0ac03f01800bc029010007c022007), (3,0x100017008003e007), (5,0x100078833c152086), (6,0x80033815e09104301980c004e), (16,0x19c0be05802bc11c061016808003e007), (20,0x4001fc0cf05f01fc0c005e010007c022007), (38,0x19e05e01800bc04c02000f8058010007), (49,0x8003f81e20cf03f01800bc028010007c022007)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d83e3800b6037e002d80e0800b6061a002d83fe800b6110e081c800fc094c003f024d000fc11c4003f0313000fc135c003f0315000fc0c64003f0719000fc00a4003f0007000fc0f0c003f031d000fc148c003f0617000fc124c003f052d000fc015c003f02fb000fc095c003f002d000fc13f4003f0505000fc0244003d002984a1800a6065600298242800a60abe00298172800a6011600298124800a60a020106800fc0f0c003f024f000fc0934003f0253000fc144c003f0251000fc2274003f0057000fc216c003f0493000fc11c4003f0313000fc135c003f0315000fc0c64003f0719000fc0c74003f0523000fc185c003f06e5000fc03dc003f00d5000fc1d3c003f001f0014c11b4005302e50014c022c005307fd0014c0aac0699001f80098007e1286001f80048007e01ee001f81298007e049a001f82388007e0626001f826b8007e062a001f818c8007e0e32001f818e8007e0a46001f830b8007e0e9e001f81e18007e0926001f802b8007e05f6001f80198007e0a22001f82238007e04ae001f81278007e0a26001f81288007e113a001f842d8007e0ebe001f819b8007e06b2001f81978007e10be001f82278007e07f6001f82318007e10b2001f80a08007e02a6001f80ca813ba000b00090002c008c000b03c30002c216c000b04710002c0c4c000b04d70002c0c54000b03190002c1c64000b031d0002c148c000b06170002c1b94000b017f0002c05cc000b063d0002c1f5c000b075f0002c2514000b03e50002c0ab4000b06cf0002c1534000b032b0002c0d2c000b07fd0002c101c000b02950002c1ba4000b0277013940006004600018003800060786000182498000606fa000180148000605d2000181ad800060002000580028007e04aa001f812d8007e0dbe001f802980bea000b07710002c1dcc000b010f0002c124c000b00070002c0f0c000b00230002c00a4000b02e90002c0d6c000b00790002c018c000b04970002c01fc000b037d0002c094c000b05130002c0584000b01730002c206c000b00810002c0c2c000b04a70002c009c000b04ad0002c0c64000b071d0002c1c6c000b03150002c0c5c000b00370002c007c000b02fb0002c02ac000b05bb0002c0154000b006d0002c1fa4000b097d0002c104c000b00690002c058c000b0005004dc112c013700a7004dc01bc060d008184a1802060ee2008183b980206021e0081824980206000e008181e1802060046008180148020605d2008181ad8020600f2008181be8020604a600818289802060f8e0081800e802060102009b818a8026e0632009b82828026e0a06009b801b8026e003e009b805580cf2010300070040c0df4010303c30040c094c010305130040c25f4010305bb0040c02ac0103001f0040c00dc001d001d81d9804aa000309430000c124c000300070000c0f0c000300230000c00a4000302e90000c0d6c000300790000c018c000300b10000c125c000309650000c066c0003037d0000c094c000305130000c0cac0003055f0000c09240003030d0000c129c000307c70000c12b4000307190000c0c64000303150000c0c5c0003097d0000c005400030001000ec02ac003b081b000ec1b7c003b0177000ec00dc003b0039000ec05bc003b001d0040c014c010300d10040c1c74010300910040c142c01030081004dc11ec013703b300954020606fa008183728020602f60081822380206007a008182428020604a600818289802060e320081818c80206062a008184be802060b0a008180b0802060102009b82268026e1226009b84c18026e0ce6009b82dd8026e0d32009b834b8026e033e009b808b8026e0a4e009b826f80c1a0123028b0048c0a1c0de100818009802060012008184a180206088e0081838c8020606320081819580206060a008183da802060f860081838a802060e36008183ae8020606b2008182ef80206082a008184a28020608160081834780206122600818092802060ce60081832881a5a005309430014c001c0053037d0014c008c005304930014c00a40103010f0040c024401030081004dc13f40137071d004dc141401370319004dc0c5401370077004dc02340137008f004dc025401370107004dc170c013702490280402060012008184a180206004600818003802060192008181a9802060102009b819a8026e047e009b81148026e0f8e009b801b8026e092a009b807d80772012309430048c00a40123010f0048c1dc40123058d0048c1ebc012300070048c0df4012300230048c0f0c012304930048c0584012305750048c002c012307dd0048c0c2c012305010048c0244013704fd004dc1c74013701e7004dc018c0137008d004dc023c020d009184a1802460052009182c6802460f5e009183b8802460aea009183ee8024602c200918005802460b7e009183b980246021e0091801180246000e009181e1802460926009181298024604a20091806580246019a00918028802460a5a0091824a80246003200918007802460446009181138024604420091849e80d3a00a303510028c0df400a3002b0028c015c00a3086f0028c1f6c00a300510048c07a4012303610286400a6000e002981be800a60046002981e1800a6092600298014802460006009184bb80246090a0091804a8024600f2009182968024604aa0091812d802460dbe0091802980bea00f3037d003cc00ac00f30057003cc1b7c00f30257017d401de06fa007781e1801de092600778129801de04a200778126801de09ae00778189801de0b3600778433801de00e600778296801de127e0077812a801de00a606de8039c0df400e7002b0039c015c00e70941036f4018e06fa006380198018e0fb60063802980bea000709430001c00240007032b0001c157c000702490001c1404000700070001c0df4000700230001c0f0c000704930001c16fc000700630001c00cc000700030039c0c5400e7050f0039c0c6400e707190039c0c7400e709450039c0d4c00e702fb0039c014c00e707c10039c1264020d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16b0016c0954005b00150016c0064005b025b0016c0ce4005b02fb0016c1f1c005b04590016c015c005b00590016c0c2c005b01c50016c0c34005b04b90016c0bac005b016f0016c20b4005b02990016c06c4005b08330016c104c005b05c30016c0184005b05bf0016c002c005b08ad02884007e1286001f81298007e049a001f82388007e0626001f826b8007e062a001f818c8007e0e32001f818e8007e0a46001f80118007e000e001f830b8007e0a26001f81288007e113a001f81e18007e0926001f80b08007e049e001f82968007e00ae001f80428007e01aa001f807b8007e05f6001f80198007e04be001f82888007e0016001f80028007e0052001f83a78007e0662001f800f800b60672) (ReplayFast.packedGroup 2 0x5580048015610ee005581ac801561026005581558015604be068a8016c250c005b02530016c0934005b00010016c11c4005b03130016c135c005b03150016c0c64005b07190016c0c74005b05230016c008c005b00070016c185c005b04ad0016c0f0c005b05130016c124c005b01610016c13f4005b05050016c007c005b))))
def a18 : List (Nat × Nat) := [(0,0x10006782f8120060010007c022007), (1,0x4001fc0f106781f80c005e010007c022007), (2,0x5540bf05c029c12e07f03c019e09002f014008c030017808804001f0080038014004), (14,0x80038419e09d), (15,0x8003f819e090030017806002000f8058020007), (20,0xce60fe07801f80a204f), (22,0x4001fc0cf05f02400c005e018008003e007), (40,0x23e0e005d02b015006f030013c07c02f010004401c007), (42,0x1d00ddc6c50a704b80fe07b03b81b80bc05002780bc01c007), (49,0x6e02800f805e029010004401c007), (57,0x155023e06e02800f805e020008803801a004), (59,0x5d003701780a002f010007c022007), (60,0x11f037014007c02f010004401c007), (72,0x230055010006402c008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d802b801f605f6007d8019801f60072007d812b801f602e6007d802c801f60046007d8242801f6044a007d811f801f603d6007d819a801f6066e007d82e8801f6088e007d81ac801f6065e007d80ec801f610be007d8227801f608c6007d842c801f60282007d80a9801f6032a06ae8036c250c00db01730036c124c00db00070036c0f0c00db00010036c058400db007b0036c00dc00db00570036c016400db00170036c160c00db00230036c163c00db07c70036c0ebc00db09270036c02e400db07cf0036c1fbc00db01950036c01b400fb0181003ec0e2c00fb039d003ec1f24130d006d800d801b61286006d8004801b601ee006d802b801b60786006d8249801b604a6006d8127801b605f6006d812b801b60072006d812d801b600d6006d8036801f60656007d8196801f600fa007f80ef801fe03a6007f8199801fe0e2a0358803ec0f4410b1006d800d801b60012006d84a1801b60786006d802b801b60dca006d807b801b601aa006d83a7801b60be6006d8236801b6103a006d842f801b606b2006d81a4801b60666006d8325801b60652006d8187801b60f0e006d83e2801b6073e006d8073821c200d700130035c250c00d700090035c121400d707630035c1d3c00d705550035c03ac00d7033501ac4016612860059800b801660b06005982ce8016602ce005980118016602fe005980b080166034e005982c580166114a0059821d801660b7e00598005801660bba005982f6801660bde0059817d80166063a00598019801660e320059818c80c5a006f0007001bc0004006f0161001bc01ec006f0017001bc094c006f0513001bc124c006f0173001bc14b4006f0015001bc00b4006f0037002cc060400b3039d002cc0f0400b305cf002cc074400b301d9002cc0ebc0e75003784a1800de02e600378249800de04a600378289800de0002003780b0800de00f600378003800de002e00378296800de002a00378016800de04ba0037812d800de003200378011800de07860037817d800de010e0037801b8016600b2006b8195801ae093e006b811c801ae090a006b82af801ae0a16006b8186801ae0be2006b844080d7200b30943002cc00dc00b3030b002cc05cc00b30493002cc094c00b30513002cc000400b30161002cc01ec00b30007002cc005c00b3052d002cc005400b3002d002cc096c00b30019002cc008c00b304b9002cc016400d703150035c0c6400d707190035c0c7400d704ad0035c148c00d702eb0035c0c3400d702990035c20cc0b85005984a180166000e005981e1801660002005980b08016600f60059800b801660926005982968016604b60059817d8016601f2005983a78016606620059801b8016606160059806b8016600b2006b80b9801ae04a6006b8289801ae002a006b8016801ae0032006b812a801ae02d6006b824a801ae0046006b825c801ae02ce006b80bf801ae09ae006b84be801ae0c12006b82e8801ae0b9e006b839d801ae06d2006b8035801b608da006d83fe801b6103a006d814c801b60352006d82fd801b606ba006d8256801b6061a006d838c801b60e3a006d844a801b60632006d817b801b605be006d827d801b6062e006d8182801b609aa006d8285801b60ab2006d8162801b6043a006d82cc801b6024a006d807881c6a00d709430035c12e400d7016f0035c170c00d701eb0035c07e400d7030d0035c156400d7035d0035c087c00d7082d0035c01840b75003784a1800de000e003781e1800de0002003780b0800de00f60037800b800de092600378296800de04b60037817d800de01f20037806b800de02e600378129800de0a260037800a800de005a0037800c800de0b0600378011800de0b1e003783e3800de075e00378493800de003a003784be800de0f9e003783f7800de067a0037818a800de0a1e00378416800de06320037822b800de0e3200378256800de05d600378124800de0abe00378314800de0b8600378195800de0ac600378187800de0f8a0037840e800de01ce072a8016c250c005b05830016c1674005b01670016c008c005b01a70016c162c005b08a50016c10ec005b073f0016c1774005b097d0016c17bc005b03150016c0c74005b0719018c4005e0012001780b38005e0046001780678005e06a6001784bb8005e114a075a8000c250c000300230000c001c000303c30000c094c000305130000c124c0003024d0000c0004002f0471000bc0c4c002f04d7000bc0c54002f0319000bc1c64002f04ad000bc00b4002f058d000bc1ebc002f0771000bc043c002f01a9000bc1dcc002f0505000bc140c002f0037000bc005c00d7006d0035c129c00d7030b0035c1f1c00d7001d0035c0ce400d7033b0035c0f5400d704f10035c01ac0de9006d84a1801b6002e006d8003801b6006e006d8129801b6049a006d8238801b60626006d826b801b60046006d81e1801b60a26006d8249801b6092a006d802b801b600d6006d81b0801b60dea006d8287801b6087e006d81ea801b60b7e006d827e801b60672006d8064801b60f8e01c08016c094c005b024d0016c0004005b04710016c0c4c005b04d70016c0c54005b03190016c1c64005b04ad0016c008c005b002d0036c02c400db01c703ce400b60026002d84a1800b60012002d8129800b6049a002d8000800b608e2002d8189800b609ae002d818a800b60632002d838c800b6063a002d8291800b60046002d8003800b60c2e002d8256800b60786002d8289800b60926002d80b0800b6005a006d821e801b6087e006d81c5801b60c22006d8288801b60016006d80e0801b60b86006d83af801b60392006d8242801b60f8e006d800e801b60492006d819b801b60672006d8280801b6002a006d8296801b600ae006d8042801b601ee006d8276801b60e0e006d802a801b600fa006d8036801fe04ae007f801c801fe10b2007f81ac801fe051a007f807780baa00db00090036c015c00db02530036c1f9c00db068b0036c09c400db02ab0036c041c00db03590036c038408f5) (ReplayFast.packedGroup 3 0x8f50043c0c7c010f05210043c0a34010f026f0043c205c06b9008180048020600da0081801b8020601ee0081806a80206010a0081802b80206000e008180008020602c20081803d80206002e00818011802060786008182498020604a6008181278020609fa0081817d802060dca0081801c8020604be0081803e8020600fe0081824f802060472008183ad802060a16008181ac802060be20081815681f5a00ff0943003fc1b9400ff0023003fc1d3c00ff046d003fc1ff400ff081d003fc101c00ff0331003fc0aac00ff0887003fc0d2c00ff030d003fc148c00ff05f1003fc205c00ff07d7003fc1ba400ff03e5003fc09dc04e5007d8009801f61286007d8004801f60786007d800b801f60926))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c3001bc124c006f0173001bc00dc00b30057002cc021400b300f7002cc016400db006d0040c0204010f01810043c10f4010f043f0043c0e2c010f039d0043c0f04010f05cf0043c07e4010f04850043c170c010f01eb0043c0764010f08e90043c1fdc010f07070043c0c34010f066d0043c0c84010f05230043c058c010f00ff0043c2164010f) (ReplayFast.packedGroup 1 0x1bc250c006f0007001bc0004006f0161001bc01ec006f0017001bc160c006f059d001bc008c006f))))
def a19 : List (Nat × Nat) := [(0,0x80033c17c090030008003e007), (11,0x1fc0cf04881bc0c002f), (22,0x2d404001fc0f1067827812206e030017803000e), (27,0x80033c17c06002f008003e007), (53,0x2fc0fe07e03c00e006e033017809e01f), (62,0x23e10007f038019e09103801800bc03601800bc03e007), (63,0x5f82e014e097038019e07f03881b80cc06002f011807c030017808801c00a)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd5000ac03dc002b02b7000ac02e4002b05ed000ac13f4002b02fb000ac01f4002b0039000ac00cc002b025f000ac01fc03d9000384a18000e006e000380008000e07fe000380118000e000e000381e18000e0926000380408000e00320003827e8000e002a000380158000e00ae0003807b8000e05f60003812b8000e04b60003800f8000e00f2000380468000e0322000383f88000e010e0002800cc250c0033037d000cc0e2c003303c1000cc06d40033061f00e040056128600158003800560926001582968005604b60015800c80056002a0053812a8014e092a005380408014e06160053801b8014e0002005380118014e0786005380bf8014e04a6005382898014e04a20053817d8014e00a6008b80458023e011a008f844e8023e0372008f81dc8023e004e008f80e28023e063206228046c250c011b06df0046c0bf4011b00950046c148c011b05c301864022e1286008b80038022e0786008b801b8022e0926008b82968022e04b6008b817d8022e0032008b800a8022e04aa008b824a8022e0102008b80008022e07fe008b80118022e04a6008b82898022e04a2008b82c48022e0fe2008b804580236000601c48045c250c011700f90045c014c0117030b0045c05fc011700870045c2274011701b90045c188c011703b90045c009c0631008784a18021e0616008782808021e0dbe008780468021e011e0087817e8021e020e008782918021e0e3a008781868021e0772008782af8021e0c96071a8040c250c010300370040c0004010304010040c0ffc010300230040c001c010303c30040c163c010305850040c1f1c0103001d0040c1f3c010306c90040c1fbc010302dd0040c01b4010300590040c03dc010300810043c10f4010f037d0043c0f04010f01cb0043c01ac010f07f3024240206128600818003802060002008183e380206003a0081802c8020601ee0081802b8020607fe00818200802060b1e00818364802060b0a0081816e8020600da008183f780206006e00818011802060786008182498020605f60081801c8020604b60081803580206003e0081804a801e200b30495002c401b61286006d82c5801b60f3e006d84b58234200b30253002cc144c00b30493002cc14b400b30015002cc25f400b3033d002cc0c5400b306d3002cc0c6400b30505002cc0ee40a0500378004800de128600378011800de000e00378067800de06a6003784bb800de002e00378195800de066600378001800de0c2e04b48000c250c0003001b0000c008c000300070000c0f0c000302530000c144c000301610000c0004006f0167001bc160c006f007b001bc005c006f0037002cc066c00b3035b002cc259400b300b1002cc0cac00b3055f002cc092400b3030d002cc129c00b307c7002cc229400b303af002cc249c00b304ad002cc121400b307cf002cc1fbc00b30719002cc0f0400b3032d002cc0c4400b30319002cc100c00b30315002cc0c1400b3097d002cc203400b3039f002cc0f440e5d) (ReplayFast.packedGroup 0 0x2b0057000ac0214002b))
def a20 : List (Nat × Nat) := [(0,0x40019e0be030008003e007), (1,0x10007f033c12006002f008003e007), (10,0x11f08003f819e0c905702b015009104481b80c005e01f00bc04402000f8038014007), (12,0x38019e0bf048018006202f), (27,0x10007f033c0de06002f008003e007), (44,0x11e05f827013005e017808003e007), (54,0x2000f106e836419e0b0), (70,0x2200f0070018009e030010004401c008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1254 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1254 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1254 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1254 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1254 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1254 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1254 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1254 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1254 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1254 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1254 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1254 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1254 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1254 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1254 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1254 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1254 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1254 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1254 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1254 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1254 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1254 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1254 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1254 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1254 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1254 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1254 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1254 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1254 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1254 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1254 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1254 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1254 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1254 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1254 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1254 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1254 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1254 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1254 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1254 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1254 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1254 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1254 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1254 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1254 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 54, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1254 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<2934) : outRef i%2≠0 → outRef i/2<1254 ∧ newAt (outRef i/2)=i := by
  by_cases he0_23 : i<1472
  · by_cases he0_11 : i<704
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
      · by_cases he5_8 : i<512
        · by_cases he5_6 : i<384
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
        · by_cases he8_9 : i<576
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
    · by_cases he11_17 : i<1088
      · by_cases he11_14 : i<896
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
        · by_cases he14_15 : i<960
          · have h := routePg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
      · by_cases he17_20 : i<1280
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
        · by_cases he20_21 : i<1344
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
  · by_cases he23_34 : i<2176
    · by_cases he23_28 : i<1792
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
          · by_cases he26_27 : i<1728
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
      · by_cases he28_31 : i<1984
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
    · by_cases he34_40 : i<2560
      · by_cases he34_37 : i<2368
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
      · by_cases he40_43 : i<2752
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<2934 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<2934 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<2934 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<2934 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<2934 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<2934 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<2934 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<2934 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<2934 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<2934 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<2934 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<2934 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<2934 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<2934 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<2934 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<2934 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<2934 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<2934 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<2934 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 38, newAt (1216+i.val)<2934 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1254) : newAt i<2934 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_10 : i<640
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
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
  · by_cases he10_15 : i<960
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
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
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
