import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xd283560d4127308e4286264098c262c8d408a822906341d0241c902073090149f431d162832e15b02ba0ad82fc09e866309d865f197827407d822216a41c116945a406f406a078829807b01e60de02700dc436f00bc0300bec2f40bcc2f20970258095c006089021b0868219068419f else 0x1f94cf41fd07e633d87f1367ccf31c347181c30c9a1c54714367463918c8c5c18e0631316863735e4c5912dcc9212c4ce612b04ae322d2850d903823070384307d2cb49d028e0a34c740a24c6d07601d43064c17074cc14304d2f04bad2d24ad52a84a112b41914978193864c1645280) else (if page < 3 then 0x4bdd2ed4b7d2d54b212b84aad28734c0ac72b0cac02afcd3b2a78a992a6caaa3424a9c2aacd0b2aa0d062aa4d084c0127626b89af27dcca1327ca003278e6424c096c25ac96f3184c6025b4c5f39253034bd92f14bb12de4b512c74add2aa4a61286349c82120b08232088d8f1fa0cf1 else (if page < 4 then 0x3ed0fdd3e9c2413e1cf533d493144c4d3114c393064be92f54b892bb4ab928a2fe4bf82fd8bf54c493104c352f94b852ba4ab52892f78bdd2f70bdb36ccdb42f20bcd368cbc92f30da22f38da539a530c3620b6c2da4b772de4b782ca0b623600b612d8cd7f2d94d823940b154c2d304 else 0x45f52563adceb33ad525c4515144450ce603958e54446d1194940e0b3800dbd43590d943551fa34c903340c91f1335cd2334691b73478fd3462cbb62ef0b504218b072c1916b29aca6627a09e53f2495a43c87a81ebc7ac1ea86e41968fc2428c61c1860f6641e8454115445b1160fb7))) else (if page < 7 then (if page < 6 then 0xebc17b05e0171049010d03111af3048f443d00f303c48f0c3bc4ecd3a18e7739a8e5b3948e163730d6134f4c072f3cb7e2c58ae92b68aad280c99624388ea20e87f81c6466d16d04ba0e243050a44231077cf3a3cdcf363cd51ad3c9cf253c3cf0e4659198497cf063c0cf003c04eec else 0x26ac9a52674952253c94b2524943250093324b4926247c8ca231c8c222f08a72270894221c86d1e607941e307871dc87571d207361b086ac1a7c6951a3868719e0610183460518005c716f0563158055c155c542149c51b144044e112c446110843c10d441610143fc0fc03e40f3c3c0) else (if page < 8 then 0x13984d60a2027b09bc26c097c1c406cc1a8069819e03300b002b41a9032d34b4d213474d08f133be4ef53b6ced53a5ce943a40e3938dce3338b0cd43340ccd332ccc532f8bac2e84b9c2e54b822d14b382cccb202c68afc2bd8a542944a4d2920a4328eca252864a1027649d1272c9c8 else (if page < 9 then 0x3ea4f613d54f5b3b48ed12654c7e264cc7c3994e63242890b30b4e4b38bce2838988b839a08b739308b6389ce2519b066931ec66b368066a3678c7930b05b135e8c281564548369054636040010c0cc9c0c04c7108fc23008bcc5d3068c18057814432741433178c51222c86f2194864 else 0x33e91a8016c3480c5c8f0315cac52228c5339392003dcd0e102c512c45983864394162037838503b017c0320a6d05348ef2090828009cc2b07942992fc0d0733c8c8e487512a44a110a46f91bd44211bc494524f4949072485d213484506448592124840f4d48511e44714fc43ee0fac)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x29fd33e2820a814cf495e4cf096027ad33b4ce53384cdd3344ccd3294ca13224c6d3153c5cf08383ccdc3374bbf2c389ed389134100a003847b8ce00140c3e00284c31db035108342b10d5005933f049d0108bee41d8ab740440450c582da11f43550150040205005233b12192b108d2 else 0x28009f02780960254091024008f007c01025f48f623d48f823c8657195059916705970b9c2090820203081424a0658c0a3044bd12b2cda8369c82e3a08e833bbc36e1bb061f188438d1354e8a3b3cece3b40e1c3984e1a3918f3e4d38d6c30fcc4f3100c872d4d3402c78b552ef533f) else (if page < 13 then 0x11f849f12a10da46190e84605182459c7cd38288193404eaf44f8ebf40d08062130f343ca429f2068a942a4caa4207118f37d47b02a6913f34902b20a5cc6b0c808262a3c23208cc6dd1b8c6dc4758ce40e0ce440b18d7d0c9521c3860d0e2a847530aa407b003885000344d2132400b else (if page < 14 then 0x3b150ce43a9169466cbc32d787dc38510ef45a919e46b923e48fd262490126331dcb142c40b132d5c6302a20a892a387d52a150b942f102142d914b42450cc4091176453526c49b518c49050d1499080d27d04a327cc9f118b09681288969258c9612598e123c24f2f2f00e133b184a5 else 0x1210ab127bc0480d5c80c36f080730182940c3cf4312d82c01c00ac63cf07ad29a832b03750941bf47021c14be82df1092445116e425526b409cacf2b38ad844cc6f21be483220cc839443912d40a114a4524b5930148352b40b742f8916844d50bd44d9189423901e408d0e743a4e10))) else (if page < 17 then (if page < 16 then 0x408062430f4c4d3de01ae343cda9203ce2300b049812580492f1cd020aa80471c3d1f22ad0f4a36e50ca0a6c64f2a542be2f6003d2fcc3531bdc7162c20d2d0a811533f651f40aac6ff2aece4a2a58ac2325913d2ad46713f54f2025c86fc2061039201446b184cdd00ab0f2b3854ab6 else 0x15a464300c86f50cc49fe020c63f31087082f5c3460d0d0b531541fb4d1835a0d983283e6c478486cc4135ed21a0b2831b23450012fb134d35dc6351888bd41fc06412a9cd870cec1c807181ed07bc03334bc8120d7c1d912e4b5b06b49e601cd06a3de8e9e316c082202c80a20101db) else (if page < 18 then 0x3cece41309110b38202c31c24e5f2a440a5387c0813ec4e0d2d70bc22a08e0733b42d90994d251fac2170c4c34f2a604b445f8f7402a0ce53c7c0462a7c45630f0c720dcc35e3f5896421ec2cb141c1b60dd12184d245041c280361d680a62a5c7863b0003a1b9c22625c481b35acee1 else (if page < 19 then 0x2078d00341515403c11a31eb8ff729c8ca3116867c11784c60f590350e284bc01c10053a803d52188861402d1fe45391ff49088de3d2501044791881ad86e634847c54050ce22a0c0662a30a8b3824800437c49721146fe381406e12cc495467d161243c37c2104a874854df439644c4 else 0x13514324bfa3664ffe33e515511b4bc54530ce7207470e2b9c6f41c106ef38ed00044bccda30a8cb83c84cd32081099)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1c153540224a364d513544d51354208435c0d886ea0d800702b413544d50f2c4d513540d0135413c86fa2a6c7032b180531c9d35407813542ab0831207c0462de9354154c2c62a588144d500682038d0d1c9471728ac37f34283814d511584d50d1d4d5049d1ca072300004891230724 else 0x4d5135433c13544d5004d48713544d50aa833093544d51354209d35448613544d513544d510e04d513544d500ef4d513544d513544d513544d513544d503681c20ac43394c052ae93542848a464d50ac81c1c70a2b0d3544d511223da8cc331d4aa60c546e91ba08171734a113c2d354) else (if page < 3 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d50c734d513544d513544d513543175354335d35401013542b453544d508304d513544d513544d513544d5135431653543c213544d5135439253543cb8ab74d50a504d50aaf3cbd354 else (if page < 4 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354))) else (if page < 7 then (if page < 6 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d5135418fd3544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513541bf93544d513544d513544d513544d513544d513544d513544d50be14d513544d513544d513544d513544d513544d513544d506e1) else (if page < 8 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else (if page < 9 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d5135446ad3544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513541f853544d513544d513544d513544d513544d50acd4d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513543bad3544d51354) else (if page < 13 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else (if page < 14 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513543c493544d513544d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d50da34d513544d513544d513544d513544d513544d513544d51354))) else (if page < 17 then (if page < 16 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d505c74d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354) else (if page < 18 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else (if page < 19 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x12e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2b086ca815406a01700b00560220056b01780ac017ac07602f015eb01780b4057d80bc05a02b9402a00d003801800a404c024d202901380279014809c01326053019806c028013808800d9c05e027003e701b80bc04f9c05e029013de029013801f701780a404f1f088c7813c03e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747013805c01e008003a01a00a47013805c01e008003a01a00647013805c01e008003a0140065d01e807401b6c07601b005db01d807c0376c03a01b005db00f8074037d807c03a01bf807403600b8c02600b0038010006402c008b201900b8026b80dc03e017ae01f00b801eb80dc032017ae01f00c805fe01900b801e2809402a00d0030015009001220090018008002200e00600222009002800c004001100700322009002800c004001100700222009002800c00400110060022780bc03e00f9e02f007802e780bc02200fbc03e011007c3011804c016004001a00a00243011804c016007001a00a0024d016807401b3405a011006cd00e804401b6807402200d9a01d006802ed0088034017d0088034017080440120050018004801800924052019004c9014804401324032011004d2019008802648044012007c8044012007,0xfad0f490ee50e810e6b0e070dd90dab0d7d0d500cec0cbe0c910c2d0bff0bd10ba30b760b490b330acf0a6b0a0709a3093f08db08ad087f0851082307f507c8079c0738070a06dc06ae06800652062605c2055e04fa04960432040403d603a8037b031702b302850257022901fc01ce01a10175011100e300b50087005a002c0000) else (0xbe05b027807ff817c0b604ffe06102f807f0817c09e01ffe06102f813f0817c0b601ffe06102f816f0817c0b604ffa05d0268077e81840ba01dc205d0268077e81840ba04dfa05d02d8077081740b601dfa06102e816fc81840b2019c20590248067c81840b2049f205902b8066c815c092019f205902b8127081640ae019f206102c815f081640ae049e20610288047881840a204dc20510278047881840a204fa204f02480468813c09a011c205102781369e111a701b80bc050027812808c00ecf027811c01f9e04f025811f3c0a204f007e7814409e047a584ae9610dd604f025802ed813c09600bd605b027812e7813409600bd604f026812f1c09e047003e3812408e007c7033812408f8e057024811e7812408e007ce04f024811eb813c092047a084ee82137a084b68211fa08476821119d847e740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006a740ba03d00f807803b015006a6c0b603b00f8070037013005a5e111,0xbc40b960b680b3a0b0c0ade0ab00a820a540a2609f809ca099c096e0940091208e408b60888085a082c07fe07d007a207740746071806ea06bc068e06600632061c05b80589055a052b04fc04e604d004a204740446041803ea03bb038c035d032e030002d202a4028e02780262024c02360220020a01a6014200de007a00160000)) else (if page < 3 then (0x2e2141b884dee212fb884b6e2129b8847ee211db88446e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3881b40d2051fe06f02780bf7819c09e02fde06b02780bff81bc0d602ffe06f035813f881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04fe206f03580bf881bc0d604fb6852eda10db603b00e006d035019009802cb603b00f806d035019009802ce206d02680b7e81c40da04dfa06d0358137881b40d602de206d0358137e81c40da06bb403a00f00690330190090028f206902480a7881a4092029f207103480a7c81c40d2049f20690338127881a40ce029e20690338127c81c40d2067b0853ec2141b084eec2137b084bec212db084a6c211fb08476c2119b08446c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc0580280082c00e004001840b805802800830817c0ba059fe05f027807ff817c0ae04f,0xc460c300c1a0c040bee0bd80bc20bac0b960b320ace0a6a0a0609a209740946091808ea08bc088e08600832080407d607a8077a074c0736072006bc0658062a05fc05ce05a00572054404e004b204840456042803fa03cc039e0370035a0344032e0318030202ec02d602c002aa0294027e021a01b6015200ee008a005c002e0000) else (if page < 4 then (0x33c12208f045d6827412208dad0488234117940aa04d023811808b005548264122089a9048822410f32091044821efe17dbf85e6fe171bf8586fe14fbf8506fe13bbf84befe11fbf8476fe111bf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85e6fa171be8586fa141be84befa11fbe8476fa111be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfa0750368177e81ec0da05df606b02d80eff81ec0d603bfe07b035816fe81ec0b603bfa07b03580efe81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2161bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01a00b0038f207502c80e7c81d40d2039f207702c80e6ec0f603f01dc0e406602b00dbf81dc0ae037fe077033815fc81dc0ae037f207703380dfc81dc0ce057fe07903b80dff81e40ee057fe07903b819fe81e40ea035b88586e214f,0xc260bf70bc80b990b430b140ae50ab60aa00a8a0a740a5e0a480a320a1c0a0609f009da09c4096008fc08980834081e080807f207dc07c607b0079a0784072006bc065805f405c60598056a053c050e04e004b204840456042803fa03e40380031c02b8028a025c022e01ca019c016e0140011200e400b60088005a002c00160000) else (0x3fc1f20f705bff83e41ee0e78003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee0760340160070ff07883bc1d7fa0f107682b7f41da0eb056f883b41d60adfa07703b01d60ca05501abe01e00e90730390190068f807483981c80c805401a3e41e20e9054f883a41ce0a9f907883a41cf0007083781b80d80680183841bc0dc06c0340140060e006f83681ac0ce04f017bfc1be0cf04fff83841be09fe106f833c13ffe0e106f833fc01a20ce0660320120050f1068833c123c20d10678247c41c20d1067f703781a00cf065023809dbe0d1067813f4419e0c7027ef834419e0c7d1067832c09fd60cf065822ffc1f60bf05ddf02f01760b20550268075f40be05e02ec1640aa01d7b02f81700b7053025806dee0bf05b825fd01780b805a82c8128034f405e02e016a0a404a00d2ec16e0b5059f702f81600af055023805ddc0be05802bc14c08e0177602f01600ad0550290059d80bc05802b415408c0167582b415608be805c02c01520a604400a2d415a0a9052df028013e09a04b023803dbc0be050027c13408e00f6f02f814009f04b023803dbc0be04f826812c08e00f6e02f014009d04a0230039b40ba04e026c12408a00d5d827c13608bbb04f8274137b00b8050026412c09400c6c02e014009904a02200316e09f04b821edc13e09904bd8028012208e0460220021a00b004882381180880086802c01400910470230021a00b0050024411c08800867827c11e08b,0x10ca109b106c10150fbf0f680f390f0a0edb0eac0e560e000daa0d7b0d4c0d1d0cc60c700c1a0beb0bbc0b8d0b5e0b080ad90aaa0a7b0a2509f609c709980969093a090b08b5085f080907da0784072e06ff06a9065305fd05a70578052204f3049d044703f1039b034502ef02c00291023b01e501b60187013100db0085002f0000)))) else (if page < 7 then (if page < 6 then (0x6a82601200180087f03540fc005fc06a81f000bf00d503c00175415c02e002ea82a0050005d5048004000bc706371c08d01040ff81fff40fbf607bf903cfb81dfc40e3de06fed036f581afa40d3ce067e1030ef817f540aba2051bf01fdd80eee40736a035b3019d880c6bc05f5a02dab015d3809e9404b420219f00fce80766c0372e01791008c7803e3401b1600b89004c3801e000ff07d03d81dc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83ec1ee0bf8003f41f40f406e02f00f90007e83d01d80dc05e01f3f81f80fb079036817407afc07d83c81d40da05d01ebfc1f60eb05dff83f41f60bbff07e83ec1d70007c83d81e80e806c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d01d00d805c01e3f81ee0f2073035816c076,0x9c309870958092908fa08cb089c086d08570841082b0816080107ec07d707c207ad07980783076e07590744072f071a070506f006db06c606b1069c06870672065d06480633061e060905f405df05ca05b505a0058b05760561054c0537052204cb0474041d03c70398034102ea0294023e020f01e001b1015a010300ad00560000) else (0x1aa0ba05600e8059aa0b605600d8059aa0ae05600b8059fc0d505401f8051f80d505401f0051f00d505401e0051aa0a803980a3c01aa0a803800a3541500650146a833815004e0146a82e815003a0146a82d81500360146a82b815002e0147f03540fc023fc06a81f0047f00d503c008fc01aa070011ea833809c023d505d00e8047aa0b601b008f5415c02e011ea82a0050023fc06a82780f801ef806a82780f001ef006a82780e001ed504f019403daa0ce04f013803daa0ae04f00b803daa0ac04f00b003daa09e011807b5413806500e6a82e813803a00e6a82b813802e00e6a82b013802c00e6a82a013802800e6a827004601cd504f027003c01cfe06a82600fc018fc06a82600f8018f006a82600e0018d504c0194031aa09e04c0078031aa09c04c0070031fc0d503f004ff01aa07c009fc03540f0013f006a81c0027aa0ce027004f5415c02e009ea82b0058013d505400a0027fc0d504801f8021f80d504801f0021f00d504801e0021aa0900398043c01aa0900380043541200650086a82e812003a0086a82b812002e0086a82b012002c0086a82a01200280086a8240046010d504f024003c010d504e0240038010,0xda10d650d290ced0cb10c750c390c0a0bce0b9f0b630b270aeb0aaf0a800a510a2209f309c4099509660937090808cc08900854082507e907ad07710742071306d7069b065f062305f405b8057c0540050404d50499045d042e03ff03d003a103720343031402e502a9026d0231020201c60197015b011f00e300a70078003c0000)) else (if page < 8 then (0xd804ea0139602b005cb00d802eb007802f600f005cb006802e3805c00f7007801e3802400f3802400fe009003d400ba0059002d801e6005e046efd886b1d6069dcbc64bfe07e03540fc07cfe07c03540fc078fc07c03540f8078fe06a81f80e7f00d503c01cff01e00d503e01c3e01e00d503c01c3c01aa0730387f03540fc065fc06a81f00cbf00d503c0197c01aa070032ff035419c07e0277e035419c07c0277c035419c0780276a83380e604ef006a83380e004ed5067019409dfc0d505d01f8075aa0ba03980ebc01aa0ba03800eb5417406501d6a833817404e01d7f035416c07e01b78035416c07001b6a82d80ca036d506702d809c036d505d02d8074036fe06a82d00fc034f006a82d00e0034fe06a82b80fc02efc06a82b80f802ef806a82b80f002ed505701cc05de00d505701c005daa0ae03280bb5419c0ae02700bb541740ae01d00bb5416c0ae01b00bbf01aa0ac03e00b3541580730167803541580700166a82b00ca02c,0xb600b4e0b3c0b1b0afa0ada0abb0a9a0a790a5a0a390a1909fb09e909d809c709b609a4098c0974095c0944090808cc08900861083207f607ba078b075c072d06fe06cf06930657061b05ec05b005810545051604da04ab046f043303f703c8038c0350031402d8029c0260022401f501b9018a014e011200d6009a006b002f0000) else (if page < 9 then (0x13608d045e3823c10f2e089043c5821fb81cfa81cfd81ac057ec0d604bda06b015ed035812fd81b40d7bc0da06bce047013e9033809f4819c08fdc0d2067ea065da065d2065d6023e606bce023d6067ca023d6065ce065f605b00ddb025806fd816c0977c0b601bf605f02ddd02d806fd81740b7740b604bee057023d902b805fb81640af640ae047e6013b6013e605bae013e6057b6057ba04d006ed02e81366812c01bb409a04ba503280d405a026012c015a4092009b2049004e902c81274812408f64092047ca0059a005ca04d92005ca0499a049cc0475808e7011ca023,0x6fd06db06b906970682066e065a0639061805f705d605b50594057305520531051004fc04e804d404c004ac049804840470045c04480427040603e503c403a3038203610340031f02fe02dd02bc02a802940280026c025802440223020201e101c0016901480127010600e500c400b0009c008800740060004c0039002600130000) else (0x6f02f813e000ff07d03b81bc0beaa804f017803c0092e05700f806002f011803a20090024811c060020008803a6c07301f00e006e026e2051024dc010007103701940612e05701b807c030017808f8e04f024ff037819f8e0e7067f3833c17c0b0057821f841bc0d50680283c00be00ed07503901980ac8003c41dc0e806802c37813c01f0007083781aa0a0f006d0358124070002c700c205b0100074034005be04f007ed035813801c002ff03681ac07e002f002000c205e02e014006002000880179c18e0be05802bc11c02eda06b033809c0059b01d807c03801b80c804d6004001840bc0580280082c008003081780b805001055400500180099c0ae04788024009e030010004401800888014006002000880380197e07f02000fe07a03b013c07dc7033813f8e057027dc01e008003e81c40dc0680278137f81f00f707903981adf60eb055f683ac157ee0e7053fb839c18fde0e7063f4839c14fd20e7063fb83a41cfde0e9073f5839f5412bea0d5dd06aec835754127e60d5db06aeb8357981ac0ce064031c10dca0d5d5066ea8326ac13608bab047822eac11a08b,0xcfb0cda0c900c510bfa0b960b4c0b2b0ae10a8a0a670a460a2309da099e098d094408fa08d9089c085307fc07db079f076306e60690065405fd05a6054f051d04fc0498044103dd03ba0397032602dd02bb0299027702550233021101ef01cd01ab01960181016c01570142012d0118010300ee00a50090007b0066004400220000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x31117e415c02ec445fbc440b405700d005d88015c02ec405f9bf45d105400a2fd174efc02a00517e8ba20ac0165f82e8dd02d4da82c0da62bfcae243cac242c46205c44204f3c377d3064b7d0b4fb483f81f807e03e76b07c01e37783800c1ac0d360ce02769d067013b2402e8075880168034bf00ac01671637683900c99c8c9355010c0060025540450028009c606771809d900a804f0260120044012008803c0090006a834014006002601232015009804801100480140060027f03e81ec0cc06402b0150044012c940ba04f00e803d2e03700f806002f013003b2015009804482180111c01e008003a0130064b80fe04f01f00c005e02a007554027807c01e004d8a0da06b01fc0be04fb0038010006102f017009e020008d540880140060029010007402200e0025f810007f039813c07dec0be05c02dc14c096b803c019e080038819409e030d1067823eaa05380dc05e02b814009e01f00d805c01c004e004001840bc050024811c060020008803a5806501e00c005a00cb002000fa06102f013c04001d008f802b810007103701b00a003e01800bc05400eaa804f008803c00955022009002800c004001d00c804401c004fe07002000fe07a03701840bc05c02c00f804155005e0110078013398330190071028813f4d03574e05c01e00cc06402000fa07903881b80a0030aa8023,0xf960f640f4c0f0d0ee80ed00e9e0e860e610e2f0e170dff0de70dcf0db70d9f0d870d6f0d580d410d2a0ceb0cc60ca10c6f0c4a0c250c000bdb0ba90b910b5f0b2d0b170b010a850a2e09bf0950091108ba0871082707c30784073806c7064705fd05b40550052e0494040a03c0034f02b8027901ec0155011600ca00b200180000) else (0x17703201500980480025b40c805402601200096903201500980480024ac0c805402601200092703201500980480024540c805402601200090d03201500980480024240c805402601200096d011004801400600243404401200500180092f07501e80dc06c03581280557107301d80dc068033811804d6107301d80dc068033811804d7f07301d80dc068033811804d1f07301d80dc068033811804d7f06d01e80bc05c02d81280356106d01e80bc05c02d81280356106b01d80bc05802b811802d7f06b01d80bc05802b811802d1f06b01d80bc05802b811802d6106601b00b805002681280197106401a00b005002481180116106401a00b005002481180111106401a00b005002481180111f06401a00b005002481180111f045012805401a00700300171f043011804c016007002000f0287be0ca063012808d0207be0c60237bc39f05f02f007c03cdd869a0b001848622383781b805e02e48422283781b805e02e6482fb05000826b12b41dc06e95e0ee0374d707b01dad2047003ad415fc13801cb5057f04c0062d30260031600aaa09204800480215f8aaa09200976a39f83c81e007203876a3a083c80e5da0e7e0f203974307901cba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019bb583f80fdcf8e2fb141b40d602d015b39833019004c02469c3398320091a701980c802601234e19cc19804cc9462105b00db25188f2502e816c03a01b64805b00db25188417403ac90621,0x111910cf1085103b0ff10fa70f5d0f130ec90e7f0e350dd10d6d0d090ca50c410bdd0b790b150ab10a4d09e90985092108bd085907f507910745071306c80697064b05ff05ce059c05770552052e04fc04ca04a50459042703db03a903770352030602d4028802560231021901da019b0169012a00f800c600ae006f004a00180000)) else (if page < 13 then (0x2100e804708084023c40620118002f81780b80580282020b9b9050de82e6fc173720b1c202100ff883841bc0d50680182c007d03081700b60500278083841aa0cf05f818009fe20ee076038419e0b00387e83b01c20d5056f4107803540e100070835419e091f003881b00c205e02e014009e02f01076b2e804001ec0ee030817c09e022ff07d03c41bc0cf05f01fba083f01aa07cb805b02780f005e02000f807401c00cb002000c205c02d814009e020ed617e07e83ec176080037016c09e02fe0617e07e83b01aa0ad032016c09e02fed617e07e83b01aa0bc039813c05fdacdde16007e83b01aa0ad02e014009e020fd07603ac1aa0bbdde0d5067827c122060e106a833c13e09a047007bb585f81fa0ec06a82b40ce04f017c001fa0ec06a82b78e0cf027c700b802000e804c0191002800bc0400110070033c81aa0cf027013409774023c09e02f008804001a00b003ac007103081780b805001076b32403ac15a09f04580fc05f2e09502a80dc06a01780b004c02200880380152e09502a80dc06a01800bc0580260110038015aa0ab04e822c039b809d04d025011801cd505e028013a08b00e71c1e40d5067832ef814409f3c09600fe80717035019a3805b02580f004001d00676b3a11c0c1e20e907201fc0ee06402bc780bc03e010007c02c00eddc6c506d035ba11c0c1c806a0330193a01c5c0e206f027f4038b81bc09e02fee06f02f81600af050027c11c02e00f4001c40dc05002480c00520200088033901a80cc06402a01300900220027203501980c8022009002800c0048681c80d4066032008b901680ac05401100480140060025b40e405a02b01500251503901680ac0540096402a0130090022009002800c004,0x13be139e137d135c131212fc12e712d212bd12a81287123e11da1191113b10ff10cd109010130fa00f4a0f180e9c0e380db80d380cc50c380bfc0bb00b5a0ae70aaa0a870a3d09e6099d092a08d3086d07d5073d070106b8066f0632061105f005be056704e70490045e041203d303940317029a022b01bc0172010300b9006f0000) else (if page < 14 then (0x102079038df82bc13f7e0a1bf058df82f7f80fc077fc07e037fe03f00fc081fc0c301050c041630105ec0417f010788386020f9070c041f20f18083f41c30107e83c73c19604f025df01f808003e81e80f206c01af901c80d6f00f804001f40f207602c00d7c80e406fe4072019fc06e02ffc07602ffe03f017fe02f00ff101880bef415a09dbd05d82768413a091a104f8276fc1760afe105082678414209fe10508247fc17e0b7ff05f82be020ff07cc041fe0fdff05f82ee020ff070ff82fc13f0107f83c68008001f00f00700300107d01e80b710168047d01d80b7880c405bc80a4033c80dc053880a4023e4072029c405e029c405a029e2031014c081e40c30207d03cc081fc0fbf407a03b8103e8186040fa071c405e011,0x8d508b30891087c086708520831081007ef07cd07b707a1078b07750752072f070c06e906c606970633061205ae058d056c054c052c050b04eb04ca04a8048604640442042003fe03dc03ba0398037603530330030e02eb02c902a6024f022e020e01ee01cd01ad018d016d014c012c010c00eb00c900a700850064004200200000) else (0x2000fe079028009e03001680740237007801fc0e206702801240617003f81c40a004f02680c005b55025c11e037017806002f010007c01c0049701fc0dc03001780a801dfc08003f81e80dc05e01f00f00700300105f81fc07f03d01d80dc05efe04001fc0f206e02f00f807803701800832402e816c03fcc035817009e04d02500b4040011007003220050016807402200eed60fe07c0206e00f004001fc0e206c02780463809c02e00ec04001f00e8033c010007d03d01c40dc06b02e014006001db801e40e206e036019c061fe0fa07b03b81bc07ee106782f813e096047007bb81ce0be05782a411c02e8002f00f8078038018008003e01a00747007602000e806800b720b704cfa02d00efa03b00efd01e80760407b02039b90548267e41720a9f905c82d7e41720998083f41f3620ad048fa031e406302031f105882b6100f80770808403b880879010c08086c415e0a9b105782b6c415e091bf05b82bfc41620affc0760378101ffe021fc063f80e7f01ede82c6f41760adfd05e8277f417a0adfd05e82ee8413e099a104c82468413e091b1050de8286040e2061,0xcf20c810c1d0bb90b2c0ad50a4b09f4096a093808ae0864083207ce076a06e00689064005ea0594051704cd04ab048b046b044a0435042003fe03dc03ba0398037503530340032d031802f602d602b502a2028f027a02580236021401f201d001b0019b018801750162014f013a011800f600d400b20090006e004c003700220000)))) else (if page < 17 then (if page < 16 then (0x1bc0cf05f027c134091b001840ae04f02680740339cc1b4057026012339835419c0c802471c19e0879704400fe05002780bc040011007001fa01c5c0fe06f027df01f808003e81cc0d805ce060fc07903c01c808003081780a004f02680c0041da8e060f20720192bf04b823c09203700c005e02000f80380140090024001c40ba04f02680bc040011cf03881840b804f02680b4040011afc11e049017807c03b01b808003e00e0025f81fc08003f81b80bc05b01df4238183900e206f032013e000e206c027813405e0200088032bf058413c092037017806002f010007c01c004b002000c205e02e014003bde0d1067f030b803f81e00e404001c40d8064028013c061ac0b604c025c124086e0617e07f03e01e40e403f81e80e406a032017bf81be0da06b033813d1004801c40a00200088038019fc08003f81e80dc05e02e016c09403e00d5f81fc08003f81e80bc04f017ce01f40c205c02d814009e02000e80680197c07e01f40f4071036017007955022005002780c00400110060012fc0fe04001fc0f206702f00fbf80fe07a03881b80bc02f013003ac007f030813c09a02000edf01f808003e81cc0b801dc4010107a02c8128034bf05c01fc0f004001fc0e206e036019c0bc0509e02f017007602000f807401c00c8003c41dc0e806802bef01600ad0550290119fe0fa07c03c81e20e606f035819f10027813405e0200088033b583f80ec06e030813c09a02f00edc01e007903881b80ce05001876b2fc02e40e2069033f6b0bf03f80ec06e030813c05fd042e00f207802000e406e0340140061aa056026fe83ac1c20d5056f4238185c01e00e404001c40d8064028013c061dc0de06a82c014009c04700b803c01cf1067828012208e04674107883541780ad03e4b819e04f02580f806002f0154e81d80d505d016c04601db001c40c205c02d814009e020f10708354123e007103601840b805b028013c05e020b0055506a8240021aa0c7050026410e018dde0ee07403541a007003201822005002780bc0400110067e83e81e80ec06e01f3b583d81d00d50408186e007f038819409e030,0x182d17e4178d174e170f16ec166e162f15d8153114f2144b13e8137812eb1287122e11be112410cd10ab10110fc80f2e0ee50e810df70d930d090ca50c320bce0b5e0b070ab00a6409cc095c091208c908590802078f072b06df067905f905d7059b05010484043b03ef038b033402d002a1022401e5019c013600df0096004a0000) else (0xddc69b009c001fc0bc05b02780f007602f015006ac20ca04001c80e206e02f01680a8050027811805e022007002800974023c09e02f016c09e02f011008003b74023c09e02f00ec04401d0075c01e008003e81c40dc050016dc021a08003a81c80dc06d035019c0c8054028013006802f01600123c05e02780bc04001f00d6ee06a8130091f808003f81f40e605e02e00f803b7c07e02000fa06502e00f2e208003701840ae050027813404000ef003881b80d806102b814009e04d01800bc04000ed505d828013e09dc2051024f8033c19007103701a00c205802781240600200046c4339cb815c06e01d80bc05a00ea701b80d205e027812809200e8f015c07c02000f806401d9809c0480234115bb81aa09e04801780b605002780bc04001f00e8064023bb01abbb81aa0c802601230817c0afbb8d8a0d58e01840b603b00e80325c03e017808c02200ee060f2011c001e20eb06802f815e08ebf03f80fe07a038817809e03ee80703ddc6b102b58010006102b814009e0199c040017007c03c01a80c004001d00d0066f80fc04001f40d605c02580f2f815c03f3a01f00f007602300d74238183900e206f03200bef008003c81d80ca058b081b80bc057028013c09403e010007c01d6106782000e407103701780ae054028008003e0078f017806e02000f801e20090038818406002000880380110007103281840400110070022c20ca04001c80e206e02f01680a8050027811806002200700280097004001c40dc0650285c410007f03701840bc05702800f80415c08003d81c40dc06b02800f805e00eae047003dc01000710328184023c0c2fc0fe07c03c81d40e404001fc0c805e02780f806f1f057013c07c03001780a8040011007001fb01d60bb05802b411802cb4c09c043807c036004dc05e028013a09a04a71c1ce087fe07801f80e1c702b8126aa05380dc06b02f015c0a004f01780ac009bb41fc0f207803901c007203801780b005001f00f00700300107002000c205e02c014007c03c01c00c004155029c0f003881840bc05c027813408c02f01071c0ae007,0x17e417bf1742166915e91583151f144613ef13bd134d12f6127811d41198117710d310bb106410000fa90f6d0eb90ea10e620e410e1c0dd20d880d630d0c0ca80c900c6b0c140b8a0b260b050abb0a620a18098d08e8089e082d07ca06f106a7062905ac058b0541048d040203ac0360031702f402c502a20215014700bd00230000)) else (if page < 18 then (0x70307f03540fde00d503801a80cdbb81aa0cf033813c08fe00e90730354151e20de06a833c0c174038e0d504e024010c06a032017c0a004e02400f005e02000e8033540d4066032015809c04800ef1c1fc0d504301f80d5fc0d504f00fc05f5f838e0cf049015c0099cc38e0e606a82700c974038e0d506781a80c802200275833c17c0b00578238117c00d50307030bf04001fc0e706a82e014e06402f013c07c037e847030bf03f81aa0cf05782ac14009104581900bc04f01f00ef5419e0be05b82c015e02ee006a82c40c1bb81aa071028813e580ac03881ac07803001780b4019d08e0612e07201b80c803e01780a401c00bddc1c706a813f7703540be04f00feee2aa04401aa04f0180080032011004eee2aa04401aa05001800a40400110074b80ce03e01800bc04c00ee8470307201bc0c804f017eee06a814409e0118003e41d00d505c73833c1720af043f42381955038e0e406781900090006a82800e2060028813e000fd07803541780ac03e6732bf035413c09204881c40dc06102780c005e01f00c8038009e00d5037813c05fa00910470230110010e406b033019005a02b01300914409e04baa804f008803ec20fe04001fc0dc06702f00c005e00ee106782c012208e0465c00f20710360140060029e206e036014007c03001780b40475c06e01f00f006002f016808c0193605b00f8070037013004ef007801ec0024812004f017804801f97c1abbb8d8a6b18f017807c02000f804ec008003081780a004d00ed5409701b80ce04f01f00c005e00a002622057027805c01eaa81c7067815c0097e07f02000fe07a030813c05f9c09e032807b8183c81e00e403857e08802400e204f018008001c00c0025d004e0248039e007103701840bc05002480c004000996019407803001680aac007d030816c0a004f0106ee06a81680adbb81aa073,0x153b150914cd148114451409132e12cb1281124511f911ad114710f110cf10280f5a0f040ed50e960e250d980d660d270ca70c270bd00b770b380afb0abf0a590a0209ab08dd08a1085807f507d407a2072406db0684061505a5054e052e04d504bd0498044e03f70377033802f902950266022701a7017500f800ae005700250000) else (if page < 19 then (0x1bb82c00d504001c40c205c0278083ac1aa0cf057818009fc707303540c804ffb075835415faa09002e013c078030010007400b0007f83d81e40e406f033c17dbc0be050027c13a099047007bc81c80cf05f02bc15209204779039019e0be05782b412402eba20e106a833c1780720368137c41ce0d506782b412208b00862206a833c17809d048818409e02e011008403901078833c1240910460043a01c5c38e0e406d035819009204301a809a012ba010007883b01aa0cf0110042000f1076035419e091ba00e106a833c14002200f0048021748aaa09e011007802574038e092043019c024004cf049024411fe20e606a834019e0ad05402440e1c706a833c12004d0110042e916a4045740b4e022cf057824811fe40f1077839019fe40ef072033c15ffe0f2077839019fe40ea0730393901680a8052809248114086e606a82bc11fdc0d505f02c015e0aafe07d83c81d40da05d6a82c415e04f00e6a82f01580a004e82400399cc1aa0ce027dd006a827803daa0b805b02a014e0a004b8243f81aa0cf04f027012007e028013f5419e0bb05802bc05dd00e2e6ee2aa035412005e028013c05e02000f8074022004bf03f81f80f806a81fc0ec05e02780f805f7e07f01fc0f207602f013c07c02f8003f81e00d506781835415c09e04e026012005e0118082000e106a833c141c0c38e0d5067827813809003200f806002f01000478e0d50678270092022ddc0fe078035419e08002700f805e01dd50538182fc0fe04001fc0f206e03201780b4054027813009003e0090013c01aa0510278047f81e00d504802000fe07103301900a004f01f00bc04c020008c001fe0f6070835419e0be8003c41dc0e8070833c161aa0cf05f02b011c02e01600a35413c04f017808801faa0cf05f02c012008e03880c4045e00d504800c405ff80f007683a81abaa0cf050023c0c1bb81f80f806a81e00e206d03501a6e804b80fe06e01800bc04c012,0x163515c21579153c150d149d143913d61373131012aa124711ad115610bc1056100c0f990f4d0ef40ec50e550dfe0dd90db40d850d490d0d0cd10ca20c660c440c150bcc0b830b470af10abf0a8d0a2a09ba097108b0082507b4076a06fa06bd061605cc054c052a045e04220357030002a9024601fd018d0151011500d900660000) else (0xe0667309d03c81dc0eb073035419e0cc06402f815e09e047016c09e03e010d801d60d5057827bac1aa0af03f80fbac1aa0af02d7f83e81dc0cf05f02bc13e08ed8a0d5030817c09f9201d60d5057dd006a82400217402c011e06a833c1780ba05002780fa06102f013c077d60d505f82bf3983540c2051027e730b003540fa06102f014009e020ce616006a81fc0fa061027807710035417e03b01b80cefe0cf04f02000c205c02780ec03e01de065d008003f81aa0cf05c02780fa06a032018409e03e01d8076e803541780ba0500278039d60d50578197ac17c0b0057829811dd60d505f02bc15bd60d5057813b8183981aa06402b811f981aa0ce032013bac1aa0af03e71707e03ac1aa07c027580100079030815c0a0020ff07c83a01aa099,0x908081307d6079a076b070806c90697066505b10582054304d0046a041e03a002d20279024a020101c50196014a010e00df0093003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1243 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4945 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x80000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000004484000209100400080004000400000000000080080004000000200000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4946 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4946 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4946 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4946 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4946 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4946 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4946 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4946 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4946 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4946 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4946 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4946 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4946 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4946 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4946 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4946 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4946 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4946 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4946 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 27, refAt (1216+i.val)<4946 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1243) : refAt i<4946 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4946, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1243) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4946, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1243
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8384028020e05d60083814e8020e0d3a008381248020e0f6a088e801bc0c74006f037d001bc007c006f0347001bc20ac0bd9001b82498006e0916001b80248006e128e001b84a58006e092a001b84a78006e0582001b81168006e094e001b815d8006e11be001b84b78006e023e001b80f58006e0cfa001b84978006e05ae001b82448006e081e001b83d18006e01d6001b830b8006e0152001b84228006e0bae001b800d800de002e00378487800de06fe003781be800de06120037834a800de032200378041800de118a00378383800de00760037801b823860e12032c8462c124c118b048b0462c252c118b04950462c253c118b02c10462c08bc118b00490462c251c118b04e70462c250c118b04810462c08b4118b04ad0462c2384118b02050462c0bac118b0249014e421160926084582458211605ba0845809d8211604f6088e83cec1c1c0f3b0709019641c76090e071d824481c7601ba071d806981c760f4605928351c126c0d4704970351c0a240aa9067d8249819f60916067d84a5819f6092a067d84a7819f60582067d8472819f61236067d8333808b2021f08410087c124c021f085f0087c161c021f05a70087c211c021f04870087c1224021f04910087c123c021f02d50087c2684021f09ab0087c043c0cfb0593033ec19f40d4707330351c1f6c0d4701090351c03940d4700d102ca419f605aa067d8180819f60212067d806e819f601be06a28180c0b04060308a10180c0f5c060305890180c0adc0603067d0180c19b406030301038ec1bdc0e3b06fd038ec0cdc0e3b0969018140c0609260301824580c0612960301824a80c06129e0301802480c06128e0301816080c0609ce0301811780c0612860301824080c060c5a030183ce80c060602071d812480812021f02d50087c0b04021f092f0087c124c021f048b0087c252c021f04950087c253c021f00490087c251c021f07a30087c226c021f083d0087c1a8c021f09830087c034c021f02b70087c19f4021f066d0087c043c0e3b00e9038ec195c0e3b0687038ec139c0e3b022f038ec250c0e3b0481038ec18b40e3b079d038ec0c040e3b0249010241a8e092606a3824581a8e009206a384a381a8e093606a3824b81a8e0aaa06a3835181c76118e071d825180a1a0d4704930351c122c0d47094b0351c12540d47094f0351c01240d4709470351c0b040d4706710351c23140d4707430351c08bc0d4709430351c18b406550687802481a1e09360687824981a1e09220687824c81a1e0dee0687835981a1e127a02968339c0b040ce7092f0339c124c0ce7048b0339c252c0ce704950339c253c0ce708410339c01240ce709470339c0b5c0ce704870339c12240ce702cd0339c1c6c0ce7071d0339c25bc0ce7022d0339c237c0ce7091b0339c129c0ce704ad0339c1dbc0ce702d50339c15140ce7085f0339c26840ce709ab0339c13ac0ce708ff0339c0a740ce702a10339c09240ce702910339c1ed40ce702e90339c22fc0ce706730343c231c0d0f05870343c14740d0f05a70343c060c0d0f05550343c04240d0f09830343c03740d0f07a302c9414760926051d842f814760b0e051d82d1814761082051d833081476090e051d8244814760916051d828e81a1e0fda068782aa81a1e0c2e068783f081a1e0f3e068783d281a1e0276068780978164a0b0f049102c3c123c0b0f042f02c3c10ac0b2904eb8379813ae0dea039e8257c0bac05410291824980a4609220291817380a42009302c10024c124c009304870024c12240093048b0024c127c009309410024c25e4009309870024c2634009309930024c25ec0093053f0024c252c0093097d0024c1a14009309a30024c26a4009305450024c217c009309a10024c2134009303dd0024c2104009307ed0024c26ac009309af0024c10a40093042f0024c1e8c009305a30024c164c0093059d0024c0274009300490257c1c6c095f071d0257c267c095f01830257c012c095f07230257c24bc095f09910257c237c095f022f0257c0aec095f04af0275c054409d705870275c13ac0d0f08ff0343c19640d0f06a70343c09241089058780f58161e0bce058781718161e0b0e0687817581a1e0d4e02a082c3c22840b0f03d702c3c23fc0b0f07e302c3c1bcc0b0d015181708054605b2015180968054604f60151837081552009706610025c05440097012900b4401261326004984d4801260a8a0049842f80126109a004981ee8012609160049824f801260926004984d780126085e004982d1801260b3a0049824380126091200498214801260f46004982c9801261082004984c68012612f60049829f8012612fa004984d0801261346004984c3801260d0a004984a58012612f2004984a08012613620049847f80126135a004984d9801260306004980248012e0586004b83918012e0cc2004b80a88012e025201688024c26d40093049f0024c2504009309790024c2634009309930024c25ec0093053f0024c124c0093048b0024c252c009309a30024c26a4009305450024c217c0093084d0024c0f74009309b10024c23fc009309ad0024c26cc009301210024c048c009304870024c1224009309af0024c10a4009307a30024c164c0093040d0024c211c009304950024c25c40093098f0024c261c0093097d0024c1a14009302c10024c24bc009308df0024c239c0093022f0024c0af40093004b0024c0dac009306870024c06c400930049004240dae1142036b81eb80dae06d606a381bf81a8e0b0e06a3834881a8e0d4609b7834c81a920a6706870299c01240109004b82188012e1142004b81eb8012e0b12004b82be8012e0ae6004b84ae8012e068e004b82998012e0a82004b83518012e0362004b802580212136b049f04dac2504136b097904dac2634136b099304dac25ec136b053f04dac124c136b048b04dac252c136b09a304dac26a4136b054504dac217c136b084d04dac0f74136b09b104dac23fc136b09ad04dac26cc136b012104dac121c136b048904dac26d4135d) (ReplayFast.packedGroup 3 0x306818ec124c063b0495018ec122c063b02c1018ec25bc063b092f018ec0dfc063b08c501844047e0e66011f816a8047e002a011f84878047e06fe011f834b8047e0d2a011f83a882012006f0733001bc124c006f0495001bc122c006f02c1001bc25bc006f02d5001bc253c006f0847001bc19d4006f0083001bc243c006f037f001bc1a54006f0751001bc00dc023f06970402400de061200378383800da010707330041c124c0107048b0041c252c010702c10041c12540107094f0041c0124010709470041c1d6c010702d50041c1d4c01070083008fc0da4023f0691008fc1a541009008382498020e0916008380248020e128e008382568020e094e0083816a8020e1296008383698020e11c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x378253800de095a00378351800de0036003782c9800de081600378206800de0e660037838e800de045e00378273800de128600378240800de054e0037846f800de12de003783ad800de03d60037808b800de05aa00378497800de006e011f808f80c76063a034783a980d1e01060347816480d1e100a0347834e80d1e0d220347844780d1e0f36) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3782c3800de0b460037833e800de1342003784d5800de021e00378420800de0b4e00378245800de0092003784a3800de12960037824a800de129e00378160800de045a) (ReplayFast.packedGroup 0 0xde090e00378244800de0ce600378249800de10be))))))
def a0 : List (Nat × Nat) := [(13,0x3a11c0c2c210006a833c17c0b005781e40bc050027813407c01d), (27,0x38199cc2000d506782f81600af040013c03a00d), (36,0x3ac1aa0af), (37,0xe821700780354100067028013c092030), (65,0x7030bf04001aa0cf05f02e016c0af05382000f206403081780b005002780f805a01d), (135,0x1c0cce6160080035419e0b005782000c204f), (168,0x3b583c41dc0ec05801a40ce049), (328,0xfc07d83a81aa0ba), (384,0xd506782c015e061027808804201c), (437,0x5001aa0ba05b02b015008003e80f8074020), (599,0x2000ff07d03d81dc0be), (629,0xd505d02d80fe03f), (654,0x38199cc2e00f8078035419e080033014009e030), (665,0x13a05d01f40f405b01f00ec05401f), (707,0x1b141aa073), (825,0x703080035419e0b0057820009e03f), (830,0x1aa0cf05802bc0c004f), (835,0x4001fa0d505f82e815e07c), (849,0xed610007b03a01aa078), (910,0x67306a81e40c2059), (974,0xd5050824403c018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x487000dc12240037048f000dc006c0207053f0081c24dc020702f10081c0bbc020704b70081c13b40207080f0081c1514020700a70081c1e8c020708b70081c1604020704310081c15dc0207056d0081c2544020705670081c16ac020705430081c0f94020704e30081c043c020706e70081c1bdc020706fb0081c1af4020706b30081c1bf4020700370081c1534020708ff0081c2654020709350081c039c02070103008fc1cd40f6d010f824a8043e0926010f82458043e0092010f84a38043e101e010f84a18043e05e2010f82548043e0582010f82668043e0906093e800dc124c00370847000dc21040037048b000dc012400370947000dc0b04003708a1000dc0f5c00370589000dc15f40037049b000dc125400370497000dc253c0037094b000dc24bc0037067d000dc0b540037011f000dc006c021f06770087c1b9c021f075b0087c25bc021f022d0087c237c021f04a70087c12b4021f010f0150c15b4054305750150c15bc054305770150c1a44054305810150c160c0543058b0150c15140543069f0150c1c84054306990150c217c054309a10150c161c054309ab0150c2014054305a70150c1c740543028502aa4043e0926010f82458043e1296010f824a8043e129e010f81608043e0036010f83738043e045e010f80248043e128e010f82738043e1286010f82408043e11be010f83768043e108e010f808f8043e0cfa010f84978043e1082010f816b8043e0602010f808780a860e3602a183b780a8609d602a182a280a8611fe02a1842f80a86134202a1835780a860d4e02a1835880a86135602a1832b80a860a3a02a180c180cea021f04950087c124c021f048b0087c0124021f09470087c006c021f06e70087c139c021f09430087c252c021f094f0087c0b04021f022f0087c0c04021f04990087c1ba4021f06ed0087c1274021f04850087c2044021f04810087c08b4021f04ad0087c237c021f096f0087c1d6c021f08470087c047c021f067d0087c24bc021f08410087c0b5c021f04910087c043c054302eb0150c03dc0543093d0150c0a84067b02e9019ec03b4067b086d019ec168c067b033b019ec048c067b036b019ec06ac067b074f018e40cee01da033b828980cee0fb6033b84d380cee059e0204818ec0ba4063b02eb018ec07ac063b01cf018ec075c063b086b018ec056c0c2d02a1824d80a86091202a1824c80a86091602a1832b80a860f0a02a1836e81382053700ed014dc06ac053704c5014dc04840109010f82498043e108e010f84a88043e0ace010f824a8043e0916010f81608043e0dce010f84b78043e1296010f84a78043e0092010f84a38043e0eb6010f84208043e11fe010f83578043e0d4e010f832b8043e0522010f83308043e01da010f84d68043e0536010f80648043e126a010f81698043e098a010f808b8043e0246010f808a8043e113a010f81b58043e0eca010f82d58043e10ee010f81f2814a200370493000dc211c0037011f000dc19f4003702c1000dc24bc0037048b000dc252c00370495000dc253c00370049000dc251c003702d7000dc19cc0037001b0087c1514021f05810087c1534021f05770087c15b4021f010f0150c1d6c054304e70150c25bc0543022d0150c08bc054308df0150c15c4054309430150c1524054302bb0150c129c054304ad0150c0af4054305850150c1a44054306990150c1a7c054306a50150c0254054300970150c0264054308870150c13d4054307ed0150c168c054306a30150c196c054306170150c0c040543031d0150c23fc0543029d0150c0a840677025b019dc0b9c06770935019dc010c0109031d817580c7602b607708180c12540603062d04454047e0cfa011f839980c02021f05810087c15dc021f056d0087c1534021f08410087c124c021f048b0087c0124021f09470087c19c4021f06f70087c1bec021f07250087c1acc021f06fd0087c1614021f08ff0087c2654021f09350087c03dc021f00370087c0ba4021f00ed0087c06ac021f086d0087c2664021f05a70087c12ec021f018b0041400de0d0e0656800dc19cc0037067d000dc0b040037092f000dc210400370493000dc122c00370049000dc251c003702d7000dc217c00370587000dc168c003705a7000dc26ac0037010f000dc07ac003701a5000dc006c006f0671001bc1c94006f06b3001bc23fc006f0083001bc00dc023f03a3008fc0e7c023f0617008fc056c023f01b500eb4020e09360083824b8020e0aaa008384638020e09460286801bc23fc006f085f001bc26ac006f0493001bc122c006f02e5001bc1c74006f018b001bc20c41031001b842f8006e0cfa001b84d58006e1342001b84208006e0926001b82c38006e0b4e001b83398006e05aa001b81608006e125e001b82458006e1296001b824a8006e129e001b84238006e0092001b84a38006e0eb6001b82738006e12de001b81168006e045e001b84a18006e094e001b82568006e0d46001b838e8006e003600378180800de0c5a0037819d800de06820037819e800de0d220037834a800de0d3e0804800dc19f400370841000dc124c0037085f000dc161c003705a7000dc122c00370049000dc251c0037094b000dc12540037094f000dc0b040037022d000dc129c003704ad000dc1a8c0037071d000dc08bc003704e7000dc250c00370481000dc237c0037096f000dc043c003701a5000dc0454003701eb000dc26ac003709a1000dc168c00370673000dc0b540037092f000dc121c00370489000dc1ccc0037001b001bc164c006f040b001bc00dc0107031d0041c1d4c01070083008fc047c068f02c901a3c1a841009031d817280c760922031d824780c76121e031d81bf80c7606fa031d809a80c760d2a031d842580c76033e031d80c881652023f0733008fc124c023f048b008fc252c023f02c1008fc1254023f094f008fc0124023f0947008fc1d6c023f02d5008fc1d4c023f0083008fc0b24023f0675008fc2014023f069d008fc1a44023f088f008fc1e6c060d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b824a8006e090e001b82448006e0922001b82478006e1082001b84238006e003600fb829e803ee05e200fb8274803ee101e00fb8087803ee094a00fb8255803ee099600fb81db803ee064200fb82a8803ee0a9e00fb8373803ee059a00fb837d803ee0e4a00fb835e803ee0d6600fb837e803ee006e00fb82d3803ee07b600fb844f803ee0d4600fb81d0803ee075200fb847f803ee069600fb83e8803ee035600fb80c5803ee09b600fb82a9803ee01f6010383368040e03b2010380f08040e1056010382a18040e0b56010382b38040e12a2010382b68040e0aee010382c08040e0a8a010383fc8040e0812058c800dc124c00370847000dc21040037048b000dc012400370947000dc12540037) (ReplayFast.packedGroup 2 0xde0dfa00378359800de0d7a00378166800de0ce200378249800de091600378024800de128e003782d3800de006e010380418040e0b32010380d58040e01da010380c58040e133204ba807dc14f401f704e902a84006e0926001b82458006e0092001b84a38006e0a0a))))
def a1 : List (Nat × Nat) := [(13,0x70306a82c015e080), (27,0xe8210006a833c17e0af04001c80c204f01d80dc03e01d), (65,0xed61000738354170078), (125,0x3581a6c1ce04e), (135,0x1c706a82f81600af), (333,0x17408003f81f40c205e02800f807803b015008003a01a), (384,0x5d006a82ac11601c), (398,0xe847030b0839010007f03e81e80cc05e02e013c07c03c), (413,0xba016006a82c014008e04602000fa06102f013c04001d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b82d58022e11fa008b84598022e0152076c8043c124c010f07a30043c10ac010f05a30043c006c010f07050043c1bac010f003b0043c248c010f08dd0043c213c010f048b0043c0124010f09470043c13a4010f053d0043c24ec010f00eb0043c030c010f040f0043c1ccc010f07230043c0b0c010f02d70043c223c010f06170043c1c04010f06350043c04ec010f018303cf4015e0036005783828015e0dd60057801d8015e12460057846e8015e0926005782458015e0092005784a38015e09d20057829e8015e1276005780758015e0e66005783918015e0e52005783938015e0ada005782a48015e12a2005784d38015e0fce035e801dc124c0077048b001dc012400770947001dc125400770487001dc122400770491001dc123c0077053f001dc203c0077003b002bc0d7400af04cb002bc0c8400af054f002bc010c00af0543002bc16ac00af0567002bc254400af056d002bc15dc00af0581002bc151400af07f9002bc10240b19004381778010e05e2004382438010e0912004384008010e014a004383d18163a00770493001dc122c00770049001dc251c0077053f001dc203c007702ef001dc0bc40077001b001dc1c8c00770729001dc1c9c007702c3001dc1c14007706eb001dc125400770487001dc12240077048f001dc24ec00770937001dc2354007704b7001dc13b4007700a7001dc1514007703dd001dc1e8c007708b7001dc160400770847001dc10c400770577001dc15b400770549001dc2544007709a7001dc1d4c00770567001dc245c0077067f001dc16ac00770253001dc150c00770539001dc039412ed0037821a800de0312019e800dc124c0037048b000dc012400370947000dc14140037001b001bc0bb4006f0037001dc14f4007700fb001dc0bc4007704e9001dc043c007703db001dc227c007704a5001dc0ecc00770671001dc1acc007703dd001dc231c0077076903f6400de003600378176800de092600378245800de0092003784a3800de090e00378244800de091e0037801b800ee0a7e003b8178800ee11aa003b825b800ee09da003b8087800ee094a003b81ee800ee0f46003b845b800ee0ce2003b8359800ee118e003b8420800ee085e003b83b48169a006f001b001bc0bb4006f02c1001bc24bc006f067d001bc1a14006f06ef001bc00dc007706b3001dc1a1c07a90037800d800de0cfa00378377800de0d1a00378380800de092600378245800de12960037824a800de129e00378176800de0092003784a3800de05820037824d800de092e00378116800de094e00378256800de0512003781e4800de07a60037826f800de0492029c800dc124c0037048b000dc012400370947000dc0b5c003702c1000dc141400370495000dc12440037048f000dc006c006f03dd001bc1864006f03db001bc217c006f0545001bc1604006f0577001bc15b4006f00fb001bc2354006f053f001bc253c006f094b001bc19f4006f092f001bc1534006f0037001dc19dc007706e7001dc1bb40077075b001dc139c0077096f001dc08b40077022f001dc237c00770571001dc250c00770549001dc0af400770485001dc120400770301001dc1dbc00770585001dc1a64007702a7001dc1a440077069f001dc1ccc007706a5001dc024c00770091001dc025400770099001dc221c0077003b0021c0ad4008706110021c0884008702490021c24cc008702ad0102400de091e00378248800de0036003781ee800de0c320037842f800de0a8a00378160800de0a0a00378249800de091600378024800de128e003781ed800de01f60037846a800de0a7e00378497800de0a9a0037833e800de12960037824a800de129e003782c0800de0aee003782b6800de07b20037816b800de090e00378244800de006e004383ad8010e09ce004384b78010e045e0043846f8010e0ae2004384a18010e0a920043815e8010e090a004381808010e0ede004382c28010e0d32004381538010e0d220043834f8010e0e66004383528010e0126004380478010e01220043804a8010e0132004380918010e110e0043801d8010e056a004380218015e0e16005783838015e0faa005784d38015e0436005780658015e002a0057825f8015e05a60057844d8015e0012058e8021c0ad40087048f0021c1244008706190021c217c008705450021c1604008705770021c124c0087048b0021c1414008700490021c251c008703db0021c03ec008708d50021c14fc0087094b0021c0b04008704950021c253c0087075b0021c15c40087096f0021c1524008706910021c139c008709430021c15b40087022f0021c0c04008704810021c1844008702490021c096c0087077f0021c0814134d003b8247800ee0922003b830c800ee10be003b82a2800ee0a9a003b82c0800ee0aee003b82b6800ee1102003b8282800ee10fe003b8168800ee126a003b8469800ee0086003b8415800ee010a003b802b800ee0eae003b841a800ee0c16003b80db800ee00760606801bc1414006f0493001bc122c006f0049001bc251c006f048f001bc1244006f0619001bc0f6c006f00fb001bc2354006f053f001bc217c006f0545001bc1604006f0577001bc15b4006f0881001bc21fc006f02d7001bc214c006f0495001bc0b34006f06f7001bc1bec006f0725001bc1af4006f06b3001bc1bf4006f0585001bc1534006f0995001bc24d4006f099b001bc1cd4006f0751001bc010c006f08d3001bc00dc010f01030043c1344010f03650043c0f14010f09510043c151c010f05670043c1884010f05ab0043c14a4010f07e50043c0234010f00870045c11cc01150103837e8040e126a0103837b8040e0df60103835e8040e132a010380218040e0ea2010383598040e059a010382498040e0916010380248040e128e0103816b8040e10a6010380818047e0d0e011f81e18047e0a8e011f83108047e0fe6011f80da8047e03ae011f80f28021a020709350081c2654020700430081c1d44020701ab0081c021c0207008d0081c04841349) (ReplayFast.packedGroup 3 0x729002bc1cac00af0727002bc0b0c00af066f002bc214c00af088f002bc0c4400af0383002bc0f1c00af03bf002bc0dc400af03dd002bc245c00af0015002bc151c00af086f002bc165c00af0009002bc16a400af0029002bc020c00af0111002bc1a3400af00dd0083400660036001982498006609160019802480066128e0019801d8006609d20019829e80066127600198382800660dd6001984918006611ba00198399800660e4600198394800660e4e0019816b80066092a0019824480066092200198247800660f460019807580066085a001980438006607ba0019830c8006610be001982a2800660b02001982bb800660ada001982a48006600ae001984d3800660032008b82b38022e0fce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8782478021e0c32008784378021e12fe0087842f8021e0222008782a28021e0b02008782bb8021e0ada008782b88021e0a92008784d38021e002a00878004800a200af0019002bc006c00af0493002bc122c00af0049002bc251c00af003b002bc13a400af053d002bc24ec00af0705002bc1bac00af0923002bc237400af0733002bc1c8c00af) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8782458021e0092008784a38021e09d20087829e8021e00ae008780648021e0e020087800c8021e1276008783998021e0e52008783958021e0e4e008781618021e0922) (ReplayFast.packedGroup 0 0x21e0036008783828021e0dd60087801d8021e12460087846e8021e0926))))))
def a2 : List (Nat × Nat) := [(12,0x35415e04d), (13,0x3541600af), (27,0x17807c02000fe079034015c08e038), (29,0x35419c0af), (33,0x34e071c1aa007), (43,0x6a82bc0e005c), (67,0x377035415e05c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x490038c01c4011b05790046c15fc011b05810046c15b4011b05450046c022c011b085f0046c1dac011b09ab001d401c6093e0071800c801c607ba00718008801c600ae00718374801c6091600718249801c60816007183f6801c6108e00718206801c6009200718043801c6108200718170801c6057e00718244801c609c20071816b801c6055a00718064801c600e2008d82d1802360b0e008d842f802360a8a008d82c0802360aee008d82b6802360116008d8076802360ed6008d832b8023603ba064c8045c1bb4011706e90045c1254011709390445401c6092600718423801c6081a00718024801c608160071833d801c6055a00718064801c60e0200718170801c60916007180388022e0c2e008b82a28022e027a008b842f8022e0f3e008b84d58022e02e2008b8444820a20023049f0008c0064002303dd0008c021c002304930008c211c002302d70008c19ec002302ad0008c0324002307010008c00540023049d0008c1254002304870008c1224002304990008c022c002300230008c1fa40023058f0008c164c002303d90008c1514002303db0008c1604002305870008c15dc002305a30008c15b4002309510008c159c002300710008c104c002304f10008c209c002301750008c05c40023017b0008c1dac0023002d0008c2174002303430008c0aa4002300110046c0eac011b062b0046c1fac011b0213049a401c60b02007182bb801c60ada00718011801c6057e0071833d801c605c20071800a801c6093a0071824a801c6093200718245801c60c2e0071803880236027a008d8288802360f3e008d838b802360d9a008d83648023602e2008d80bc8023611b2008d82a680236126a008d83b5802360552008d8445802360426062a8045c124c011708470045c19ec011700c90045c1c04011702e10045c0054011704870045c12240117048b0045c15e4011703930045c0e3c011702f70045c1604011705a30045c0124011705450045c185c011705930045c04ec011707a30045c21a40f3d008781708021e002a008782498021e09160087845d8021e029a008781c98021e071e008782d18168200af02e1002bc005400af0493002bc122c00af040b002bc015c010f08bb0043c1f84010f039302d14015e0926005784238015e081a005780248015e0cf6005781568015e0192005783808015e05c20057800a8015e093a0057824a8015e09320057802b8021e0f9e008784148021e0ed6008781548021e083a008784448021e02d20087807c8021e1356008780bd8021e10be008782a28021e0b02008782bb8021e0af2008782b68021e10ba008784458021e126a008782a68021e0426062a802bc122c00af0493002bc102c00af07ed002bc032400af0701002bc0b8400af0171002bc00ec00af0169002bc03dc00af02d9002bc04bc00af08ff002bc1a8c00af027d02aa40126002a004984508012607ae004982c480126092a00498011801260a1e0049818f801260b56004982bf801260ace004982b68254200770701001dc0b8400770111001dc05c4007704c7001dc106402d10019833d80066055a00198064800660e020019817080066002a00198429800660a0a0019824a8006609260019824880066091e001982458006610fe0019830c8006611020019842f800660a8a001982c0800660aee001982bc800660ada001980118006602b2001983f48006610de00198205800660a8e0019800c800ee0b3e003b800d800ee1112003b8414800ee0222003b80b8800ee098e003b820c81e920037084f000dc03c41105001982068006602b200198011800660cf600198156800660192001983808006605c20019822c80066027a001984a88006602d6001982b38006602e2001982d5800660f0e00198414800660022001980018130a002b0853000ac124c002b048b000ac0124002b0947000ac006c002b06eb000ac1c14002b0715000ac0b0c002b0727000ac1cac002b0729000ac1c8c002b003b000ac13a4002b0923000ac14f4002b08dd000ac24ec002b0733000ac0064002b0057000ac03b4002b08bf000ac195c002b03c3000ac0f2c002b0377000ac0e1c002b0317000ac2104002b0547000ac1c04002b00c9000ac0054010f03dd0043c1854010f060f04374015e0036005782498015e0916005780248015e128e0057801d8015e09d20057829e8015e1276005783828015e0dd6005784918015e11ba005783998015e0e46005783948015e0e4e005781618015e0cde0057816b8015e00ae008783808021e0192008780438022e07ba008b84208022e0116008d818980236134e008d8187802360612008d82d1802360b4e008d82b6802360c2e008d8041802360aee008d809e802360b02008d83cf802360a8a008d80c1802360e3a01068045c021c011703dd0045c015c011700190045c006c011704930045c122c011700490045c251c0117003b0045c13a40117053d0045c24ec011707050045c1bac011709230045c2374011707330045c12540117094f0045c1c8c011707290045c0b0c011706f90045c19bc011702c10045c121c011704890045c022c011b05490046c243c011b03810046c0e14011b05770046c1fb4011b05a30046c1604011b00830046c1f84011b05450046c04c4011b05930046c1c74011b000904304022e0926008b80438022e07ba008b84238022e0036008b83828022e0dd6008b801d8022e1246008b846e8022e0916008b80248022e128e008b82748022e0a7a008b802b8022e0192008b83808022e0032008b849d8022e0e66008b83918022e0e56008b83938022e0586008b837c8022e05a2008b82438022e0912008b82478022e0efe008b83a98022e002a008b84bb8022e0052008b83298022e0c6a008b80838022e05a6008b827f8022e109e008b84ba8022e116e008b813e8022e0c1e008b806e80dd2005300150014c1d4c005300c90014c1ccc005301110014c04540053011b0014c1f3c005300290045c14b4011705150045c1354011704dd0045c22240a75) (ReplayFast.packedGroup 3 0x41d002bc0afc00af067b002bc0ab400af00c9002bc1c0400af02e1002bc005400af0495002bc05a400af0889002bc05ec00af00f9002bc26ac00af085f002bc151400af0581002bc15dc00af0579002bc15b400af085d002bc222c00af0935002bc153400af06c3002bc1afc12710019820580066108200198249800660916001984a38006605c20019800a800660102001980b8800660096001982ce800660b46001981c98006602b20019842e8006602d60019843a80066075e0019816e800660c9206568008c0afc0023067b0008c0ab4002300c90008c0054002308a10008c0f5c002305890008c124c0023049f0008c0064002303dd0008c211c002300870008c004400af040d002bc015c00e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b1002bc160400af0577002bc15b400af0015002bc15e400af0175002bc05ec00af0871002bc217400af0935002bc084c0a990019824980066108e0019833d80066055a00198064800660e020019817080066002a0019824580066081a001982058006600920019800c8015e1052005783b58015e00ae0071845d801c60fc2007181c98168a00af) (ReplayFast.packedGroup 0 0xaf))))
def a3 : List (Nat × Nat) := [(8,0xe706a81c40c205d02780b4040011), (10,0x1aa0af), (12,0xe060e606a81c40c204f02480b4040011), (13,0x6ee06a81840be04f), (20,0x2c20f004801c40c2054027813006002d0110074022004), (29,0x11103881b80c205e0280124060020), (36,0x1aa04f011004401e004), (43,0x19202e20d504e826c0dc05e02780b404000e), (69,0xba010106a82b012001c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d842080076110a001d83278195a001b00950006c0064001b03dd0006c0044001b04930006c211c001b067b0006c0ab4001b00c90006c1c04001b00150006c1274001b04950006c121c001b04890006c1264001b048f0006c122c001b03e30006c0a94001b000d000ec103c003b038f000ec13c4003b0381000ec163c003b0593000ec05d4003b0171000ec0f64003b0545000ec00b4003b03db000ec1604003b02a9000ec26ac003b0577000ec15b4003b0951000ec159c003b001d001ec22dc007b00e5001ec1104007b088b001ec21c4007b06c5001ec0d34007b06bf010c400760e02001d8278800760306001d80bd8007602ea001d800a80076071e001d806480076093a001d824a80076092e001d8216800761306001d841e800760b56001d81e080076065e001d83bc800760e86001d81a6800760e16020e8006c0254001b00190006c0f74001b067b0006c0324001b07010006c0b84001b04930006c121c001b04890006c122c001b000d000ec1604003b0545000ec217c003b0593000ec161c003b07a3000ec1094003b05a3000ec21a40f3d000d81528003607c6000d804a800360032000d81ee800360022000d824980036108e000d833d80036055a000d8064800360e02000d817080036002a000d816880036093a000d8243800360912000d824b800360aee000d82bc800360ada000d83f48003612a2000d82c7800360b26000d82f98003607b2000d82a28003607b6000d82c3800360b46000d800680076000a001d82d780076007a001d80b48007602fe001d80b88007602f6001d801680076003a004d8364801360d9e004d849a801360b0a004d8385801360eaa020e800ec0aa4003b03e3000ec0054003b048b000ec235c003b007b000ec0074009b00690026c01340d49006780648019e0e020067800a8019e11fe006783658019e103e0892801ec122c007b0493001ec1fb4007b02ad001ec0b84007b02d9001ec04ac007b006b001ec04c4007b0555001ec2604007b08ff001ec1b2c1229000d804a800360912000d8243800360e02000d800a800360af2000d83f4800360b1e000d81ec8003607b6000d84d5800360b0e000d81f18003605a2000d82f8800360bf6000d82fe800360032000d81ee800360022000d82bb800360a92000d82b6800360926000d8423800361082000d833d800360192000d8170800360ae2000d801e800360f4a000d80b58003605b2000d816e80036014a000d847f80036001a0067809b8019e08a6006782328019e028a006780dc81f02001b06cb0006c1224001b04870006c163c001b03d90006c0f6c001b09ab0006c161c001b03e30006c0b44001b05f10006c17dc001b02a50006c19ec001b02ad0006c0324001b07010006c0b84001b00150006c049c001b060d0006c2454001b046f0006c0fac001b006700064029605ba00a5816c80296091200a58243802960b1e00a581ec8029607b600a582c380296091600a58249802960fda00a5842380296108200a5816880296013200a582aa80296024e00a5830680296027200a5832b802960d5e06408033c000400cf00e10033c131c00cf011d0033c01f400cf007f0033c1b3c00cf02bb0033402660d62009983a38231a007b0095001ec1224007b0487001ec1c04007b07e9001ec163c007b03d9001ec0f6c007b09ab001ec124c007b0019001ec0f74007b0847001ec2544007b067b001ec0ab4007b00c9001ec0b54007b049d001ec1254007b0499001ec123c007b048b001ec05d4007b0171001ec060c007b002d001ec0424007b02a9001ec0264007b083d001ec00f4014b08b70052c0394014b04410052c222c014b06370052c1b14014b06bf010c4026602f6009980ba802660ace009981528026607c60099824e80266092a0099824b80266001a009982d78026607c2009983a480266041e009983f5802660e160934804ac124c012b0019004ac0f74012b0847004ac19ec012b00c9004ac0b84012b0487004ac122c012b040b004ac13b4012b07ed004ac14fc012b008d004ac023c012b00f7004ac26ac012b0105004ac23fc012b085f004ac1514012b0581004ac15dc012b0093004ac2184012b02a5004ac001c012b000900434024e05b2009380978024e0266009382aa8024e0ae2009383588024e0e8e08c68047c19ec011f02ad0047c0b84011f08890047c00ec1051008d817080236002a008d8249802360916008d845d802360fc2008d81c98168a010f049d0043c125c010f00f90043c26ac010f085f0043c1514010f05810043c15dc010f056d0043c15c4010f09510043c24d4010f05af0043c1d24010f070b0107400660cf600198156800660192001983808006605c20019800a80066092200198247800660c320019800d8006610be001982a2800660b02001982bc800660046001980ac800660fd2001984378006611120019801d820a2002304930008c122c00230011000cc251c00330847000cc0064010f008d0043c021c011f04e30024402360cf6008d8064802360e02008d817080236002a008d8249802360916008d80b8802361036008d80468023e1176008f83f08023e072605a28046c0774011b01710046c2104011b02e10046c126c011b04870046c1224011b04910046c1264011b048f0046c05ac011b08750046c0b74011b01430046c195c011b06490046c1e14011b058f0046c164c011b02e70046c0a2c011b03d90046c1514011b08ff0046c0f6c011b054d0046c149c011b06f504214021e00220087800c8021e10820087815f8021e0cf6008781568021e0192008783808021e05c20087800a8021e093a0087824a8021e090e008782448021e0932008783b58021e005a008781548021e084e008782c78021e0b26008781ec8021e0a8a008781ed8021e0b02008784d58021e0aee008782bc8021e0ada008780ac8021e0116008784458021e0c560087802b8021e10ea0087832b8021e0e2208be8038c0b6400e302e10038c126c00e304970038c1eac00e307a90038c0a0c0aa9) (ReplayFast.packedGroup 3 0x198216822da001b04930006c0064001b03dd0006c211c001b00110006c0034003b04e300244004605c20011800a800461176001181c780232001b00950006c0064001b03dd0006c0044001b04930006c211c001b067b0006c0ab4001b00c90006c1c04001b02e10006c0b54001b00150006c121c001b04890006c123c001b048b0006c0034003b0827000ec20a4003b07ed000ec0444003b0171000ec0774003b0169000ec05ac003b02d9000ec0b74003b0425000ec163c003b0593000ec0f64003b0545000ec0f6c003b0581000ec26ac003b0577000ec15e4003b0109000ec15b4003b0549000ec2544003b001d0016c22dc005b09830016c20f4005b04370016c1554005b05af0016c26040f4d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x169000ec1d0c003b0211000ec05f4003b020f000ec082c003b01f7000ec1614003b0571000ec1b3c003b005d000ec1a64114d0019827180066002a0019824a80066090e0019824480066091e001982458006608160019820780066071e001982c98006609f6001982a2800660b02001982bb800660ada001984a8800660ace001982d5800660862) (ReplayFast.packedGroup 1 0xec1c1c003b06c7000ec1c04003b02e1000ec1274003b0497000ec0374003b00df000ec1064003b0555000ec16bc003b))))
def a4 : List (Nat × Nat) := [(6,0x3540e206102e813c040011), (8,0x70306a81c40de04f), (12,0xd5032813c04400f), (14,0x1dacc905f82d3035413e09103881b80c2059028012405e013), (51,0x1c0c2fc0fe06a81c40dc06b030813c05e00e), (56,0x1dacbf017008003540e206e034819c0a0030), (67,0x6a82200c205f02780a0044018), (71,0x7103701840bc050024808002200e), (73,0x1dacbf00ff06a81c40d2049), (76,0xff07c83a01aa0a9)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5470016c1884005b07070016c15ac005b00150016c1274005b04990016c0394005b00e30016c16cc005b06570016c1c44005b08650016c0864005b035b0016c0aa4005b01fd0016c1b34005b05490016c1a7c1151001d826e8007609aa001d827180076001a001d83808007605c2001d800a800761142001d81eb800760b12001d824e80076092a001d8249800760922001d824c80076091e001d842080076108e001d800e800b60af2002d82bf800b6063e002d8185800b60b02002d82b6800b60a8a002d84a8800b610be002d82b3800b60b56002d8294800b6126a002d8383800b6005a003d82ca800f601ca003d8071800f6087e003d8220800f6067e003d832b800f60e22003d8432800f60c52003d810c800f60716003d82a0800f603fa003d81fb800f606f6003d845f800f60d3e003d8357800f611fe003d83f1800f60dea003d80f280212005b000d0016c0054005b001d0016c0c2c005b08a10016c0f5c005b05890016c15fc005b056d0016c138c005b04950016c0c7c005b04930016c211c005b09510016c159c005b05ab0016c14a4005b09350016c1c1c005b05790016c1604005b05450016c24dc005b00bd0016c122c005b00190016c1fb4005b08410016c1374005b04d50016c0324005b07010016c1274005b04870016c1224005b04990016c00b4007b08ff001ec00f400bb0593002ec03ac00bb00e9002ec0cfc00bb0657002ec1c4400bb0865002ec086400bb038b002ec07f400bb06f5002ec0dec00bb0821002ec1a740ef5003d8064800f609aa003d8420800f60916003d8249800f6108e003d800c800f60fda003d800e800f6001a003d800a800f60616003d82bc800f60b02003d82a2800f6126e003d805e800f6092a003d818f800f61142003d81eb800f60b12003d82bf800f60ada003d84a8800f60ace003d82d5800f609c6003d8294800f6005a003d847f800f60726003d82d1800f609ba003d8380800f605c2003d8068800f6098e003d80f5800f60306003d801e80176009a005d80b48017602de005d838d801760d3a005d816e801761086005d82a4801760c82005d80dc80e5a009b048b0026c124c009b07ed0026c04a4009b012f0026c04cc009b059d0026c1554009b05710026c1d1c0105003d8271800f60a52003d800a800f60af2003d82c0800f60a8a003d849b800f6017a003d826a800f60936003d8243800f6092e003d8247800f60cee003d801e801360a86004d81f78013607d2004d82ee801360ba6004d8171801360312004d816c80136050a0554801ec1bac007b06e7001ec0054007b030b001ec2284007b03d7001ec1624007b057f001ec15b4007b0935001ec1c1c007b0579001ec1604007b0545001ec24dc007b00bd001ec1354007b02ab001ec121c007b003d0026c0874009b02490026c080c009b02a50026c07d4009b05d30026c04cc06cd003d800a800f6091e003d8157800f6041a003d82ee800f6032a03888016c0054005b08a10016c0f5c005b05890016c15fc005b056d0016c24d4005b07070016c15e4005b05810016c1514005b04e30016c0aac005b07010016c0b84005b04930016c121c005b04910016c123c005b048b0016c1aa4005b025b0016c0874005b02af0016c00b4007b07fb001ec0344007b0093001ec131c007b05dd001ec174c007b02e3001ec0fa4007b0975001ec150c007b06b1001ec0834007b0395001ec06440711002d800a800b6093a002d824c800b601d6002d8074800b6067e002d832b800b60e22002d8357800b60432002d80fe822fa003b0493000ec211c003b0019000ec2284003b03d7000ec1624003b057d000ec15cc003b0953000ec15a4003b04e3000ec0aac003b000d000ec0324003b0701000ec0b84003b02d1000ec1254003b048b000ec1b1c003b090d000ec0094003b08a5000ec009c003b04fb000ec1e34003b0707000ec0074005b042b0016c10b4005b04b70016c168c005b05ab0016c14fc005b05670016c2544005b002d001ec1aa4007b025b001ec00f4009b06010026c03ac009b04250026c16cc009b079f0026c25cc009b01830026c20f40b61003d82b6800f60aee003d82c0800f60a8a003d825b800f60a7e003d826e800f609aa003d8064800f60e02003d8170800f61142003d81eb800f60b12003d82be800f6090e003d8444800f601a2003d8263800f610c2003d80c1800f605b2003d8094800f60266003d828e800f6013205748016c124c005b08470016c1254005b04e30016c13ec005b001d0016c10b4005b05ab0016c159c005b09510016c15b4005b05770016c1604005b05450016c10ac005b05a30016c1b1c005b00190016c1374005b04d50016c0324005b07010016c0b84005b04910016c122c005b08ff0016c1b2c005b08210016c05ac005b04250016c1fec005b00d10016c1df4005b04c70016c185c005b01eb0016c11ac1125001d824980076108e001d8486800761142001d81eb800760b12001d82be800760ae6001d84a9800760ad2001d80068007609c6001d827d800760f1a001d8383800761082001d826a800760e02001d817080076093a001d824a800760922001d824c80076091e001d800e800b60aee002d82c0800b60a8a002d842f800b60b2a002d8218800b601ca002d8071800b60882002d82d5800b60cae002d82b3800b60b66002d84a8800b60e22002d8432800b60432002d82c1800b603fa002d82b7800b6117e002d8037800b60d3e002d8357800b610fa08fe800ec1e8c003b04e3000ec13ec003b0493000ec211c003b090d000ec1b1c003b048b000ec0064003b07ed000ec1374003b04d5000ec0324003b0701000ec0b84003b0495000ec121c003b0489000ec1244003b048f000ec15b4003b0951000ec159c003b05ab000ec10c4003b0433000ec22dc003b0595000ec168c003b04ed000ec2224003b085f000ec14fc003b0545000ec0074005b04c70016c2184005b01eb0016c060c005b01290016c024c005b016b0016c185c005b08ff0016c11ac1125) (ReplayFast.packedGroup 4 0x76001a001d8064800760e02001d817080076002a001d8429800760a0a001d824a800760926001d8243800760922001d8247800760916001d82718007609aa001d826e80076003a002781ee8009e10fe0027830c8009e11020027846a8009e10be0027829f8009e0a8a002782c08009e0aee002782bc8009e0ada002783638009e004e002d827d800b60ad6002d84d3800b6126a002d82d5800b60e0e002d82b3800b612a2002d8201800b608a2002d822a800b608b2002d82a3800b60c42002d82d3800b6005a003d8441800f6007a006b8034801ae01d6006b8437801ae01a2006b8444801ae098e006b8430801ae023a006b8049801ae120205988034c127400d304990034c16cc00d306c50034c07f40431003d822c800f608aa003d8429800f60916003d8228800f60a8e003d8310800f6002a003d8247800f60922003d830c800f610be003d82a2800f60b02003d82bc800f60aee003d8170800f60a92003d801e801a60d9a00698365801a606b6006981b2801a610ca0069802e801a601da0338802ec195c00bb070d002ec1abc117d003d800a800f6091e003d8248800f60c32003d842f800f60a8a003d82c0800f60af2003d8363800f60e02003d816a800f609de003d8455800f6023a003d8212800f60212003d8068821ba005b056d0016c159c005b09510016c1164005b04550016c214c005b048b0016c1144005b))
def a5 : List (Nat × Nat) := [(14,0x3540e206102e813c04000f), (38,0x74238197e02000d503881a40c8049), (46,0x1d041fe0f006a82ec15807c), (52,0x16a0afe0d5056828012201c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa582bb802960af200a58387802960ada00a583cc8029612a200a58447802960ace00a5836380296012a00a5845d801ba012b0495004ac14f4012b054f004ac0bbc012b04e9004ac23b4012b041304c5401be007a006f81ee801be1082006f8249801be090e006f8244801be091e006f8245801be00de0095804a8029601d600a5807280296116e00a58215802960b4e00a5800a8029600de00a5824380296091200a5804a8029601d600a582c9802960a8a00a582c0802960af200a5824980296091e00a582458029601ca00a5845b80296085600a582d180296109e00a5801e8029607ba00a584208029601da00a5832b802960e1e00a5801380296003a00a58064802960e0200a581708029605aa00a5824d80296093200a58052802f6021200bd80f5802f6030600bd8411802f602d600bd816e802f6052a00bd8321802f60d5e00bd80338185a012b006f004ac02f4012b08a1004ac0f5c012b0589004ac15f4012b0573004ac009c012b0953004ac0074012b0015004ac1254012b0491004ac123c012b00950071c1b0401c707070071c1c2401c7088b0071c134c01c705b30071c0cfc01c703370071c0cac01c7056d0071c22f401c705770071c15140b0100bd8006802f6002a00bd8243802f6091200bd8185802f6134e00bd8016802f60ada00bd82c9802f60aee00bd82a281602014b04930052c121c014b04890052c123c014b048b0052c03b4014b00eb0052c0394014b06570052c164c014b08b70052c1514014b00d50052c034c014b05810052c1554014b05770052c1d04014b056d0052c1904014b09510052c09c4014b05af0052c251c014b0743004140256002a0095824a80256090e0095824480256011a0095844580256067e009582b680256005a009582bb802560b26009582a281602011b049d0046c1264011b06c50046c07f40431006f801e801be07ba006f8420801be004e006f800e801be001a006f8064801be0e02006f8170801be05aa006f824e801be092a006f8249801be0922006f824b801be091e006f8245801be0816006f83f6801be00de008d80b5802360302008d80c180236011a009580848025601a20095820a8025601ba0095806f80256017e009582aa80256087a009582ca8025610be009582a2802560b02009582bb802560ada009584d38025612a20095839f802560b5e00958384802560e860095810880256041e009580f98025612860095804a8029601da00a58445802960d8a0628804ac1554012b049b004ac124c012b0497004ac1264012b048f004ac195c012b070f004ac1d04012b0297004ac19e4012b0287004ac020c012b0299004ac0b8c012b023701404023609da008d829f802360916008d824980236007a008d81ee802360816008d83f6802361082008d80068023605c2008d824d80236092a008d8243802360922008d824c8023605a6008d807c8023601ee008d84d580236020a008d847f8023610be008d82a2802360b02008d82bb802360ada008d804980236134e008d849a8023610c2008d839f8023612b2008d8383802360d52008d8152802360ffe008d8104802360562008d80fd8023603fa008d844580236042e008d8076802360e26008d832b802360d5e008d814680a5a00df04ed0037c14fc00df048b0037c124c00df003d0037c0f7400df040b0037c1fb400df08410037c003400df02e10037c126c00df04950037c121c00df04910037c126400df02dd0037c01bc011b02d30046c03e4011b00f70046c26ac011b01050046c23fc011b085f0046c1514011b05810046c15dc011b056d0046c024c011b09a70046c24d4011b08610046c1cfc011b09590046c1c1c011b06a90046c0a94011b07ff0046c0824011b02b10046c07ec011b01fd0046c222c011b02170046c03b4011b07130046c195c011b06af014a401be05ba006f8276801be0a7e006f8245801be0926006f801e801be07ba006f8205801be0fda006f8204801be057e006f8013801be003a006f8006801be0192006f8380801be05c2006f816a801be093a006f824a801be0922006f824b801be091e006f8035801be0212006f8068801be082a006f806e801be01be006f820c801be0aaa006f80b4801be0302006f805f801be0db6006f821e801be08da006f82ca801be10be006f82a2801be0b02006f82bb801be0ada006f84d3801be12a2006f82d7801be0e12006f83a1801be041e006f80f9801be1286006f8153801be083e006f80a5801be028a006f8076801be1116006f8362818a200d7048b0035c124c00d7040b0035c1fb400d708410035c032400d707010035c0b8400d700150035c07ac00d701250035c060c00d701690035c012c00d702d90035c04bc00d701330035c216c00d705550035c11b400d706170035c168c00d704770035c0e4c00d703730035c02640f4d003d8013800f6003a003d8064800f60e02003d8170800f6002a003d8429800f605a2003d8249800f60922003d8247800f60916003d830c800f61102003d846a800f60036003d842f800f60a7e003d82a2800f60b02003d82bb800f60af2003d8363800f6005a003d8437800f6081a003d8205800f60a8e003d801e801ae02d6006b80b4801ae0252006b820c801ae082e006b8263801ae023a006b8092801ae10b6006b836d801ae087a006b8236801ae104a006b8310801ae07f6006b82d3801ae0eee006b804981662007b0015001ec123c007b0491001ec1864007b085f001ec1514007b0581001ec15e4007b002d001ec21bc007b001b001ec0074007b00c9001ec1c04007b02d5001ec0604007b0183001ec0424007b00d1001ec1054007b0883001ec10f4017d002d8363800b6003a002d8064800b605c2002d83d1800b6084a08668013c0074004f00c90013c1c04004f02e10013c0b54004f00150013c124c004f04050013c100c004f03570013c211c004f01590013c1b1c004f03dd0013c01fc004f001b0013c0474004f017b0013c0424004f016b0013c05a4004f04250013c106410dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe384508038e07ae00e382c48038e092600e382488038e091e00e382458038e003a00e380378038e007a00e3838d8038e0d8e00e381ee8038e0af200e382bf8038e072600e381cb8038e0fda00e382c08038e0b4600e383878038e0a8a00e3842f8038e135600e382ca8038e01a200e3804d8038e098e00e380f58038e024a00e380c18038e017e00e3805e8038e05ba00e381388038e02de00e382d08038e012600e382388038e03ae08fe805ec126c017b0499005ec0a54017b0785005ec1abc017b02e7005ec075c11fd00a5800a80296092600a5824380296091200a5824780296091600a58428802960b2600a582c780296116e00a581ee802960a8a00a5842080296108e00a582c0802960cae) (ReplayFast.packedGroup 2 0xe3800a8038e092200e382478038e05c200e380718040e1176010380088040e0af2010381ee8040e0b020103830c8040e10be05448074c141401d304930074c124401d3048f0074c14f401d3080b0074c220c01d305950074c0f7401d303db0074c211c01d3091f02a84038e0e0200e381708038e10c600e382058038e002a))))
def a6 : List (Nat × Nat) := [(19,0x3540e206102e813c046020), (22,0xd503881b80c205d027813405e020), (30,0x37703540e206e030817409e020), (53,0x38185841aa07103701b40c205e027812406000e), (55,0xd505681c40dc06102e813c060020), (70,0x1aa0ad050027412201c), (74,0xe0669d2bf03540ae04e), (82,0xd505681f00c205d02d0130090020), (94,0x1c0c2fc0fd076035417808003e01b80bc03e), (113,0x1aa0ad03e01c40c205d02d013c092020), (116,0xd504e016809c049)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1378176804de0d1a0137806f804de052a013781e4804de066201378138804de0e86013780418251a0263040d0098c1254026304310098c0d7c0263048f0098c12440263048b0098c124c0263088f0098c0f74026306190098c217c026305450098c1604026305770098c15b4026309510098c159c026305ab0098c13ec026303cb0098c1c3c0263042f0098c214c0263040b0098c151c026305970098c16a4026308bb0098c126c026304990098c07ac0263012b0098c02b40263009f0098c0b9c026301b30098c0a5c026306af0406404ae0cc2012b847e804ae0b3e012b81388190a013f0125004fc1034013f05df004fc02fc013f0047004fc027c0985011f84298047e0916011f82058047e0a8e011f82cb8047e0926011f82178047e0b4a011f84318047e1176011f83808047e0d8e011f83c78047e0f26011f80f58047e0306011f80958047e02d2011f832b8047e05b2011f80948047e025e011f80998047e0c42011f81e88047e06ee011f82358047e013200ec8072c13b401cb053f0072c218c01cb040b0072c029401cb07330072c0b5401cb04930072c124401cb048f0072c122c01cb00e5008fc1c04023f011f0098c220c026305950098c0f740263085f0098c2104026308470098c1fb4026305450098c195c026305810098c15dc0263056d0098c04ac026306350098c041c0263064b0098c03dc026300dd0098c09c4026308ff0098c1554026309470098c2524026306af0098c09f40cb5012b8363804ae0e02012b8431804ae1176012b80f5804ae0306012b80b5804ae02d2012b816e804ae025e00ea808fc1b1c023f0701008fc214c023f048b008fc102c023f0547008fc165c023f0863008fc22ec023f0493008fc121c023f042b008fc213c023f00d1008fc026c023f05a5008fc18d4023f065d008fc2224023f01eb008fc0b74023f05d3008fc0b64023f0129008fc04bc023f0133008fc03ac023f0657008fc0f44023f0621008fc11ac023f00ed008fc026406ed00ed84498155a01d7049b0075c126401d7070f0075c0a5401d707850075c1abc01d707410075c0b9c01d7089301e94039610a600e5824580396081600e582a3803960b2e00e5843180396117600e58052803960e6600e5816a80396092600e58447803960cc200e581e380396079600e582d48039607ba00e5838780396003600e584418039601a200e5809580396021a00e5824f8039604e200e580f5803960c86059a8052c1ccc014b02b30052c214c014b049b0052c124c014b04990052c122c014b00ed0052c03ac014b00e50052c0294023f040b008fc218c023f0547008fc165c023f00e9008fc038c023f0109008fc0414023f011f0098c223c026306610098c0f1c026303cb0098c16a4026303dd0098c1c3c0263001b0098c220c026300d10098c04ac0263049f0098c09c40263059b0098c0a54026306430098c0bb4026301eb0263404ae081a012b824a804ae0646012b81af804ae091e012b8248804ae0916012b8249804ae111e012b81ee804ae0c32012b842f804ae0a8a012b82c0804ae0aee012b82b6804ae12a2012b82b3804ae0b56012b827d804ae0136012b8068804ae0036012b81e3804ae10a6012b8205804ae0a8e012b82cb804ae0b52012b8330804ae09da012b829f804ae10c6012b8399804ae128e012b82cf804ae025601318263804c6022e0131808e804c603d601318090804c6024a0131805f804c6101201318238804c6026201378449816620263048f0098c12440263048b0098c124c0263088f0098c0f74026306190098c217c026305450098c1604026305770098c15b4026303cb0098c0d7c0263049b0098c1264026306af0098c0a5c0263028d0098c0eb4026306cd0098c1d44026308770098c0214026307970098c096c026306a90098c0ac4026307ff0484404ae091e012b8248804ae0916012b8249804ae111e012b81ee804ae0c32012b842f804ae0a8a012b82c0804ae0aee012b82b6804ae078e012b8429804ae0816012b82a3804ae0b2e012b82d4804ae0796012b81af804ae10c6012b8399804ae05aa012b824d804ae090e012b824c804ae05da012b838f804ae0e72012b83a5804ae0e9a012b8346804ae052e012b8403804ae0792012b8041804ae051a012b813e804ae0ce2012b83a3804ae0e86012b81d6804ae0f06012b84ba804ae0ae2012b8198804ae05b2012b812d804ae0016012b82e7821da023f00ed008fc214c023f048b008fc1ccc023f00eb008fc0394023f00a5008fc102c023f0547008fc0acc023f00e9008fc038c023f0109008fc0414023f04ed008fc14fc023f0597008fc218c023f040d008fc1414023f049b008fc1254023f0493008fc1244023f0497008fc123c023f0737008fc040c023f0841008fc0f74023f087f008fc1864023f0881008fc006c023f0883008fc217c023f05a5008fc0344023f009b008fc1514023f0581008fc15dc023f056d008fc043c023f0363008fc2544023f0567008fc16ac023f04fb008fc04ac023f011f0098c09bc026309470098c167c026300b10098c131c0263068d0098c1bbc026303d10098c0f54026302630098c09f4051100b18206802c609f600b18276802c60a7e00b18088802c6024a00b1805f802c60162013182a0804c6098601318098804de055a01378340804de0006002a8098c25ac134d012b8176804ae0d4e012b8370804ae098e012b82ab804ae07a2012b80f5804ae0d96012b80c4824a2023f0363008fc15b4023f0493008fc122c023f094d008fc218c023f040d008fc1ccc023f0487008fc09ec023f0963008fc0b64023f0681008fc046c023f04c7008fc1a34023f03d1008fc099c023f0571008fc0024023f05d102914046e081a011b80888046e0ba6011b825e8046e0006011b80078130a021f049b0087c1264021f070f0087c1b74021f0273014a40426002a0109824d804260932010981c880426072e01098387804260dba0109813980a52020b08bb0082c184c020707990081c1c3c0cad) (ReplayFast.packedGroup 4 0x257084f0095c10b40257042b0095c03940257010d0095c0494025701eb0095c22ec025700a50095c214c0257049b0095c1254025704930095c1224025704910095c12640257048f0095c122c025704d90095c0efc0257088f0095c0d7c025703cb0095c151c025703dd0095c1c3c025705970095c18640257086f0095c16a40257085f0095c030c0257012b009bc1514026f00a9009bc1604026f0577009bc15b4026f0951009bc159c026f05ab009bc13ec026f00bf009bc2074026f043b009bc130c026f07ad009bc004c026f06af009bc175c026f02dd014a40436014a010d83998043610a6010d824d804360926010d824c804360916010d8086804de023e01378215804de109e01378098804de077e01378447804de0796013782a3804de07ba01378387804de0b2e01378437804de0b5201378061804de1136013783fe804de05da01378346804de06620137814a804de0792013783a1804de04e2013780418251a026300c9031a4047e090e011f82448047e091e011f82458047e0f4608b68086c124c021b04870086c122c021b04290086c1e8c021b08510086c0f74021b088f0086c03240f2500e58052803960e6600e5816a8039610a600e5824d80396092600e5824c80396091600e582058039610c600e582a3803960b2e00e5807280436085e010d807880436023e010d81e5804360b52010d8387804360262010d832980436021a))
def a7 : List (Nat × Nat) := [(79,0xaa816106d01e80dc05e02e016c0a004f025012403a00e), (82,0xd505681840ba01d), (88,0x2e815502c20f1073835415a06e03581780a004f024811805e020), (114,0xf006a82b40f8061027812405e01d), (117,0x5f81fa0ec06a82b410007c03c018409e02f), (118,0xed217e07f03f010007c03d018409e02f), (129,0x741078835415a07c), (130,0x1c5c1aa0ad03e01bc09e02f), (132,0xd505681f00e002e), (134,0x160078035415a07c030813c09001d), (135,0xfd078835415a07c), (141,0x5540b083200d0058028012408c030010007402200e), (143,0x6a81680ac048), (149,0x1e00d505681f00e006102b813c05e01d), (152,0x5800e206102f017009e020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab830c802ae10be00ab82a2802ae0b0200ab82bb802ae0ada00ab84a8802ae0ace00ab82d5802ae09f600ab8429802ae077e00ab82a3802ae0cc200ab8052802ae014200ab809e802ae117600ab8399802ae01ca00ab8427802ae0e9e00ab8342802ae05d200ab8159802ae018600ab844d802ae022200ab808a802ae024a00ab80e7802ae017e00ab836d802ae01560145841c805160846014582a0805160b3e014583c38051600a201458113805160622014581588051612b2014580fd807e2027b0733009ec0394027b0493009ec10ac027b05a3009ec213c027b042d009ec1d3c027b0685009ec0ba4027b0495009ec1224027b0491009ec123c027b048b009ec02dc027b00bb009ec1304027b081d009ec026c027b07db009ec073c027b086b009ec04ec027b04d9009ec223c027b035f009ec23f4027b03dd009ec1864027b086f009ec217c027b013f009ec1514027b05d7009ec1604027b0013009ec15dc027b04c3009ec15b4027b05ab009ec25440acd013b8243804ee0916013b832e804ee0272013b80a0804ee0c2e013b81ee82142019b07330066c0294019b00a10066c0394019b084f0066c10b4019b042b0066c1d3c019b06850066c0ba4019b02d50066c0acc019b04950066c124c019b04890066c122c019b02f10066c0bbc019b063f0066c202c019b08010066c13a4019b07f70066c1304019b04350066c10ec019b09470066c050c019b09430066c04f4019b010b0066c0b6c019b05a70066c0a9c019b02270066c1b1c019b01a50066c060c019b01cf0066c21ac019b08eb0066c262c019b05450066c0f74019b05810066c21bc019b05770066c1044019b06390066c033402770141009dc15b402770895009dc182c027705d7009dc05ac02770167009dc06fc0277056b009dc1004027702a9009dc005c027702df009dc055c027702d9009dc0b9c02770569009dc16b402770599009dc1cfc02770959009dc04ec028b07b300a2c1ba4028b06f700a2c1c0c028b04fd00a2c09140409013b8245804ee026e013b8358804ee0132013b8463804ee0e8a0944809bc15dc026f0555009bc22b4026f06d5009bc15c4026f022302a540396092600e58215803960b4600e58427803960d0a00e5816a803960a0a00e5824380396091200e58245803960a7e00e5817780396096e00e5840580396086a00e582a7803960aa200e581d980396076a00e58085803960b1e00e581ed80396113e00e5836380396030600e5806680396028200e581ee803961066016a8050c0294014307330050c0b54014302b30050c1414014304950050c124c014304870050c1224014304910050c123c0143048b0050c03940143053d0050c0bc4014302ef0050c04dc0143042b0050c10b40143084f0050c028402770801009dc130402770435009dc10ec027705a3009dc04f402770701009dc1b1c0277010b009dc07ac02770183009dc0514027704e9009dc203c027700fb009dc153c027704cb009dc0d74027703b3009dc250c027703db009dc227c0277058f009dc0a9c027703dd009dc03340277060b009dc20cc0277013b00b5405160936014582498051609320145824580516128e014580a1805160cae014582d3805160e1e0145813880516052a014583c2805160d5e01458173805160b3201458365807620287085300a1c122c0287084100a1c166c028703dd00a1c151c0287040f0437404f60a7a013d8429804f60916013d81da804f6077e013d8330804f609d2013d82cd8151a026f053d009bc124c026f0487009bc122c026f07a3009bc04f4026f013700a1c0ed40287088f00a1c0d7c0287091f00a1c0f7410a1013d829e804f6090e013d81b1804f60cae013d81dd804f61082013d848f804f607ba0850809bc1b1c026f0701009bc124c026f00eb009bc10bc026f05a3009bc1e8c026f053d009bc0bbc026f02d5009bc1414026f0487009bc1224026f048b009bc1c3c026f0137009ec0b74027b0271009ec251c027b04e9009ec03ec027b054f009ec0ecc027b03db009ec227c027b058f009ec0f74027b0863009ec1054027b0833009ec05ac027b01830083404de0d8e01378380804de092601378075804de085e013782d1804de0862013783d1804de0a7a01378177804de05aa0137824d804de090e01378244804de093201378245804de052a013783c2804de0d5e01378173804de025601378365804de02ae01378079804de021a01378285804de03c6013780f6804de082a01378278804de10a2013782c9804de0b1e013781ee804de0a8a013782a7804de0b0201378274804de0aee013782ce804de0ada01378233824020257053d0095c121c025703bd0095c23fc025703650095c247c025703dd0428404360e02010d83658043602ae010d80798075a01d700e9008f40396014a00e5839980396092600e5824380396091600e5845d8039601ca00eb8086803ae03d600eb80c1803ae01d6012b83d1804ae023e012b8428804ae07ba012b8420804ae111e012b832b804ae0e02012b8064804ae0f1e012b8411804ae05ba064e8075c039401d7010d0075c060c01d701250075c07ac01d708bb0075c029401d707330075c126c01d704990075c10ac01d7042d0075c213c01d704b70075c14fc01d7012b0075c1c0401d700c90075c197401d702dd0075c03ac026f03dd009bc2104026f0657009bc1c3c026f0295009bc02f4026f06af009bc1b2c11fd00eb8429803ae091600eb845d803ae019200eb8380803ae104600eb82a3803ae0cba00eb816e803ae092a00eb8248803ae091e00eb830c803ae10de00eb842f803ae027600eb82a2803ae0b0200eb82bb803ae0ada00eb8075804de06c60137832b804de12a201378310804de0ace0137847d804de0b5608028075c214c01d7048b0075c22ec01d700c90075c1c0401d708230075c151c01d706c70075c126c01d704930075c126401d7070f0075c0a5401d707850075c03ac026f06af009bc0b9c026f07ab009bc224c026f0621009bc16640b4d) (ReplayFast.packedGroup 4 0x2ae014a00ab8050802ae019a00ab829e802ae027a00ab845d802ae109e00ab8216802ae0e9e00ab8342802ae0e6600ab8159802ae092a00ab8249802ae090e00ab8248802ae091e00ab8245802ae09b200ab8447802ae06be00ab81ee802ae0c3200ab842f802ae0a8a00ab82c0802ae0aee00ab82b6802ae12a200ab82b3802ae0b5600ab827d802ae015600b38428802ce10c600b383ed802ce022a00b38092802ce017e00b38059802d607e600b581fc80142016708530059c122c016703bf0059c151c016706610059c0284016706850059c02940167084f0059c121c016704930059c223c016703dd0059c02ac016708510059c218c016707db0059c073c016702e90059c1d3c016700cd0059c14f40167048f0059c1254016704910059c13640167042d0059c0d7c016706190059c217c016705450059c1604016705770059c15b4016709510059c159c016705ab0059c13ec0167013d0059c22ec016701250059c02fc016708390059c167c016708fd0059c1ccc016700e50059c1b6c016701150059c0474016704290059c0acc016702bf0059c107c016704c30059c1504016700b3005ac02d4028b006500a2c089c028b062f00a2c18c4028b090900a2c2564028b01fb00a2c07e4028b001f00a2c0ac400a100ab8066802ae0a7a00ab8247802ae092a00ab8248802ae09b200ab8216802ae06be00ab8245802ae092600ab8447802ae07ba))
def a8 : List (Nat × Nat) := [(80,0x3c01aa0ad03e018405e01d), (85,0x78035415a070030815c05e01d), (102,0xe383c01aa0ad030815c05e01d), (114,0xf006a83380fa06102e015c05e020), (117,0xd504e01680ac04e), (134,0xbf03f80fe07a03881840b602f), (149,0x1fc0d504e01f809c04c), (155,0x1dacc401780b803e015a0a504001f40ec07103601600a0030), (157,0x1d081e00d503e81c40cc06403081780b8050027812005e020), (158,0x1e00d503e81840b8057027811c05e01d), (161,0x74007303540cc048)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8630067c1514019f05810067c15dc019f056d0067c2544019f05670067c16ac019f00cf006fc22ec01bf04fb006fc235401bf001b006fc19a401bf053f006fc045401bf0125006fc073c01bf009f006fc23f401bf00df0072c23ec01cb06810072c242401cb00b30072c02fc01cb05410072c111c01cb061f0072c07ec01cb01bf0072c007c01cb02dd0072c0524028d009f80e78027e0e9e009f81748027e035a009f841c8027a01bf02b3006fc01fc01bf0487006fc02ac01bf07a3006fc122c01bf0493006fc223c01bf03dd006fc214401bf00cf006fc006c01bf035f006fc123c01bf0491006fc186401bf085f006fc151401bf0581006fc15dc01bf056d006fc1ccc01bf0883006fc028401bf00a5006fc218c01bf0669006fc045c01bf0879006fc049401bf0115006fc047401bf08d5006fc14fc01bf08bb006fc125401bf0323006fc254401bf0567006fc16ac01bf03c7006fc214c01bf03bf006fc151c01bf0597006fc16a401bf0661006fc136401bf074f006fc23f401bf059f006fc23ec01bf00b3006fc150401bf0633044c4033e06be00cf829e8033e123e03b4803fc02ac00ff07a3003fc028400ff074f003fc1a1400ff00a5003fc1ccc00ff02d5003fc0acc00ff0505003fc125400ff0493003fc122c00ff06c7003fc01fc019f02df0067c0564019f01530067c053c019f01570067c14f4019f00eb0067c033c01bf012b006fc0bbc01bf042f006fc168c01bf00b5006fc185c01bf08f3006fc0f7401bf0417006fc105401bf083f006fc041c01bf00fb006fc154401bf0121006fc060c01bf0947006fc189c01bf07f7006fc247c01bf0167006fc250c01bf02dd006fc089c01bf026d006fc0a3c0f2900b58174802d608b600b5822e802d610d600b580e88059a00ff06c7003fc02ac00ff07a3003fc028400ff074f003fc1a1400ff00a5003fc1ccc00ff02bf003fc01fc016b00cf005ac037c016b0183005ac02d40c6900df829e8037e05de00df84118037e02d200df80b58037e082e00df82318037e027208f28067c14f4019f06c70067c0294019f07330067c0acc019f04950067c124c019f04870067c1224019f048b0067c0b3c019f00cf006fc218c01bf086f006fc163c01bf0593006fc0f7401bf054f006fc151401bf0847006fc13a401bf0627006fc1fdc01bf0581006fc251c01bf0943006fc15dc01bf02a7006fc089c01bf056d006fc254401bf09a7006fc1cfc01bf0959006fc07ec01bf0207006fc07e401bf0205006fc0a9401bf02b1006fc1c0c01bf0707006fc1c2401bf07b3006fc24d401bf05af006fc14bc01bf0223006fc1b2401bf083b02a5402d6056600b58075802d60a7a00b583d1802d6092a00b58249802d6090e00b58244802d6091600b58169802d601e600b5807a802d6025600b5805a8037e059e00df80678037e10c600df82c78037e0a9e00df83138037e0fee00df84a48037e049600df84a18037e040200df80ff80c0a016b02b3005ac03ac016b0445005ac110c016b053d005ac0bbc016b074f005ac1a14016b02e9005ac1ccc016b02d5005ac041c016b0763005ac1054016b00b5006fc21ac01bf01d10411402d60f4600b58243802d6091200b582c9802d60a8a00b582c0802d60aee00b582b6802d6092600b58437802d607ba00b58423802d60b1e00b582a7802d60a7a00b58177802d6056600b58075802d60e6600b58479802d611d200b58231802d609ae00b580b9805a200ff06c7003fc1e8c00ff0685003fc1ccc00ff02d5003fc127400ff0493003fc125c00ff048b003fc032400ff007f005ac03e4016b00f1005ac1354016b00f7005ac26ac016b001b005ac047c016b085f005ac0f74016b040b005ac1514016b0847005ac1fb4016b08ff005ac1604016b0577005ac15b4016b0093005ac2544016b0935005ac05a4016b0171005ac060c016b0107005ac0374016b00df005ac106c016b0555005ac16bc016b06b1005ac1d0c016b0981005ac1c2c016b0083005ac23e4016b020f005ac07dc016b002b04d3401fe0192007f8363801fe0e9e007f8342801fe05d2007f8399801fe0926007f8098801fe0cba007f808a801fe024a007f80c1801fe039e007f822e801fe0272007f80b4801fe0f7a007f82d1801fe0266007f8066801fe00a6007f8072801fe0166007f803f802d605de00b5805a814fa01cb00c90072c197401cb045d0072c105c01cb0463009d4014e0566005381fe8014e07fe0052803fc04cc00ff0493003fc168c00ff0685003fc1b1c00ff00c9003fc04c400ff0183003fc05a400ff065d003fc04e400ff045d003fc047400ff0015003fc0b4400ff00e5003fc04ec00ff05f9003fc180400ff0465003fc229400ff007f009ec0af40c5d00e5815480396025200e58305803960c1200e5845280396011e001e805ac0454016b00cd005ac0494016b02b3005ac0b44016b063d005ac0144016b00b50072c112401cb00bf0072c229401cb05370072c04a40c1500cd81598033607ca00cd81f38013a015700a10055c1d3c015706850055c0294015707330055c0acc015704290055c10ac0157042d0055c213c015700e50055c03340157053d0055c22ec0157013d0055c02ac028b06c700a2c0324028b013100a2c1974028b011500a2c0494028b018300a2c1174028b013900a2c0504028b016900a2c02cc028b013300a2c02d4028b03e500a2c0f9c009d00b58092802d605a200b5805a80516017e01458452805160a6e014580948182a026706850099c22ec026706c70099c0324026701310099c060c026701690099c0b64026708530099c122c0267065d0099c1174026705470099c04e40267011d0099c124c026705a30099c0054026704550099c13bc026706210099c04ec026706cb0099c169c0267012f0099c04cc028b059900a2c1554028b009901aa402d6023a00b58363802d6002a00b58168802d60c4600b5836d802d610f600b58202802d60806007e8059c0acc016700250059c02fc016703f30059c0fe400a1) (ReplayFast.packedGroup 3 0x77800a801de0726007782d1801de0916007781c7801de0af2007782c0801de0a8a0077842f801de109a007781ee801de0b420077824a801de063e007781ab801de1142007781eb801de0b12007782bf801de0ada007784a8801de0ace007782d5801de05ee0077815f801de089200778057801de0c3e007782a0801de05520077800f801de044e0077840a801de00f20077803b80216010a038a803fc029400ff0733003fc0acc00ff02bf003fc125400ff0493003fc121c00ff0491003fc123c00ff048b003fc028400ff02e9003fc1a1400ff074f003fc02ac00ff07a3003fc01fc019f04d90067c0efc019f088f0067c0d7c019f03230067c0f74019f06190067c220c019f08510067c217c019f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x495003cc24dc00f3030b003cc256400f30125003cc045400f30121003cc26ac00f3031f003cc0d5c00f308a1003cc0f5c00f30589003cc15fc00f3056d003cc254400f30567003cc16ac00f302f7003cc029400f30733003cc124400f30077003cc02fc00f305df003cc0ac400f303f5003cc150400f30227003cc090400f301fb00fc401de0926) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x581003cc151400f3085f003cc213400f303dd003cc0e3c00f30493003cc0e4c00f305a3003cc122c00f30617003cc121c00f30489003cc164c00f3009d003cc168400f3) (ReplayFast.packedGroup 0 0xf30015003cc15e400f3))))))
def a9 : List (Nat × Nat) := [(41,0x23805c01e008003a013), (59,0x27411c07603541600ad03d01a80b604f026012c07c03c017008003a010), (60,0x2c20ec06a82c015a07a03701a80c205b028013c09803e01e00b803a010), (63,0x1e00d5056818405e01d), (79,0x15502c20da04001f40dc06b02f01700b6050027812403a00e), (89,0x14e08e01b80bc05c028013c08c03c017808003a00b), (90,0xf004001f40e206502e0140078030), (102,0x23805c01e008003a005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f816e801fe0732007f80d3806fa00f30015003cc15e400f30581003cc151400f3085f003cc213400f303dd003cc125400f3031f003cc0d5c00f308a1003cc0f5c00f30589003cc15fc00f3056d003cc254400f30567003cc16ac00f30493003cc0e4c00f305a3003cc0bdc00f3038f003cc122c00f3053d003cc230c0719003f800a800fe1142003f81eb800fe0b12003f824a800fe0926003f8245800fe00fe003f82bc800fe0afe003f81c9800fe071e003f817b800fe063e003f81ab800fe0b02003f82b6800fe0b46003f82a2800fe12a2003f842f800fe0ace003f8426800fe0b56003f81ee800fe007e0079829e801e61186038c801fc122c007f0493001fc0054007f007f001fc0e3c007f0579001fc1604007f0545001fc217c007f084d001fc0f74007f07ed001fc2104007f0393001fc168c007f0391001fc1c04007f08a1001fc0f5c007f0589001fc15fc007f00a5001fc1ccc007f0487001fc1224007f00c9001fc26ac007f0011001fc04c4007f0183001fc00fc00f307a5003cc013400f30617003cc012c00f307ab003cc01c400f30593003cc0e5400f3074103f740136002a004d81c8801360af2004d82c0801360a8a004d842f80136109a004d81ee801360022004d80b58013605ba004d849b801360936004d824c8013608a6004d809c801360a3a004d81cb801360e82004d838780a52007f0733001fc0294007f0015001fc01fc007f0391001fc15e4007f0581001fc1514007f085f001fc26ac007f0131001fc073c007f0183001fc07ac007f084d001fc0f74007f0011001fc0324007f048b001fc124c007f038f001fc1fb4007f0701001fc2284007f03d7001fc1624007f057f001fc121c007f0489001fc1c6c007f02c3001fc1cec007f073d001fc1a3c007f067b001fc0d9c007f0079001fc0134007f0085001fc0ba4007f0139001fc05bc007f003f0054c06fc015305930054c069c0153009301cc4013605b6004d839980136002a004d81c8801360af2004d82c0801360a8a004d842f801361356004d8098801360306004d84268013607ba004d8008801360192004d8249801360726004d82d1801360e02004d81c7801361142004d81eb801360b12004d82bf80136090e004d82448013605ba004d84838013602de004d801f801360b26004d809780136009a00a983a080e52007f0495001fc0054007f0579001fc1604007f0545001fc24dc007f030b001fc2564007f0733001fc217c007f09ab001fc04c4007f0125001fc044c007f084d001fc0f74007f0011001fc0324007f031f001fc0d5c007f08a1001fc0f5c007f0589001fc15fc007f056d001fc2544007f0567001fc16ac007f0701001fc0bdc007f0393001fc0b44007f0489001fc1e8c007f00a9001fc175c007f02a9001fc004c007f04c3001fc2074007f082d001fc02fc007f0897001fc0fa4007f03ef001fc1c1c007f0209001fc07dc007f05af001fc0354007d0079803f801e6002a007981c8801e60cf600798185801e60d1e007981b3801e60e7a00798399801e6014a007982bc801e60b02007982a2801e610be007984d5801e60262007980e7801e6030600798092801e6022a007980f5801e6109a007981ee801e6002200798064801e6092a0079818f801e606ae00798450801e607ae007982c4801e60afe007982b6801e612a2007982b3801e60b5600798249801e60726007982d1801e60e020079817b801e6071e00798245801e60c2e007982d0801e605ae0079803c802ae0f4600ab84c5802ae014200ab8055802be05ba00af80b7802be05b200af8093802be072a00af804c802be0f7203988055c1cf4015702c30055c1c6c015700150055c0e44015705790055c1604015705450055c217c0157084d0055c0f74015700110055c122c015704930055c0e3c015707ed0055c2284015703d70055c16240157057f0055c0afc0157049b0055c125c015708150055c0e2c015700850055c0ba4015701410055c12d4015701bf0055c0b64015707a90055c049c015701ab0055c0e54015702830055c1ac407310085800a802160af2008582c0802160a8a0085842f80216109a008581ee80216072e00858387802f200f30015003cc01fc00f30579003cc160400f30545003cc217c00f3084d003cc0f7400f3038f003cc124c00f30393003cc168c00f3048b003cc185c00f30391003cc19ec00f3073d003cc0b0c00f3071b003cc1ccc00f300a5003cc26ac00f30131003cc060c00f301eb003cc004400f300c9003cc1c0400f30487003cc122400f30593003cc04a400f3016f003cc0b7400f300790042c0e5c010b070f005e401e60e6600798052801e6002a0079817b801e6092a0079818f801e606ae00798450801e607ae007982c4801e60afe007982b6801e612a2007982b3801e60b56007982bc801e60b02007982a2801e610be007984d5801e6022a00798092801e6061600798426801e607ba007981c7801e60926007981c9801e60b4600798245801e60c2e00798243801e60912007982c9801e6013a00798050801e60b420079849b801e612b20079815f801e6092200798247801e600f2008582ca8021601a2008582e980216054a0085810480216010a00ab8381802ae096202288050c0acc014302a90050c07ec014300510050c1504014303f90050c0fd4017d0085824980216002a008581c9802160b460085824580216071e008582bc802160b02008582a28021610be008584268021607ba008582d080216092a0085849b802160616008584ac802161142008581eb802160b12008582bf802160ada0085815f8021604120085840a8021611720085833a802160dda0085837d802160e0e008581c5802160fb2008581248021609fa0996803cc124c00f30015003cc0e4c00f305a3003cc122c00f3038f003cc15e400f30581003cc151400f3085f003cc213400f303dd003cc168400f300a5003cc1ccc00f302b3003cc0afc00f300790042c112c010b01b10042c1f24010b038b0042c0aa41029) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa982b6802a612a200a982b3802a60b5600a98174802a605ee00a98170802a60e6600a9816a802a6090e00a98244802a6010a00a980df802a605ba00a9809f802a604f600a984b1802a60b2600a9816c802a6009200a9828b8046a010b04930042c122c010b02db0042c251c010b00150042c15e4010b05810042c1514010b00790042c24dc010b094d0042c0b9c010b01af0042c069c010b038b0042c0e64010b06ad0042c12bc010b029f0042c128c010b0249026f401fe0926007f8245801fe05b6007f84a3801fe002a007f82bc801fe0b02007f82a2801fe00f2007f849b801fe129a007f8174801fe05c2007f824d801fe092e007f8172801fe0dc2007f8131801fe0512007f813d801fe04fa) (ReplayFast.packedGroup 2 0xa9800a802a60af200a982c0802a60a8a00a98342802a60e9e00a9803c802a6134200a9842f802a6135600a983ed802a6039e00a9803f802a6072a00a9838e802a6092600a98245802a6126e00a984a6802a6092a00a9818f802a606ae00a98450802a607ae00a982c4802a60afe))))
def a10 : List (Nat × Nat) := [(31,0xf006a82b40c201d), (38,0x2e00f006a82b410006b028013c06002e), (60,0x35409c02e), (63,0x5f01f20f106a82c010007d035817007802e), (66,0x8003c41aa0b003e81ec0d602e), (80,0x2aa05382380ad04882340dc05e02e014009e04601e008003a004), (84,0x4001e20d505801f40d606102e00c005c01d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd582a280356003600d580af803560b0200d582bb803560ada00d584a8803560ace00d582d58035609f600d580588035610de00d583d180356018600d5809f803560bae00d5800980356017e00d5840e8130a016307330058c02940163074f0058c0454016300cd0058c1414016304930058c122c016302db0058c251c0163048f0058c1244016306190058c0f6c016300fb0058c01fc016304950058c014c016304590058c217c016305450058c1604016305770058c15b4016309510058c159c016305ab0058c13ec0163015f0058c006c0163003f0058c218c016300b1006ac027c01ab009b0441402be11fe00af8365802be02ba00af80d3802ba0193074f0064c124c0193048b0064c0b6c019309470064c113c019307330064c0b54019304870064c12240193048f0064c032401ab00cf006ac0f7401ab07ed006ac23fc01ab0555006ac1b2c01ab015d006ac02bc01ab01e7006ac07c401ab06a5006ac070401ab01bf006ac067401ab013f006ac041c01ab050b006ac218c01ab084f006ac03cc116d00bd83a7802f6007e00bd8370802f60d4e00bd836e802f605da00bd8249802f6091600bd816d802f6128e00bd8227802f600fe00bd8052802f60e6600bd8159802f6057e00bd838d802f60d0200bd805e8035603be00d580f58035603e200d5806480356019e00d5841c80356038200d580df8035607ba00d5823480356027e00d583f68035611fe00d582aa80356030a00d5806880356109e00d5807b8035601e600ea8068c1ccc01a300530068c033401a302d50068c0acc01a302d10068c127401a304870068c122401a3048f0068c122c01a307db0068c042c01a308630068c034c01a300e10068c17d401a305f30068c22dc01a300310068c1f3401a3004f0068c011c01a302a9000f402f60e3600bd83a7802f6007e00bd8370802f60d4e00bd8176802f6092600bd8245802f605b600bd84a3802f600fe00bd8052802f60e6600bd805e80346039e00d1806480346019e00d181ee8034611fe00d180ae802ba019f05050067c121c019f04910067c123c019f06190067c0f6c019f00fb0067c006c019f07db0067c030c019f086304284032605aa00c980d680326034e00c9847f8032607a600c981ee80326110600c984278032601a6010a805ec1a4c017b06e1005ec1a9c017b06dd005ec1ba4017b02ed005ec19dc017b0737005ec1274017b049b005ec02f40193046b0064c069c019301bd0064c0f4c019303790064c06140193039d0064c088c046500bd8349802f60d0200bd838d802f60dc200bd8353802f60dba00bd8176802f6092600bd8245802f605b600bd84a3802f605c200bd8282802f6092200bd8247802f6037e00bd816e802f608d200bd8057802f607ba00bd830c802f607b600bd807d802f611aa00bd8449802f60a7e00bd818c802f606f200bd84a6802f604a200bd8132809e2015f04930057c122c015f02db0057c251c015f044f0057c1414015f04910057c123c015f07ed0057c23fc015f05550057c224c015f01db0057c075c015f00fb0057c0624015f00f30057c165407b5007f801f801fe0e6e007f8170801fe014a007f800a801fe0926007f8245801fe0af2007f81c9801fe0212007f82c0801fe0b46007f8342801fe0e9e007f82a2801fe10be007f8426801fe07ba007f803c801fe1342007f84d5801fe0fb6007f80f5801fe034a007f80e7801fe00fe00af838d802be015600af8229802be010a00af8353802be073200af80d380c72010b04930042c122c010b02db0042c251c010b00150042c15e4010b05810042c1514010b00790042c24dc010b094d0042c0ba4010b08a10042c0f5c010b05890042c15fc010b056d0042c0d5c010b02e10042c0214015f01bf0057c0b74015f027b0057c258c015f02650057c1a5c06cd00ab839d802ae092600ab8245802ae002a00ab82bc802ae0b0200ab82a2802ae00f200ab849b802ae129a00ab842f802ae109a00ab81ee802ae05c200ab8084802ae0d0a00ab81c9802ae0b4600ab8450802ae07ae00ab82c4802ae0afe00ab82b6802ae06ae00ab81c7802ae0e6e00ab830b802ae0b4200ab8054802ae04de00ab813d802ae12c600ab813b802ae05b200ab834b802ae049200ab81b3802ae04ce00ab81ca802ae0e3a00ab80cf802ae05c600ab80c3802ae031e00ab81cc802ae053a00ab835a80e2200ff003f003fc0b8400ff0109003fc1a1400ff00a5003fc005400ff0579003fc160400ff0545003fc01e400ff09a1003fc217c00ff09ab003fc1f6c00ff01a5003fc07ac00ff0111003fc24dc00ff084d003fc0f7400ff0495003fc0c7c00ff0357003fc228400ff03d7003fc162400ff057f003fc15b400ff0951003fc159c00ff05ab003fc124c00ff0393003fc168c00ff02f7003fc0e3c00ff0737003fc1ccc00ff0487003fc122400ff048b003fc01fc015705a10055c09bc015700a90055c258c015709610055c0124015704bd0055c00ac015700170055c003c015705930055c000c098500a9800a802a60af200a982c0802a60a8a00a9842f802a6109a00a981ee802a6071e00a98249802a6072600a982d1802a6091600a9830b802a600f200a984d5802a60d0a00a98450802a607ae00a982c4802a6093a00a9824d802a60cee00a98374802a60d4e00a98370802a6073200a981ca802a6030e00a983e9802a60f8600a9838e802a60daa00a980d5802a60de600a982bd802a6071600a981c4802a604620234803fc1a1400ff0015003fc15e400ff0581003fc151400ff0079003fc268400ff085f003fc26ac00ff07db003fc073c00ff01eb003fc213400ff03dd003fc1d3c00ff02e9003fc124c00ff0393003fc168c00ff08a1003fc0f5c00ff0589003fc127400ff049b003fc122c00ff0453003fc01fc015303950054c02a4015706770055c1ba4015706a70055c0e64015701a70055c056c015701c10055c1dcc0157031d0055c06140157018b0055c1bd40157057b0055c0e240157038b0055c08c40469) (ReplayFast.packedGroup 3 0x5a5005ec0b6c017b0947005ec01fc017b003f005ec0294017b0505005ec1244017b048f005ec0bb4017b06dd005ec1a9c017b06e1005ec02f401ab0657006ac155c01ab03d1006ac210401ab06cb006ac0f7401ab0619006ac033c01ab03db006ac07ac01ab00fb006ac006c01ab00ed006ac24ac01ab01b3006ac0624110500bd801f802f60dc200bd8353802f60dba00bd8176802f6092600bd8245802f605b600bd84a3802f608b200bd803f802f6014a00bd8399802f60a0a00bd824a802f6091200bd8248802f6091e00bd83a7802f6017a00d580648035603d600d5808a80356024a00d580e780356019a00d5802980356107200d580578035607ba00d5830c8035607b600d5842f8035601f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd5824980356091600d5816d80356128e00d5824780356092200d5830c8035607b600d5807d80356003600d5822b8035610a600d58227803560a8e00d582cb803560b4a00d58087803560aae00d581e88035601da00d5836580356125200d580d98035603120882805ec115c017b0493005ec214c017b048b005ec113c017b0547005ec165c017b) (ReplayFast.packedGroup 0 0x3560a0a))))
def a11 : List (Nat × Nat) := [(63,0xd5056818405c01d), (66,0xbe04001e20d505802000fa06b02e00f006202e), (84,0x17e0bc04041e20d503e81a80c202e), (85,0x17e0bc03c41aa0ad035018406202e), (87,0xe0617e07f03e01aa08003e81ac0c202f), (88,0xddc16106a82b410007d035818409201d), (94,0x2020d505681ac0c201d), (100,0x16007f03f01f00d504001f40d606102e00c005e01d), (103,0x37705801ce0d504001840b801d), (104,0x16008e03f81aa08003f81e80f206e03201840bc05c026012807c03c01a00b003a010), (106,0x37705f81fc0f8078835415a08003e01ac0c202f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x739005ec1a34017b0685005ec1bbc017b0103005ec043c017b0327005ec0f54017b0841005ec0d8c017b03c3005ec0f44017b03dd005ec254c017b0547005ec1864017b0569005ec167c017b0621005ec217c017b026f005ec2614017b0275005ec12e4017b0545005ec09ec017b0277005ec006c017b053f005ec1604017b0267005ec0944017b0577005ec0ddc017b08a3005ec15b4017b0061005ec2544017b08cd005ec159c017b0081005ec16ac01c9009f801f8027e0926009f82458027e05b6009f84a38027e017a009f804f803260d1a00c98342803260dde00c980878032607aa00c9806f80f42013f00bd004fc124c013f048b004fc0b6c013f0947004fc113c013f0459004fc01fc013f003f004fc1cdc013f02e1004fc0294013f0733004fc0b54013f0487004fc1224013f0491004fc123c013f009f0064c033c019303dd0064c2104019307ed0064c040c019302e90064c1d3c019300b10064c13a40193094d0064c14f4019300f90064c0b3c019300c30064c218c019306250064c2684019304df0064c09dc0193058f0064c042c019305450064c098c019304a30064c0994019302dd0064c0f64019305810064c1554019303db0064c15dc019300d30064c16540193056d0064c15c4019301ad0064c1a4c019301bf0064c0324022701c90089c035410f100f9816a803e6020e00f98262803e60ca600f98427803e601ee00f9808f803e611fe00f9806e803e601be05548058c0b54016304870058c12240163053f0058c0bc4016302ef0058c1294016304ab0058c12a4016306a30058c137c016302cf0058c041c016304c50058c260c016304150058c1e8c0163011f0058c163c016300f102a74027e017a009f82498027e0916009f816d8027e128e009f82278027e00fe009f801f8027e0e6e009f81708027e014a009f83998027e05aa009f82488027e091e009f808e8027e03d6009f808a8027e039e009f80588027e07ba009f84208027e0fda009f80818027e05d2009f83a78027e00a6009f804f803e601f20113829f8044e05e2011382558044e0952011383518044e04f6011381728044e05ba011380578044e037e011381758044e05ce011383af8044e095e011381698044e0d52025c807cc0ba401f308a1007cc0f5c01f30589007cc15f401f30573007cc116401f30953007cc15a401f30493007cc115c01f305a3007cc122c01f302db007cc251c01f3044f007cc0b8401f30015007cc125401f304e9007cc253401f3053d007cc09ec01f304df007cc232c01f302dd007cc092401f30251007cc06fc01f308a3007cc0b9c01f30473007cc06bc01f301a7007cc23fc01f30659007cc0b3401f306ad007cc01f401f3068101864027e0e66009f808a8027e0e9e009f80298027e05d2009f82458027e0926009f82278027e0fda009f80f58027e0246009f822b8027e0b46009f816d8027e128e009f822c8027e05b2009f82508027e094a009f81318027e0946009f81328027e05e2009f80578027e0aaa009f829e8027e0a7e009f81758027e1196009f806a8027e01f2009f804f8044e05a60113814e8044e0ebe0113811f80a4201f308a1007cc0f5c01f30589007cc15f401f30573007cc125401f3095d007cc16ac01f306c9007cc159c01f30951007cc15d401f30693007cc1a540d49009f83998027e022a009f83a78027e019a009f80e78027e05d2009f841c8027e034a009f80928027e0246009f82298027e089e009f822b8027e08b2009f84508027e07ae009f82c48027e0afa009f81688027e0922009f82478027e09f6009f807a8027e0aee009f82c08027e0a8a009f842f8027e0e3a009f84d08027e017e009f807c8027e0aea009f83498027e0d2a009f83528027e033e009f83678027e0876009f80cb8027e0f46009f82ca8027e013e05fe807cc045c01f30491007cc123c01f30935007cc21e401f306c9007cc20bc0b2900f5824a803d60ada00f582b8803d612a200f5849a803d60d2600f582b381f7201e704870079c122401e7058d0079c10240b2100d581758035604b600d5835480a72016301eb0058c0474016301110058c045c016300bd0058c214c0163048b0058c113c016305470058c124c016302db0058c251c016304590058c01fc0163003f0058c1cdc016307330058c1414016304950058c12440163048f0058c21fc016306190058c0f6c0163085f0058c03ec016305450058c23540163001b0058c057c016305810058c14fc016305770058c25340163056d0058c2544016305670058c16ac016300b1006ac040c01ab010f006ac0bec01ab04fb006ac035401e702eb0079c039401e704df0079c128c01e702650079c15c401e706930079c1de401e703530079c096c01e706a9014e4039605f600e5827d80396091e00e58248803960c3200e5842f803960a8a00e582c0803960aee00e582b68039611aa00e5829f80396093a00e5824b80396059e00e5812880396134e00e58496803960d0200e5846780396005600e582868039606a600e581bb80396054a00e58199803960e1600e583a48083a01bf049b006fc125c01bf02e5006fc098c01bf027d014440356021e00d5828280356092600d582458035605b600d584a380356091e00d58248803560c3200d581ed8035601f600d580af80356003600d5822b8035610a600d58227803560a8e00d582cb803560b4a00d5824d80356092e00d582ab8035601aa00df83658037e05ca00df81318037e03aa00df817180a22016304950058c14140163087f0058c11640163048f0058c1244016306190058c217c016305450058c1604016305770058c15b4016309510058c159c016305ab0058c01fc016304930058c122c016302db0058c251c016303db0058c03ec0163015f0058c006c016301cf0058c0494016301150058c0294016307330058c1224016302e90058c1d3c016308390058c02c401bf00cd006fc21bc01bf04fb006fc1e8c01bf00c3006fc04fc01bf05d7006fc004c01bf00bf006fc20740985) (ReplayFast.packedGroup 3 0x7b813a801ee05c2007b8137801ee04ee007b8167801ee04f6007b8133801ee05b2007b8320801ee05d6007b800a801ee1142007b81eb801ee0b12007b82be801ee0ae6007b8429801ee092a007b8081801ee064e007b81b1801ee0786007b81bb801ee1082007b84a9801ee0a8e007b8349801ee07ba007b82b4801ee0c42007b84c2801ee0972007b80b0801ee00c2007b800d801ee0a7e007b8262801ee11f6007b84b0801ee0492007b808e801ee0bce007b8451801ee00f600c9817180326059a029c805ec027c017b007f005ec00fc017b0737005ec0b84017b0733005ec2284017b03d7005ec1624017b057d005ec15cc017b0853005ec1254017b0491005ec123c017b048b005ec1c7c017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4910064c18640193085f0064c1514019305810064c15dc0193056d0064c15ac019305690064c1a4c019305050064c21fc019307330064c1254019304870064c14f40193053f0064c006c019309610064c1314019309a70064c228c019301110064c12f40193002b0064c005c019300090428401ee0e6e007b8249801ee0916007b806f801ee128e) (ReplayFast.packedGroup 0 0x64c123c0193))))
def a12 : List (Nat × Nat) := [(61,0x10007f83e41e20d505682000f806a030817005e020), (79,0xd505681ac0c201d), (88,0x3b585802000f1073835419c0b004001840b8020), (94,0x2000d505682040c201d), (100,0x6ee0e304001e20ec06a82000c205c02800bc05201d), (106,0x2000ff07b03b819e09f), (111,0x2000ff07c83c41ce0d5), (114,0x1d00e2e6ee2aa04401f80f106a83440f805e02780bc04001d), (121,0x1a70ce60d5), (122,0x2fc05841aa0a804f01b80bc02f011008001c004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x145824a8051609260145824880516092e01458247805160916014584a68051609d201458313805160fee014584a38051612860145813780516044e014583208051604da01458173805160526014583898051604560145815c80516128a01458163805160e8a0145811a80516050e014581188051605c6028080a0c14f40283085300a0c12540283049300a0c121c0283049100a0c123c0283048b00a0c0d84028303c100a0c15540283032500a0c0f34028303b900a0c151c028307ed00a0c169c0283091f00a0c1fdc028303dd00a0c259410dd013f8429804fe0926013f8245804fe0d02013f8349804fe0252013f809e804fe0236013f81e0804fe0aaa013f81e6804fe062a013f81dc804fe0a8e013f82d3804fe12c2013f81378167a027b053d009ec2284027b03d7009ec1624027b057d009ec0dbc027b0355009ec15d4027b036d009ec0bd411d101298249804a609160129807c804a6023601298183804a606de012982b8804a606e6012982bb804a60b46012982c0804a60a8a0129842f804a6126e01298426804a612c2012981ee804a604de05a0808dc126c02370497008dc099c023707470141403e610a600f98249803e6091600f981e0803e60aaa00f981e6803e6062a00f982a3803e60fda00f982d3803e60b3e00f981ee803e604de00f9846a803e612c2053e8004c027c0013007f0004c00fc001308530004c1254001304930004c12440013048f0004c122c00130009007cc0d8401f303c1007cc155401f30325007cc0be401f303cd007cc151c01f307ed007cc169c01f3059f007cc0f7401f3049f007cc09bc01f30619007cc190401f3085f007cc0f4401f30545007cc1d3c01f30581007cc15dc01f3056d007cc254401f30567007cc16ac01f3007b007cc1a0401f30963007cc14fc01f308d504c4401ee091e007b8248801ee0c32007b842f801ee0a8a007b801f801ee0e6e007b804f801ee0b3e007b813a801ee05c2007b8137801ee04ee007b8167801ee093e007b8310801ee0012007b805e801ee00fe007b8052801ee0e66007b8159801ee0926007b8044801ee0a7a007b829f801ee0036007b8309801ee11f6007b8124801ee098a007b83d8801ee023a007b808a801ee024a007b8147801ee0166007b82a6801ee0d9a08988004c02f40013009f0004c01fc0013003f0004c1cdc001302e10004c0294001307330004c2284001303d70004c16240013057d0004c15cc001304950004c124c0013048b0004c037c001309470004c09bc001302750004c09ec001302770004c1904001302d90004c099c001302cf0004c01ec0013074f0004c03e4001303dd0004c211c001309530004c15a4001301290004c14f40013053f0004c2584001302490004c00240237056d008dc15d402370577008dc1a4c02370581008dc15140237085f008dc161c023709ab008dc168c023704c5008dc047402370115008dc073c02370053008dc21ac023708a3008dc185c02370061008dc2334023702cd008dc1b3c02370975008dc09fc0b150009806f8002602520009829f8002612c20009829e80026092600098423800260916000984a38002604ea0009839980026092a00098243800260912000984a88002612c6000982b3800260d0200098011800260012011b81b78046e0ae2011b818d8046e06e6011b82bb8046e0b56011b82d18046e0b02011b830b8046e0a8a011b842f8046e1356011b82628046e0222011b83c38046e0056011b800b8046e0b26011b804e8046e0836011a8004c1ccc0013074f0004c1a04001309770004c008c001304930004c211c001309510004c159c001308410004c12540013048b0004c04ec001307bd0004c21ac001305a30004c169c001306170004c018400130009009ec0444027b013d009fc1f6c027f0545009fc26ac10bd0009824a80026005600098291800260012013f82d5804fe0862013f82168047a027b0081009ec0444027b08cd009ec1f6c027b06cf009ec196c027b027f02c2404ee038a013b80e3804ee0a46013b8029816aa025302b30094c04cc025305450094c1604025305770094c15b4025305710094c1a4c025101338243804ce091201338475804ce0816013382078164a025302b30094c045c025303db0094c124c025308470094c1d3c025307330094c1254025309510094c159c025301210094c104c0253086b0094c0714025301c70094c073c025300530094c1f6c025305ab0094c26ac025303b30094c258c0253050902914048609260121815980486022e012181ed804860b0e012182d18048605de0121817880486108e012183998048605aa012182458048612f60121830b80486131201218051804860fee012184b08048612c6012184748048607ca0121847a8133a022f02ef008bc124c022f0847008bc1414022f0487008bc1224022f03d9008bc044c022f097b008bc262c022f0551008bc1e8c022f091f02c74044e090e011382448044e0816011382078163a01f30733007cc029401f3003f007cc01fc01f3009f007cc02f401f3007b007cc1d3c01f30737007cc124c01f3048b007cc037c01f30947007cc09d401f302e1007cc09bc01f30277007cc0b3c01f3027b007cc099c01f302b3007cc124401f3048f007cc186401f3085f007cc151401f30581007cc15dc01f30571007cc1a4c01f300c90044c022401f3040b007cc103c10dd0089817780226091e00898248802260c320089842f802260a8a008982c0802260aee008982b68022607b60089839b8022609260089824580226128e0089813a8022605c2008981378022604ee008981678022605aa0089828280226092a008982438022612f6008982a8802260c4e008983fb8022612c2008984a180226134e008981138022604da0089817380226051e008982a6802260d9a00898044803e6109e00f983d1803e6110600f98428803e6088a00f9820a803e6123e00f98083803e6024208348044c0b54011304c50044c133c011301210044c23a4011304050044c101c0111) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x14f82458053e017a014f80048053e0566014f804f8053e028a014f80a48053e0a7e014f84a68053e00fe014f809f8053e0e6e014f81708053e014a014f83998053e1142014f81eb8053e0b12014f82be8053e0ae6014f824a8053e1082014f84238053e11fe014f80818053e12a6014f83658053e01ee014f80b18053e05d2014f83a78053e0ad2014f84368053e0b46014f830b8053e0b42014f81378053e12c2014f813b8053e059e014f82628053e022a014f84588053e00a608a280a6c0acc029b003f00a6c027c029b000900a6c0514029b007f00a6c04fc029b00bd00a6c0294029b073300a6c126c029b048700a6c125c029b040b00a6c103c029b03c500a6c2144029b06cb00a6c03dc029b016300a6c0f74029b084100a6c040c029b02e900a6c1d3c029b086b00a6c0734029b01f100a6c1a94029b01d500a6c0b24029b02e3014340526013e0149803f80526007e0149805280526092601498243805260912014982478052609160149846a8052609720149827680526096e014981ee805260f460149845b8052610820149847f80526085e01498078805260206014983658052602c6014982d18052605d2014983a7805260352014980eb805260c2e014980f8821aa028b050500a2c124c028b048b00a2c14f4028b014100a2c0514029303b700a4c0ecc0293055100a4c168c0293098900a4c0f6c0293089f00a4c127c029305a101ee4051602360145839b80516057e0145824e805160936) (ReplayFast.packedGroup 0 0x14f801f8053e0926))))
def a13 : List (Nat × Nat) := [(4,0x4001fe0d505681e00c201d), (61,0x74038b9bb8aa810007f835415a06101e00c003a004), (68,0x6ee0e384001fe0f1073035415a09c04001a80c205c01e00c005e020), (124,0x10007c03c41aa0ad03c01a809e010), (137,0x1a701aa065), (139,0xe066b00e383981aa09c), (141,0x2000f90788354152078), (144,0xe065d00e384001e20ec073035410006a03201840b805001e00c005e01d), (148,0x100078835415a078035013c050010), (153,0x6730e383981aa09c), (157,0x57e0be82480b805001e00c005202000e804401c004), (158,0xd505401a809c028), (159,0x8003c41aa0ad03c01a806202f), (160,0x1f00d504e01e00d404e), (162,0x10007f03c41aa0ad04e01e00d404e), (164,0xe383f81aa0ad040018409e01d), (166,0x8003e41aa0ad03c01940c201d), (167,0x38184001aa0ad03c01900c201d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56d0058c169c016309510058c269c016300b1008cc16bc0233048d008cc1c240f150107816a8041e130601078083804660ca60119806e8047a01f3003f007cc124c01f3048b007cc253401f3007b007cc040c01f3074f007cc002401f300bd007cc01fc01f30737007cc0b8401f300a5007cc1ccc01f302d5007cc121c01f30489007cc123c01f302cf007cc030c01f30863007cc189401f300b9007cc268401f304df007cc09dc01f3010b007cc151401f3026f007cc034c01f30581007cc251c01f308b7007cc15dc01f304a3007cc099401f3056d007cc035401f30571007cc24d401f30693007cc1a5401f306c9007cc01140eb100e5805e80396007e00e5839b8039605c200e5805280396092600e582458039611aa00e5800d803960a7e00e584a68039601ca00f98067803e60fb600f984a3803e6059e00f98137809da01cb00e5007cc100c01f30401007cc123c01f30491007cc186401f3085f007cc151401f30581007cc15dc01f3056d007cc15ac01f30569007cc00fc01f30493007cc122c01f308d5007cc14fc01f3094d007cc141401f3087f007cc002401f302e5007cc02f401f3007f007cc1ccc01f30495007cc121c01f30111007cc047401f30119007cc069401f300f900a2c228c028b09a700a2c032c028b068100a2c2124028b04bd00a2c00ac028b071900a2c1b24028b001700a2c0d14028b085100a2c0354028b00dd00a2c1074028b02e300cf403e6092600f98245803e6129a00f9839b803e612c200f98128803e604de00f9826f803e6128e00f9816c803e604ca00f982b8803e60d2600f9834a801b201cb003f0072c01ec01cb01030072c1d3c01cb00a50072c1ccc01cb00f90072c045401cb00cd0072403e6091e00f98248803e60c3200f9842f803e60a8a00f982c0803e60aee00f982b6803e611aa00f9829f803e6003600f9805e803e6007e00f98052803e60e6600f9816a803e6092600f98245803e6019e00f98292803e6128e00f981378258a01cb04950072c141401cb087f0072c123c01cb04910072c186401cb085f0072c151401cb05810072c15dc01cb056d0072c254401cb05670072c16ac01cb003f0072c124c01cb048b0072c235401cb053f0072c253401cb007b0072c040c01cb074f0072c0ba401cb00090072c02f401cb007f0072c1cdc01cb00a50072c1ccc01cb01230072c044401cb01cf0072c032401cb09630072c269c01cb02dd0072c09bc01cb02510072c06fc01cb09470072c137c01cb02e70072c128c01cb02650072c12bc01cb05710072c0b3401cb06930072c1a540d4900c9827d803260e6600c9824380326055a00c98065803260d0200c983e280326005600c9800b80326001e00c9842880326000604c2803dc02f400f7009f003dc01fc00f7003f003dc1cdc00f702e1003dc029400f70733003dc0b5400f702b3003dc214c00f70505003dc125400f70491003dc123c00f7048b003dc210400f703dd003dc21fc00f70619003dc0f6c00f7085f003dc0f6400f70545003dc044c00f70581003dc151c00f70577003dc188400f7059f003dc15b400f70455003dc09bc00f70951003dc190400f70567003dc16ac00f7013f003dc006c00f700c9003dc235400f70275003dc14fc00f70277003dc258c00f702cf003dc1a0400f70525003dc133c00f70111003dc01ec01cb074f007240326108200c981ee80326056600c9804f80326027e00c9800d80326092a00c982828032610fe00c9842980326091600c9824780326092200c9830c8032607b600c981ec80326022600c982a3803260c4200c9822a8032610be00c982a2803260b0200c982bb803260ada00c984a8803260ace00c982d580326007e00c982cf8032604de00c9805e8032600fe00c9839b80326014a00c983998032605aa00c9824e80326092e00c980a48032601f200c9829f8032601920145817e8051612c6014584b0805160ae20145827d80516019601458340805160a4a01458498805160222014582868051600560145819a80516054a014583a4805160e16020e809fc214c027f048b009fc123c027f0491009fc2104027f03dd009fc1864027f03db009fc0f64027f0113009fc151c027f0621009fc1154027f085f009fc1514027f0581009fc15dc027f056d009fc1414027f053d009fc1544027f08e9009fc247c027f04110437403e6013e00f98429803e6091600f98247803e6092200f98420803e607ba00f9830c803e607b600f981ec803e6022600f982a3803e60c4200f98004803e6030e00f9803f803e60d9600f9801f803e60b3e00f98137803e60c8200f9822a803e610be00f982a2803e60b0200f982bb803e60ada00f98172803e6017a00f98052803e60e6600f9816a803e6029200f9800d803e6125600f9829f803e603d600f982928258a001300bd0004c027c0013007f0004c00fc001300a50004c1ccc001302d50004c0acc001308530004c124c0013048b0004c002401f3013f007cc051401f3014d007cc0f0401f30555007cc0f4c01f303cd007cc03e4029f054700a7c169c029f00f700a7c058c029f002300a7c1494029f08b1031040536017a014d8004805360566014d801f80536013e014d80a2805360292014d803f805360e6e014d80528053610a6014d824880536091e014d8245805360236014d80a68053e0a8e014f80a78054e07ba0153830c8054e10be015382a28054e0b02015382bb8054e0ae2015380648054e04de015382cf8054e014a015380a68054e029e015381ee8054e017a015382498054e09160153801f8054e0e6e0153803f8054e0012015381598054e013e015380a28054e02920153808d8054e091e015382488054e0c320153842f8054e0a8a015382c08054e0aee015382b88054e0192015381378054e128e015380678054e0246015384408054e027e015383998054e0206015382d38054e0e9e015382cc8054e0d96015380418054e059206a48064c124c0193048b0064c14fc0193094d0064c0b84019302770064c0b3c0191) (ReplayFast.packedGroup 4 0x3f003f000fc01ec003f0103000fc1d3c003f02e9000fc0024003f02e5000fc02f4003f009f000fc01fc003f0737000fc0b84003f00a5000fc1ccc003f02bf000fc2284003f03d7000fc1624003f057d000fc15cc003f02d1000fc1254003f0493000fc121c003f048f000fc122c003f00e5000fc0f74003f0847000fc254c003f0569000fc02c4003f0115000fc0494003f0183000fc073c003f0053000fc0334003f07bd000fc21ac003f05a3000fc185c003f08cb000fc1684003f02d7000fc12e4003f026f000fc09d4003f053f000fc2584003f027b000fc09dc003f08a3000fc0b64003f02cf000fc0924003f0243000fc1ec4003f02e7000fc06fc003f01c1000fc0614003f00e1000fc051c003f0873000fc030c003f014b000fc0374003f009d000fc174c003f00f9000fc1814003f00f1000fc02fc003f00b3000fc187c003f05ef000fc0aa4003f0003000f403e60e6600f98214803e6109e00f9805f803e60166041e8070c1e8c01c304210070c213c01c3098b005f4030e0bfa01468058c124c016300e50058c0f74016308470058c01ec016300090058c02f40163003f0058c1cdc016300a50058c1ccc016302d50058c121c016304890058c123c016301070058c030c016308630058c1894016300cb0058c2684016300f90058c163c0163010b0058c15140163053f0058c0f64016300e10058c1604016302f10058c0f6c016305770058c161c0163))
def a14 : List (Nat × Nat) := [(4,0x2000d505681e00c201d), (15,0x4001fe0d5056818409e01d), (61,0xe8010006a82b40c201d), (97,0x1d807003681a80c80540260120058004), (100,0xddc55408803540c204f0178074022004), (131,0x16006a82000f206102e014009e020), (159,0x74006a82700d404e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f82a2800be0b02002f82bb800be0ada002f80178025e1312009784a68025e0c4e009783fb8025e1286009781138025e04da009781148025e0456009781738025e0526009780fd8025e08fe009781658025e134e0097811e8025e0d02009781628025e0146009783528025e01220097804b802c6039a00b18066802c6038200b18474802c6030a00b18201802c60a9600b18118802c606b200b180c581322014706950051c1b5c0147013d0051c088c0a95002f8159800be00f6002f829e800be0266002f82a2800be0b02002f82bb800be0ada002f8177800be0e9e002f801f800be0926002f8245800be128e002f8137800be0012002f836e800be0dd2002f8176800be00fe002f839b800be014a002f8399800be057e002f824a800be08a2002f8209800be10d6002f81d9800be12a2002f80e2800be038e002f83fb800be0ace002f8029800be1286002f82d5800be044e002f82a1800be0452002f8452800be07da002f8154800be03f6002f8187800be0d02002e803dc00fc00f70009003dc1b8400f706a7003dc1b7400f702ed003dc01fc00f700a5003dc01ec014703c50051c0f04014701130051c0f0c014703d90051c1d3c0147086b0051c0f6c014701f10051c02240147053d0051c13a4076500898365802260922008982478022611260089807b802260352008984948022603120594803dc0b5c00f7049f003dc00fc00f70009003dc1b8400f706a7003dc1b7400f702ed003dc027c00f7007f003dc029400f70853003dc141400f70493003dc124400f7048f003dc122c00f70547003dc188400f70103003dc007c00f705a3003dc169c00f705a1003dc155400f70599003dc0f7400f706cb003dc186400f700cf003dc0f6c00f701eb003dc03ec00f70893003dc03dc00f701a9003dc24a400f7018904414007e0566001f82178007e0856001f81e78007e0f7a001f80758007e0d96001f80f8814820013009f0004c01fc0013003f0004c1cdc001300a50004c1ccc001304930004c122c001300bd0004c0024003f02e5000fc01ec003f0103000fc0ba4003f074f000fc007c011300890051c028c0163053f0058c2534016309610058c0944016302dd0058c09bc016304df0058c251c016302d90058c0b5c016302650058c02c4016703db0059c217c016703d90059c1514016701130059c1604016705770059c15c4016706930059c1a54016700b30065c11d4019704770065c1fc4019701d300d0402ce092600b38245802ce128e00b38399802ce0b4600b382d3802ce0b4200b382cc802ce07ba00b38365802ce019e00b3809181a92016302e90058c124c0163048b0058c2134016305870058c0f74016305a30058c23fc016306170058c1b2c0163086b0058c0dbc016301cd0058c1a4c0163069503524028e011200a3800f8028e017a00a3804f8028e007e00a382498028e091600a380a48028e016200a381ed8028e113e00a382c38028e07ba00a382d18028e014600b381d9802ce09d200b384b0802ce04de09468058c1414016304930058c122c016300fb0058c1544016309470058c09bc12c100a382458028e0c2e00a382d08028e05ae00a381378028e12c209888044c007c0113003f0044c01ec011301030044c1d3c011300090044c02f40113009f0044c01fc011300a50044c1ccc011302b30044c1414011304930044c122c011300a30044c14f4011300890058c0edc016303b30058c1544016309890058c168c016303db0058c227c0163049f0058c168407b900a382498028e091600a38051802c6063200b184d3802c6061e00b18189802c60d9600b1807b802c60ada00b182d1802c60aee00b182c0802c60a8a00b1842f802c6133a00b18426802c603d600b181ee802c60f8606168051c1d3c014702e90051c1ccc014704930051c032c014706810051c008c014701070051c25dc014701110051c0474014701eb0051c0454014701cf0051c18ec014700530051c1ef40147086b0051c003c014705a70051c1664014706cb0051c03dc014707f50051c2124014707c303054022609260089824580226129a008981748022605ca0089839b8022605c20089815f80226092a0089824380226092200898274802260c4e008983fb80226128e00898099802261286008984788022604de008982a280226044e008983658022604f6008982c08022604da0089816c8022604d2008982bb8022605ce00898149802260ada0089838980226134e00898115802260d0200898111802260a960089836b80226030a0089835280226039a01c0800fc00fc003f007b000fc040c003f074f000fc0024003f00bd000fc027c003f007f000fc0294003f0733000fc0b54003f02b3000fc1414003f0493000fc1244003f048f000fc122c003f001f0044c14f4011302ef0044c028c011300b10044c10ac0113084f0044c1304011300d30044c10ec011305a30044c042c011301a50044c20c4011306170044c0f74011306190044c21bc011303db0044c03ec011305510044c251c011300890059c09bc016706810059c25840167030504aa402c6056600b18399802c6014a00b1801f802c600fe00b1804f802c6017a00b1803d802c6020600b183a7802c6003e00b18051802c60a7a00b18177802c605d200b1839b802c605c200b1824a802c6092600b18243802c6091200b18245802c60f4600b18075802c610a200b182c9802c60b1e00b18218802c607ba00b182a2802c60a9e00b18423802c60b0200b184a6802c609d200b183fb802c60aee00b184a3802c60ada00b18137802c612a200b184b1802c612c200b1813b802c60ace00b18340802c6059e00b182d5802c6024200b18209802c610d600b182a1802c60a1200b180e2802c607da002a8051c14f4014702ef0051c0bc4014705050051c124c0147048b0051c102c014700e90051c202c014700a30058c10bc016305a30058c185c016303dd0058c20fc016300fb0058c1544016309470058c02240163091f0058c09bc016306810058c25840609) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x74f0051c1ccc014702b30051c0b440147049d0051c014c0147004f0051c00c4014700970051c07ac014707bf0051c041c0147086302fa4025e01ee009783658025e1126009784948025e0352009780c48180a012300f70048c1d3c012307330048c0b44012306a50048c1dd401230091004bc048c012f01cd004bc079c012f01a9004bc014c012f00cd004bc1efc012f0107004bc21ac012f0863048c400be00fe002f8365800be0e9e002f801f800be0926002f8245800be00f6002f84a3800be04de002f8004800be0dc2002f8353800be0dba002f8374800be0dce002f8176800be013e002f839b800be014a002f8399800be0566002f815f800be092a002f8248800be0a7a002f80a0800be0266) (ReplayFast.packedGroup 2 0x18c058c006306cb0018c007c0063074f0018c1ccc006302b30018c0b440063049d0018c0244006306d10018c1b5c006300b10018c014c006300cd0018c013c006300a30018c00c4012f086b004bc07c4012d00b1807b802c60d9600b1816a802c603be00b1808a802c6125200b180cc8042a0147))))
def a15 : List (Nat × Nat) := [(4,0x10006a82b40c201d), (15,0xfe07e035410007d039817005e01d), (23,0x35415a07f03e818409c01d), (24,0x1fc0fc06a82000fe07d03c81840b804f01800bc03a00c), (61,0xe706a82b40c201d), (68,0x1b142fc0fe06a82000fe07d03c818409e02f), (72,0x3f81f80d504001fc0fa07903701840b804f01f00e006001d), (88,0x4741fc08003f81e40c205c02780e405e020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f82828027e10fe009f80048027e11ca009f83718027e0d56009f83768027e0926009f82cf8027e0c42009f824f8027e08aa009f82598027e013e00a1839a802860cfe095e804fc0024013f06ed004fc2354013f053f004fc2414013f0495004fc1414013f087f004fc123c013f0491004fc1864013f085f004fc1514013f0581004fc15dc013f056d004fc1154013f0951004fc159c013f05ab004fc2394013f06e3004fc01fc013f02f9004fc13ec013f05b5004fc1564013f06df004fc0f44013f074f004fc1b94013f03c9004fc236c013f06c7004fc23ec013f0025004fc214c013f048b004fc0f6c013f03d9004fc044c013f0547004fc22ec013f06cb004fc1bac013f06e9004fc1b9c013f02ed004fc1264013f05bd004fc156c013f05c3004fc1574013f05c5004fc027c014303150050c24b4014309350050c095c014304e50050c1f64014302470050c090c014305b90050c171c014305650050c157c014305c10050c16fc014305610050c158c014305c90050c16ec0143007b0050c16dc0143017b0050c118402d1009f80048027e11ca009f83718027e0dbe009f81e88027e0e9e009f817c8027e12a2009f83768027e120a009f83758027e05da009f81598027e092a009f81568027e049e009f84578027e03f6009f81018027e12be009f84a18027e03e6009f80fa8027e1026009f82d78027e06ea009f834d81d6200ff048f003fc124400ff0619003fc217c00ff0545003fc160400ff0577003fc15b400ff0455003fc254400ff0025003fc002400ff06ed003fc235400ff053f003fc241400ff0505003fc21fc00ff06cb003fc239400ff06e5003fc1aac00ff06eb003fc0bb400ff02b3003fc125400ff07c3003fc078400ff01ed003fc00fc00ff04d9003fc01fc013f0917004fc0c44013f095f004fc22bc013f01fb004fc1cd4013f0871004fc204c1285007f8004801fe11ca007f836f801fe0dca007f8365801fe0d56007f8176801fe004a007f83e1801fe03da007f801f801fe0796007f83a7801fe092a007f8282801fe10fe007f8247801fe0922007f830c801fe10be007f82a2801fe0b02007f82bb801fe0ada007f822a801fe12a2007f82b3801fe0b56007f826c801fe09f6007f80f4801fe03be007f80f1801fe11aa007f829f801fe11f6007f8376801fe120a007f845d801fe0dd6007f805f801fe00f6007f8398801fe1212007f8050822ba00f704fb003dc1b2c00f7052b003dc0fec1131003f845d800fe0d8e003f846d81eaa004b01010012c03f41105000981598002610a600098245800260e660009805280026007e0009803f80026013e000980048009605da0025836e800960d4e0025837080096004a007b8081801ee0786007b81e8801ee07aa007b8420801ee027e007b82a3801ee0d96007b81ee801ee01ee007b8310801ee0f86007b80f5801ee0f7e007b8083801ee10c6086e8012c01ec004b003f0012c0024004b06a70012c1b74004b06ed0012c0bb4004b009f0012c01fc004b00a50012c0acc004b04950012c124c004b04910012c123c004b001f0012c0094014708ff0051c1664014702fd0051c0ca4014703650051c0f74014705a70051c18640147013f0051c217c014701490051c15140147053f0051c1604014705770051c15b4014709510051c159c014705ab0051c028c016303190058c259c016301fb0058c025c128500a3800d8028e0e6600a3816a8028e0a4a00a3808880322012f0737004bc0b84012f0495004bc1224012f0479004bc215c012f02ad004bc0944012f0959004bc080c012f01f504ab400be0d4e002f8376800be0e6e002f824a800be0d02002f8349800be0632002f81bc800be12ce002f8128800be12b2002f80fd800be0406002f80fa8250a004b003f0012c124c004b048b0012c01ec004b09470012c09bc004b00090012c1b84004b06a70012c1b74004b06ed0012c0bb4004b009f0012c01fc004b07370012c0b84004b00a50012c0afc004b04950012c00bc004b01490012c14fc004b0025004bc1a04012f0693004bc025c014703150051c0dd4014709670051c0944014709590051c07ec014702030051c07d412850097807b8025e09260097800f8025e0b46009783a78025e0e660097816a8025e05a2009782438025e0912009782478025e0916009780278025e0112009780488025e03be009780f58025e019a009783df8025e020e009780858025e10c6009780698025e01860097845b8025e035201be8048c03dc012306cb0048c122c012308930048c1f0c012309290048c06a40123059d0048c0624012303dd04414022601ee008983658022603e2008980e78022611260089849480226020e008980d4802260312008984318047a009f01130027c21ac009f03d90027c07c4009f008901ed4009600fe002580178009602c60025836580096014a002580048009605da0025801f800960dba0025835380096003e002583a7800960926002582458009600f6002584a38009604de00258370800960dd20025804f800960e6e0025839980096057e0025824a80096009e002580488009600620025836b800960162002581f28009605520025811480096102a0025815e80096044e002584a1800960546002580128025e08a2009784358025e0032009780e581dda004b07330012c1d3c004b00530012c058c004b00f70012c1b2c004b00150012c025c004b011d0012c07ac004b04ef0012c14ac004b07c30012c00940c150097807b8025e0e9e009783998025e05aa009783df8025e133a009780838025e0a4a009782a28025e116a009782a68025e035600d08027c058c009f00f70027c1ccc009f08530027c1254009f04930027c1244009f048f0027c122c009f03610027c0f04009f05550027c0c94009f02f90027c151c009f07ed0027c169c009f03dd0027c1884009f06190027c217c009f05450027c1604009f05770027c15b4009f09510027c159c009f05ab0027c13ec009f08b10027c1efc009f04c50027c218c10dd) (ReplayFast.packedGroup 3 0x5850050c08ec014302dd0050c08c4014301bd0050c06140a95009f83c08027e03a2086a803fc002400ff08e5003fc1b9400ff08bb003fc1b2c00ff06e3003fc1aac00ff06df003fc0bb400ff0015003fc141400ff02d1003fc124c00ff0487003fc122400ff0491003fc123c00ff087f003fc186400ff0881003fc0f6c00ff03d9003fc044c00ff0025003fc027c00ff0661003fc195c00ff05a7003fc1b1c00ff08db003fc155400ff007f0050c140c0143017b0050c07b4014304ef0050c1f2c014309290050c06240a69009f82478027e0922009f830c8027e10be009f82a28027e0b02009f82bb8027e0ada009f84298027e0916009f81ed8027e07b2009f80898027e0a8e009f846a8027e0a7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8bb0050c1b2c014306ab0050c1b7c014306ed0050c1ba4014306e70050c0bb4014304910050c123c0143017b0050c07b4014301d10050c1f0c014304bb0050c0b4c014305270050c1354014302e70050c06ac014304e50050c217c0143052b0050c14c4014307d90050c090c014305450050c0af4014300630050c16040143054d0050c09b40143) (ReplayFast.packedGroup 0 0x14304b90050c14fc014301870050c1b940143))))
def a16 : List (Nat × Nat) := [(4,0x6a82b40c201d), (18,0x6ee06a81fc0be04f), (23,0x8083c41aa0cf05681f806202f), (31,0x6ee0b803c01aa079038819c09e02f), (39,0xfe07e035410007f03e81e40ca06102e013c07802f), (61,0xaa812e03f81b80ce04f02580c005e004), (63,0xddc10106a82b40fe06a02e013c05e01d), (68,0xbe83f81aa08003f81f40f206102e013c05e020), (72,0x7420bf03f81cc0d504001fc0fa079032018409e02f), (75,0xf1073035419e0ad050027011a087), (79,0x1f808003f81f40e206502e013c078030), (80,0x5c42020eb07083540fe07d03c81a80ce05c02780f006002f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb38447802ce079600b381e4802ce11fa00b381ee802ce01ce00b38077802ce05ae00b380c3802ce004a00b38441802ce10de00b38259802ce03aa00b3804d802ce01ae00b38096802ce0bb600b382f2802ce055e00b38031802ce0a3e03a48051c2394014706e50051c22ec014706cb0051c1b8c014706ab0051c1b7c014706ed0051c0bb4014706770051c1274014704930051c121c014704890051c1244014704970051c123c0147048b0051c1b1c0147003f0051c039c014700ef0051c028c016702d30059c0404016706250059c149c016704d50059c0094016704e50059c047c016703db0059c217c016703dd0059c102c016704ed0059c0f64016705450059c211c016707ed0059c14fc016705810059c15540167024f0059c15dc016705030059c15b4016701710059c2544016709a70059c19fc0167002b0059c0a94016700070059c083c0b5d00a384728028e0dc600a383558028e05da00a384298028e092600a382458028e014600b38290802ce03aa00b38058802ce07ba00b38441802ce10de00b380c4802ce032600b38205802ce0aaa00b382a3802ce0b4e06208058c124c016305a30058c122c016308410058c169c016305550058c1f0c016301890058c185c0163040b008f4028e11ca00a383718028e0dca00a3836f8028e0dda00a381768028e092600a382438028e091200a3824b8028e093200a382478028e091600a380f08028e03da00a380f78028e09e200a38051802c607ba00b183f6802c60aaa00b18052802c6059e00b18279802c60a0e00b1812f802c6116e00b182a2802c6085600b1825b802c6031200b182c0802c60b4600b1829f802c60aee00b1830b802c6017200b1812b802c60ada00b1849a802c60ec200b180dd802c602ca00b180d0802c6034600b18397802c60872061a8052c13c4014b04930052c121c014b04890052c123c014b048b0052c05a4014b07ab0052c04bc014b06170052c22dc014b042b02d14028e11b600a384378028e02d600a380b48028e025e0902801fc22ec007f06cb001fc214c007f048b001fc0f0c007f0657001fc0f44007f0547001fc2104007f0621001fc0f74007f0187001fc00fc014700250051c07b403a9007f800f801fe0012007f8472801fe0dca007f845d801fe0d96007f8355801fe0dbe007f8176801fe002a007f824a801fe0922007f8247801fe08b2007f803f8028e0d8e00a380528028e064e00a3817d8028e0cae00a384208028e07ba00a3830c8028e004a00a3846d8028e10be00a382a28028e0b0200a382bb8028e0ada00a384a88028e0ace00a382d58028e09f600a3840f8028e014600b18421802c608de00b180f181dda014b06c70052c113c014b04590052c1b94014b08bb0052c1b2c014b06e30052c1aac014b06df0052c0bb4014b00150052c1274014b049b0052c124c014b04910052c123c014b048b0052c039c014b00ef0052c069c014b01390052c028c014b03dd0052c1fb4014b05550052c0294016307cb0058c12ec016306250058c149c016304d50058c062c0163016b0058c217c016305110058c0744016305450058c01cc016306d90058c1604016305850058c1534016307bb0058c08c40a9500a5837180296091600a582498029605da00a58355802960dca00a580518029607ba00a583f6802960aaa00a583a7802960dbe00a5837680296090e00a5824480296091e00a580f38029603da00a580f8802960fae00a580b6802960ece00a580e18029609e600a5828380296033600a5845b802960a8a00a5835280296085a00a5825b802960b0200a5839a802960a7e00a582bb802960ada095e8051c0094014708db0051c210c014701ed00b5401fe003e007f8004801fe11ca007f8371801fe0dca007f8355801fe0dbe007f8374801fe05da007f833b801fe093a007f824d801fe0926007f8245801fe111e007f81e5801fe0792007f81ee801fe01ce007f8077801fe034e007f8012801fe1106007f8437801fe0f96007f80c4801fe01ae007f80f7801fe0daa007f81cd801fe0466007f8111801fe06e2007f834a801fe026a019e800fc0024003f08e5000fc1b94003f08bb000fc1b8c003f06ab000fc1b7c003f06e9000fc0bb4003f0677000fc1414003f049d000fc126c003f0495000fc1244003f048f000fc007c00ff0459003fc01fc014708410051c0f740147087f0051c1864014700250051c217c014705450051c1604014705770051c15b4014709510051c159c014705ab0051c028c014b04d90052c0f2c014b03c90052c13ec014b074f0052c069c014b07cb0052c078c014b01f10052c06fc014b01c10052c11bc014b01850052c1ddc014b039b0052c1a4c014b02330052c088c06e100a3824a8028e0a0a00a3803f8028e108200a381ee8028e10fe00a3822c8028e091e00a382488028e0c3200a3842f8028e0a8a00a382c08028e0aee00a382b68028e12a200a382b38028e0b5600a380128028e117600a383658028e002a00a383638028e11b600a380508028e05f600a3827d8028e103e00a384218028e03c600a380f68028e0a5600a38237805aa014301a703b1401fe1176007f8365801fe0cc2007f832b801fe0d8e007f809c801fe0e9e007f80d3801fe0ec6007f83e3801fe0c4a007f80f88210a003f0009000fc2394003f06e5000fc22ec003f06cb000fc1b8c003f06ab000fc1b7c003f06ed000fc1b9c003f02ed000fc19dc003f091b000fc124c003f0487000fc1224003f0497000fc1264003f048f000fc122c003f007f000fc0f74003f0841000fc223c003f0657000fc1b1c003f074f000fc007c014305a30050c169c014305550050c027c014305a10050c185c0143049f0050c12e4014301870050c049c014304b30050c14fc014300a10051c05a4014702cf0051c1894014705070051c02dc014700b90051c097c014707c30051c1514014702570051c0784014705e50051c1604014700630051c15dc014705850051c15b4014702390051c24d4014702af0051c1cd40c35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb382bb802ce0ada00b384a8802ce0ace00b38059802de0c2e00b78209802de09e200b78476802de03a200b78075802de01ce086a8059c14f4016704e90059c04cc016705450059c1604016705770059c15b4016702ef0059c1b2c0167044d0059c061c016704c10059c119c016708e90059c03ac016703df0059c06a4016709010059c078c03b500a382498028e091600a381db8028e076600a382d18028e131200a3816b8185a00ff0505003fc124400ff048f003fc186400ff091d003fc0f6c0aa1001f83658007e0012001f84728007e0dc6001f83728007e0d56001f836f8007e0dce001f81768007e0cee001f848d8007e0926001f82478007e0916001f845d8007e003e007f803f8028e0146) (ReplayFast.packedGroup 2 0x28e092600a383658028e00fe00a381ee8028e108e00a3829e8028e056600a3824a8028e091600a380a08028e027e00a383308028e0cae00a383638028e02ae00a383a78028e014600b38274802ce022e00b38099802ce07b600b382a2802ce0b0e00b382c0802ce0b46))))
def a17 : List (Nat × Nat) := [(15,0x4041aa0ad03f813c05e01d), (31,0x7f03f01f00f006a82000fe07c03881a809e02f), (63,0x6ee07f03c01aa08002700f805e01d), (80,0x3c010007f03e81c40dc06b02e014006001d), (81,0x3f81f80f8078035410007f035013805e01d), (82,0x7030b803c01aa08003c81c40dc06a02d0140098030), (88,0x7030bf03f81f00d504001fc0ee07203501780b403e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d842f80136109a004d81ee8013600f2004d81c8801360022004d8245801360926004d81c7801360fda004d81c9801360b46004d84508013607ae004d82c4801360afe004d80b480136009a007180388185a00db00150036c0d5c00db08a10036c0f5c00db05890036c15fc00db056d0036c254400db00090036c239400db000b0036c01e400db05790036c160400db05450036c24dc00db09230036c1aec00db05af0036c1ae400db03490036c122c00db04930036c0e3c00db085f0036c213400db03dd0036c1fb400db08410036c197c00db030b0036c1c1400db02b70036c19d400db03930036c168c00db04910036c123c00db02eb0036c149c00db06f10036c249c00db02e10036c093400db094d0036c040c00db07890036c09dc00db06890036c1d3c00db026f0036c251c00db05a10036c099400db00830036c056c00db01a70036c0d9c00db06d10036c1a5c0ee9000b80048002e11ca000b800a8002e1142000b81eb8002e0b12000b82438002e0912000b82488002e091e000b81768002e0dce000b83758002e0dda000b836f8002e0d56000b83728002e0dc6000b8005801b60722006d82bc801b60afe006d817b801b6063e006d81ab801b600f2006d81cb801b60732006d81ca801b60b02006d82b6801b602aa006d83a7801b60a8a006d842f801b60a0e006d849b801b60a4e006d8482801b6003e006d8032801b60f46006d82ca801b60b26006d8073801b60352006d8097801b61086006d80ef801b603ca006d80f6801b602d2006d80b7801b60e62006d833d801b605ba006d809c801b600ee006d84af801b6008a05e08032c125400cb09510032c159c00cb05ab0032c24dc00cb09050032c123c00cb04910032c217c00cb05270032c213400cb04870032c122400cb05070032c055400cb08e50032c062400cb01d50032c078400cb01e90032c07b400cb00630032c1cc400cb067b0032c242c00cb095f0032c191c00cb05290032c015400cb0519030d4018e10be006384268018e07ba0063849b8018e090e006382448018e0a0e006383d581472003f0079000fc0054003f0579000fc1604003f0545000fc24dc003f08a1000fc0f5c003f0589000fc1254003f06f5000fc1bcc003f06f1000fc0e2c003f0389000fc225c003f0645000fc1d74003f0215000fc08341285000b80048002e11ca000b83718002e0dca000b83558002e0dbe000b83768002e0dd6000b83738002e05da000b833b8002e1236000b81598002e002a000b84298002e092a000b82498002e090e000b82448002e0922000b82478002e0916000b800f8002e101a000b81ea8002e11fe000b82cc8002e05fa000b81948002e06ca000b81e78002e078a000b81e98002e0d8e000b81ee8002e0b4e000b82a38002e0c32000b81ed8002e10be000b81ec8002e0a8a000b82c08002e0aee000b82b68002e12a2000b82b38002e0b56000b80598002e1176000b846a8002e11b6000b827d8002e0a7e000b82818002e120a000b80368002e00c6000b83108002e0016006580d780196103e006581d8801960d92006583678019611de006581d3801960c8a006583ae80196042a006581068250a001700090005c2394001706ab0005c1b7c0017001f0005c0f54001706e50005c2034001708530005c122c001703c50005c151c001705990005c124c001703cf0005c169c0017091b0005c19dc001706e70005c1bac001706e30005c0acc001700b30005c22ec0017048f0005c1244001708ff0005c0f74001706190005c0f6c001703d90005c1224001703d30005c121c001702ed0005c1b1c001708db0005c140c0017006d0005c018c001706210005c04e4001701d10005c217c001705450005c1604001705770005c1bb4001706e90005c12740017049b0005c125c001707630005c1b64001700ef0005c0e740017086f0005c08cc0017012f0005c026c001700d70005c088c001705d50005c15c4001702a50005c002c00cb020f019a4018e092a006381948018e06ca006382478018e09220063847f8018e07ba0063830c8018e10be006382a28018e0b02006382bb8018e0ada006384a88018e0ace006382d58018e07a60063817e8018e101a006382498018e090e006382458018e05ae006380938018e031a006382608018e0966006381358018e0bd2006380308018e00c6006580328027606f2009d81d3802760a86009d81128027608f602388036c123c00db04910036c002400db08e50036c1aac00db001f0036c23fc00db03dd0036c186400db03db0036c0f6400db04890036c1b9400db06e30036c0f4c00db06df0036c0f5400db04870036c0bb400db080d0036c1b1c00db02b30036c02cc00db08bb0036c236c00db05030036c074400db01810036c05dc00db04950036c0ca400db03650036c217c00db05450036c160400db05770036c15b400db09510036c159c00db05ab0036c0bf400db04fb0036c214c00db048b0036c0f1400db05470036c166400db04930036c0f3c00db05a70036c1d3c00db06e90036c19dc00db049d0036c126c00db07a30036c220c00db086f0036c039c00db012f0036c02dc00db06210036c027400db00b90036c070400db01850036c0e7400db02330036c0ae400db02230036c15c400db06950036c018400d900b98223802e6088600be805bc039c016f01ad03b1402ce092a00b38194802ce06ca00b38247802ce092200b3847f802ce07ba00b3830c802ce10be00b382a2802ce0b0200b382bb802ce0ada00b384a8802ce0ace00b382d5802ce05fa00b3829e802ce025600b381de802ce112a07a2800fc0024003f08e5000fc1b8c003f06e5000fc1aac003f06df000fc0bb4003f0495000fc124c003f0491000fc123c003f048b000fc1b2c003f001f0059c14f40167007f0059c0f74016708470059c028c016702db0059c251c0167080f0059c13a40167054f0059c0c84016704cb0059c03cc016700430059c1514016705430059c1604016705ab0059c15dc016705670059c15b412a1) (ReplayFast.packedGroup 3 0x6d8041801b6078207ec8026c002c009b00090026c2394009b00150026c2284009b03d70026c1624009b04950026c124c009b04970026c1264009b048b0026c15e4009b057f0026c0e3c009b02f70026c0c7c009b03570026c01e4009b05810026c15b4009b05450026c2544009b085f0026c24dc009b05670026c2134009b09230026c199c009b065f0026c16ac009b03dd0026c19d4009b02b70026c1c14009b06bb0026c0c2c009b07ed0026c16bc009b00490026c01b4009b03990026c0954009b02610026c23dc009b02cf0026c146c009b03910026c242c009b050d0026c05c4009b004d0038c1a0c00e306ff0038c0e5c00e300830038c1e84128d004d800a801360af2004d82c0801360a8a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48f0011c21fc004706190011c217c004705450011c1604004705770011c15b4004709a70011c24d4004700230038c234c00e309250038c254400e305670038c16bc00e305ab0038c215400e308830038c216400e3005b0038c23440055006d8005801b60012006d8472801b60926006d8245801b61082006d832b801b60f42006d84a3801b604fa) (ReplayFast.packedGroup 1 0x4707390011c1cb40047071f0011c0acc004700150011c1414004704950011c12440047))))
def a18 : List (Nat × Nat) := [(5,0x80835415a01d), (15,0x3841aa0be04701fc07e02e), (17,0xddc0d504f0260120081028013c05e01d), (38,0x6a82b405c01d), (49,0x19cc2e00f8078035410007903881b809e030), (50,0x33997401fc0f8078035417c0b005002000fe07903881800ae04f01f0088024004), (54,0x70307f83dc1aa0b805681f00f001d), (89,0xfe06a82700fc04e), (91,0x1e008003e81c40dc06b02d814006001d), (92,0xa701ec0dc05b028013c08c00e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59802d80166102e005982e5801660a1a0059825f80166057a0059802f80166122e005981548016606de005984a6801661222005981148016604ca005981378251a008b040b0022c121c008b04890022c103c008b05930022c1514008b05810022c15dc008b056d0022c21bc008b03dd0022c2104008b004d0022c0024008b08e50022c002c008b00470022c197c008b030f0022c1a04008b09230022c1aec008b032f0022c1ae4008b034d0022c0084008b04510022c0064008b04130022c0adc008b00230022c03fc008b08790022c016c008b01c90022c1434008b09170022c040c008b02e90022c1d3c008b00e7043540086001200218472800860016002180238008612460021835d800860d720021815b800860cbe0021801180086009a0021815980086092a002182498008609160021829e8008605de00218274800860fee002184a38008602660021816d800860f42002182a280086027e0021832b800860b02002183a7800860aee002182b680086134e0021849a800860d92002180108011600a2004582288011608260045822e8011608be004584a8801160ace004584768011601d6004582188011601ce00458022801660b56005980de801660a86005980e48016607e200588028c0acc00a3053d0028c13a400a301330028c151400a305810028c15dc00a3056d0028c24d400a306c90028c269c00a306810028c121c00a309210028c0f7400a300510038c103400e304110428401460a0a00518159801460a7a00518274801460266005182a2801460b02005182bb801460ada005184d380146126a00518364801460d02005184908014607ba0051843f80146004200518249801460916005184a38014605b6005183fb8014605de0051800a80146092a005184ad8014611d20051827c80146124a0051804080146106e0051827b823ca008f04950023c1244008f048f0023c14fc008f00470028c0d7400a303b30028c153c00a303210028c132c00a309890028c03cc00a300430028c203c00a305450028c150c00a305810028c16ac00a305770028c159c00a3056d04a84011e0a7e004781778011e05e2004780118011e009a004780048011e11ca004781598011e092a004782498011e126e0047846a8011e09da0047825b8011e014e004782a28011e07ba0047808f8011e0b02004784208011e108e004782188011e0aee004782b68011e12a2004782b38011e0b56004780388011e0f22004780818011e134e004781748011e0e9e004780738011e0cfe004783408011e12ee004782a18011e0986004784078011e001e004780238014612f600518028801ce038e086a8038c160400e305770038c15b400e304930038c13b400e304b70038c047c00e3042f0038c168c00e308d50038c0f7400e308410038c12e400e300230038c013400e3000b0038c002400e3048b0038c22ec00e306610038c1b1c00e300710039c1d3c00e700e70039c01cc00ef00b5003bc02dc0c2d00738472801ce11820073848b801ce0d6e09a68038c013400e308d50038c0f7400e308410038c198400e306c70038c22ec00e304950038c13b400e304b70038c047c00e304310038c124c00e308470038c160400e305770038c15b400e309510038c159c00e305ab0038c10bc00e305a30038c169c00e302f10038c0bbc00e300a70038c12e400e300230038c002c00e300090038c239400e300150038c126c00e304990038c122c00e306570038c1e8400e306630038c1c3c00e302970038c251c00e302dd0038c0b9c00e3080f0038c150c00e304130038c138c00e306170038c02b400e3006d0038c153400e306510038c0a3400e301ed0038c23fc00e307d70038c1d9c00e308c10038c1adc134d006d8366801b600e6006d82f5801f20047000b0011c0024004708e50011c124c0047048b0011c008c00db053f0036c0bc400db006d0038c235400e304ed0038c12dc00e303dd0038c047c00e308410038c10bc00e305a70038c01c400ef0661003bc1a0c00ef06ff003bc195c00ef07a1003bc251c00ef04ab003bc12940d450071824a801c600460071829f801c6001600718036801c609da0071825b801c6023e00718218801c609260071846a801c607ba00718423801c6126e007182a2801c60b02007182bb801c60ada007184a8801c60ace007182d5801c61142007181eb801c60b12007182be801c60ae6007184a9801c60ad200718217801c61082007182d3801c605e200718177801c6014e007183a6801c60e7200718396801c6009a00718004801c611ca00718159801c6057e00718244801c6092200718245801c60f220071839b801c6020600718038801de1146007784d3801de0d1600778073801de0aaa007784bb801de01be007782a1801de0986007784a3801de12f60077823c801de08fa00778007801de008e00778137801de10ae0077832a801de102a00778448801de042e0077835c801de04b2007783548087a00db053f0036c0bc400db05050036c124c00db048b0036c154400db03b30036c0f6c00db089f0036c262400db03dd0036c12ac00db04a50036c210400db07ed0036c1a8c00db06ff0036c1a2c00db010303304008e0012002384728008e0566002382498008e091600238011801b60a7a006d8274801b6128e006d816d801b60f42006d809f801b60cae006d8344801b60d06006d8059801b60cc2006d812a823da004700090011c23940047000b0011c248c004706bb0011c1ae4004707050011c197c0047004d0011c124c0047048b0011c01b4004702e10011c23dc0047094d0011c1994004702550011c09cc004700710011c0f7400470023003bc232400ef0317003bc1a24063100718420801c611fe007183448040a00db00090036c239400db000b0036c248c00db06bb0036c1ae400db06fb0036c19d400db065f0036c013400db04930036c125c00db04990036c122c00db09270036c244c00db02550036c098400db02cf0036c008c00db03dd0036c223c00db06830036c1bfc00d9) (ReplayFast.packedGroup 3 0x1800080016116e0005823c8001610b2000582a08001600b600058007800160a1a0005825f80016111a0005848b80016000a005984a6801661222005981b7801660cca005981328016604de09468019c103c0067040b0019c121c006704890019c123c0067048b0019c10c40067042d045b40006009a000180048000611ca0001800580006008e00018491800060d72000181a6800060d920001832f80006061e00018340800060d7600018197800060042000182288000600320001820780006081600018209800060e0a0001838180006056e0001815f80006002a0001824980006090e0001824480006091e00018245800060a86000180198000600020059802280166116e0059842c80166103a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1835d800060d720001838280006056e0001832f80006009a0001824a8000609260001824380006091200018247800060916000182288000608260001820580006081e0001800c80006061e000181a680006065e000182c9800060d0200018364800060a8a000182c0800060aee000182b68000612a2000182b3800060066000182d580006008a) (ReplayFast.packedGroup 0 0x180108000600120001847280006001600018023800061246))))
def a19 : List (Nat × Nat) := [(0,0x6a82b40ca01d), (16,0x6a82b409c01d), (17,0x6a82b410201d), (25,0x3540ca013), (35,0x6a833815a01d), (40,0x1aa0cf04f026012006402700bc04001d), (54,0x3a815c07a03701b00d604a01d80c005e00e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4c10007c150c001f04c30007c164c001f06170007c11e4001f00410007c004c001f007502e64001e0012000780058001e008e000780008001e0006000780038003e0916000f80108003e0926000f82158003e0b46000f80268003e11ca000f832f8003e134e000f82b68003e0aee000f82c08003e0a8a000f842f8003e109a000f81ee8003e1196000f83f68003e1082000f84918003e056e000f835c8003e0a02000f84868003e05e6000f81818003e0072000f80ba8003e106e000f835d8003e05fe000f801a8003e0e06000f833a8003e0046000f82438003e0912000f82478003e0bb2000f806d8003e01b2000f82aa8003e0106000f82c98003e118e000f84a38003e0b3a000f84b68003e05b2000f816d8003e0bc6000f80308003e0252000f83308003e1212016c8003c122c000f04930003c2394000f065f0003c269c000f056d0003c15dc000f05810003c1514000f085f0003c2134000f03dd0003c1fb4000f042b0003c168c000f09230003c1c14000f06fb0003c0b8c000f09130003c249c000f03190003c0934000f094d0003c187409bd000380108000e0012000384728000e0016000380238000e12460003835c8000e009a000382808000e121a000380008000e056e0003832f8000e0046000383408000e002e000380028000e081a0003804d8000e018e000380038000e00720003802d8000e097a000380158000e001e000380018130a000f040d0003c248c000f06bb0003c1ae4000f07050003c0adc000f06750003c197c000f04930003c121c000f048b0003c0cb4000f00070022c0364008b050d0022c1744008b02d90022c231c008b03510022c04bc008b034f0022c25341221001780268005e0d02001780108005e0012001784728005e0016001780238005e12460017835c8005e0a02001784868005e0926001782158005e0b46001780008005e0e0a001783818005e056e0017832f8005e0046001781598005e0916001782088005e002e00458062801160f5e0045802d801160102004580608011600720045849a801160ada004584b6801160aee004583ef801160b02004581a7801160a8a0045847b80116129a0045842f8011605a60045812a801160cca00458426801161262004584778011604de004581ee8011602c60045829580116101205a0801cc1b2400730837001cc186c00730055001cc00e4008b00410261400160d02000584728001612460005835c800160a020005848680016092600058215800160b460005835d80016056e0005832f80016090e0005824480016091600058437800160b26000581ee800160a8a00058465800160b02000582bb800160ada0005849a8001612a20005836480016106e000582d78001610b20005802d8001603c20005800280116097a004581f281432000b048b0002c124c000b07ed0002c10ac000b05a30002c2394000b09230002c1c14000b02cf0002c245c000b066b0002c2534000b09110002c0954000b08ff0002c187403a9) (ReplayFast.packedGroup 1 0xf056d0003c00e4000f05770003c1604000f05450003c217c000f084d0003c0f74000f00070007c02ec001f081d0007c026c001f))
def a20 : List (Nat × Nat) := [(1,0xaa80d5056815c03a011), (2,0xaa810006a833c100064030015c09e04c02400bc03a011), (3,0x1d08ba2554072035419e0cc06402b413c06402b813c05e02000f807401c004), (28,0xaa811e04f015c05e02000f807401c004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1244 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1244 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1244 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1244 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1244 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1244 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1244 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1244 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1244 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1244 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1244 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1244 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1244 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1244 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1244 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1244 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1244 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1244 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1244 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1244 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1244 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1244 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1244 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1244 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1244 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1244 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1244 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1244 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1244 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1244 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1244 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1244 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1244 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1244 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1244 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1244 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1244 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1244 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1244 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1244 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1244 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1244 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1244 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1244 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1244 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1244 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1244 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1244 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1244 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1244 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1244 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1244 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1244 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1244 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1244 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1244 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1244 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1244 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1244 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1244 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1244 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1244 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1244 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1244 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1244 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1244 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1244 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1244 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1244 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1244 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1244 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1244 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1244 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1244 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1244 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1244 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1244 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 20, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1244 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4948) : outRef i%2≠0 → outRef i/2<1244 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he39_58 : i<3712
    · by_cases he39_48 : i<3072
      · by_cases he39_43 : i<2752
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
            · have h := routePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
        · by_cases he43_45 : i<2880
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
      · by_cases he48_53 : i<3392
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
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
        · by_cases he53_55 : i<3520
          · by_cases he53_54 : i<3456
            · have h := routePg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
          · by_cases he55_56 : i<3584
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
    · by_cases he58_68 : i<4352
      · by_cases he58_63 : i<4032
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
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
        · by_cases he63_65 : i<4160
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
      · by_cases he68_73 : i<4672
        · by_cases he68_70 : i<4480
          · by_cases he68_69 : i<4416
            · have h := routePg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · have h := routePg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
          · by_cases he70_71 : i<4544
            · have h := routePg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
        · by_cases he73_75 : i<4800
          · by_cases he73_74 : i<4736
            · have h := routePg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · have h := routePg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4948 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4948 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4948 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4948 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4948 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4948 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4948 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4948 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4948 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4948 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4948 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4948 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4948 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4948 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4948 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4948 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4948 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4948 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4948 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 28, newAt (1216+i.val)<4948 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1244) : newAt i<4948 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
