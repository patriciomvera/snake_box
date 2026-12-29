import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3860dfe05fc183067c11c1c381571c281553830dfd0aa029812e0e0b37f048f089c26407cc54107c01ef07b81ed14fc53e07b0179123817c05ec4b9052414812d814612d0145126016905a820a05cc1910c24312079c3080c1c1e2099425c07441d007381cd0730195065012c04ac12a else (if page < 2 then 0x28789500fc43f026cc3ec0fb497c25ece4d38e0e290be031624a8928248831824943150810203259420124ac15f2464e4c3908e3738a0e1d3848e04392ce2714b4e4a3900e2612ac4a938f8e243868e000b78e323864dff08e823b09101ae07fc1fe1da01fd07f076707ec1fa1d94e22 else 0x393ce2b381c9e520f483620ec8382064816272081727249c520849c726307b1262c7b02628ac81d3474c256074b1d409571d3c9562ad8e703994e5c3938e4438a8e1e38189dd19a867619c866d18d49ba19009bd18c89bf18fc9bc166c5a426185a128e89841474953146c514254451a)) else (if page < 4 then 0x2e3cb8d318cb8c315c3990e683a10e78c052ffcbc92e04b7e0484e7e39f4e7c39e4e7239a4e643978e5238b8e213858e0a24189022404e783944e4738808e9239c8e823688dd28fc8dc28f88de2904acd39e8e773940e2c28a889f22788972264a24225889a289886f39d8e713998e5d else (if page < 5 then 0x3430da333d4cf93630cf8376ca832a08a813714dc32958cb932dcdae3730ca13280d9f327cd9e3208c7e3620c81309c9d627549d8275cbf1251493e24d4b9e24208cd222c88a218486621907ee1fbc7f91fc0cdd33fcbe72f987383390b982e58b95181460c182057c3164c862f744fb else 0x2460b702da8b572cfcb1e2c50ae42b60ace2b0ca932974a4d290ca3428a09f1263495924448df22c489b21c084c20907b31dbc7141a08644169854914784c3127c3f90c6c26d08141a60590b6b2d88b60374cb532d44b4f3744de72ce0b333708b062c20b072b6cd1e3470d2436d0d0d))) else (if page < 9 then (if page < 7 then 0x133c4c7132448712104891220486120847f120447911ec46e11c0465117c460115c459110844410c443310683940e4c3910e303870e083840df43770dc436b0d903600d643510d4c3430d103410cdc3390cc810d044410e042c10c042810204140f903ec0eb03940d602c40a502a0d71 else (if page < 8 then 0x21747e01f747e21f847db1f687d31f547cf1f447cb1f1c7bd1ee07ba1e487941e3878a1cbc72a1cb07241c8071d1b9c6e51ba46e81b986e31b706dd1b646d41b586ce1b246ca1af86c01ad06ab17e45fc17d05e317785d817545be170057415c456d158855c156855813cc4ee13ac4d7 else 0x2b0098025443a07dc1ea03480ab0258ea43a8cea03a7cb462c70b2f2cb4af42bc0aee2aa4aa62aacaaa2aa0aa22a8ca6f29b0a7329c4a6e29a8a622990a082828a092814a03268899b2674991264c8c523188c223008c122e4885221c8862208884220487e21fc87b21f487621cc860)) else (if page < 10 then 0x1518a3b13084bf24c0a221300a1f24b4a1d1278a0727f89fc120c47611d0a2011cca0627f49fb09b026b262026a260097e06c81a50690954253494b068891f247491b04180fd28100f203c4955253c9481b086ac1a946a4116841c105841507d01d407481cf072c14c052813004b40d3 else (if page < 11 then 0x82c14023ec9c626ecdd9228489d1184d3637c0def37b8de63778ddd364cd7a3740dc136f8c0b3028da03024c08364495b2ee4bb83624bb63608bcd2f28b9a2e4cb912e2cb842e08b7f2e148572c6476e1db096d2b247131c449312adcab52a94aa02a786e41b806df1b78aa42a7c548 else 0x23902d933642590b8ca68139c2380b7004e27043dd0f948f920c48ce0924c1737c8032197804a03fcaad28306ec28549c0011004f0d9c28420cc70125388932524aba1880db22e741ba06ecdab30c09d2318809a34b831a3184d5f3328d2d35a831912e811402a470019b8673006892f)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x2cc0b2e2d90b553aa4ea83a9ca13286ca142870a373a88946251c9763a6888d3a608053a5c73d3a58e953a50e932d0ce923a44e8f3a34e8b3a0ce823a04e8039fc18e0968b2b2d1cb3c2a2ca8c28e09ab25dc8d221a079d3a6401d00a0da426c004925080050fc840217fc5a9072424a else (if page < 14 then 0x6f0189062018a062c1c507001c806f81c406fc12427809eb27a49e8245491323888e024288f023bc84f21388a622948a4228c84020fc83e2910a582924a4a1c187051bd0ad519e06792b80ae22c9830415f858013fc5010eacae82ba8b162c54b172c38b0f2abcac52b18ab32ad0616 else 0x1d14a8e2cf4b56234ca8f2c443e30f043de0ee83d00f98d4c333cd4a34bc61a207c6642c0458219949da08847e508202131eac9f928589b20c5cab016cc22f02384d10a6423f273081a18e09b625045cb10040090178008004c010003c1bd1d7075e14e853814dc53412bc4ae12b04b0)) else (if page < 16 then 0x2c40cb032bccd134c4d6023508942cf86282a40cd634c8d6135c0dd43754de93758dea236c96821ac86d144088e188c51114145081430809202880d2020c9d30e4d3e3464cb131e0c9a32b4c4334fcd1a37d0df53544dd732ccdeb19587a51e783e11e907a214387480f807491d08740 else (if page < 17 then 0x77c2da0b7c2770f24655294c651081891018403b609c427c0854b6e09d86ee084064b2d84c1231186090a98c7a31ec58d165059623d88b031e4d3d37ccc45311c843210484b3124d07161058a19ec67c19f46813120d18345c891243867e21108a83270d3030d0c3e3338cd02c48a8d else 0x860ca726f82b827345fa195ca702d14aef235c6600af83a0274459c369c22832a802e083853309d480f361c66f272802d3574a6923fcb392bf4dd20b6c7d62194d8b023421208ccd1536c421c360c17020d01712740ba520e472135940570a947c90e5821d0ed424301e482c00ec5cc))) else (if page < 21 then (if page < 19 then 0x3044e9c12342e526d01920bf029c26b42ba2ea46372c802b6196c6270adc88f36bca2101c4bba2000cfa14806ea23e051914248890f5063e1490a29277ca2300041740b249e419702cc19d43f70188ba32e28af504e405a0164af10a58af3254881b26d46542500589289c3fd2e84826 else (if page < 20 then 0x30546670a1cd6c307c7c019a460a1a88b77202c05d100cc1426a83e80808969259002f233c0411594df10c2848b0bc46da2af48aa18acbf81f9c43c046c435009c8d5276430126dc02b2e888021d6875314ac666123096716782ac14a8c3126c4b2106108e52ab065d0b341ca25302c7 else 0x2ab80530140e9d1dd0a990fec98e20108671a8c73c1e7071627e887222308d13a845b217641153660c7132542c20bd48ca04e83f307801f624787431ce4513252890b0be8b36240c65f0a14a0b18e868008342862fc0ca2091403f0f7c38d023008f09f464522606340ef40451834165)) else (if page < 23 then (if page < 22 then 0x5ac16f1d280c22e1cb7a2dd40ed0e60d2629482cb0b2823e0b8030b033c3b20ea8b3216b4b632d508cc31d07e42f08c230de00431fc40392ea86330a547701d381773604c7318ec52c2f0cbc419b0099260c26f277863c180029435ac1e1104c40407ac28d0f488423a789241734871 else 0x332031f0c80c2e36b4d2a36ccda83474da6331cc4f3318db53414a7e2b08dd8360053b14f0b7336e8abf2b003b40158bab1a2403a1a1868e30e868c32a4a1a3450b6f25c4ded1a209a7346cb9c19880753368d4719c070901847ae129029f010001f00f8d3530e0445187011216d0900) else (if page < 24 then 0x30d89db310839530b062a0a2c09133d8e9b2c30d6e0458d0f2ef8a352c340920c34a0e16046ed3000c3d30908010c7405500f09c31a3c691270805429e8c85250ca112f003a30eb4d2830b4d5217f8a0f0eb83790130ad029789b90e90b032a6ca8401807ff30a8a9c1050a601c98a94 else 0xeaa18d83b30f5828c134005f32c8cf20c848900ba06eb2ff854a0134b2c0af02bd01940663348da531c85120c149d313f82a32cec2a927c097a0bec3bf2da49b80a742a11470b1f27b44080c7848a2d601130ebcd84204c0d129dcc3c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x43c86b3964b69263c303010033d19c43ab24509930bb43ac04105ff0dc43d939644eb0688069000013023501c02bc425f0b1026a330c5082178ace268c2eb19089e2225403921b41c109f8985356808e0ea0acf2c34300058427b260c05821cc98408e435b170c3732e143d10fc8ad7 else (if page < 2 then 0x39641133964e593964e593964e593964a34044831339649a10af82c23964e593964e5911b4e59081011029d0e592670e590a0052b0fbc86f2028e5939640300c2ca47219c2ab0a4c9983964e593964e59202c2813964e590f9c3cf39645f10fac3e939644873964e593964a2f396403c else 0x3964e593964e5939644b23964e593964e593964e593964e593964e593964e59396499f3964e593964e593964e593964e592198e593964e593964e593964e593964e593964e591970e593964e593964e59262ce593964e593964e593964e593964e593964e593964e592944e590fd8e59)) else (if page < 4 then 0x3964e593964e593964e593964e5939646493964e593964e593964e593964e593964e593964e593964e593964e592da8e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e592c5c79e3964e593964e593964e593964e593964e593964e593964e59 else (if page < 5 then 0x3964e593964e593964ae63964e593964e593964e593964e5939643d03964e593964e59195c18b3964e5939640343964e593964e5939640903964b143964e593964e593964e593964e593964e593964e5905b8e593358e593964e593964e590ea8e593964e5939649723964e593964e59 else 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59))) else (if page < 9 then (if page < 7 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else (if page < 8 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e5939645733964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59)) else (if page < 10 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else (if page < 11 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else (if page < 14 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59)) else (if page < 16 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else (if page < 17 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e5939640243964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59))) else (if page < 21 then (if page < 19 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else (if page < 20 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59)) else (if page < 23 then (if page < 22 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59) else (if page < 24 then 0x3964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59 else 0xe593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e593964e59)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4a423b29088ca015003801800a404c0240044a015006801c00c005202600469014809c01326053019805c028013808800d9c06e02f013ee02f013801f380dc052027bc052027003c7c2331f088c7813c05e01f008003e01a00747813c05e01f008003e0160075f00f806c02f1d08cc742231c04e017007802000e80680291c04e017007802000e80680197403a01b006db01d806c0176c07601f00ddb00f806c017d807c03600bb601d00d802fb00e806c0176c03e01d00df601f00e806fe01d00d802e3009801c008003201600a00223009802c00e004001900b00523009802c00e004001900b00223009802c00e004001900a0022b80dc03e017ae01f00b801f700f805c00f5c06e01900bee01900b801f700f806402ff00c805c00fa80740320158802400a002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401c008a201100680268813c02200f9e02f00f803e7807c01e00b9e02f008803e7807c02200ff804401e00b9a02d00e8036d00e804401b3403a00d005da01d006802e6804401a00bb402200d005f402200d005c9014804401324032011004c9008802400f48044012007c8044012007,0xe030ded0dd70d730d0f0ce10c7d0c4f0c220bf40bc70bb10b9b0b370ad30aa50a8f0a790a1509b109830955092708f908cc089e08710843081607ea0786072206be065a062c05fe05d105a305760549051d04f0048c042803c403600332030402d602a8027a024c022001f201c50197016a013c010f00e300b500870059002c0000) else (if page < 2 then (0x3c81840b2057c205902b81278814409e011c20510278047881840a204fa204f02480468813c09a011e205102781370814409e04da784be9e129a7847e9c06e02f014009e04a023003b3c09e047007e781bc09e047cf02f813c08f9e04f025811f3c0a204f007e7814409e047a204f023803f5813c09600bb604f025802f5816c09e04b9e04d025802f3c18e04f023e3813c08e007ae04f024811e8212fa084b682129a0847e8211da08466821119d84be7611f9d02e80f403e01e00ec05401a9b84be6e12d9b847e6c0b603b00f8070037019005a6c0b603b00f8070037013005a5e12d97847e5e11d9784465c0ae03700f806002f015003a5a1299684765a1119602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b405400c9502a80d402e01600ac04400ad603b015802f580bc05600bd603b01780afb01780ac017ac05a02b005eb01d80b4057d80b405600bbc05a02b005f602f01680ae5211f,0xb420b140ae60ab80a8a0a5c0a2e0a0009d209a4098e0978096208fe08cf08a008710842081307e407b60788075a072c06fe06cf06a00672065c06460630061a060405ee05d805c205ac05480532051c050604a2043e0428041203fc03e60382036c0356034002dc0278021401b001820154012600f900cb009d0070004300160000) else (0xb884bee211fb88446e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3f81bc09e02fde06b02780bff81bc0d604fe206f02780bff81c40de04fe206f033813f881bc0d602fe206f035813fe81c40da04dfa06d03580b7e81b40d604de206d03580b7881b40d604dfa07103681afc81a4092029e206902480a7c81c40d2049d206702480a7c81a40ce029f20690338127881a40ce029e20690338127c81c40d2067b0853ec2141b084dec212fb084b6c211fb08476c2111b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020fe05f027807ff817c0ae04ffe05f02d807ff817c0b604fc205f027807ff81840be04fc205f02d807f0817c0b604ffa05d0268077e81840ba01dfa06102e8137e81740b601dfa06102e816f081740b604df206102c8067c81840b2049f205902b8066c815c092019f205902b8127081640ae019,0xc940c7e0c680c520bee0b8a0b260ac20a5e0a300a0209d409a60978094a091c08ee08c0089208640836080807da07ac077e0750072206f406c60698066a063c0626061005fa05e405ce05b805a2058c052804c4046003fc0398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0xb704f825c10f6e09904b821edc13e09904bcf826412e087b504e826412b600a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c014009104702200219a0ad04e82373413a091046e6824411a08bc904c822410f92091044821f1814c096047022010e006bf85f6fe179bf85c6fe161bf853efe141bf84eefe137bf84befe11fbf8476fe119bf8446fc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa161be84befa12dbe8476f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3f81ec0b603bfe07b03580eff81ec0d605bfa07b03580efe81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171bc8586f212fbc847ef00f804001e40ec0740340162f00f804001e40ec06802c00e2f00f804001e40e806802c00e3f81dc0ae037fe07703380dff81dc0ce057f207702b80dff81e40ee037fe07903b815fe81e40ea035b88586e214fb88506e2137,0xbe00bb10b820b530b240af50a9f0a4909f3099d096e093f091008e108b2085c08460830081a080407ee07d807c207ac07960780076a0754073e06da0676061205fc05e605d005ba055604f2048e04600432040403d603a8037a034c031e030802f202dc02c6026201fe019a016c013e011000e200b4008600580042002c00160000) else (if page < 5 then (0x1e20ed06682b7f41e20ed066fc83a41920a9f907883a4153f20f10748327e41d20e7054fc83c41d20e78003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00304041c20df06cf0837c1ba0d9fe070037c1b40d6067017bfc1be0cf04ff0837c19e09fff070837c19ffe0e106f836ff41ba0cd04ef0837419a09dfd070837419bba0db0668277f41ba0db066fc83841b2099e106c8324133f20e106c8327e41b20d704cf703781a00cf065031811dde0cf063813f7c19e0c7027f7833c19604fdf067832c09f9e0cd065822fa01b00d00648318110048e706b831c08f920c7043811f3c1920c7043ff02fc1740b6057027807df40be05e02ec16409a01d7b02f81700b7059029806dec0be05c02dc16409601b5e02e016a0b20520250069e80bc05c02d41640a401a7a02f01700b505902500697c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc15408e0177702f815e0aa053023805dda0ad0558297ac1760af055dd82b415608baf05682ac117d00b805802a414c0880147382dc15e0a7b7057829c10f6e0a9053821ebc1520a7043df028013e09a04b023803dbc0be050027c13408e00f6f02f814009f04b023803db80bc050027413408c00e6e8274136095bb04f82741373e09d04d822f601700a004c8250110018,0xf450f160ee70eb80e890e5a0e2b0dfc0da50d4e0cf70cc70c980c420c130be40bb50b860b570b280af90aca0a9b0a6c0a3d0a0e09df0989095a092b08fc08cd089e0848081907ea07bb0765070f06b90663060d05b70561050b04b5045f040903da03ab037c034d02f702c80299026a023b01e5018f013900e300b4008500560000) else (0x38e046808207fc0fffa07df903cf981cfc40e3de06fed036f581afa40d3c2061df02fee81776c0b7b2059d702be881473409b92049bf01fdd80eee40736e037b501ad880c6bc05f5a02dab015d3809e840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0107f03f01f00f00700202000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8083fc1de0df8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03b01b80bc03e7f83f41f60dbff07e83ec1d70007c83d81e80e805c01e3e41ec0f40740360170078ff07c83dc1afe20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1e00ef075039819c0ae0377f83bc19e0aff1077833c15ffe0f107782bffc1e20ef067fe83b419a0ad,0x942092c0916090108ec08d708c208ad08980883086e08590844082f081a080507f007db07c607b1079c07870772075d07480733071e070906f406df06ca06b506a0068b06760661064c06370622060d05f805e305ce05b90562050b04b40484042d03d6037f0350032102ca0274024501ef0198014100eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x79827813001e00c7e027013007c00e0063cc13809800e0063f81f807e03e004ff01f007c03c004ff81e607e009fe03cc0f8013f807981e0027e60f0038004ff00f8065009f98194027f80e003e0180027e60e0030004ff019c07c027004fcc19c04e009fe02e80f803a009fe02d80f8036009f982d806c013fc05701f005c013f305700b8027f80a803e00a0027e60a8014004ff013c07c00f004fcc13c01e009f98260030013fe07982400fc010fc07982400f8010f807982400f0010f307802400e0010f30480194021f80e004801f00c0010f307002400c0010f30480154021e60ce0480138021e60ba04800e8021e60b604800d8021e60ae04800b8021e60ac04800b0021e60a804800a0021f809003e008c021e60900118043f013c09003e0078021e609e0480078021e609c0480070021f809804801f0030010f304c0240030010f3048004c021fc0fc03f01f000bfc0f303f0017f01e607c002fe01f00e6005f807981e000be60f00380017f01c007c0300017cc1c0060002fe03380f804e002f9833809c005fc05d01f0074005f305b00d800bf80a803e00a000bf809803e006000bf809003e004000be609000800178e0c6,0xdaf0d730d2a0cee0cb20c760c470c180be90bba0b8b0b690b2d0afe0ac20a930a570a1b09ec09b009810945091608da08ab087c0840080407c8078c075d071406d806a9066d063105f505b9057d0541050504d6048d0451041503cc03900361032502f602c702980269023a01fe01cf01930164012800f900bd0081004500160000) else (if page < 8 then (0x79838016806001a7f03f015c07e03e00bbf01f00ae03e01e005dfc0f305701f805df80f305701f005df80ae03e01cc05de60f005701c005df80ae03e019405de60ae03280bbf01c00ae03e018005de60e0057018005de60ae02a80bbcc19c0ae02700bbf01740ae03e00e805df80b605701f006c02ef305b02b806c02efe07e02b00fc07c0167f03cc15807e0167983c01580700167e02b00f80650167983c01500700147e038015007c03000a3cc1c00a803000a3cc1740a801d00a3cc16c0a801b00a2d81680a801b00d0051fc0fc03f01f0047f80f803e01e0047fc0f303f008ff01e607c011fc03cc0f0023f307801c0047f80e003e0180047e60e0030008ff00f8055011fe03380f804e011f9833809c023fc05d01f0074023fc05b01f006c023f305b00d8047f80ae03e00b8047e60ae017008fcc15802c011f982a0050023fe07e02780fc07c00f7f03cc13c07e00f7983c013c07000f7982780aa01ef3067027809c01efc05d02780f803a00f7e02d813c07c01b007bf013c07c011807bcc13c02300f7f03f013807e03e0073cc1e009c0380073cc1c009c0300073cc16c09c01b0073cc15809c0160073cc15009c0140073cc13802300e7983c013007000c79838013006000c7982600aa018fc04c01f0046018,0xebf0e830e3a0df10db50d790d3d0d010cc50c960c4d0c110be20ba60b5d0b140ad80a8f0a530a1709db099f0956091a08de08a20859081d07e107b207830754072506e906ba068b064f062005e405a80579053d050e04df04b00467042b03ef03c00384033b02f202b60287023e020201c6018a014e011200e300a7006b003c0000) else (0xa8017400b20058c0271802e600b8c00b3002d80178b1c0f811bbf621ac7581a77f81f80f303f01f3f81f807e03e01cff81f00f303f01e3f01f00f303e01e3f81e60f003f01c3f01e60f003e01c3e01e60f003c01c3f81f807e03e0197f01f007c03c0197f81e607e032fe03cc0f8065f807981e00cbf80f003e01c00cbe60f00380197f81f80e003f01f00c1f80f807001f00f0060fe07983800fc060fc07983800f8060f807983800f0060f307803800e0060fc07001f00ca060f307001940c1fc0fc03f01f00abfc0f303f0157f01e607c02af983c00e0055f307001800abf80ce03e01cc09df80ce03e019409de60ce032813bf019c07c02a813bcc19c0550277f03f017407e03e00ebf01e60ba03e00ebf017407c03980ebf01e00ba03e01c0075e60f005d01c0075f80e005d01f00c003afe07e02d80fc07c01b7f03cc16c07e01b7e03cc16c07c01b7e02d80f807301b7c03cc16c07801b7983c016c07001b7e02d80f806501b7982d80ca036fc07002d80f806001b79838016c06001b7982d80aa036f305d02d8074036fe07982d00fc034,0xca80c960c850c740c610c4e0c3c0c290c170c060bee0bd60bbe0ba60b6a0b2e0af20ab60a7a0a3e0a0209c6098a095b092c08fd08c108920849080007c40788074c071006d406a50669063a060b05dc05ad05710535050604ca049b0452041603da03910355030c02c30287024b020f01d30197015b012c00e300a70078003c0000))) else (if page < 10 then (0x5d02d806fd81740b7dc0ae017ae04700bf702b811fb817c0af640ae017ee05902bd902b811ef81640af5402bd40ab740ab640abcc0276c0275c0276c0af54027cc0ab6c0ab5c0abb409a00dba04d006ed02e81368813401bb40a204dba051026d2819406a02d013009600ad2049004d9024802748164093a40a2049b2051024c902380274812408f64092047a2049023e5002d5002e502acd002c9002e5024d5024cd024e6023ac0473808e5011e6013d804ee013a804e5806c0172c01a00bac01a00bd8034017e00d005c700b801e700b801e7004801ee009003ca005,0x6e706c606a50684066306420621060005df05be059d058905750561054d05390525051104fd04e904d504c104ad048c046b044a0429040803e70390036f034e032d030c02eb02ca02a9028802670253023f022b0217020301ef01db01c701b401a1018e017b0168015601440132011100f000d000b1009300720052003200130000) else (if page < 11 then (0x11002800c004001100700323009802c00e004001f00c804400f7e07f02000fe07a03b013c07dc7033813f8e057027f4038b83a81cd7807c02000f207603280e2f00f804001e40ec05501c4d80ec03e01c00dc027e60b3fb079fb83cfd41e7e60ebf3073f5839f741b60cbd906b831fcc1b7e60d7db06bf6833411bba0cd046f6837419ba20cd046e6832c11bba0cd065f503681980cb045012ba4192089d90648227a41b20c9c90638227341935608d045cd82341178e0a7043e3825c10f4e097043e3823c10f8e089043d3822410f2e089043c5821f980cfb81cfd81ac057b40d602bda06b025fb03681afb819c04fa40ce027d2067023f7034819f781a40cfd40cbb40cba40cbcc047ac0479c04794047cc0cbac0cbec0b601b,0x8d1087a080907a50782075f072d06d6067f06350620060b05f605e105cc05b705a20580055e05490534051f04fd04db04b9049704750453040a03e803c603a40382036d034b0329030702e502c302a1027f025d023b0226021201fe01dd01bc019b017a01590138011700f600d500c100ad009900850071005d0049003500210000) else (0xbe03f010007d03d01540792e03700f806002f013003ab01500a5cc056027011a08a0067f02000fe07a02f013c07c03b01800bc05a00e8003841b80cf050027c0e0060ba00ba04c00e80312c01e00c005a0230064b80fe04f01f00c005e02a007554027807c01e004d8a0da06b01fc0be04fb0038010006102f017009e020008dc010007f03881a009e030008df810007f039813c07d70078033c100071032813c061e60be05e02ec13403a96019407803001680337817c0a004f825811dbb8d8a0f3aa8110048014006002d014808002200e0027f038010007f03d01b80c205e02e016007c020aa802f008803c009b40d602d015800ba680cba680ab550047bb8d8a05a02b6f02f813eaa04b815c06e01f00c005e02d014803800955009e02f0078012d012003400844012004902380c00400110075c01e007103701940a00309b01cc07c03801b809b881440937e07f02000fe06e02b813c07c037e3813c093fc0de067e304b80dc06b01780b403fc7073833f9c19e0be05802bc10f5808a036012807803001680a803400e006002eb811406e02500f806002f015006801c00c005f1c1ae0cfdf067823e000ff079833c17c04ff305f02e016e096f002c001e20ee0740340161bc09e00ff605f02e016e0b204b4001fa0fa07a03b01790007083781b00d00504001e20ec0740340161fe0f3077037817d7c09e00ffe04001fc0dc06102f015c0a003e010005f4e19cc00bc008003081780b805001800800220059b01d807c03801b80c804d6004001840bc0580280082c008003081780b805001055400500180099c0ae047,0x1260120911b21190114710b0104c100d0fc30f5f0f200ed40e630dff0db50d510d080cbe0c750c500bc30b2c0aed0ab10a990a810a690a370a160989094a091b08b70860081607f507840761074006e906c6067d05e6054f052c050a04c0048404730429040803bf0375032b02e102a5028401fa01d50158010100aa005300210000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x76907f03e00fc078ed20fc07c01f00f1dac1fc07eed60fc03e76a3a1f683a0f3e38bec506d03580b4056ddc6c506b015b7703681ac05a02b6ec06b015b771b141b405add86c5d3867306401234d0320091a70ce60cc02669a339e4805b00db2418871002b805d880bf37e0150028bf05d1ba05a9b50581b4c57f9ae0fa03d4d6257cae243caa241c86225c82223ee434bd3064ba50c8f2217ddf42d3b48110008b4811800cfe07e03e00fc07c03c76907f03f00fc07ced60f803c70237683800c1bbc1c0060dd80da02d6b034d833809da6819804cc900ba01d62005a00d2fc02b00599c8c9355010c0060025540450028009c606771809d900a804f0260120044012008803c009a68098048c805402601200440120050018009a680a204f008ff03e81ec0cc06402b0150044012c705f028013e09a043807bf01e409e03e01900c205a02c815009802200f6e02500f806002f016806801c00c005cb00f606b01e00c005a00c,0xb2f0af00ab10a8c0a670a4f0a370a1f09e009ae096f094a0918090008ce08a90877085f083a082207fd07e507c007a8079007780760073b0723070b06f306db06c306ac0695067e06670650062c060805bf0580055b0529050404df04ad04880463043e0419040103cf039d0387037102f502d00261022f01c0016a00d300570000) else (if page < 14 then (0x33011406c02e014009a04a015006801c00c005dc419006802c014009204600458419006802c01400920460045e419006802c01400920460045fc19006802c014009204600453c11404a015006801c00c005ca411404a015006801c00c005dfc11404a015006801c00c005c4411404a015006801c00c005d0411404a015006801c00c005c7c11404a015006801c00c005c7c10c046013005801c008003c4620383601a005802844a20683400a11188120d002844420383400a10307c20ca063012808d0207ba0ca063012808df00e8417c0bc01f00f3dc1ce82f817803e01e7c03a305f00fbe01d182f0079ee0e7c17803ce886ee0b805900e0065d00dd41700b201c00cba21bc82e0071d00ddc170038e786ea0b801c73837305c00e3781a782c0061bb0d34160030dd06960b001848422283781b805e02e44b06f017a42111c1b805c8960dc02e69c325053009b4c191829804da60c8c14802495c48507601b32417d82800419102800413509560ee0374af07701ba6a83e81ec07a03b5a408e0075a82bf827003969813801cb5057f04c0062d302600315f8aaa09000876a39f83c81e007203876807903c00e4070ed474107901cbb41cfc1e4072e860f203976a3a083c00e1d0c1e0070e8471707503980d4066e8071707501ab9f03a80d5d00e2e0e603373e073019ae8169c13c01e,0xf860eef0e8b0e270dc30d5f0cfb0c970c330bcf0b6b0b070aa30a570a2509f309c10975092908de089308620831080007b5076a0739070806d706a606750644061305c705a20570054b051a04e904b804860455043103ff03da039b03770345032002ee02c90297024b020c01da01a801830151012c00e000ae0089005700320000) else (0x7101880a6040f20618103e81e6040fe07dfa03d01dc081f40c30207d038e202f008c201d008e10108046100c8046100f8047880c40230105cdc8286fc173720b1c202100ff6b0bf03f80ec06e030817805f6003e81840b805b028013c041e20ee076038419e0b003847813c05e02d813c05e02000f8076c008003081700b605002780838e0cf027c700b802000e804c019dc0be05782b411c08b0174400a0029010004401c00cc900bf05781780b8022010007401c00cb801c40dc06c034014005bac41e6054dd805a02b5f028813e7812c01fd00e2e06a0335d004f008803d1c02d812c07802000e80334d155038e04f0025d007f02600fc02200c4780bc03e010007c02c00e9601ac0780300168090019d00e2e071037813fa01c5c0de04f017eec02f813c03fbc0a204fd386730260123b81bc0be05802bc14009f04700b803dc80d406603201680ac054011004b901a80cc06401100480140060027203201680ac0540260120024004e405a02b015004401200500180094b01100480140060024ac04401200500180092701100480140060027502280f406e03601ac09402a00d003801800bb083a80f406e03601ac09402abf83a80f406e03601ac09402abf83680f405e02e016c09401ab083680f405e02e016c09401aa783680f405e02e016c09401a8e83680f405e02e016c09401abc83580ec05e02c015c08c016b083580ec05e02c015c08c0168e83580ec05e02c015c08c016bf83580ec05e02c015c08c016,0x1123110210e010be109c107b1059103710170ff70fd60fb60f960f750f5f0f4a0f350f200eff0e990e350ddf0d6e0d0a0ce70c9d0c470bf00b700b190af40acf0aae0a8d0a5b0a2909d20993094708f00899085a081b07e907c80796071906aa063b05cc055d051304c9047f03e80384032002bc025801f40190012c00c800640000))) else (if page < 16 then (0x4081e40e37e0b704fdf82bc13f7e0a1bf058df82f7f80fc077fc07e0378103f81e7f80fc03f0207f030c0414301058c0417b0105fc041e20e18083e41c30107c83c6020fd070c041fa0f1be03f010007f03e81d00b803bcf065813c097e80ec06b7807c02000fa07903b016006bc80dc033e4072037fc06e01ff203900cc201d00cc201f00ce10108067f01b80bff01d80bff80fc05fc406202fbd05d82768413a091bf05d82defc1760afbf05d827f84142099e105082778414209fe10508247fc17e0b7ff05f82be020ff07cc041fe0fdff05f82ee020ff070ff82fc13f0107f83c68008001f00f00700300107d01e80b7101780b710168047d01d80b7880c405bc80a4033c80dc053880a4023e4072029c405e029c405a029,0x8cf08ad088b08690854083f082a080907e807c607a50783076d07570741072b070806e506c2069f067c061805e905c9056505450524050404e304c304a30482046204420421040003de03bc039a037803560334031202f002ce02ac028a02670244022201ff01dd01ba016301420122010200e200c100a100810061004000200000) else (if page < 17 then (0x4b80fe04f01800bc05a00e005cb80fe06e01800bc04c00e9701fc0dc03001780a801d1e03f813c03e01a008803a380550168074023fc08003f81e80dc05e01f00f00700300105f81fc07f03d01d80dc05efe04001fc0f206e02f00f807803701800820007c03c01800a404001900880380199201740b601fef033c15e0a004f826803d1c02e00b403a014008c400a0029010006402200e88014005a01d008803a3805c01e007402801100676b07f03e01031e04f01fc09e01f00d004401d2805401a006e03001480980493c09c04081780b802000f807403400e0065000fe07101f00f00700290107f83e81ec0ee06f01fbb817c0af053024411ddc0cf05f02bc154091e106782f813e096047007a000bc03e01e00e006002000f806801d720b504cdc82dc133e80b403be80ec03bf407a01d8101ec080e6e4152099f905c82de020fd07cd882a4123620ad048fa031e406302031f10588247c41620ad8403e01dc202100ee2021e4043e808604043620af048df82dc15fe20b1057fe03b01bc080fff010fe031fc0737a0b504ede82c684132091a104f8246c41437a0a18103f81c6040e2061,0xd330ccf0c780c210bca0b8d0b030aac0a2209a50973091d08d3087c083207db07a9074506e1065705f305aa0561051804c204450423040103e103c103a0038b037603540332030f02ed02cb02b802a50290026e024c022c020b01f801e501d201bd019b0179015701370122010f00fc00e900c700b20090006e0059004400220000) else (0xfe03f81c40b6050027808003e0110064001fa0f30708277f81e60e002f816c09f1e02f016c07602000f803ba01c5c0fe06f027f4107e03c813c07c00f64807f02fc13e07f03e81e409e03e01c00c0041d041f80f207001f00c1cfc1fc0fc07901f80f9cfc1f80f207801f00e17e07f02000fe06e02f016c0776003881840b604f0268082c20fe04001fc0dc05e02d808003e00ed006782c013e0910440042000ff079833c13e04fb002000c205e02e014003bde0d1067ce01fc0fa05c02d813c09402000e8068019fc0df06d035819c09eaa8110038814009e02000880300091004801c40a00200088038019fc08003f81e80dc05e02e016c09403e00d5c02800b403a01a008803afc0fe04001fc0f405e02780bf8e0d7064d800fe07103081700b605001071707f03a81cc071037813eaa04400a004f018008002200c0024001fa0f307602ee000e106e033c13e0700305f81fc08003f81e40ce05e01f76b08003cc1e20e106481e2000f1076034019e0af0387e83cc1d80dcfe03f81e80e206e02f00bc04c00e8083f81d40e6070833815e0a604701b805d8802020f40590250069c70738326aa071c19204f0024f01780b803b010007c03a00e0067d03881b80d605002680c003a00c8003f41f40f407882b6000ff07d03d81e20e1067c4009e04d017808002200ce3833c1933003c01480740320130060022e00f003c81c40dc06702800c26007803800e806402600c00468033c1920c7058028012204fd0058028012208b04476a39f85c01e40f004001c80dc06802800c32402e406c0288003fc1d60db06782fabf02400200048f02780bc02f010007c03400eee06782bc14009f048823810e04f0176382c0140091046021c02110028013c05e02000880323805b0168074028011fe071028013c09a03c01800b405400caa812e037013c07603001780b40097007801fc0e2067028012406155025c11e037017806002f010007c01c004f106f033c15e0a004f823805c01e,0x16a8162b15ee15a5154e150f14c3142913dd1391134512e1128a120c11b6116c111510f3106910200fad0f490ebf0e6a0e060de30d7f0d260cb30c760c1f0bbb0b620b0b0adc0a6c09e109950972093308c30854080a07b3075c073906d60672060f05ac056304d604a4045a042803c4034702f1029a025001d4016100fd00700000)))) else (if page < 21 then (if page < 19 then (0x3401920a9050024411db10ce7bb8d8a0139702b80dc03b01780b401da70ce6061028813e9c06e02f013c09404900700269c06e034817809e04a024803a3c05701f008003e0190076ee3629ac0d38673067813a5e06e02f016c0a004f02300f804001f0076802fc12208e0446ee362817c09e01fddc6c5039eee36284780bc03e01d80dc04001f0077f03e00fe07903b01a00c205e02c013c07c0380106ee36285f81fc08003f81b80c205e02e816407c01ffe04001fc0dc05e02d80ec04001f0076ec0bf03f810007f037017809e03e01d80dfbc1be0cfc205f02bea03301900b604c02400880095809c0480234115760af05680bbcc17c0bc05d82aa7403e01d808c03a01ae060f2011df81fc07f03d01c40bc04f01f58010006102b814009e0199b00f806e032013007c033ec0b7059029812c03688013c09202900f8046f815c03f3a01f00f007602300d5e010007903b01940b1780b802000f207603881b80d005802867306d01940af1e02f00dc04001f003c4012007103080c00400110070022c008003f81b80c205e02b814009a04601f008001d7004001c40dc0650285c410007f03701840bc05702800f8041ec0e206e03081780b6046010003ac008003081780aa020b802000e20650308046d3027010e01f00d80138e0e7043d7823c10ffc0f003f01c37604780bc03b010007c03600e003e9a2d3155022009f04d825c12004f0180080022004e7c55409702b812005e028013c05e02000f8044009fc0f004881f80e1bb023c04f01f008003e0160077f03c017e07e03871c0ae049e7c06f02780bf4d01840a204fe004001840bc05802800f807803801800833983680ae04c0245801c006102d81600a004f01000774d83cc19c057ba009e00f004b8e0cf043fe02000fe07d03881b80b805b0280134078030,0x14c214791461143c13e513a6134212de1287122e11a311671128110310830fdf0f380ebb0e2e0e0c0deb0d890d4d0d1e0ce20c980c730c0f0bb80b610b180ace0aad0a630a19099b0969091f08ae080907bf074106d20688063e05f205cf05ad057e050b046403bd0381031b02df02bc028a025801ce018f011e00ec00ba00970000) else (if page < 20 then (0x38419e0be050027c12c08eb001c40c205e02e013c041c40dc06102f0140092020008803a000ff07d03d81dc0beff07d03b819e0be057827c11d9200fa03d017580100079030815c0a0020de05f028013e09d04c823803d740b4e022e605702a014e086bf03f80fe07903b017809e03e017df81fc08003f81e40dc06402f01680a804f026012007c0120025d009701fc0dc03001780980257609f04e825811dac41e60ce02762005d80c4023e6087027012c017e6087028812e8813c097920aa80f304f80e802200d0027982ec13e09d01d6c52aa04781e609e02f00ec04001f0070013cc13804c0240073771a6c1e755009e011007ec5079804ec20fe04001fc0dc06702f00c005e00ef302d0158047b101e60ce033dc00e206e03601400736004001840ae050023807f8419e0b00488238119dc0bb05802bc11c08b0174d816c03e01c00dc04c013ba012e03700f806002f013004800d1e02f00f804001f009d5409701b80ce04f01f00c005e00a0025f810007f037016c09e03bddc673067013f4e19cc29c07103701b40d606902f013c01da70ce6071028813ebf044012007102780c004000e00600138e0d7043e2005d82b405d3a03980f807803b0154b00ca03c01800b4055f40c205e02d812807c03c01d80a80356003e81840b60500278083771a6c027bc09e04bdd816004001840bc05000edd008f02780bc03b011007401df40bc05c02d812807c03c01d80a8035de0cf047eec0276ec039ca015006801a80c005a0290045f01f808003e81940b803cd38673032c7c1fc08003f81b80c205702800f80417104001b80c2057028013c09a0200074501b009403c01780b403400e006002f081440935c08003700ec07003001780b404000e,0x13da1384132d12be1274121111df11881125110010c410530f870f210ee50eb30e810e450e160df50d8f0d530cc60c8a0c650c330c0e0b900b610b2f0ae50a8e0a4509ef0998092508db085b080407d20745070606860663063105e7059d052104ca04a50484042b03c503490327030f02f70293023c02170199011b009e007d0000) else (0xd88065e1050808803c01000258006d03381920900090040009b10ce77441dc0bb04700b8059bb42000fc079034019e0b004081fc0e407003255504f008803c012d880ce02a013afc82b805d7e4168034b52022ba20a80145d105600b2b015002c0146c434d8152e816c03a01b62105b00db1082e8075bb8d6369c13c02200f5d027807401ed880058083fc1ba0da0667083781b80d60680320140098fc06e836819809cb082000e206e03581780ae050027813407c01f0075c41fc08003f81b80d605e028013c08c03e0077d02ec1640aa04d00eb7017806e030017808003e00e003dc01e008003881b80d804f008cb815c06e01f00ec06002f007002ff01b408003e81e80d805e02d813c07801d005e7024811fe010007903b01c40dc05802800e0060029bf00e805c02c014c08801458010006102f0140092019bf83c010007103701b00c205e0280126000e206e03601840bc05802800fe9c07b03581780a004f023003bb584001ec0e806c02e00f1dac2fc0fe04001e80dc05e01f58010006102f015c0a00490105fc0dc05e028013c094049018008002200ed3867302adf810007f03d01b809e01ffe07802000fe07903881b80ce05e0280087881840bc05c028013c0400110070033f81c40c205002781240400110077982f81780bb045fe83cc1d80cd04ecb015806c01e00ec06002f0168033a1155023c0f3032017806e02000f8038009e60f003800840230107983c00e0010d8869a2aa033c09c004d8855406701500090107983c00fe07002780dc04001f008803b4d05801e60cf04001e40c205902800880417807c02000fe079034016006fd081e606402f813c03ffc09e04001fc0f406e02f013c03e01a008d5409702b80dc03701800bc05a00e0026f02f816e09f04e823803d2006b01800b404801d0088038018008,0x14e814d014871421140913bd132312e412b2128d12681250122b120611d711b21183115e1139112110ef10c010a8106b10080fcc0f270e8f0e460dd70d730d020c6b0c4a0bc00b670b100a920a2209be096508ff089b081007eb0794070a068e061f05e305a7053604a9046d043003e403a5031a028d022901dd015300d3007d0000))) else (if page < 23 then (if page < 22 then (0x2bf0440120030010004801c00c00457e088024009e0300100048018008c900f605f029812c039014de01d808003e01d002e802a4140091047021fcc19c0c80437083581a00cf064828013e09a04379827c13a03a002e8031c1600a0048821c0210007883b81920c70585f810007f03d01d80dc05ebf838010006e030816c0a004f023008001d7107002000dc06102d814009e046010003afc04b015803b01800a804800c9702b80e206e01f00bc05400eae027808803e012007c781e608003f81b80bc03b017008003e005afc0f306782c015a0a000857e0798240021dac2000f306482e00f17401b40ba05802bc15408a011007b8183f81e607ee060fc07981f32403cc15409a01d7c03641ac0c804c62007703a81600ac053023811402eea05702b015608aee05f02c015e0a60476ef058024411c088038814409e010c9057e05b02b811408001f00f006002d014808001c004bf20ee05f02a814c08e01757e0bf81b80bc03e01800bc04001f0070013c419e0b00500244111b141fc0f2032017c09e01f9e040017807c03c01c00c004001f00b003b2400e805c02cb803c010007903881b80a00298802400e2061027807c022008f807003641ac0c8e006c83581900988003f81e40dc06102f015c0a001ffe05d02000fe07a037017807c03c01d80a8035d40ba05602ac115d40ba05702ac1156003881840bc0580280082b012006c01e00c005a020008803800bbbc2fe0e004001c40dc06c02f016009b1e03f817803e016008803afe0e004001c40dc06c03081780b0050b002000c205c02d814003fbc0c705f028013e08700f4780bc02f010007c02c00e8003fc1f40f606f02fa9c07103581780a004f02300380178802000f106782bc1400910096c42bf033c1760ad04c80c405e012c400cf057013c05e02d010007c03400bd8857e088033c176099043814005c01d009003aa00e204f02480e005202600f80472401c4074031dd869bd88059026011eb813c02e00f5f827c074036,0x16c6165315e01587153f14f614c71457141b13c5137b13241299120e11a8114410fb107010170fe50f990f260ef40ec20e830e470dd40d980d4f0cdc0c280bcf0b420af90aa00a1609e40980091c08e008a40834079d0761072506ce065105d1057a04fc04a5044f03f803ae033d02d7026401e4014a00da00a80090005e002f0000) else (0x4001f20f207083781ba0cf0505802aa8240024010afc09000900433c15e08ff2070837c19f0007883b81d00cf0587903c41de0cff1068833fc81de0cf057f0834419ffe0e106e033c141a20cf048c001c20de06e033c141fe0f2077833fc01da0ea06602b2000e106f037019e0a00307c03c01d20e606401a3c81d40e6cc0646d027813809b045006b6817409c04d822803514086f206d035bc01d20e606402a00d1f00e90730320150068b4c09804001840bc0500248080026011afc0d004702301100100026c02e014009904b02233812202c01157e07f02000fe07a037017806002f010007c01c004ce048813c058022ddc69b2aa83200b404f023808b381900ad04e8247c419c02c01170037c1b40d6067027b7715f81e60ce02b7e83cc1e20aded60fe07e020777035819c04e02676a38183cbfc1e20ce04800b00459cc1ac0ce064013bfc1e20ce06402bfb818e0be05802bc10fa6c2c00da06b01f40c205e02b014009e020f306b033819204c0110012d01500a58003e41e60d805c5c40fe07603701840bc05b02800832403d817c0b804b00bc052027aa80130025c01e007d03881b80a002d8f027809e03e010007c0340168f017807c03700f806401dbb8d8a55408f02780bc037010007c01c004afc110048014005a0200070020009bb8d8a55408f02780bc03e01b808003e00e0027902e816c0b3e106f03681b00cf06602701233a05d00f807803b015004e740ba035816c07803b015007eb800b7401e40cf05d828004401ebf03f80fe07603881b80bc03e,0x11bf115b111c10ea10c81099104f10200ffe0fcf0fad0f710f4f0f050ed60e9a0e430dfa0dd80dc30d7a0d310d1c0cfa0cb10c680be80b8f0b460b170a700a3409ce09920963091a08db08ac087a083b081607cd078e07520709067c0626060405c7055604f004cb0474041003b9032c02b9021f01f0018d013600d200bd00640000)) else (if page < 24 then (0xcf0580264123ac438e0e606b013fc819e0be057828012392091047023010e010da05d027813608fc90101077023807e01fe847030a701c40c805e027812808c01100757e0e3833c0ae0048003e41e20ee06782a78b1a70ce7c0c1e40f003870836c19e0cd05ff16002c001e40f106782b7781b40a004f827012c08e0456c507981fc0ee06a032016b6283cc1e0070d881c7067819c00960012004f017804801fb40d603501980c805a02b5d004e0072bf008e000f2070835c19e0a00488237c419e0c904e8247c819e0be05782a411de40cf05f02bc15a02eafc0cf05f8230024010bf00cf06482800580220080012bf04780bc03e01d80dc04001f00700138183cc0fe06f032013f5819e05a02b0134045ac0cf02b0134045d08e06071037819009f60025c11e04801c40bc04f017808003e0100024001c20de06d834018e0a00306d02e815609c04de7307303681ac09c02b0123a103a81cc0d603201680adb409e04e026c1159e0b00500244118010f206782f816009f0488042000f907883b819e0c905867827c11f0007f835c19e0bb8003841ac0d0067832413e09a043007b6283981ac07203301900b4056cf0568280122010f1070834019e0c9048813c02160012004f00f804801e004f107703a81d00d006602c015806cdda0f2068833c0e40700320183a0071c19206402b013e020f106782441180108003c41dc0ec06782c00e1d08e060ea0730192000fd07903841bc0d00500182e8071c10c06700900131003b819e0be05802a805d9e091047f163768192bf1554025c581c006403069c08003c41dc0d006601c0098028e060ea07301a80cc064,0x12d412a51266121d11d41198114c10bf1080103610110fdf0fa30f8b0f4e0eeb0e920e600e210dd50d7f0d5a0d420cde0ca20c590c100bc40b5e0ade0a920a490a0d09c1092708c30887082e07d50799075006fa06a30681064405c60560052404c1046803f80392034602fc02a50266020201b6015d013b011600f100bf004c0000) else (0x155023c11002f014009e037017808003e01b00880136283cc0be04f00ff0337784bc1e40cf05f81c809e049011007c024011e066ef09783c81e00cf05f81c809e04900f8046fc155025e0f205f82b80fe04f01800bc03e018009003b1017e0aa812f07902fc15c0ac03f81b009e02f011007c031bb8ba01c7032813c024004f2078833c17e09ff2078833c17e0a9ba00f2078833c17e0120086ee36285f81fc08003f81b809e03e01d80deaa04b815c06e01f00ec06e030017803b4d83cc047a00a9050024411c08dba00f206782f804401e00e4f013c05e022009003c009da41e40f107703ac19e0b003e01e27810007f03701780ba05b02780f804001f0076ee362847813c07b03b817807c02000f803ba01c5caa814e09702780bc05002780c005e02b010007c009d00e2e5540a7047813c05e02b814009e02f010007c009e60df06782877c1a20cff90798380142098f807982d8072019f304f013c024011007c061ee833c1940c6027dd00798260031c0c1fc0f807982000fe05e02b813c03e01900770307c03cc0f1fc09e03f81f40dc05e02d808003e01d0076f833c142051f8079833c13c09804801fc0bc0510278137f81f80f3050827813809804802000fe07d037017809e04c024003bf813c08003f81f40dc05e02780ec03e01d008f6907e03e010207fd34071028813f621a6cb4c55404f02700fe06102f008003e0190077f03c81780b0057023007c03200eddc69b03081680b2019ddc69b039eee07981840a3a701e6090030814409e012ba00f3048004802142013ed60e606f035819e0a103f570016000f207883b819e0b00500244021c20d1064f0307503980de06402780bee803c819e0610108016000f2070833c1400990306782c013a091,0x140d13661327128011e61132107110180fdc0fa00f470eba0e3a0e150dcc0d730d1d0caa0c130b860ac50a1109e209c00984094808ff08b3088107e707b5072b06fc0672059a050304c4049203eb037c0330030b02d902800241022c01d301be014d012b00d20086002f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1589 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3754 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400100000000000000000000000000000000000000000000400180000080800188020010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3755 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3755 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3755 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3755 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3755 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3755 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3755 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3755 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3755 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3755 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3755 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3755 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3755 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3755 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3755 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3755 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3755 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3755 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3755 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3755 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3755 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3755 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3755 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3755 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 53, refAt (1536+i.val)<3755 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1589) : refAt i<3755 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3755, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1589) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3755, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1589
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed805482f1a00b307f5002cc1f8c00b3094d002cc2cc400b309ef002cc19ec00b30679002cc1a7400b30b65002cc012c00b30b53002cc095400b3029b014e4012e0c5a004b833d8012e0fc6004b83b08012e049a004b81498012e1462004b842b8012e04ea004b814c82d72000b05b70002c1854000b02d90002c2d6c000b00a50002c250c000b00f50002c12a4000b001b0002c0b04000b019f0002c05fc000b07f90002c1f8c000b00050025c0b9c009705c90025c2af4009709690025c047c0097079f0025c2d940097046b0025c18a400970b310025c2db400970b910025c09bc00970be90025c2dac009706790025c0b8400970b530025c152c00970b7f0025c15740097062d0025c092c0097077b0025c2fdc009702410025c318c00970beb0025c149c0097014f049d400160cce000582db800160c2a0005816c8001616b6000580528001612860005807a800160956000583b4800160036000581608001602760005805480016056a000583fc8001605ae000583f18001600ce000584dc80016057a000581208001601da00058329800160ca2000580258001611ae000583b380016091a0005801380016000e0005826180016000a00598553801660b06005985c3801660c9a0059834f8016613de0059860180166129a062a8025c02940097001b0025c03d4009709430025c0b6400970b5b0025c16dc009706150025c0b5c009700a90025c0b04009707690025c019c009702bd0025c0904009707330025c199c0097013b0025c2fac0097046b0025c07b40097004b002cc172c00b30669002cc13cc00b30be9002cc18ac00b3012f002cc161c00b300590104c20c40afd01ed8052807b6003601ed807a807b6128601ed816c807b616b601ed82db807b60c2a01ed816b807b6015201ed8160807b60ed201ed8033807b6057a01ed8120807b601da01ed8329807b6095201ed8333807b6171201ed8339807b6027601ed83fc807b60fea01ed85eb807b604ae01ed8104807b6056201ed80f6809760afe025d83c88187204af0beb012bc11ac04af0667012bc0b9404af025d012bc095c0907025b0241c23b4090706690241c1d640c5503d183fc80f460fea03d182a880f460aaa02088120c1fe4048307f70120c1fd4048307e30120c0bcc04830b710120c2dcc04830c590120c2f940483028f0120c29a404830a650120c1544048305550120c21940483020905eb403b60cae00ed83b4803b6015200ed816b803b6003600ed8399803b60b6e00ed830a803b605b200ed85ad803b601ea00ed809d803b6014a00ed815a803b60fc600ed80768090608d6024180ba8090609ba0241847c809060cde0241852e809061752024183d98090614de024183b8809060b82024184b68090602d2024180b782482025f012f0315405d608d601758333805d60b9601758334805d6007a01758279805d617d20175852f805d60c56017583d3805d60b0e01758553805d60fd609148076c195c01db065b0076c186c01db065f0076c006c01db00f50076c120c01db00a90076c1da401db02d70076c26e401db02c10076c019c01db05b70076c185401db04a50076c12a401db04ab0076c05fc01db013b0076c03b402eb00a500bac0ad402eb07f900bac1f8c02eb094d00bac2fac02eb0a6b00bac235c02eb076700bac123402eb05c100bac009c02eb058300bac1c6c02eb000700bac130c02eb04c500bac2e1c02eb0aa700bac1a7c02eb0c0300bac18a402eb0c1900bac1a4402eb0bbf00bac2fcc02eb096d00bac05d4048307d50120c1484098d021383b48084e0036021381608084e01520213816b8084e18ca021382ac8084e0ad2021382ad8084e0ac6021382b28084e0ada021386338084e0e66021380338084e07a2021382448084e0ca60213832b8084e0482021383388084e007a0213852f8084e0f6a021381098129e00a20a5c8120c195c048300f50120c12a4048307690120c006c048300a50120c02a4048302b50120c0b5c048308f90120c2974048307b30120c29bc048307710120c301c048305c104b64084e09560213800d8084e01ea021382418084e0e360213832b8084e0ed2021380548084e05ae021383998084e0572021382548084e17260213833b8084e05b2021385ad8084e094e021382528084e03a2021380768084e014a0213815a8084e05a20213840e8084e0f6a021383d38084e128a021385378084e14ba0213833d8084e0426024183b880906180e0241847c8090616aa024182e08090601ce0241838e80906048204fb8263813ee09f60a338519821ca090706570241c1da4090700a90241c0b5c090707330241c0294090702b50241c24dc0907048305cac297c172b002705cac2074172b0771053742326058208c984ea823260b0608c9852e82326126e08c983da8297a091303d10244c0b5c091300a90244c0b040913001b0244c1da409130c670244c019c091302bd0244c1ccc091304a90244c158c091305650244c2e4c0913055b0244c1564091302d90244c2d6c091300f50244c12ac091300a50244c0ad4091307f90244c1fdc091307f50244c1f8c091309ef0244c193409130b870244c2324091305830244c00ec0913048905cac120c172b067105cac009c172b002d05cac25b4172b004b05cac1d9c172b02b105cac0bc4172b0bd705cac1a34172b020905cac1544172908c9863382326095208c982b1823260aca08c985c9823260ab608c982ac8232601ea08c98255823260ed208c9800d82326033e08c9807682326014a08c9815a82326091a08c982498232600a608c980168232611920c69846b831a612ea0c698338831a609860c698262831a610620c698419831a60d1a0c698178831a609f60c6985f7831a603320c2e81e8c0b5c07a300a901e8c0b0407a3001b01e8c1da407a30c6701e8c019c07a300a501e8c250c07a300f501e8c12ac07a30a6901e8c195407a309ef01e8c195c07a3064d01e8c2e1c07a309d501e8c0f4418d307b50634c1ecc18d30a5f0634c31a414dd) (ReplayFast.packedGroup 3 0x7a700f6c0bc403db0a0900f6c2b8403db03f700f6c108c03db041500f6c314c03db00a9050c4067e0cf2019f856982cc2000302b50000c1dcc000307ff0000c20c4000308210000c1fdc000307610000c235c000300270000c219c0003048f0000c0ab4000300070000c0004033f058300cfc2e1c033f099f00cfc0d5c033f037700cfc198c033f027b010c403b60ee600ed8400803b6100600ed8418803b6104200ed83fc803b60fee00ed816b803b60fc600ed85ff803b6180600ed81a1803b611e200ed81df803b6089200ed81b4803b6062a00ed821e803b6003600ed84f7803b60f4a00ed83cf803b60f4e00ed85c2803b60c9a00ed81f6803b6083600ed8204803b60e5e00ed85c3803b618a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19f00f6c11ac03db067900f6c19dc03db056900f6c15ac03db09d100f6c176c03db045100f6c0f1403db046500f6c110c03db037300f6c0c7403db043500f6c197c03db061b00f6c196c03db065700f6c194c03db09ef00f6c193403db0b8700f6c284403db026100f6c284c03db08e300f6c2a5c03db02a700f6c241403db07a500f6c1e7c03db) (ReplayFast.packedGroup 0 0x3db))))
def a0 : List (Nat × Nat) := [(0,0xddc57e08803f017e0a604081c40a002b00c804401c004), (2,0x36284bc1e40bf027812403e011), (37,0x1dac1fa0f207703781ae0bf05482640fc078), (44,0x7032e803c81d80de067833417e0a903f01f00f0018), (118,0x17401f80f206782fc132081038817809e01f), (151,0x70237685801c005e02e01600a0020), (186,0xe046c531085801e00cf06682fc0bc05a028008003e017), (207,0x1c0c1f807c), (246,0x10007e03cc0fc07c03000f8060020), (265,0x7033779b1425e0cf05f81c809e049011007c024011), (299,0x39f9b142c00f2078037419a09d038014009e020), (488,0x1da0cd05f827413401c), (1124,0x3629884aa811e07982fc0bc02000f8038014004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2098104809360c9a024d84f7809360a0e024d8286809361712024d834a81a12041306130104c16a404130b530104c0b8c041305b10104c264c04130bf10104c2e1c041305cb0104c29fc04130a130104c2e2404130c190104c1a540d090063817e8018e1006006380008018e112e08ee8000c0bf4000308170000c2084000308310000c200c000308010000c1dcc000301ed0000c067c000307ff0000c1fe4000300ed0000c186c0003065b0000c195c000306530000c0824000309ef0000c1934000300630000c1e940003079b0000c2c140003073b0000c0004049b06130126c264c049b062b0126c093404ab0c03012ac2db404ab0b77012ac02d404ab08a7012ac16a404ab0acf013740936033e024d84c9809360c56024d8309809360602024d82358093614b6024d833c809360852024d81b2809360c4a024d821780936085a024d8538809360d2a024d85c4809360482024d85a9809360cde024d812f809361776024d848980936181206628120c0bfc048303010120c26ac0483023d0120c2e3c0d090209833c808260a0e02098284808260a1602098286808260792020981df808260d2a0209805a808260e7a0209830a808260772020985c4808260aee020982db808261732020985438198a01db019f0076c11ac01db0a5b0076c119c01db065f0076c2fb401db0a870076c306401db06730076c18ac01db06930076c19f401db00b50076c26cc0c4900b585bb802d616fe0b608046c11e4011b099f0046c27bc011b065f0046c194c011b061b0046c196c0cad000183fc8000605fa0001840b8000610420001841880006100600018400800060ee6000180f6800060ffe000183268000617aa00018031800060f4a00018000802360042008d81ad82b8200c708ef0031c18c400c704490031c0de400c703210031c115c00c704390031c19cc00c70b870031c2e2400c706670031c284400c70b770031c2dfc16c1000183fc8000605fa0001840b8000610420001841880006100600018400800060ee6000180f680006033e00018235800060ffe000180008018e0cb2006381f68018e07f60063832d8018e0c36006384d98018e16ee006385bf82d8200030b050000c1934000302c10000c1fe4000302fd0000c205c000308210000c20c4000308030000c2004000307730000c07b40003019f0000c11ac000307ff0000c210c000308410000c05a4000300010031c03b400c70b870031c023400c70063005ac0194016b0917005ac0b9c016b0969005ac18ac016b097d005ac29fc016b061b005ac2e24016b0673005ac23bc016b079f005ac1e9c016b0621005ac1974016b0051005ac314c016b0583005ac02d4041300710104c16f4041306930104c19f4041302090120c1854048303010120c033405fd020985bf82d8200c708210031c018c041302090120c1ed4048307a70120c23bc048304570120c1094048306730120c014404830b890120c247c0b050209803180826033e020982358082610620209841080826041202418120809360f3e024d8477809360832024d822b809360ce6024d852380936007a024d85c4809360b06024d802981d0a048302c10120c2084048308170120c2984048306210120c2c3c04830a79030d4082600c60209841080826102e0209847c80826178e02098028808260cba020982c1808260c360209801d808260b96097c8046c2c14011b02c10046c1fe4011b01ed0046c067c011b046b0046c19e4011b00670046c2c5c011b072b0046c25a4011b062b0046c25f4011b0a7f0046c186c011b0b890046c19cc011b08ef0046c1e7c011b07a70046c1884011b065d0046c314c011b00330046c00e4011b00bb0046c1a74011b05830046c1864011b0c030046c0234041306150104c269c041305790104c2494041306950342403b6058200ed8410803b6102e00ed824c803b6092e0b168000c05a4000302fd0000c205c000308210000c20c4000308030000c2004000307730000c07b40003019f0000c11ac000306790000c02a4000300a30000c17f4000300010076c138401db04e30076c137c01db099f0076c0de401db036d0076c1a5401db07430076c197c01db079f0076c1e9c01db0b890076c186c01db06210076c0d7c01db008f0076c01cc0e79000180be800060152000180b4800060c9a0001817e80006102e0001841080006106200018401800061002000183b98000603da000180cf8000608d60001817980006170e0001807680006000202098395808260e82020984b4808260b7e020984be8082617120209830d808260ce60209832e8082611de02098629808260f3e06208076c028c01db0b050076c1ed401db07a70076c23bc01db04250076c290c01db008f0076c26dc01db06870076c15840d050001832680006170e000183fc8000601da0001832f8000600020209830d808260ca60209832d8195a01db08310076c205c01db01690076c02a401db00a30076c03a401db0b050076c0b0401db02fd0076c208401db08030076c200401db07730076c07b401db019f0076c11ac01db0a5b0076c119c01db06790076c2a1c01db0c190076c1a5401db00ed0104c19740413040d0104c186c04130b890104c26bc188500ed83b9803b60cf200ed817e803b6102e00ed8410803b6106200ed8401803b6100200ed80f6803b6033e00ed8235803b6183200ed834a803b6150e00ed80b4803b6015200ed82fe803b6014600ed8034803b6160a00ed85ea803b6148e00ed8502803b600e600ed82c1803b6091e00ed8048803b6135a00ed839e803b6056a00ed85a1803b6174600ed81ec82e220003064d0000c2e1c000301690000c205c000308310000c02a4000305fd0000c0b14000300a30000c01a400030b050000c1fe4000302fd0000c2084000308030000c2004000307730000c07b40003019f0000c11ac0003065f0000c3084000307370000c186c000306150000c196c0003065d0000c03b4000306570000c28140003069d0000c1874000300010104c2e8c16f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x24d82168093614e2024d832f809360d2a024d85c4809360c36024d832d809360cae024d8329809360482024d8599809360cde024d816d809360b02024d85ad80936116a06848104c184c041302ff0104c067c0413046b0104c296c041304670104c16c4041305a90104c2d74041302ed0104c093404130209012ac194c04ab0657012ac196c04ab061b012ac25bc12f9024d80cf8093608d6024d833c8093614aa024d85f3809360636024d8337809360d2a024d82c081cf2041306130104c16c404130b5d0104c0bb4041309930104c067c0413046b0104c19e4041302090126c138c049b097b0126c0db4049b06950126c2f74049b073d05c4408260c26020982d8808261206020984c980826171e) (ReplayFast.packedGroup 2 0x120c26cc0483061b0120c196c048306570120c194c048306150120c15dc048306670120c259c0483097b0120c19bc048306950120c31740483024105c440826033e020982358082614b60209833c808260c26020984c98082605fe02098104809360622024d82148093606ca024d831280936085e))))
def a1 : List (Nat × Nat) := [(0,0x7e02fc102071), (49,0x73f07e03c81d60db06782040f8071), (70,0x1bb8b4e013), (90,0x4001f20f2070833c140060), (118,0x33984001f80f205001f00f0060), (260,0x7e03c80f804e), (288,0x1da8ddc6c5079033809e004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65b0017c1974005f00330017c2c5c005f006b0017c0114005f02b70017c00bc0133022f030f401f60412007d8477801f611da007d8401801f6024e084e8031c08f400c702090031c067c00c7046b0031c296c00c704670031c19e400c704730031c11c400c705a10031c295400c70c0d0031c2f9c00c7058d0031c0c6c00c706730031c186c00c706950031c196c00c706570031c194c00c709ef0031c193400c700990031c018c00fb02d7003ec1fdc00fb081d003ec1fec00fb07a5003ec1ecc00fb024d003ec197400fb073b003ec23bc00fb030d003ec00f400fb0941003ec23dc00fb0c55003ec073c00fb0b15003ec2a8400fb0307003ec2ffc16f5006382398018e033e006382358018e14b6006382338018e0b1a0063830d8018e0cb60063832b8018e0ca6006384f78018e0c9a0063811e8018e181a006385b78018e16f2006381658018e0b42006382408018e08e20063823d8018e08fa006385e68018e179e006380ac8018e0c3a006381848018e0f02006381118018e15fe0063804e8018e00c6007d8112801f6043e007d8163801f615ca030c8031c11c400c7047b0031c11f400c701590031c067c00c7046b0031c296c00c704670031c163400c7061b0031c196c00c706570031c303400c702cb0031c08f400c70bcd0031c187400c70b790031c2f3c00c703090031c1e0400c705a10031c11cc00c706530031c27bc00c7064d0031c120400c70b6f0031c088c00c70aff0031c05ec00c703050031c026400c702df0031c2d4c00c706790031c0c6c00c706950031c2f9c00c706730031c082400c707e70031c206c00c708ed0031c03ec00c7007d0031c2d7400c706850031c225c00c7006300a3c051c042f05e704774026608e6009980cf8026608d60099852d8026608ce009982c6802660c360099832d802660cae009983298026613de009983268026617ce0099833980266047a009986068026616de009985bc8026605960099852a802660b42009982408026608e20099823d8026608fa00998104802660b9600998337802660132021785e68085e179e0217830e8085e0612021783c08085e02b20217810b8095612d20255811180956060a0255857f8095600d20255847c809560c420255810f809560fce0255840d809561752025584768095611de0255807d823fa043f0b6f010fc2de4043f02cb010fc0894043f09bf010fc087c04ab0b55012ac16bc16b9022383c08088e16f20223840f8088e17fe022386008088e10aa022384298088e0d3a022385eb8088e058a022381638088e0f16022384248088e00f6022380508026a042f0099010bc0564042f019f010bc11ac042f0a5b010bc119c042f058d010bc186c042f065b010bc195c042f0c0d010bc0b2c042f023d010bc2f34042f061d010bc2de4042f0bcf010bc0c24042f0781010bc2954042f05cb010bc194c042f0471010bc11cc042f0905010bc3134042f02170111c0ad40447081f05d74085e08e6021780cf8085e08d60217852d8085e08ce021782c68085e0c360217832d8085e0cae021783298085e13de021783268085e0b42021782388085e08fe0217823d8085e08fa021781828085e15fe0217802f8222a02b3019f00acc11ac02b30a5b00acc119c02b3058d00acc186c02b3065b00acc195c02b3065300acc303402b3047300acc08f402b302c300acc2fec02b3030500acc1da402b3076f062640266033e009982358026614aa00998337802660b96009982398026614b600998233802660b1a0099830d802660cb60099832b802660ca6009984f7802660c9a0099833c8026606360099834a8026617ce00998339802660cce00998606802660b42009982598026608e20099811e802660412009983f1802660ff2009983fd802660f4a009983d980266049a0099839d8026611de0099855e80266061a0099802a8026611ee009980d98026612be0099850380266180a009985e58026616f6009985e9818aa00fb0be7003ec19e400fb031b003ec1a5400fb0561003ec1a2400fb0473003ec067c00fb046b003ec296c00fb0467003ec163400fb061b003ec196c00fb0657003ec194c00fb09ef003ec193400fb023d003ec303400fb0b79003ec0b2c00fb0481003ec11c400fb047b003ec11f400fb0209003ec2f3400fb0bcf003ec187400fb0309003ec1e0400fb0099003ec0b1400fb0217003ec197400fb0789003ec01ec00fb007d00acc028402b3073100acc208c02b3084900acc2bf402b306a100acc207c1801009980cf8026608d60099852d8026608ce009982c6802660c360099832d802660cae009986068026605960099811e80266179a0099830e8026616f2009985e7802660612009983c08026617ce009983398026616de009982d08026609020099823d8026608fa009985648026610aa0099811180266103600998182802660056009981638026611da0099804e8026602b200988126c0bf4049b0be70126c19cc049b0a550126c199c049b031b0126c3034049b04b30126c08f4049b07f70126c0004049b07a50126c23b4049b08ef0126c2dc414e9023d8104808f6033e023d8235808f60cf2023d830a808f60602023d817f808f60af2023d82bb808f6049a023d852a808f617ce023d818d808f60cde023d834a808f6047a06848126c0824049b019f0126c11ac049b09b30126c186c049b065b0126c195c049b06530126c1854049b05770126c19e4049b02410126c29fc049b024d012ac2d4c04ab066b012ac0b8c04ab0b89012ac095404bb0695012ec143404bb04d9012ec138c04bb09ef012ec284404bb064d05c34095606020255817f80956019a025582db809560aee025582bc80956173202558342809560e7a0255833180956124a0255828580956168206188126c29fc049b02090126c0c04049b02ff0126c0334049b05b70126c15e4049b019f0126c11ac049b08cf0126c26ac049b023d0126c198c049b0b550126c2d74049b0c190126c267c049b0a630126c0abc049b02ed0126c0eec0e41) (ReplayFast.packedGroup 4 0x17c1e94005f07fb0017c2074005f023d0017c2dbc005f07f90017c1fdc005f02d70017c1f8c005f02090017c067c005f046b0017c296c005f04670017c19e4005f02b50017c2ffc005f0c010017c302c005f0bd70017c00bc008b06570022c196c008b0a5f0022c186c008b065f0022c25f4008b0bed0022c3064008b099f0022c19cc008b06950022c1a64008b09050022c23bc008b08f70022c0004008b082b0022c0124008b0c550022c073c008b01d50022c2c5c008b094f0022c00cc008b09ef034e400be0fee002f811e800be1802002f85eb800be108e002f85bc800be16d2002f83fc800be056a002f80f8800be189e002f8158800be17fe002f85d1800be0ff6002f840e800be05ae002f830e800be0caa002f83c0800be005e004584f7801160d020045824f801160946004581c0801160766004582f880116016609468017c0ad4005f023d0017c1fe4005f0ba30017c1874005f0b790017c2da4005f07f70017c07c4005f0c4f0017c1954005f07810017c17ec005f0c010017c2f5c005f08470017c0ac4005f01ef0017c0ab4005f0b6f0017c1f8c005f0c0b0017c2ffc005f07b30017c2074005f0b0d0017c1e94005f07fb0017c1fd4005f02d70017c1d84005f00630017c0824005f019f0017c11ac005f0a5b0017c119c005f064d0017c1a74005f0bd50017c1e2c005f07c70017c2294005f073b0017c2e1c005f00490017c17b4005f007d0017c19cc005f0bed0017c186c005f))
def a2 : List (Nat × Nat) := [(23,0x2e803f01e40bf05782440f803b), (49,0x7e03c80f8005), (271,0x1e40cf05f02ec1600af), (273,0xba05a6077033c17c0af05602a012202d0148090018008), (286,0x7e03c819c07c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1801e81d0a010307eb0040c1e940103023d0040c2dbc010307f70040c0b5c010307e30040c08240103019f0040c11ac010300810058c073c0163022f0058c051c016301670058c23b401630b710058c0a3401630be50058c3164016302eb0058c1874016306550058c1e4410b900af84a3802be01620b148035c1e9400d7081d0035c0b5c00d700630035c082400d7019f0035c11ac00d706790035c193400d708950035c006c00d7025f0035c1a7400d7006b0057c047c015f00af00cdc19cc033708ef00cdc1fac0337019b00cec1974033b041300cec186c033b069500cec25f4033b08f701304066e0f4a019b83398066e11de019b816b8066e0412019b858a8066e039e019b82f2809ca015f02090057c01ac015f011f0057c018c015f064d0057c2254015f00f90057c097c015f069d0057c0114015f06570057c1da4015f001b0057c1e94015f081d0057c0b5c015f023d0057c067c015f046b0057c296c015f04670057c19e4015f0bed0057c09d4015f061b0057c1974015f0b150057c01a4015f01cf0057c0974015f08670057c23bc015f06550057c1fac015f0c590057c051c015f0167034c401ae0c9a006b812f801ae0d3a006b8031801ae112a006b8022801ae0cae006b83b4801ae0412006b800d801ae0f4a006b840e801ae0ff2006b816b801ae0fc6006b811e801ae033e006b8235801ae14b6006b8233801ae015e006b85f6801ae0c36006b832e801ae0f9e006b8019801ae0336006b81bc801ae08ae006b8224801ae170e006b85c4801ae16da006b85bb801ae150e006b848b801ae0b2e006b8305801ae00d2006b80358067605c2019d8126806760082019d82be806761242019d8003806760b06019d846c80676001e060e80cdc20740337019f00cdc11ac03370a5b00cdc119c03370bed00cdc186c0337065d00cdc00cc033707cf00cdc1da40337020900cdc006c033707f900cdc1fdc033702d700cdc1f8c0337076100cdc018c0337023d00cdc049c03370b1500cdc01a40337006b00cdc06740337019b013dc199c04f70a87013dc29fc04f7060b013dc2e1404f70867013dc2db404f70b77013dc195404f70597013dc0b8404f70041013dc010c04f7057d013dc0ab404f70007013dc125404f70663013dc2e1c04f70543013dc186404f70211051d4066e0ff2019b83f18066e047a019b80cf8066e1712019b83158066e0a1e019b82898066e16da019b85bb8066e016a019b82cb8066e08aa019b81708066e0fde019b80c68066a04eb0505013ac2e24132100af8104802be003600af83d2802be103a00af816b802be0ce600af8477802be024e00af813a802be0f9e00af8019802be162a00af8058802be039e00af8139802be0a4e00af8294802ba04e707a50139c19cc04e708ef0139c08f404e70b6f0139c1fdc04e702d70139c1f8c04e702090139c19e404e706950139c1a4c04e700b30139c000404e707ef0139c308c04e708ed0139c312404e70b710139c0a3404e7027305ae409d60412027583d2809d60ce602758477809d6024e027583b4809d600360275840e809d6047a027585b7809d616f2027583fc809d60fc6027580cf809d608d60275833c809d60cba02758209809d608120275830d809d60d2a02758349809d616da027585bb809d6016a02758138809d612fa0275847b809d61846027584af809d60cd2027585dd809d60abe024a812fc018c04bf0895012fc1e9404bf081d012fc1fe404bf02d7012fc1f8c04bf023d012fc082404bf019f012fc11ac04bf0a5b012fc119c04bf0679012fc097c04eb065d013ac104c04eb0419013ac186c04eb0695013ac25f404eb0bed013ac23dc04eb0261013ac300c081102618093809860ed20261800d8098601f2026183f58098612be026182e5809861312026182c782a8204bf0063012fc225404bf0045012fc195c04bf0769012fc082404bf001b012fc1e9404bf02d7012fc026404bf0673012fc085c04bf011f012fc2f1c04bb0209012ec047c04bb0063012ec225404bb00f9012ec19cc04bb0769012ec006c04bb02d7012ec08f404bb019f012ec11ac04bb0069012ec04dc04bb01cf012ec08bc04bb062f012ec118c04bb0379012ec115c04bb0b87012ec2e2404bb0a87012ec093404bb0697012ec236404bb0ab5012ec000404ab00f9012ac0ba404ab05e9012ac04a404ab04d1012ac130c0c1d024d83f18093617ca024d862c809360c3a024d832a809360f2205d88117c19cc045f01590117c1fac028d021783fc8085e0fc60217811e8085e18060217821e82e1202b305b500acc05ac02b3068300acc15840d0d00998022802660cae009983b48026604120099800d802660f4a0099811e8026616de0099816b802660fc60099803180266033e00998235802660cf20099847780266024e009985e38026600d20099806180266039e0099804c805660bca0159834a805660166015980a38056602ce015984768056617ca0159862c805660c3a0159832a805660f1e015983c8805660f12079680a3c2574028f0c5500a3c29fc171100b3847b802ce038600b380e2802ce032600b380d881cf2013307f9004cc1fdc013307e3004cc08f401330209004cc067c01330001004cc1fac013307ef004cc23b401330c03004cc31640133062b004cc111c013303d5004cc2a1c01330bad004cc250c0cc5007d83fb801f605ae007d83f1801f6047a007d8104801f6033e007d8235801f614b6007d8233801f60cf2007d832f801f612fa007d84c5801f6150e007d860c801f60d2a007d847b801f618aa007d8000801f60fd6007d85cd829d2008b07690022c0824008b001b0022c1e94008b081d0022c1fdc008b02d70022c1f8c008b023d0022c067c008b046b0022c296c008b04670022c19e4008b065b0022c297c008b061b0022c197c008b097d0022c262c008b0bed0022c2a1c008b0c190022c25a4008b09650022c19cc008b06950022c073c008b08ef0022c23dc008b0c550022c0004008b07eb0022c2e6c14e9) (ReplayFast.packedGroup 4 0x358477800d600fa003580ef800d603a6003580e5800d604120035833c800d618320035834a800d611ee00358543800d612fa003583fc800d60fee0035816b800d60fc6003583b0800d600c60035811e800d6010200358076800d60c560035817b800d60fde003580c6800d60f9a003585b6800d616ee00358601800d604e2003582cb800d60d3a00358172800d605c2003583b5800d6141600358175800d6006a00778056801de008200778162801de00ee019b81568066e04320a68801ac00d40337003700cdc160c033705cb00cdc015c033701b300cdc035411a9008180cf8020608d60081832f80206133e008181cc8020614e60081810480206139e008180ed8020614b6008182338020617da0081833c8020618320081834a8020611ee008184c5802061452008184be8020605d20081807c802060eda008183f5802060252008182c28020600d6008182e5802060c0a00818277824ca00d702e90035c043400d70ae90035c12dc0e4d002f83fd800be005e006b81cc81cea005f002f0035c194400d7064f0035c1e9400d7081d0035c0b5c00d700630035c082400d7019f0035c11ac00d706790035c01ac0103008d0040c27bc01030b9f0040c12740103049f0040c128c010305070040c14240103050b0040c1434010303cb0040c0cc4010303b30040c1a54010301270040c1da4010300450040c1cf4010306570040c2e24010300af0040c0e04010300b10040c0204042d00b1848b802c611f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x358329800d60cae0035832d800d60c360035832f800d6133e003581cc800d614e60035852c800d60f4a0035852d800d608ce003585f6800d6103a0035852f800d60ce6) (ReplayFast.packedGroup 0 0x3583fd800d6033e00358235800d6005e))))
def a3 : List (Nat × Nat) := [(23,0x17401f80f205f82bc0f803b), (26,0xfc07902fc15e07c02f00ec03c011), (34,0x62107e03c817e0af03e00ec03e011), (53,0x69c33985fc10006e03081740b6059028013c04000e), (62,0x1c5cce617e07f03f01e40bf03f81f0076037), (64,0x33985fc1f80f204f01fc0f806102f00f803c011), (76,0x39f95f81f80f205f82bc13207c01d80dc03e011), (87,0x2f00f806e032013007c03200e), (88,0xdd811e02f013c07c03b01b808003e00e), (89,0x1d00e2e17e07f02000fe05e02780f8076037), (163,0x38b1bb82fc0fe04001fc0dc05e02780f8076037), (172,0x39f01fc0de04f), (294,0x5f82aa04401e40f106782fc120050010004401c004), (298,0xd3416004001840bc04f010004401a009), (304,0x1bb8d8a0fe03f81b80c204f01f00ec03e011), (314,0xe2c073)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c10022c1fac008b02e90022c296c008b04670022c2fb4008b061b0022c196c008b06570022c1964008b06530022c0084008b0a990022c224c008b06510022c00f4008b064f0022c00d4008b0c470022c1d54008b00530022c17a4008b0bd70022c160c008b0c0105be400ce0eba00338104800ce023a003383f5800ce05f600338174800ce003e0033816b800ce047a003380cf800ce08d60033833c800ce0bca0033834a800ce005e0033830d800ce0cb60033832b800ce0cb200338329800ce11a2003380b7800ce0042003380e1800ce0b72003380c9800ce00660045801a8011609c20045827e8011611ce004584fe801160256004582f480116121e0045862b80116150e0045822682e22006b0743001ac172c006b0a7f05c4400ce04120033800f800ce0cb200338010800ce02de0033832b800ce0ca600338168800ce05ae0033817d800ce05820033811b800ce047a003380cf800ce08d600338339800ce0e7a00338285800ce0a4a0033828f800ce035e003384f7800ce0b9600338326800ce006600358054800d613720035858a800d6170e0035862f800d60d3a0035854883182006702090019c00840067001f0019c0b5c006707e30019c08f4006707510019c2b8c006705b30019c23b400670be5030e400be05f6002f852d800be08ce002f84be800be17da002f847b800be0386002f80e2800be0b72002f80c9800be0b96002f80d781cf2003f02d7000fc018c003f0209000fc067c003f046b000fc296c003f0467000fc19e4003f081d000fc1fec003f07a5000fc1ecc003f001f0017c0d84005f03b50017c1884005f04250017c1084005f0a5d0017c295c005f0a610017c186c005f06950017c195c005f01270017c25f4005f0bed0017c23dc005f06530017c27bc005f064d0017c2e1c005f05ed0017c00bc006702e90019c1d74006709770019c1fac00670b130019c04dc006701cf0019c04a40067096102c2400be0412002f83d9800be0ff6002f800f800be14ae002f8031800be06c2002f81da800be14ba002f832b800be0ca6002f84f7800be0c9a002f85c3800be0bda002f8310800be0c36002f832f800be150e002f83d2800be084a002f80cf800be08d6002f852d800be08ce002f85f6800be0cf2002f8210800be0d2a002f847b800be024e002f840e800be14c2002f83fc800be05ae002f83f1800be047a002f8076800be0c56002f83f7800be031a002f8601800be0386002f82f9800be039e0b14800fc1e94003f07fb000fc2074003f07f9000fc1fdc003f07e3000fc08f4003f019f000fc11ac003f0a5b000fc119c003f002f000fc194c003f0657000fc196c003f0a5f000fc186c003f065f000fc2fb4003f0a87000fc19cc003f08ef000fc01f4003f0035000fc0114003f0033000fc007c00ab075d002ac20ac00ab062b002ac300c00ab0327002ac300406f9001f80178007e0ca6001f832b8007e006a001f80228007e033e001f82358007e0412001f832d8007e0c36001f84be8007e0f4a001f852d8007e08ce001f85f68007e0ce6001f84778007e00ee001f840e8007e14be001f803e8007e03b6001f80e78007e0cf2001f832f8007e1832001f834a8007e11ee001f84cf8007e150e001f83d98007e047a001f85b78007e0596001f83fc8007e0fee001f816b8007e0fc6001f80318007e12ca001f849b8007e0e7e001f800f8015601ba0055803a8015605c60055802a802560366009583878025605ca009580838025605d200958086802560e4e009583f58025602520095826080256012a00b78605802de173e00b78198802de14d6064e804ac0774012b01d5004ac1a64012b0a37004ac226c012b0835004ac1e34012b093f004ac02dc012b0719004ac0b1c012b0523004a4041e0ff2010783f18041e0c56010785b68041e16ee0270803ac082400eb023d003ac067c00eb046b003ac00bc00eb0653003ac195c00eb065b003ac186c00eb097d003ac1e9400eb0a5b003ac119c00eb0bed003ac19cc00eb08ef003ac01dc00eb0035003ac207400eb0a5f003ac01f400eb01cf003ac0b5c00eb0965003ac039400eb065f003ac2a1c00eb07f9003ac1f8c00eb0669003ac172c00eb0557003ac00f400eb0195003ac1c0400eb02e1003ac01d4020f00ff0083c18ac020f0b6d0083c2ddc04dd0075840e801d6005e00758329801d60cae0075852f801d60f4a007580cf801d608d60075852d801d608ce0075832d801d60c36007585f6801d60ce600758477801d6032a0075801a801d6007a00758104801d6047a007584be801d600ee0075803e801d6039e0075816b801d612ca0075806e801d6003e0075849b801d603ba007580ed801d603a60075833c801d60cbe0075860c801d60d2a0075847b801d60d26007584cf801d616de00758165801d60ff2007583fb801d60fc600758031801d601da0075833e801d60fd6007582c2801d6145a00758393801d60cca00758267801d6175a0075834c801d602f2007584e2801d602e600758056801d60efe00758162801d6093e0075828d801d60e2e00748019c067c0067046b0019c08240067097d0019c01dc006701cf0019c197c006707f90019c0b5c006707e30019c08f4006707c50019c00cc020f0b150083c2c5c020f00e50083c0154020f06690083c172c020f05570083c0654020f07010083c306c020f01070076400d6033e00358235800d6041200358017800d60ca60035832b800d60cb60035830d800d612fa003583d2800d614b600358233800d617da00358339800d611de0035803b800d6103a0035852f800d600fa003580eb800d60cbe003584cf800d61832003583fd800d6047a003585b7800d616f2003583fc800d60fee0035816b800d60fc60035833c800d607320035852c800d60c9a0035801a8066e1796019b85bd8066e1746019b85ff8066e1802019b85b48066e1816019b85338066e0d3a019b83508066e189e019b834c8066e0f1e019b83e38066e0f9e019b842c829a200ef0125003bc04840b95) (ReplayFast.packedGroup 3 0x4583fb80116003e0045801980116039e004580ed80116008a00558339801560eba0055808e801560fd600558495801561372005580e48015605820055832b801560cb2005583298015600420055854c80156162a0055801e8015600aa00758623801d60b96007584be801d614c60075830d801d6121e0075803a80256056a009583b880256111a0095812a8009a00eb0651003ac193c00eb0209003ac008400eb02d7003ac073c00eb09b9003ac074400eb07f7003ac018c00eb023d003ac315c00eb08ed003ac2a2400eb0bbd003ac2b0400eb0bff034f4015604120055808e801560fd60055817480156047a005584fe801560bd20055862b823b2008b011d0022c1d74008b09370022c26e4008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x467002ac25dc00ab0585002ac0ba400ab0129002ac25f400ab01cf002ac1ccc00ab006b002ac00f40b95004580cf8011608d60045810480116047a004580318011605ae) (ReplayFast.packedGroup 0 0x758010801d6075e0ae0802ac076c00ab075d002ac1fac00ab011d002ac296c00ab))))
def a4 : List (Nat × Nat) := [(15,0xfc07902fc15e07c), (23,0xe806ee33985f810007f02f013c07c037), (25,0x17e07e03c817e07f03e018406e01f), (26,0x38b1bb80b4056), (34,0x18801f80f205f81fc0f806e03080e806e01f), (42,0x1bb8ce617f03f81b80c204f01f00dc03e00e), (58,0x3f015c07c027807c02400f), (59,0x6ee36281fc0be04f), (131,0x1c08dda0f206e033c17e060)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4584818011600d60045817f8011604760045815e801160b42004583f2801160fc6004582ad801160ab20045816480116008a00b784a8802de16ae00b7859f802de016e00e981b1803a6076e00e98596803a607ce00e9819e803a60c3600e982ea803a60cb600e985c3803a60cae00e98326803a60ca609ee805bc2d6c016f02db005bc1684016f05b7005bc02dc01d303ef0074c0eb401d303e90074c0d6401d30611019b402560c260095812381852008b02b30022c2d54008b05650022c1564008b02ff0022c240c008b023b0022c01ac008b0aa90022c0b54008b09d70022c0254008b00b70022c0d8c008b00450074c0edc01d30b2d0074c2e1c01d3061b0074c193401d3065b0074c27bc01d306570329402de0b4200b782e2802de0b6e00b7800e802de0cc600b78628802de14d600b785a3802de0c9e00b7819182df2012b0563004ac156c012b0559004ac2ae4012b03e7004ac186c012b0577004ac16dc176d004582d0801160c2e0045858d801160566004583f1801160fca004584a88011605aa004582b6801160ad60045811a801160fd2004585aa801160b9a004582b2801160ab2004583098011606020045817f8011612060045811d80116165a0045830d801160cb60045832b801160ca60045802280256120a0095854d8025600d60095832c802561596009582ea802560592009585a38304a00d702e70035c14e400d707e70035c1f8c00d705650035c158c00d7055b0035c156400d702cb0035c2ca400d702f10035c0a8c00d708b90133401160ab200458309801160602004585aa8011605fe0045811d80116120600458596801160c360045832d801160cae004583298011616b60045815e801160fd2004583f3801160ab600458160801160032004585ac801161826004580f58223a0067001f0019c0b5c006700630019c08f4006702090019c067c0067046b0019c296c006704670019c19e4006700330022c011400d7006b004ac0f94012b0361004ac0ed4012b0621004ac1094012b0421004ac2974012b061b004ac1e6c012b0695004ac195c012b097d004ac2fb4012b0977004ac295c012b0c4b004ac194c012b0969004ac1d74012b09ef004ac1934012b0b87004ac2c4c012b00a9004ac03a4012b0081004ac1dc4012b07bb004ac315c083d0081839680206188600a28035c00cc00d700450035c007c00d702d70035c1f8c00d700630035c08f400d702090035c067c00d7046b0035c296c00d704670035c1ec400d7079f0035c23bc00d703a70035c0ff400d703cb0035c0de400d706730035c244400d7075d0035c047c00d700210035c2fb400d7061b0035c196c00d706570035c194c00d709ef0035c193400d70b870035c01cc00d700a90035c01ac010308310040c000401030a050040c245401030be501ef401ce153200738033801ce126e0073801e801ce0b0600738029800d200d7079f0035c0de400d703cb0035c067c00d7046b0035c296c00d704670035c23bc00d706730035c2fb400d7061b0035c196c00d706570035c194c00d709ef0035c193400d70b870035c082400d704570035c2e2400d70a870035c243c00d707b10035c0e9c00d7011f0035c1d7400d7001f0035c0ff400d707f70035c018c00d7023d0035c02a400d701370035c266c00d703950035c300400d7091b044a40116008a006b8530801ae0f3e04188022c1ed4008b07a70212400ce003e00338104800ce006600458022801ae02de006b81f2801ae0f6a03e28022c00cc008b00450035c1d7400d70a810035c082400d7011d0035c1fac00d702fb0035c0ba400d7001f0035c0b5c00d700630035c067c00d7046b0035c296c00d704670035c19e400d7006b0039c1ed400e703e50039c0d8400e703b50039c188400e704210039c297400e700210039c186c00e706950039c195c00e7097d0039c25dc00e706530039c27bc00e7064d0039c2e1c00e700550039c234400e701c30039c311400e701370039c04a400e7096102c2401ae0eba006b8104801ae023a006b83f5801ae05f6006b8174801ae003e006b816b801ae00c6006b80cf801ae08d6006b852d801ae08ce006b833c801ae07c6006b81af801ae14be006b832e801ae0766006b8209801ae0042006b832b801ae0c36006b834a801ae0ca6006b84be801ae12ee006b84f7801ae0c9a006b85c3801ae00aa006b8468801ae0386006b8622801ae026e006b8094801ae12c20584802ac296c00ab0467002ac25dc00ab0bed002ac25f400ab0021002ac1d7400ab02e9002ac073c00ab01d9002ac076c00ab0c41002ac04a400ab0585002ac01ac0b9500458540801160736004583da80e72006702090019c0474006707eb0019c007c006707f90019c0b5c006700630019c08f40067019f0019c11ac006700330022c011400ab016f002ac015400e7039d0039c0e6400e708f50039c0d4c00e70b030039c312c00e70a730039c194c00e706570039c196c00e7061b0039c00bc00e701d10039c020400e7032d0039c2e8c00e70a670039c1e4c1409005581048015602de0055816b8015600c60055811e80156033e005582358015614b600558233801560cf2005583d88015618b6005581b080156076a005583108015608420055852e80156083e0055830d801560d2a0055832b80156135e005583dd8015617da00558017801560ca6005580e88015603b2005580ee8015613de005584f38015602e6005580b8801560c9a0055803980156170e0055839e801560b8a09b08022c2a0c008b07b101f2400ce04120033808e800ce0fd60033800f800ce05ae00338160800ce0eba0033801980116039e004580ed801161372004584958011600ea00458033801160e660045801e80116008a005583948015602de005582da8015602d6005582c28015607ea005581d78015607e20055827f81c8a008b02090022c007c008b075d0022c0474008b02d70022c00cc008b01cf0022c26e4008b00750022c067c008b046b0022c011400ab0055004ac186c0cb5) (ReplayFast.packedGroup 3 0x4582d0801160566004583f4801160fce004583f2801160fc6004582b2801160ac6004582ad801160ab200458105801160c0e0045815e80116012a0045817f8011612060045811d8011600d6004585ad80116008a00b78565802de12a200b785ab802de016e00e982db803a617fa00e98331803a608ce00e98628803a60cca00e9830d803a60cb600e9832b803a60cb200e98329803a60b8a00e9800e803a613de00e98326803a60d3600e980f58223a016f0b5b005bc1684016f07e9005bc1f9c016f0559005bc0d8c016f03b7005bc2cb4016f03e7005bc186c016f065b005bc195c016f0653005bc27bc016f064d005bc2e1c016f05d5005bc0cf4016f01eb04474011616aa0045815980116012a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4583f3801160fc6004585aa801160a7200458022802de06a200b781cb802de0e7600b78329802de012a00b78309802de0c2a00b78625802de049200b78564829ba012b0397004ac1cec012b0653004ac195c012b065b004ac186c012b03a1004ac1d14012b0467004ac0bfc012b0903004ac08ec012b039f004ac16dc0cc9004585aa801160a6e) (ReplayFast.packedGroup 0 0x4582d0801160566))))
def a5 : List (Nat × Nat) := [(25,0x1f80f205f81f00c203a), (34,0x2020f3063822803c00f), (42,0xe806ee33995502fe09e04001b80c205e02780bc03e004), (53,0x8083cc1be0ce06382bc11c087), (57,0x716377155023c09e02f00f806e02f010007c01c004), (64,0x74038b955029c12e05702780bc05002780f806002f010007c01c004), (74,0x38e0f3063827810e01e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19b82b68066e0ace019b82ad8066e0ad6019b84488066e1592019b83928066e044a019b84fb8066e0d52019b86098066e0422019b810a8066e0a6a019b81218066e04c6019b861e8066e078e019b83238066e0caa019b832e8066e041e019b81de8066e0c86019b83c48066e0f0e019b83f88066e0eda019b83728066e0d5a019b836f8066e0c76019b836b8066e0d82019b83688066e0d9e019b83618066e0db6019b83598066e13ea019b82fd8066e0442019b85918066e078a019b84a98066e059e019b81158066e117a019b810382ee201d302cb0074c02dc01d300450074c0c0401d306130074c185401d300e50074c037401d3073f0074c164401d302b30074c1fa401d307e70074c1f8c01d302fd0074c1d9401d30b550074c156401d30a6b0074c03a4033709ef00cdc19340337019b00eac138403ab04db00eac137c03ab09cd00eac2f0c03ab0a6300eac183c03ab01d500f5c098c03d7095b00f5c099403d7036700f5c224403d70ac900f5c0dd403d7032300f5c0b1403d7052f00f5c084403d7021500f5c14d403d7076d00f5c0d5403d7035d00f5c2d3403d7078900f5c1fc403d709bd00f5c2d2403d7013d00f5c0b84025101d582ac8075609be01d581b5807560aca01d582b18075609c201d585da80756093601d5816580756060201d5830a807560c2601d583f4807560fce01d583f1807560eca01d582b6807560e4a01d582ee807560d7a01d5844080756051201d5846f80756048a01d580ff807560a5a01d580fc807560dca01d583468075606ea01d581ae80756186601d5836f807560fe201d583e7807560dae01d5836880756039601d58191807560ece01d58003807560ed601d58361807560c6a01d5831e807560d5e063680e5c1fa4039707e700e5c0ad403dd019b81658066e0566019b83f48066e0fce019b83f18066e170e019b84e78066e1826019b85b48066e1122019b80f78066e12b6019b82968177201d302cb0074c02dc01d300450074c0c0401d306130074c185401d300e50074c037401d3059d0074c1cfc01d305910074c0acc01d307e90074c1f9c01d307e30074c0bf401d30b550074c194c01d306570074c196c01d3061b0074c197c01d3097d0074c274401d3046b0074c03a40337021100cdc08540337053500cdc29a403370a5f00cdc082c0337020f00cdc21440337024300cdc256c03370c3d00cdc0994033702bd00cdc18a40337089100cdc089403370ad500cdc0b1c033707f100cdc072c03370ad300cdc06740337019b00eac1db403ab082900eac0ca403ab09e500eac297403ab01a905564072e15aa01cb83f88072e05fa01cb83ec8072e107601cb85ef8072e185e01cb80c68072e156e01cb80ee8070a033b065300cec195c033b079500cec1ddc033b0a77052e4066e0eca019b83c48066e0fd2019b83568066e0c76019b831f8066e0d8e019b83298066e0cae019b832d8066e0c36019b832f8066e13a2019b82358066e15aa019b83f88066e0c52019b84be8066e0fca019b83f18066e05fa019b82b58066e0ad2019b836c8066e0dba019b83718066e0c82019b83228066e0d56019b80cd8067617be019d83ec806760fba019d856980676185e019d80c68067610e2019d8353806760f02019d83c3806760352019d853b80cea03370ad500cdc1fc40337078900cdc0bf40337076500cdc159c0337056900cdc0bcc0337077f00cdc21640337087100cdc24340337018300cdc30bc033702e100cdc05c4033702eb014a403a60ca600e9832b803a60cb600e9830d803a60cbe00e984e8803a608d600e984be803a6059600e9805b803a6008a00e98180803a60c2600e9830a803a601ca00e9806e803a60b3a00e9839f803a60b2200e98159803a60fd200e983f3803a60fc600e9817e803a616aa00e982b2803a60ac600e982ad803a60ab200e98564803a6045200e98143803a6051200e984ad803a611be00e98122803a6058e00e985ef803a615aa00e98435803a60bba00e9835e803a6057a00e980ff803a60a5a00e980fc803a60dca00e9852f803a60dbe00e983f8803a601d2019b81028066e1556019b852e8066e0336019d8556806760362019d80d9806760352019d833880676033e019d849c806760b72019d83ed806761076019d85c08067603b6019d831480676185e019d8512827ca0337065700cdc196c0337061b00cdc197c033709d100cdc11ac033707e500cdc1d940337056d00cdc159c033707d300cdc1ddc03370a6d00cdc067c0337022d00cdc08ac0337022100cdc081c1179012b856a804ae0fe2012b817e804ae10e2012b843a804ae185e012b80d4804ae1076019e8074c194c01d306570074c196c01d3061b0074c197c01d309d10074c11ac01d30ad50074c1fc401d302c70074c25f401d309cd0074c193c01d302cb0074c184c01d307e90074c1f9c01d307e50074c1f8c01d307650074c156c01d30bb90074c254c01d30a670074c1e3401d300e90095c0ad4025709cf0095c255402570b870095c1a8c0257069f0095c2124025700150095c1dbc025707cf0095c1b6c025706330095c1b2c025706370095c1b0c0257063d0357403a60f1a00e9832f803a613a200e98235803a615aa00e983f8803a612fa00e984e6803a60c2600e9830a803a601ba00e982ce803a60b2200e982d0803a6056600e983f4803a60fce00e9817e803a603de00e98194803a616fa00e9819f803a6064a00e98424803a60c2e00e983a2803a60f8e00e983e7803a610e200e98245803a608ce00e983cb803a6185e00e98444803a6027e00e983ef803a60e4e00e9851c818a2016f0045005bc0c04016f0615005bc184c016f05a1005bc0acc016f07e9005bc1f9c016f07e5005bc1f8c016f0b55005bc15b4016f0565005bc156c016f056b005bc0d44016f0397005bc2964016f073b005bc312c016f0c37005bc1934016f0653005bc29bc016f0add005bc0cac016f0c01005bc2da4016f0bb3005bc07bc016f052f005bc08a4016f0aab005bc0b540469) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5910074c0acc01d307e90074c1f9c01d307e30074c1d9401d30b550074c15b401d300e900cdc11e40337049f00cdc128c03370c5100cdc197c0337061b00cdc196c0337065700cdc194c0337019b00eac0a1c03ab028900eac256c03ab08df00eac091403ab03c100eac0f1c03ab05dd00eac1af403ab01ff00eac14b403ab01f900eac14d403ab06e500eac197403ab01cb00eac30cc03ab06df00eac1f3c03ab07f100eac304c03ab076b00eac1b5c03ab076700eac1ab403ab06d100eac1b0c0d69019b86288066e0cbe019b830d8066e0cb6019b832b8066e0ca6019b82518066e093a019b823c8066e0596019b81808066e0c2a019b83098066e0fd2019b83f38066e0fca019b83f18066e0eca) (ReplayFast.packedGroup 2 0x1d3001d0074c0cdc01d3032f0074c0c8c01d30a6b0074c193c17b5001d84e780076003a00e981d6803a614de00e981ac803a60ca600e985c3803a613de064c8072c02dc01cb00450072c0c0401cb06130072c185401cb00e50074c037401d3059d0074c1cfc01d3))))
def a6 : List (Nat × Nat) := [(14,0xf3057013c02200f), (91,0x2020f304f022803c00f), (114,0x2020f3057822803c00f), (116,0xf3057024009e00f), (149,0x38184041fc0f3037017807803b01c00dc060020), (206,0xba20ee04701f407a02e), (229,0x101068024411c088)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b038a403060dc200c1835d803060d7e00c183738030604d60ab0805cc156c01730c33005cc2f5c017309ef005cc1f1c01730845005cc04440173064d005cc2e1c01730617005cc013c01730709002d400fe0eca003f83f1800fe0b46003f817e800fe0ada003f82b2800fe0ace003f832d800fe0cba003f832b800fe0ca6003f830e800fe0caa003f8619800fe17ae003f8424800fe0f16003f8452800fe0f02003f83e3800fe014a003f83cb800fe017e003f8062800fe007e00b984c7802e6056e08b68052c195c014b06530052c1fa4014b07e70052c1f8c014b07c10052c1f2c014b0acd0052c2414014b095b01054028e0cae00a383298028e17ae00a382358028e00d20ad28048c1d94012307e30048c168c012306630048c274c012309d10048c11ac01230ad30048c21140123006b0048c186c0123065b0048c1974012306570048c194c0123061d0048c195401230c330048c1e2c012308a50048c1e0400d1006b82b1801ae0ab6006b82ac801ae12160bb68034c1f1c00d306570034c194c00d308450034c11ac00d300190034c1fa400d307e70034c1f8c00d302fd0034c01ac00d307970034c01a4012300c30048c0af401230b150048c083c1209006b82b2801ae0f82006b83f8801ae0cb2006b8566801ae05120ad48034c211400d307970034c213c00d300c10034c241400d3005b0034c214400d3011503144017e0ac6005f82ac8017e0602005f817f8017e0b6e005f85fe8017e01ca005f811d8017e08ce005f86288017e16b6005f83328017e0c36005f832d8017e0cae005f83298017e13de005f83268017e15b6005f85778017e0a9e088e8010c1fa4004307e70010c2d54004306130010c0c04004302ff0010c240c0043023b0010c2d6c00430021002fc0cf400bf0aef002fc153c111d002185aa800860c260021848180086061e002181b180086076e002182ac8008606020021817f80086047600218596800860c360021832d800860cae002183298008613de0021832680086170e0021830b800860856002182b2800860ac6002182138008614e2002182ed8008608d6002184f1800860c4a0021833180086147e002185c0800860ab600218489800860ce2002183b2800860fc60021829b800860b460021832e800860a6600218298800860032002183f480086056a002180108017e073e005f83038017e1536005f815e8017e00d6005f832c8017e0f82005f83b88017e008a005f82e08017e0eda005f83b58017e0c52005f86198017e04d60b488022c2d54008b06130022c240c008b030f0022c0d8c008b03b70022c1564008b03010022c0bfc008b023b0022c2cb4008b061b0022c196c008b06570022c194c008b09ef0022c1934008b0b870022c185c008b042b0022c1594008b05630022c109c008b0a710022c176c008b046b0022c278c008b06250022c198c008b0a3f0022c2e04008b06590022c0244008b07710022c277c008b00a50022c1bbc008b00a30022c0034008b01630022c2cf417bd0021815a80086096a0021825d800860cb600218160800860f9600218029800860ed2002180108011600ce00458034801160172004582e08011616220045801680116106a004583b88011613c20045824780116160e0ab88010c11ac0043011b0010c048c004306290010c1e7415a9001b83b48006e00a6001b815a8006e17ae001b80058006e108a001b80888006e005a001b802f8016a00330b55000cc0aac00330559000cc168400330045000cc00840033001b000cc0064025706130095c160c025703010095c0bfc025709030095c08ec02570b2d0095c0d8c025703b70095c186c02570b870095c196c0257064d0095c195c0257065304f7400860566002183f4800860fce002185aa800860042012b8309804ae0602012b817f804ae1206012b8298804ae0476012b819e804ae0396012b80fa804ae0a9e0b5a8010c0acc004307e90010c1f9c00430b550010c0084025704db0095c2734025703230095c25f402570a630095c186c025700e50095c196c025706150095c195c02570ba30095c2ffc02570c010095c2da402570bb10095c194c0257061d0095c30cc02570bd70095c2bdc025701ef0095c0ac4025708490095c1954025702ad045240086008a002182d0800860bda00218159800860fd2002183f3800860fc6002185aa800860ad2002185c3800860042012b8250804ae093a012b824f804ae18a2012b8197804ae0cbe012b830d804ae0cb6012b832b804ae0ca6012b8328804ae01ca012b830a804ae1746012b8600804ae16d2012b85d8804ae0756012b8351804ae15ee012b80f7804ae0562012b8424804ae0752012b8156804ae0a5a012b8297804ae15f6012b83c0804ae00f6012b80508026a01cb03010072c0bfc01cb05b70072c08ec0cc500218022800860b42002182f680086170e002183268008616aa002182b1800860ab2002185358008613de00218327800860ca6002185be800860cae0021832d800860c3600218010803960c2a00e581808039605fe00e582db8039617fa00e5811d8039608ce06648010c194c004306570010c196c0043061b0010c197c004309d10010c11ac004300450010c02dc004300210072c167401cb05910072c0b0401cb02b30072c1fa401cb07e70072c1f9401cb07e30072c1d9401cb0b550072c15b401cb05650072c156c01cb056b0072c2e8c01cb0bff0072c300401cb0b690072c299c01cb069f0072c2ecc01cb06a30072c2bdc01cb01ef0072c1f1401cb08490072c29a401cb052d0072c14bc01cb078b0072c1e0401cb05a30072c2b2401cb02290072c297c01cb02890072c2aac01cb012b011a402de004200b781d6802de06b20ae08022c0acc008b07e90022c1f9c008b07e50022c1f8c008b0b550022c1594008b055b0022c0114016f0301005bc184c016f0615005bc02dc01cb00e500cdc0074033700e900cdc2e8c03370c0100cdc2da4033701ef00cdc2b2c0337052d00cdc25440337020f00cdc0af416ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc01001fc2da4007f0bb1001fc1a94007f0af7001fc07bc007f02b1001fc17e4007f0553001fc1534007f0555001fc18dc007f02ad001fc14b4007f01e5001fc14bc007f02db001fc22f4007f0639001fc168c007f063b001fc0244007f04ab001fc12a4007f0a3f001fc12e4007f00cb001fc12dc007f003f0060c186c0183065f0060c25f4018309d10060c3144018309cd0060c2e940183046b0060c29ac01830ad30060c2e04018301ab0060c192c018306490060c02e4018306530060c299c01830a690060c195c018307950060c0574018307810060c297c018306b10060c1b04018307890060c1b24018306d30060c30d4018300c10061c0444018704ff0061c1a8c01870b870061c185c0187) (ReplayFast.packedGroup 2 0x3060fca00c183f180306057a00c1802b803060bc20a5c801fc2d54007f07e7001fc1fa4007f0021001fc017c007f0615001fc036c007f00e3001fc037c007f00e1001fc033c007f0019001fc1f94007f07e3001fc1d94007f02f5001fc1594007f0563001fc15ac007f0559001fc2e2c007f0ba3001fc2ffc007f))))
def a7 : List (Nat × Nat) := [(12,0x8083cc11400f), (13,0xba009c03e816c0a001f0088038016008), (16,0x8083cc11404e), (31,0x2020f3048822808e010), (34,0x11107982b811404e01f006802200e), (47,0x71c1e60b0050021c09e010), (52,0x37798802020f306782b014c09c04b023811407d02f00e006e03000e806402400c), (53,0x6730798270098048), (72,0x2020fc079833c1900ac054029813809804b023811405e0260120018008), (81,0x1bbcc4010107e03cc19e0ac053027012c08e0450178070037018006402400c), (82,0x31004041d40cf056029812c08e04500fc06e012), (91,0xf3057013c03e00f), (92,0xba00f304e026011407d03d01780b604a0110048018004), (96,0xc42101079816c03600b), (114,0x34d071c10e04f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4770061c11d4018705590061c19ac018702fd0061c1594018705630061c156c0187033f0061c0d1401870c130061c1d1401870b890061c194c018704670061c195c0187065b0061c186c0187065f0061c25f4018707270061c1984018709d10061c19c40187046b0061c0304018700d50061c2e04018701170061c048c018700c30095c0ca40257012b00abc1f6c02af07e100abc1e7402af034b00abc2f7c02af0ad500abc069c02af08cb00abc046c02af01d90073404ae0cb6012b830d804ae0cbe012b84e8804ae0246012b84be804ae022e012b8235804ae05fa012b8314804ae0256015783cc8055e0f42015783d18055e17be015781a58055e185e015780b28055e021e015780848055e01ce015780a0804c20257065b0095c186c0257065f0095c27440257046b0095c2b6c0257064d0095c0d1402570ad50095c2f14025700e70095c0764025701410095c046c025709b50095c13f402570a5d0095c275c02570a9d052c4030e024600c3808b8030e08d600c3817e8030e0aca00c382b18030e007e00c38061804ae05de012b80cf804ae0fb2012b83ed804ae0f42012b841d804ae0502012b85ef804ae0c52012b856a804ae185e012b819a804ae1196012b8512804ae028a012b857381d1a0247046b0091c0464024701210091c18a40247079d056a4045e1306011782dd8045e0c52011783f082f7a007f046b001fc0bf4007f0565001fc158c007f00c3001fc067c007f07d9001fc1f6c007f07a1001fc20ec007f08bd001fc2f7c007f0629001fc2b54007f0c2f001fc0b94007f08cb001fc2894007f092d001f4030e08d600c380888030e007e00c380d38030e15aa00c383cc8030e0f3a00c385ef8030e0c5200c380b28030e1052092c801fc0bf4007f055b001fc1c34007f070b001fc2384007f00e7001fc18a4007f0165001fc1f8417bd001385aa8004e0fce001383f48004e00420013802f8004e0c2a0013800c8004e0aca001382b18004e0ab6001382ac8004e007e001381818004e065e001381a28004e0646001385358004e1826001383278004e0ca6001385be8004e0cae0013830b8004e0cb60013830d8004e0cbe001384e88004e08d6001380618004e0026011785c08045e0b020117851f82eda0027003f0009c0064002700210009c2d54002707e70009c1fa40027005f0009c1854002703030009c0c8c0027032f0009c29ac0027064f0009c2df4002706170009c030c002703290009c304c002706530009c195c0027065b0009c186c0027065f0009c27440027097d0009c036c002700df0009c0384002702fd0009c158c0027055b0009c1564002700930009c004c022f02ef008bc147c022f01170091c2edc024706710091c12dc0247004f0091c048c0257034b0095c0554025700c50095c1f8417bd012382ad8048e0fb60123845e8048e0c52012381728048e10520123838682422022f051f008bc197c022f09d1008bc11ac022f097d008bc036c022f00e3008bc037c022f00e1008bc13dc022f04ef008bc032c022f006b008bc048c022f0157008bc067c022f07d905ef4004e007e001381918004e1826001383298004e0cae001381818004e065e001385358004e0c9e001385be8004e0c2e001380498004e0032001380108004e16aa001383f38004e0fd20013802f8004e0c2a001380618004e06520013832d8004e0c360013832f8004e13a2001384be8004e01b6001380718004e01be001380708004e0fca001383f18004e05fa001382ad8004e0ab2001380958004e0696001380b18004e0ce20013827b8004e09de001380658004e00d60013816d8004e00260117808b8066e0246019b837f8066e035a019b815e8066e0bc20a5c80b1c211402c701ab0520404ae0cbe012b84e8804ae08d6012b84be804ae05fa012b82b1804ae0ab6012b82ac804ae0fb2012b83ed804ae0f42012b85ef804ae0c52012b856a804ae0256016385db8058e0ce20163825b8058e146e016380d78058e146a094a8095c13dc025704ef0095c2a7c02570a3505804030e064600c386098030e0ca600c3832b8030e0cb600c3830d8030e0cbe00c384e88030e08d600c384be8030e067e00c383a28030e08ce00c3856d8030e0c9a00c381a28030e065e00c3806d8030e01c600c3806f8030e01c200c3817e8030e0aca00c382b18030e0ab200c38061804ae0e4e012b85e0804ae09ee012b8277804ae0b02012b85c0804ae0126012b80958058e033e016383ec8058e0fb6016383d08058e17be016383148058e15aa016380ab8058e15460163851a82c02025705590095c2f04025704ef0095c13dc025702db0095c196c0257061b0095c197c025709d10095c11ac0257097d0095c036c025700e30095c037c025700e10095c1fa4025702fd0095c156c0257015b0095c048c025701a50095c06b402570ad50095c2974025709d70095c1e6402570a530095c2dac02570a590095c2f7c025706290095c28d402570a4d04e14048e02b60123816d8048e08d6012383f48048e05fa012382b28048e0ab6012383888048e0e26012385758048e15aa012385298048e16d6012383148048e022601308049c1f94012707e30049c0b1c012700930091c254414b900c381918030e182600c383298030e0cae00c3832d8030e0c3600c3832f8030e13a200c382358030e12fa00c381a28030e05fa00c3817a8030e0aca00c382b18030e0ab600c382ac8030e05b200c3851f8030e097200c380658030e096e00c385ad8030e174a00c385c08030e018200c380618048e0696012380d58048e018a012383f08048e0f3a012385ef8048e0236012380aa8048e03ba0178808dc0c8c02370c13008dc194c02370657008dc196c0237061b008dc197c023709d1008dc11ac02370ad5008dc23ac02370a27008dc2974023709d70195403160c5200c58087803160e1a01308061c11ac018702fd0061c1f64018707db0061c1e8401870a1d0061c2f7c018706290061c2b54018702ef0061c2a7c01870a350061c06bc0389) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5a3001fc14bc007f01e5001fc0ab4007f0af7001fc2ffc007f0475001fc1594007f0563001fc0244007f04a9001fc2e04007f0069001fc186c007f097d001fc045c007d006983b2801a60fc6006982d1801a60ad20069832d801a60cba0069832b801a60ca60069830e801a60caa00698619801a617ae006983c0801a615f60068801fc11ac007f046d001fc0084007f0019001fc156c007f0559001fc19c4007f00d5001fc03ac007f004f001f403ae004200eb806a803ae003200eb83f1803ae17ae00eb81c6803ae071e00eb81c5803ae0ca600eb83c4803ae0f0200eb80a6803ae00de00eb832b803ae00f200eb8060803ae01d6012b8379804ae01ce012b8163804ae010a012b817882b0a0187) (ReplayFast.packedGroup 2 0x7f0b55001fc1f9c007f07e9001fc0084007f005f001fc1854007f0019001fc004c007f0559001fc11dc007f0bc1001fc030c007f0ba3001fc3004007f0bb1001fc0ac4007f05f9001fc1554007f0553001fc22f4007f046b001fc2b4c007f0765001fc1f8c007f0b8b001fc2da4007f01ef001fc14b4007f))))
def a8 : List (Nat × Nat) := [(9,0x101079822808e010), (31,0x6ef08083cc11406a02f015802000b), (73,0xc4210107981ac05600b), (97,0x4041e6090035015809e04c023004001c00b), (98,0x37783801b408003e81e80bc05b02c014009401a), (139,0xdde6c508083cc0a2049), (141,0xbf03f81e609d04802000f406e02f016c09e010), (145,0xdde101079817c0b604f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9184be802460a06009180b080246178a009185ef802460f320ad48037c035c00df05030037c2a5400df00e70037c2f7c00df0bc50037c1e6415a90069801f801a616aa006983f3801a60fd200698010801a600be0069830a801a60032006983f1801a605fa006983b2801a60aca006982ad801a60ad2006982ac801a61746006985ff801a61802006985b4801a617620069803c801a615ee00698158801a60a5a00698297801a60b4600698034801be08ea006f806b801be00de009184e8802460cda0091832f802460c360091832d802460cba0091832b80246014a00918329802460c3a0091832a802461866009185eb802460116009183c08024615f6009183e380246009e00918424802460dda07968037c008400df003f0037c01a400df00d70037c11d400df046f0037c2d5400df07e70037c1fa400df005f0037c185400df0ba30037c300400df0bb10037c0ac400df05f90037c155400df05530037c22f400df00790037c14b400df0b690037c2bdc00df0bff0037c142c00df00190037c156c00df05590037c11ac00df007b0037c2b4c00df061b0037c25f400df06710037c048c00df01ab0037c02e400df06530037c299c00df0a690037c195c00df008b0037c1e5400df015d0037c1e0400df00c102d6401a60eca006983f1801a616aa006983f3801a60fd200698010801a600be0069830a801a600f200698296801a60b46006985d1801a61802006985d8801a60562006982fc801a60aaa006982a9801a6117a006982a6801a616d20069857b801a615de006985ff801a6003200698352801a60c6e0069831c801a60c760069801f801a60a1600698535801a60026006983f2801a60556006982b1801a60ab6006982b5801a60ab200698034801be08d6006f803d801be15a6006f830d801be12fa006f85db801be139a006f8338801be0956006f808b801be01a6006f8091801be0356006f82c1801be0c96006f805c801be170e006f8324801be14ce006f8534801be0d3e006f8351801be02ba006f8424801be0f02006f83c5801be0222006f8358801be0d82006f835d801be0d92006f8371801be0dba06d2801fc2d54007f07e7001fc1fa4007f0021001fc017c007f0615001fc0aac007f003f0037c01fc00df0b8b0037c01e400df052d0037c2ffc00dd007f8181801fe065e007f8191801fe0b06007f8535801fe0c9e0b7c803cc2da40395006f800c801be0d4a006f831b801be007e006f8009801be16aa006f83f3801be0fd2006f8010801be00be006f830a801be0fca006f83f1801be0eca006f8155801be0aca006f82b1801be0ab6006f82ac801be0b46006f8034801be08d6006f803d801be0c36006f832f801be12fa006f8628801be139a006f8338801be14d6006f85e0801be09ae006f8327801be0e8a006f8233801be1316006f82c6801be0cc2006f8393801be1702006f82c1801be022e006f85c3801be16fa006f8326801be0d3e006f85d1801be1802006f85b4801be1762006f84f7801be0d46006f8577801be15ee006f80f7801be0562006f82a9801be0a9a006f82aa801be0ca6006f8533801be14d2006f83e3801be055a006f8297801be117a006f832b801be1092006f83c0801be0f16006f80a6801be0d5e006f8569801be14be006f8088801be00de0079835c801e60d6e0079803c801fe0dca007f8362801fe00fe00918366802460e720091836f81b5200f70765003dc1f8c00f705a3003dc2d5400f707e7003dc1fa400f70021003dc017c00f70615003dc196c00f7065d003dc195c00f70653003dc30cc00f707cf003dc01ec012304790048c0c8c012309ef0048c2e8c01230c010048c2da401230bb10048c1a840123061d0048c07bc012302b10048c2124012302ad0450401ee0eca007b83f1801ee0b46007b832e801ee0cb6007b832b801ee0ca6007b8619801ee0f9e007b85aa801ee0fce007b83f4801ee0042007b802f801ee0c2a007b817e801ee0aca007b82ac801ee1826007b85d1801ee1802007b85b4801ee1762007b830e801ee17ae007b857b801ee03de007b8158801ee0bf2007b82a9801ee0aaa007b8424801ee0f8e007b832a801ee03ca007b8297801ee117a007b83c0801ee014a007b83cb801ee0146007b8063801ee05ce007b82f8801ee14a2007b82ee801ee0c52007b808f81cea00d307e90034c1f9c00d302ab0034c156c00d305590034c274400d305db0034c19b400d3065f0034c295400d304e10034c186c00d305830034c196c00d3065d0034c2e1c00d306570034c193400d306530034c194400d30c330034c27bc00d30c130034c1f3c00d304a10034c127400d3049f0034c2e8c00d30c010034c2da400d30bb10034c187400d306a30034c2bdc00d301ef0034c0ac400d308490034c195400d302ad0034c1e0400d3009b0034c028400f5003f8009800fe16aa003f83f3800fe0fd2003f8010800fe00be003f830a800fe0032003f83f1800fe05fa003f83b2800fe0aca003f82ad800fe0ad2003f82ac800fe08de003f823a800fe08ee003f85e0800fe0186003f85c5800fe1746003f85ff800fe1802003f85b4800fe1762003f857b800fe03de003f8158800fe0a5a003f8297800fe0b46003f801f801a613a200698336801a60cbe0069806a801a60c360069832d801a60cba0069832b801a6014a00698329801a60c3a0069832a801a61866006985eb801a613de00698424801a60f020069857d801a60f8e00698027801a60c9a006983cb801a6158a00698376801a6059600698163808a2007f0019001fc0084007f0013001fc2d54007f07e7001fc1fa4007f005f001fc1854007f0559001fc11dc007f0bc1001fc030c007f0b8b001fc2da4007f01ef001fc0794007f052d001fc2e8c007f0c01001fc2ec4007f02b1001fc17e4007f0553001fc2ffc007f0475001fc1f8c007f055b001fc00fc00d302e70034c048c00d30a510034c177400d306710034c18a400d3097d0034c047c00d3061b0034c241400d3065b0034c195c0ca5) (ReplayFast.packedGroup 3 0x1180c2800460dea00118048800460022009b81948026e013600a183cc802860f4200a183d18028617be00a181a580286185e00a180aa80286029e0178804dc0c8c01370c13004dc194c01370657004dc196c0137061b004dc197c013709d1004dc11ac01370ad5004dc06bc02350011819180046182600118329800460cae0011832d800460c3600118048800460cbe001184e8800460246001182358004605fa001180088026e14ce009b804d8028615aa00a1847580286035e00a184688028614ba00a184a9829ba01370323004dc304c01370653004dc195c0137065b004dc186c0137065f004dc27440137079d004dc1e8401370629004dc0d2c0137082904d0402460cbe009184e88024608d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11801f800460a16001185e08004600260011800c8004605fa00118155800460ab60011819f800460646001186098004600fe001183a2800460ca60011806b8004608ce0011832b800460cb600118049800460c360011832f8004612fa001183938004613a20011833880046022e00118235800460246001180608004600de001180ec800460282) (ReplayFast.packedGroup 0 0x4616aa001183f3800460fd2001180108004600be0011830a800460ab2))))
def a9 : List (Nat × Nat) := [(8,0x2020f304802280ac010), (52,0x4041e609104702280ac010), (55,0x3819b1429c10107981ac0bc050027811801c00b), (60,0x101067824411c088), (61,0x6ef32404041e609804b0238114010), (63,0xf30480040014006), (72,0xce610107981bc0d604f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdf0049c2b5401270c2f0049c1d9c012708cb0049c17ac012707f10049c065401270b010049c026c012701dd0049c035c012705e30049c228c1701006f82ed801be08d6006f82bb801be0c2a006f815a801be05fa006f82b2801be0ac6006f83b6801be12b2006f8009801be0b0e006f8099801be03b6006f80a0801be0342006f80c3801be00de0093801f8024e0f32009385ef8024e0ece0093846b8024e0bc6009382488024e1702009380b28039a007f05db001fc11ac007f046d001fc0bf4007f0565001fc158c007f0ad5001fc1fc4007f0195001fc16e4007f0bc5001fc232c007f093d001fc2f7c007f07dd06174004e12b2001383b68004e0bb6001382358004e05fa001383b28004e0ace001382b48004e05c20013807f8004e185e001383d18004e0fba0013814a8004e15aa001385ef8004e05d6001380b38004e0fe2001384978004e0ece05e68008c0084002300190008c0bf400230b550008c0aac0023055b0008c004c00230011001fc1374007f04df001fc1354007f0627001fc1d14007f0467001fc00fc012703450049c304c0127007f0049c2e24012706530049c195c0127065b0049c186c0127065f0049c25f4012709d10049c11ac012700690049c024c014707270051c0344014700a50051c028c017f04ed005fc13c4017f00a1005fc026c017f07a3005fc18a4017f00ff0617402960cbe00a584e88029612fa00a584bb80296135e00a58314802960fc20bde8051c1354014707450051c119c014704df0051c304c014706530051c195c0147065b0051c186c014700930051c1c9c014700d10051c197c014709d10051c11ac0147097d0051c156c014704dd0051c189c014703450051c2e24014700a30052c1e74014b009b0052c065415a900a3826a8028e0e8a00a382338028e09be00a386098028e0ca600a3832b8028e0cb600a3830d8028e012600a383938028e01a200a3832f8028e13a200a382358028e12fa00a381a28028e05fa00a382b28028e0ac600a383148028e12b200a380508028e0f3200a383d08028e17be00a381a58028e022600a380988028e028200a380738028e00de00a380b282e0201430ad50050c2f14014307f10050c039c014301d902dc4026e0aca009b82b18026e0ab6009b82ac8026e0fc2009b83ce8026e17be009b856a8026e1196009b82f58026e0fe2009b80738026e03b20b008049c137c01270c130049c194c012706570049c196c0127061b0049c197c012709d10049c11ac0127097d0049c156c012704dd0049c189c012703450049c2e24012707e90049c0bf4012707650049c1594012705630049c1564012702d90049c045c0127009b0049c024c014302ad0050c1314014300a10051c30bc014707cd0051c063c014701990051c077c014700a30052c18a4014b07e10052c1e74014b0bdf0052c2b54014b08cb0052c17ac014b07f105804028e034200a382ac8028e05d200a384ac8028e129200a385598028e0e0e00a381928028e05720b488050c11ac014302fd0050c156c014305590050c1e8c014307dd0050c1f7c01430ad50050c2f7c014306290050c17ac01430bc50050c1fc4014301950050c2c04014301db0050c0774014301290050c209c02e1009b82358026e0206009b807e8026e185e009b83ef818a2012702d90049c0bf4012705650049c158c0127055b0049c156401270093004dc2b54013705eb004dc2f14013707f1004dc16e4013701d9004dc1bdc0137006f004dc2e0401370145004dc052401370bdf004dc1f74185d0093816c8024e05fa009383cc8024e0f46009385ef8024e185e009380a78024e0f9a009380c78024e0df20198803dc156c00f70559003dc2b5400f705eb003dc2f140081006983f1801a60eca006982b6801a60ad20069852f801a604620069829a808ca008307f10020c00dc008301950020c1c040b71003f8008800fe09aa003f826f800fe16aa003f83f3800fe0fd2003f8010800fe00be003f830a800fe0fc6003f817e800fe0eca003f82b2800fe0ad2003f85c5800fe1746003f85ff800fe1802003f85b4800fe1762003f803c800fe15ee003f8158800fe0bf2003f8156800fe0a5a003f8297800fe05b6003f82d1800fe007e004184be8010614c60041830d801060c1e0041832d801060cba0041832b80106014a00418329801060c3a0041832a801061866004185eb801061092004183c08010615f6004183e380106006e00418082801060f2e0041805f80102007f0765001fc1f8c007f0b55001fc1f9c007f07e9001fc0084007f005f001fc1854007f0b8b001fc01e4007f052d001fc168c007f0ba3001fc3004007f0bb1001fc0ac4007f05f9001fc1554007f0553001fc22f4007f02db001fc2da4007f0af7001fc17ec007f01e5001fc0ab4007f0bff001fc0044007f04d5001fc1d14007f0467001fc004c007f0019001fc0bf4007f055b001fc1564007f05db001fc11ac007f007b001fc2b4c007f061b001fc1c9c007f0939001fc045c007f003f0034c2b5400d305eb0034c2f1400d300690049c2f7c012707e10049c1f74012706290049c30bc012700fd0049c062c01270093004dc2524013709f3004dc20a406f5009383f28024e05fa009383b28024e0ada009382b38024e03b6009380d08024e0df6009380e18024e0fa2009380a98024e0fe20093811680f3200d30ad50034c2f1400d302fd0034c159400d305630034c0bcc00d300690049c0544012701450049c2994012703cf0049c2e0401270b190049c1fc4149500698179801a605fa006983b2801a60ac6006982b3801a60ad2006982ac801a616a2006980348024e185e009383ef8024e156202948034c040c00d3018b0034c1bf400d306f9049d400fe0bb6003f808b800fe08d6003f817e800fe0f32003f83ce800fe0f46003f85ef800fe0c52003f8617800fe01fa003f80a7800fe0df6003f84a4800fe13e6003f841480dea00230b550008c1f9c002307e90008c00840023005f0008c185400230011001fc2e2c00d1) (ReplayFast.packedGroup 3 0xc1851e80306033200c184ca803060bba00c1832a8030605d600c18296803060a6a0218805fc1594017f0563005fc2e4c017f068d005fc028c017f0b81005fc0584017f015500b94028e02ca08a2804dc01bc01370a7f004dc159401370563004dc2e4c013704d5004dc298c013702fd004dc2b5401370125004dc1fc401370195004dc2f14013700a1004dc070c013700d1004dc035c013701dd004dc077c0137060f004dc2e0401370093004dc1f7401370c2f004dc1f3401370103004dc05240331009383468024e0ece08848037c15dc00df06150037c0bf400df05650037c158c00df055b0037c156400df05db0037c11ac00df046d0037c01bc012706290049c1f840127079d0049c1f7c0127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7990060c1e84018307a30060c1a3401830ad30060c30bc018307670060c1f340183018f0060c02fc018301850060c068c018300c10061c2e04018701650061c050c018701990061c13b4018701030061c039c018700d10307403060ca600c182bb803060c2a00c1826f8030602c200c1854a8030605ce00c184a08030609da00c182c980306120a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x97d004dc186c0137065b004dc195c013704d5004dc298c01370a7f004dc1fa4013707e7004dc1f8c013702fd004dc1d9401370565004dc158c01370b93004dc026c0183) (ReplayFast.packedGroup 0 0x4dc01bc0137))))))
def a10 : List (Nat × Nat) := [(8,0x8083cc114010), (9,0xd8a10107981840b2057028013c06e011), (31,0xd8a17e0bc04041fc0f302c015c09e037), (32,0x7f035810007f03701780b0057027811806e019), (52,0x62108083cc10e036), (55,0x1b142020f302b814009e04601b804401c00b), (61,0x3819b141fc0f304001900b0057027811806e019), (73,0x3a185c01e007f0338140092011), (77,0x38184041e608702b814009e04601b804401c00b), (80,0x70307f03cc10006402f015c0a004f025011806e00e), (81,0xb803c00f2071033814009e030), (82,0xd3867308083cc0a204f), (95,0x1c0c2e00f307802000fa079032014009e030)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1852a803460b0600d185c3803460c9a00d184f780346093e00d1825181622018705650061c158c01870b930061c2b4c0187068d0061c1d9c017d009b82bb8026e0c2a009b826a8026e05fa009b84e88026e14c6009b82358026e0c52009b83ed8026e0fc2009b83ce8026e0fbe009b85698026e17be009b856a8026e185e009b83b38026e0182009b80ee8026e0bc600be8032c008400cb05770032c185400cb04d50032c004400cb02fd0032c0ba400cb076d0032c256400cb0065004dc274401370a63004dc11ac01370013004dc04a4013701db004dc068401370187004dc00fc01370799004dc1e84013707a3004dc2f7c01370ad3004dc30bc01370767004dc178c017d00658008801960eda0065801b801960042006582bb801960c2a006582ad8019609ba006583138019609be0065800c8019605fa006582b2801960ac6006582e8801960cbe006585c4801960c36006582ba801960cb60065833a801960cae006583298019600ca009b80758026e00de009b84f78026e0c9a009b85c38026e0c2e009b82558026e095a060e8037c256400df07e90037c1f8c00df02fd0037c159400df05630037c156400df049f0037c128c00df05090037c142c00df068b0037c19dc00df03c30037c03fc00df07cd0037c063c00df09f30037c04f400df07050037c162400df02b90037c00f400df07f10037c0e5c00df067b0037c2eac00df026502ee4019612b2006580c380196130e006585168183a006f055b001bc1374006f0627001bc1354006f0011001bc0084006f0019001bc0bf4006f0b55001bc01bc006f0a63001bc026c006f00c3001bc18ac006f076d001bc2564006f00370032c019401a309870068c061c01a30a2d03074019612b2006583b6801960aca006582b1801960ab60065826e801960c4e006580378019614fe006585c4801960aea0065833a8019609aa006585318019605fa006580758019601a2006583168019600ca00fd83cc803f60f4200fd8347803f608be00fd83b3803f602e600fd84fd803f602be060e8032c01940cfd00d184ac803460eda00d1815a8034601fe00d183e680346031e00d184f980346026600d180a080346034200d1807380346033200d18068803f6092200fd8307803f6098a002c8075c256401d7076d0075c0bf401d707a30075c1f7401d7083b0075c019401d7045d0075c18bc01d707670075c05cc01d709fb0075c057c0c1d006584ac801960fe2006580608019603b600658516801961266060e801bc156c006f04dd001bc189c006f0019001bc0084006f0011001bc01bc006f0a7f001bc2e24006f0565001bc158c006f00370032c1e8c00cb07dd0032c232c00cb00c70032c117400cb068d0032c16d40d1500378178800de16aa0037800c800de004200378008800de0136003782ad800de09ba00378313800de018600378315800de12b2003783b6800de00de003784be800de0c360037832d800de0cae00378329800de09aa00378531800de08ee003782bb800de0c2a003783f1800de05fa0037801b801960f42006582c9801960b4e00658132801960e760065801e8019617ea00658032803ae026e00eb84f9803ae145a00eb82c2803ae08be00eb80898183a006f0b55001bc0064006f0021001bc0044006f009b001bc156c006f04dd001bc189c006f00c3001bc18ac006f0959001bc1db4006f04df001bc11dc006f006f001bc25f4006f061b001bc196c006f0657001bc194c006f09ef001bc1934006f0b87001bc1594006f0563001bc29fc006f0b89001bc15d4006f0675001bc11bc006f0577001bc1854006f07e9001bc1f8c006f02fd001bc15b4006f0567001bc1564006f08cb001bc035c006f067b001bc1174006f067f001bc19dc006f07d9001bc03fc006f07cd001bc063c006f09f3001bc18bc006f0137001bc04cc006f01a1001bc1c14006f0a19001bc1f44006f0199001bc0ae4006f00370075c241401d704010075c22dc01d705150075c1cd401d70bab0075c083c01d701f70075c1a2c01d702bd0075c2d5c01d70bd70075c05b4151900d781788035e12b200d783b68035e0cb600d7832b8035e0fce00d783f18035e05fa00d782b28035e0ac600d783f88035e0b6a00d780b78035e02d600d783458035e0cb200d7833b8035e0d1a00d784918035e159200d783168035e0fb200d781088035e01fe00d783e68035e0cf200d7832a8035e13ea00d783c3824320187006f0061c25f40187061b0061c196c018706570061c194c0187055b0061c1374018706270061c29fc01870b890061c135401870a630061c1fa4018707e70061c1f8c018702fd0061c1d94018705650061c158c018707db0061c1f840187079d0061c1f7c018700c3006bc035c01d708cb0075c031c01d7068d0075c117401d705b503454035e0aee00d7830a8035e09be00d782ac8035e01a600d780928035e032a00d780608035e039e00d780ec8035e01ce00d780688035e092600d783078035e10f200d784828035e175600d784ff8035e057200d780fc8035e0e0200d78082830ca01a705650069c158c01a705750069c19d401a7062f0069c19ec01a7045d0069c19fc01a706770069c1d9c01a708a30069c05cc01a7015503454030e0ca600c382b28030e0ac600c382ba8030e0cea00c382bb8030e0c2a00c3826f8030e03ba00c380c28030e034600c380618034e01ae00d380638034e018200d380738034e08ba00d3833f8034e05ce00d384a08034e09da00d3827a8034e0ece00d383e68034e120a00d380cc8034e147a00d385d58034e0bba00d381758034e0caa00d382968034e0a6a02188063c0584018f016b022e4030e0aca00c382b18030e018600c784658031e0d1a00c7822e8031e0b6a068a8061c0774018705650061c158c018705750061c19d4018700c10061c19ec018706770061c1a2c0187045d0061c19fc018701a30061c0614018707cd0061c063c018700c30063c050c033100c382768030e020600c380738030e01a2060e8060c1fc40b71) (ReplayFast.packedGroup 3 0xd183f0803460f3a00d1806380346119600d181e080346062e00d1822e803460b6a07208032c00dc00cb04df0032c004400cb00210032c0bf400cb0b550032c0aac00cb00650068c026c01a305d10068c197c01a3061b0068c196c01a306570068c194c01a300eb0068c1e7401a307df0068c03f401a300d10081c0774020700c10081c0f1c0207031f0081c27bc020705830081c1934170d00fd81e1803f6063200fd84f7803f60b0600fd832682e1a01d703bd0075c0c4c01d709ef0075c160c01d7064d05c340346031e00d183e6803460ab600d1826e803460c4e00d185c48034609be00d1817e803460fb600d183f08034601a600d183f880346018200d180e980346018600d18235803460bb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7e30009c0bf40027076d0009c161c002705850009c28b4002700130082c25f4020b0a630082c186c020b060f0082c196c020b04d10082c195c020b088d0082c1d2c020b06590082c1954020b09230082c0844159100eb8314803ae01d6010584e8804160ca60105832f804160cae0105830d8196a0207076d04f94034605ea00d182b2803460ac6) (ReplayFast.packedGroup 0 0x2701870009c05ec002705c90009c0bc4002704d50009c1f9c0027))))
def a11 : List (Nat × Nat) := [(9,0xb884041e608703781840ae05002780dc02200e), (27,0x8083cc114057028011806e00b), (50,0x8083cc11406e02b814008c037), (55,0x38b84041f00f306781840ae05002300dc046020), (77,0xd3610107981b80c0057028013c06e011), (96,0xbf03f810007f037015c09e037), (97,0x1c0c2e00fc07983c0100079032014009e011), (99,0x1fc0f307801bc0d604f), (104,0xe2e10107983840de0640278048014006), (105,0x38b85c01fc0fc07c03cc1e008003f01b80a0011), (107,0x38b99202020f8079838010e07f03801bc0c2057028013c06e011), (117,0x1e60e00300048014006), (126,0x17401f00f303c0048014006), (129,0x580100079030815c0a0011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82078003e001e00a180b08028602ca0b808007c1d9c001f09590007c1db4001f09fb0007c1c9c001f09870007c003c014301730050c133c1445006f801f801be0cba006f830d801be0cbe006f84e8801be08d6006f8034801be0cae006f8329801be09aa006f8014801be0e8a006f8233801be0aee006f830a801be09be006f83f4801be0fc6006f817e801be0fb6006f83f0801be0f3a006f83ef801be00ca006f820a801be081e006f820b801be0822006f8092801be02ce003c801fc1f8c007f0765001fc15b4007f0569001fc08c4007f05350119400f60ece003d815a800f60cba003d8205800f60c36003d805f800f602f6003d80c2800f611ae003d8013800f6001e003d8248800f612ea0726801bc1f8c006f0765001bc15b4006f0569001bc3034006f030b001bc085404650029807c800a601f600298305800a613a200298531800a60c52002983f082f7a002700210009c15dc002706150009c156c002704dd0009c189c002704df0009c0044002700190009c1fa4002707e30009c0bf400270b550009c0aac002700130014c033c005300e10014c038c005304f70014c13e4005304ef0014c1604005300cb0014c00f4005302e90014c1f6c005307e10014c1e74005307df0014c026c005305d10014c197c0053060f0014c2e240053061b0014c12b40053065b0014c195c005306530014c00fc005300650014c00a4006f00370037c160c00df01dd0037c2e1c00df00c10037c193400df03c704f7401960ed2006583b580196120a00658619801961756006580fc827fa007f017b001fc0724007f00c10069400a6004200298009800a6019600298008800a60aee0029830a800a601c6002985aa800a6003200298067800a601c20029827b800a609f200298277800a60b020029801e800a605d20029804d800a60c1e00298007800a608ee0029832f800a60c360029832d800a60cae00298329800a60ab60029826e800a60c4e002982e8800a61712002983ce800a60fc2002983ed800a601be0029815a800a60fce0029817e800a60aca002982b1800a611520029846b800a60052003f832c800fe08ba003f822d800fe0d1a003f8507800fe13c2003f856b800fe0182003f8345800fe058e003f80ad800fe034a0710801ec15dc007b0615001ec156c007b04dd001ec189c007b04df001ec0ad4007b07e7001ec1f8c007b02fd001ec0aac007b0565001ec158c007b003d001fc026c007f00eb001fc10ec007f062b001fc197c007f060f001fc2e04007f061b001fc003c007f065b001fc195c007f0653001fc00fc00cb04450032c1fc400cb00c10032c073c00cb01c90032c074c00cb0aa10032c241400cb0bab0032c019400df08a90037c235c00df074b0037c0fac00df043f0037c195400df02870037c084415910065816880196056a0065815580196104a00658413801960ed600658056801960056006581c280196058a006581568019603f201e2801fc0ef4007f0657001fc194c007f09ef001fc0aac007f04df001fc03ac007f000f001fc18a4007f05db001fc156c007f04dd001fc189c007f062b001fc10ec007f07e3001fc0bf4007f056d001fc159c007f056b001fc1e64007f07a1001fc1e8c007f043f001fc110c007f0441001fc1d9c007f08af001fc030c007f06a1001fc05f4007f017b001fc068c007f0065001fc1f44007f076b001fc0ffc007f08b7001fc07dc0709003d82bb800f60c2a003d83f1800f605fa003d8155800f60ad6003d83b6800f60252003d809b800f60266003d80ed800f60342003d80c3800f6007a003f801f801be0f32006f83d0801be0f46006f8032801be0bb6006f85ef801be08d6006f83b3801be0bc6006f8061830ba00cb05770032c185400cb04d50032c137c00cb097d0032c298c00cb061b0032c183c00cb065b0032c003c00cb06570032c15fc00cb088d0032c194c00cb08130032c196400cb07330032c248c00cb02890032c27dc1209003f82bb800fe0c2a003f826a800fe056a003f83f3800fe0fc6003f817e800fe0182003f801f8019612fa00658531801960c3600658307801960cb600658007801960cae00658446801960e960065846b8019607f20065832a8019608ba0065849180196050e0065810882b22007b04df001ec0bf4007b0037001ec1e64007b00c1001ec00fc007b03c7001ec0c7c007b097d001ec160c007b061b001ec2e1c007b065b001ec1934007b0657001ec194c13dd0037826f800de006e003d85ef800f60782003d818b800f612fa003d82c1800f60c36003d85c3800f60cb6003d8326800f60cae003d8329827ba006f0577001bc1854006f04d5001bc137c006f02b5001bc1d9c006f0173001bc178c006f08d7001bc11f4006f04d3001bc183c006f0c5103064004e0042001382bb8004e0c2a001382ad8004e09ba001383138004e09be001380088004e0032001383f18004e05fa001385aa8004e05560013817a8004e0aca001382b18004e006e001380328004e05e2001382e48004e020a001380758004e0eda00138009800f601ae003d85c4800f60142003d83cc800f60f46003d82c9800f600de003d8132800f6007a011380b08044e02ca011385c08044e0e42011382358044e0bb60a54801ec1564007b0459001ec0e8c007b018f001ec040c007b00ff001ec00f40e0900a182ad8028609ba00a1831380286171200a1826f80286020a00a1807580286133a00a182e4802860aee00a1830a8028605fa00a182b2802860ac600a180508044e1196011382358044e13a2011382ed8044e0cbe0113852a8044e0c36011382c18044e0cb6011385c38044e0cae011383268044e0ca6011384f78044e00de011383ee80f0201af04d5006bc1d1401af0467006bc0bf401af05d1006bc262c01af0929006bc274401af061b006bc112c01af046b006bc1f7401af0799006bc11b401af00d7056a404160fc2010583ce80416020a011382298044e02ce044a8082c156c020b04dd0082c189c020b04df0082c03441711) (ReplayFast.packedGroup 3 0x5770007c1854001f00290007c004c001f00690007c195c001f06530007c00dc001f003f0007c0ec4001f065d0007c102c001f09ef0007c186c001f064d0007c197c001f0b870007c2744001f06170007c11ac001f006f0007c2e4c001f04070007c19dc001f09590007c003c014307d90050c1f74014307990050c1054014304110050c105c014301030050c03fc0143018b0050c2f14014301db0050c068401430aaf0050c1d6c014301c30050c21cc014309050050c0f84014308110050c069401430bab0050c0a1c01430ac90050c066401430b810050c08440143014b032a4003e0cba000f830d8003e0cbe000f84e88003e08d6000f82058003e09aa000f83a28003e08ce000f82b28003e0ac6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1383f28004e0fc60013817e8004e0ab6001383f08004e0fb2001383cc8004e080e0013820a8004e082e001383b68004e021e001384d08004e034e001385e28004e03b6001383868004e11d60013815e8004e0bc204028007c0044001f00210007c0064001f07e70007c1f8c001f02fd0007c2d54001f05650007c158c001f04df0007c1354001f) (ReplayFast.packedGroup 0 0x4e0cba0013830d8004e0cbe001384e88004e0246001382358004e0816))))
def a12 : List (Nat × Nat) := [(7,0x8083cc114057), (9,0x2020f307882d80b6050027812806c011), (20,0x2020f302a014409e011), (27,0x101079821c06c005), (30,0xe0669c07983c016c08003e81e40e206e02f014009e036010004401c00b), (31,0x10107982dc10e036), (50,0xba00f3070833c17c0a00438084024011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8246800f6091e09a28015c1734005707a30015c1e840057079d0015c1e6400570b550015c0064005700210015c00440057000f0015c004c005700370015c15640057066b0015c1fa4005707e70015c1f8c005702fd0015c1d94005705630015c156c005707670015c00f400570b1b0015c185c005700910015c2744005705db0015c19b4005705cf0015c197c00570a110015c186c00570bc10015c196c0057060f0015c195c005702d90015c194c00570ab30015c031c0057062b0015c1104005700c30015c053c0057017b0015c2d7c0057002b006fc0ab401bf0009006fc001c01bf0a3b006fc0e1401bf053505a4400ae056a002b80158037e004e00df80058037e0ed200df83b58037e072200df84828037e070a00df81328037e175609f08063c046401410091858d802460ece0091815a802460ab6009182ac8024608d60091831480246033e00918617802460eda009183e6802460186009180c18024602f6009180c380246126a0091846b802461342009183388024612fa0091830d802460cb60091832b802460ca6009180488031e023e00c784828031e13b200c7840c8031e0eee07968048c1db40123055b0048c156401230b27012a400f60f42003d83ce800f605fa003d82ad800f60ab2003d852a800f60ba6003d8189800f6063a003d82ed800f60246003d83b6800f6021e058a801bc1f9c006f07e3001bc1594006f0563001bc0bc4006f0037001ec186c007b065b001ec195c007b0091001ec1734007b003d0063c12cc018f0a550063c3034018f05db0063c248c018f0ac90063c2ca4018f046b0063c0844018f03010063c01a4018f0b930063c1954018f06150063c1e64018f068d0063c1e24018d0091801b802460c360091832d802460cae009183298024605e2009183f18024605fa0091806780246012200df83cc8037e0f3a00df83d08037e0f4600df82c98037e01ae00df85c38037e0c9a00df84f78037e18a200df84e48037e077a00df81e18037e078200df81e28037e01ca00df83b68037e0f9a00df83b38037e02d200df84d08037e0c2a00df84fa8037e027e00df81328037e0f2e00df83e580e5a01af055b006bc156401af04e1006bc0dbc01af0161006bc059417b100cf82838033e06d600cf84f78033e0c9a0b868048c15640123066b0048c032c012300370048c186c0123065b0048c195c012306530048c0bf40123055b0048c2e24012300690048c02b40123046b0048c1f84012307d90048c1f740123066d0048c18ac012304e10048c1db4012300910067c2e1c019f03c70067c27bc0c9900cb82b28032e0ac600cb80b38032e119600cb822982e22007b0037001ec186c007b065b001ec195c007b02f1001ec1564007b066b001ec1f9c007b07e3001ec1594007b0563001ec1734007b003d0065c059c019701690065c1964019709230065c2b2401970b290065c0844019703010065c1954019706150065c1e24019700c70065c232c0197045305c44031e0ab200c785e08031e006e00c7830d8031e0cb600c7832b8031e0caa00c783f38031e05e200c783f18031e02d200c7832c8031e159200c781628031e02ca00c780b08031e0ca600c782e48031e05fa00c782b28031e0ac600c782ad8031e0ad600c783ce8031e0f4200c784fb8031e0e7600c783b48031e151600c783078031e13a200c782358031e0c5200c780cf8031e170200c785938031e030e0928801ec1724007b02f1001ec1564007b066b001ec1f8c007b0565001ec158c007b003d0063c2f7c018f068d0063c10cc018f044b0063c285c018f0a110063c2e24018f0bb50063c02b4018f079d0063c1e84018f05930063c10fc018f045b0063c0994018f09a10063c0e8c018f0137050c402b60d1a00ad82b2802b60ac600ad8063802b608ba00ad82da81a2a007b0037001ec186c007b065b001ec195c007b0653001ec1fa4007b07e7001ec0bf4007b0765001ec156c007b0559001ec1f84007b07d9001ec1f74007b0799001ec00f4015b06710056c19b4015b0a7f0056c01a408d5003d82e6800f613de003d8326800f61636003d82e4800f605e2003d82ac800f60cd6003d815a800f6007a00ad84e8802b6167200ad82e8802b6178200ad8071802b616e200ad85c4802b60c1e00ad8311802b605b200ad8559802b600d200ad8315802b60eda00ad8048802b60cf600ad8232802b608c200ad833b802b6134200ad8084802b6026e00ad8099802b6143200ad8482802b6015a00cb837d8032e055a00cb80038032e186600cb80fc82d22015b02eb0056c1314015b02910056c2c44015b027f01ee402460b92009182b2802460ac6009183f8802460b6a009180b5802460d160091833b802460cf200918316802461342009180d380246031a009180ed8071a00d30bc5056a400f608d6003d8314800f6033e003d8617800f615aa003d83b6800f61342003d83e6800f6031a003d85e2800f603420572801bc1594006f0563001bc156c006f0559001bc197c006f097d001bc0244006f09d1001bc19c4006f046b001bc135c006f0745001bc119c006f098b001bc2e04006f0bc5001bc0594006f0ad5001bc1e6417bd001380078004e0022001380108004e0032001385aa8004e0aca001382b18004e0ab6001382ac8004e00d20013801b8004e007e0013832b8004e07620013832e8004e0816001381ae8004e080a001383298004e13de0013830d8004e0e8a001383268004e0cbe001384be8004e08ce001385c38004e13a2001383388004e0c2e001382358004e01aa001380918004e0026003d8207800f600de003d801e802b602c200ad80b282e02007b05b7001ec1854007b003f001ec103c007b065d001ec186c007b065f001ec2744007b046b001ec1014007b0745001ec119c007b0069001ec195c007b0653001ec0d74007b07e9001ec1f8c007b02fd001ec0284007b0407001ec1f6c007b07df001ec0194007b0415001ec00f4082100a183b6827ea00df07270037c199400df0bc10037c22cc0c29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x780038024605b20091808f80246069e009185598024606a2009180fc82d22007b036f001ec2f7c007b03c1001ec2e1c007b097d001ec1934007b061b001ec27bc007b065b001ec195c0ca5002b83d0800ae0f3a002b83cc800ae16aa002b800c800ae0042002b8008800ae001e002b8009800ae006e002b815a800ae0aca002b82b1800ae0ab2002b82e6800ae0056003d818b800f617be003d8346800f60866003d850b800f6087e003d822d800f60c2e003d84be800f6176a003d8508800f614c6003d808c800f61342003d830d800f601aa003d85e0800f6026e003d8099800f60282003d8307800f61432003d8073800f612ea003d81d1800f60b82003d8016800f613b2003d8409800f6106a) (ReplayFast.packedGroup 2 0x784be8001e0c360007832d8001e0cae000783298001e007a000783b38001e056a000782ad8001e0ab2000784f78001e0c9a000785c38001e09c20007826d8001e06ce000781b88001e0cda000785318001e0eda000782358001e01ca000780618001e0c2a000780bd8001e030e000785e08001e11ae0007849a8001e0c1e0007812a8001e055a))))
def a13 : List (Nat × Nat) := [(3,0xd8855507e03e01e60f007002e014008704001900ac050027808802200e), (9,0x10107982280a0036), (21,0x15502020ff07982280c8050), (27,0x2020f304381bc0ac05002780dc02200e), (30,0x2aa83cc1e0070), (52,0xe060fe07981bc0c804f), (55,0x69c33995501ac0560278120044004), (80,0x3881b80c205e028012402200e), (86,0x1c5c1fc0f307801c00de04f), (99,0x7103701840b6050027812402200e), (101,0xdda0fe07981c40de04f), (103,0x2e815541e6065), (107,0x3cc1e006f032015809e013)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10584cb8276201ff0a7f007fc0bf401ff02ab007fc156c01ff0559007fc038c01ff0677007fc1a3401ff07d9007fc1f7401ff0679007fc18b401ff07cd007fc063401ff01c3007fc074c01ff01d9007fc076c01ff01df007fc15bc01ff0571007fc298c01ff00e5007fc185401ff00ff0082c2724020b066d0082c18a4020b0a0d02c3403fe0f9a00ff80c6803fe0ae200ff8531803fe0ab200ff84d0803fe01d600ff81de803fe01aa00ff85e0803fe01ce00ff8307803fe150a00ff825c8282a01c705590071c19ac01c70b890071c159401c705630071c2e4c01c70bb50071c11ac01c7062b0071c274401c700e3007fc076c01ff00e1007fc1d4c01ff010d03074038e0aca00e382b18038e038600e380c98038e0d1600e380d78071201c301db0070c2ba401c304b702c34037e16aa00df800c8037e004200df80088037e001e00df80098037e000e00df80048037e006e00df83f48037e0fc600df817e8037e0aca00df82b18037e0ab600df82ac8037e0fb600df83f08037e08b600df822e8037e062e00df85ef8037e0d1a00df82198037e142e00df81e08037e089600df801e8037e0fe200df85078037e176a00df85318037e0c2e00df85088037e074600df80d38037e024200df806a8037e178200df85b68037e175600df84ff8037e04c600df81068037e038a00df83078037e03f200df815e8037e05b200df85288037e05ca070e8004c00dc001302b50004c1fa4001307e50004c1f8c001302fd0004c15b4001305650004c158c0013055b0004c15ac001305590004c0bcc001307670004c00ac0013097d0004c295400130a7f0004c186c0013065b0004c195c001306530004c002401bf09c9006fc19b401bf0bb5006fc27bc01bf046b006fc19dc01bf064d006fc2b5401bf07f1006fc037c01c306290070c1f6c01c307df0070c067c01c30c2f0070c030c01c307cd0070c063401c3017b0070c077401c301810070c068c01c305710070c15ec01c30b010070c15bc01c30a630070c06a401c301270070c2e1c01c306210070c241401c30a110070c08d401c30bab0070c27fc01c30065048e4037e15aa00df853f8037e0ab200df83b68037e023a00df85108037e012200df84958037e14c600df80728037e0c1e00df85e08185201230ad50048c1d9c012302f30048c1594012305630048c076c012301870048c2c0401230a2f0048c2914012301710048c145c0123051f05c040026006e00098015800260ece000981798002605fa0009826b8002614c600098072800260c2a00098004802460fb60091841d8024611f6009180488037e148a00df80b88037e05de00df845e8037e05ca00df806f803860c1e00e1806380386029e0440806fc156401bf0bc1006fc134c01bf03bd0069c1db414450091847d8024603ba009180c380246012200d383b68034e018e00d384748183a012304450048c1104012307f10048c063416010009801b8002600560009826b8002614c600098072800260c2a000984be800260c36000981798002605fa000982ac8002601a6000980bd8002602fe000980ee800260012009183ef8024611f6009180488037e178200df83078037e018e00df82218037e088a00df80d38037e0fe201c48004c13840013065b0004c195c001306530004c1d9c001302f30004c0ad4001307e90004c1f9c001307e30004c0bf4001307650004c158c001302a90004c0194001300270004c235c001302ad0004c037c0013060f0004c0b64001300090070c195401c300e10071c131401c70b5f010c403860cae00e1832980386055600e1810880386058a00e1832c803860f8209ba806fc156401bf0bc1006fc134401bf04a1006fc0f1c01bf03c5006fc21ec01bf09f504804034e006e00d380158034e09ae00d385318034e01ca00d3830a8034e09c200d384be8034e0c3600d3832d8034e0cae00d383298034e0ab200d383358034e14fe00d385c48034e0ece00d381798034e056a00d383f48034e0fc600d3817e8034e055600d385228034e02e200d3806f8034e0fbe00d380328034e01a600e18090803860fe200e180708038e031a00e380a78038e038600e383078038e039200e382698235a01c301210070c138401c305590070c0f0c01c3045f0070c03f401c30bc10070c069c01c300d50070c183c01c30a2b00e24030e01860c2e806fc1d9c01bf02f3006fc05c401bf0a45006fc156401bf066b006fc159401bf0563006fc024401bf0bc1006fc183c01bf00c7006fc051401bf062b006fc110c01bf015505c0400ae0ece002b8179800ae05fa002b82b2800ae0ac6002b82ad800ae0ab2002b82ed800ae0ce2002b8235800ae0246002b856a800ae0fe2002b80158037e172600df833b8037e01be00e180cf80386034e00e185178038603ba00e18522803860bce00e180618038602aa00e1861780386170200e183ef803860a3200e18314803860eda0ae8806fc11ac01bf0ad5006fc1fc401bf0123006fc0bcc01bf02fd006fc1f6c01bf083b006fc18a401bf0c2f006fc1db401bf018d006fc2c7c01bf01c3006fc291401bf01db006fc0bbc01bf08cd006fc0b941179002b83f8800ae05fa002b8498800ae03ba002b8580800ae038a002b80c6800ae034e002b8227800ae107604508003c2d54000f00190003c0084000f00110003c003c000f00130003c00dc000f02fd0003c156c000f05590003c1e64000f079d0003c1e84000f00070015c144400570a7f0015c112c0057043b0015c114400570a450015c19c40057076d0015c061c1341000783d18001e0f42000783ce8001e0f32000785aa8001e0032000780108001e0022000780078001e00260007801b8001e0fd20007817e8001e0eca000782ad8001e0ab2000780158001e007a000780488001e000e00df82ed8037e0ce200df82358037e0c5200df80cf8037e185e00df80618037e0eda00df80c38268201230c510048c2724012303bd0048c0f140123076d0048c031c012309a10048c183c012301870048c057c1489) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2bd0016c275c005b06770016c1f64005b0bd70016c2ed4005b04650016c044411a5002784be8009e0c360027832d8009e0cae002783298009e14fe0027852a8009e01be002785aa8009e0032002780108009e0022002780078009e0026002780038009e00120027801b8009e056a002782b28009e0ac6002782ac8009e01fe002781ba8009e078e0027833d8009e15aa0027821b8009e088a0027822e8009e13de0027833b8009e08d6002785318009e0fb2002783268009e176a002782328009e1672002785c38009e1342002780878009e17820027830b8009e026e002780998009e0282002783078009e01aa0027850c8009e12ea002781d28009e004e002d801680416106a0105824780416091a) (ReplayFast.packedGroup 2 0x5b097d0016c186c005b065b0016c195c005b06530016c29fc005b02d10016c1f94005b07e30016c15b4005b05650016c158c005b056b0016c1564005b07c10016c21b4005b07cb0016c1fc4005b08190016c2ae4005b02350016c0e94005b067b0016c1174005b))))
def a14 : List (Nat × Nat) := [(3,0x10107f83cc114050), (4,0x4041fc0f304381c40ac05002780dc02200e), (19,0x36204041e608a02f014007c020), (21,0x36284041fc0f303881b80ac05002780dc02200e), (22,0x1b102020fe07981c00ac05001f80dc02200e), (72,0xed67030b083f81e608003881b80c805e028013c07c011), (97,0x1c0c2e00fc07c03cc1e0080032014009e011), (105,0x7103081780b8050027804401c00c), (111,0x1010798384114050), (112,0xbf838010006e03081780b6050027812404000e), (113,0x3a103f81e60e004001fc0dc06402f01580a004f01f00dc04000e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1182b5800460ad2001182ac8004609ae001182588004609b6001182578004609aa00118338800461726001184be800460cee0011830d800460cb60011832b800460ca6001184f7800460c9a001185c3800460c2e001180088009e0cf6002784558009e165e002784e38009e164a002783c88009e001a002785c08009e16b6002785958009e07d2002780108009e086a0027813e8009e04b202a08010c1594004302c90010c2b2c0043008b0010c1e540043015d0010c025c004305ad0010c02ac004302bd0010c25e415a1001182588004609b6001183058004618a20011826a800460ab6001182ac8004609ae001183388004612fa0011830d800460cb60011832b800460ca6001184f7800460c9a001185c3800460c2e001184e88004608d6001182b2800460ac6001182578004617260011833b80046004600118394800460e82001180038004605f60011800880086004e0021859a800860c16002184e88008608d6002182b2800860ac6002182578008617260021833b800860e82002180118008618a200218003800860e520021826a800860ab6002182ac8008609ae002183388008612fa0021830d800860cb60021832b800860ca6002184f7800860c9a002182588008609b6002185c3800860c2e0021800880086004e0021833c80086080a0021817d8008609d2002182738008609d60021807d8008616aa002184ee8008605ba00218010800a60052002d85eb800b6005a003783f9800de035201c48016c12c4005b04db0016c1354005b055b0016c1564005b04d70016c19c4005b097d0016c186c005b065b0016c195c005b06530016c27bc005b064d0016c2e1c005b06170016c15b4005b056b0016c1884005b07b50016c2784005b09d70016c1ee4005b00190016c1cec005b09510016c08d4005b00a90016c1fb4005b02c70016c0af4005b05ef0016c1bac005b000d055c400a605f60029826a800a60ab6002982ac800a609ae00298338800a612fa0029830d800a60cb60029832b800a60ca600298274800a6095e0029826d800a609ce00298275800a6108a00298005800a610c600298053800a60376002983eb800a6036a002982ff800a60c4200298177800a60a3e002984f0800a617b2002984e3800a6117e002981f4800a613ce002983de800a60a3a01c28013c1014004f04b10013c136c004f04d50013c156c004f05590013c135c004f06710013c25f4004f061b0013c196c004f06570013c194c004f09ef0013c1934004f0b870013c185c004f04e50013c139c004f04eb0013c001c004f0b550013c15b4004f05670013c15ac004f05690013c22b4004f08fd0013c1874004f0bd70013c1e44004f000d0013c1dbc004f08770013c029c004f00610013c21fc004f06590013c0854004f07490013c08cc004f09450013c0b4c004f084b0013c0ae4004f00430619400860cb60021832b800860ca6002182b3800860ad6002180e6800860042002784568009e11fa0027830e8009e10d20bd68010c0784004301cd0010c073c0043065b0010c195c004306530010c19e4004307d70010c1884004307b50010c006400430bd70010c21140043000b0431400660ada001982b58006613ae001983dc800660e760019811a80066057a085e8008c0bec002304d50008c156c002305590008c135c002306710008c25f40023061b0008c196c002306570008c194c002305650008c158c002304af0008c2e4c002306770008c13a4002304db0008c139c00230011000cc19e400330b35000cc002400330769000cc1dbc00330905000cc2f5c00330013000cc0784003307d7000cc275c0c41001383f88004e05f6001382b28004e0ac6001380e18004e038a001380c98004e034a0b808008c13540023055b0008c1564002304d70008c19c40023097d0008c186c0023065b0008c195c002306530008c1594002305630008c12bc00230b930008c19dc002305670008c15ac002302f90008c22b4002308fd0008c187400230bd70008c1e440023000d0008c21dc002308490008c07340023009f0008c003c002307ef0008c230400230b5b0008c09f40023025901504003e0fe2000f817d8003e0aca000f82b18003e0386000f80e28003e0326000f830082e02001307f10004c0bec001305650004c158c001304af0004c2e4c001306770004c19e400130b350004c0024001f01c30007c0714001f01930007c069417010009817d800260aca000982b180026095e000985c9800260cee0009859a800260cf2000983f88002609aa000982ad800260ab20009826b800260ce2000984be800260c360009832d8002609d20009826d800260962000982738002603ae000980f0800260fae000983108002613c2000980048003e10e2000f83cb8003e185e000f81698003e0f9e000f85908003e04a603828004c18840013065b0004c195c001306530004c2114001309f50004c2f5c00130ac10004c275c1209000780108001e0022000780038002601f20009807d80026005200098218800260fc204328003c003c000f00210003c156c000f05590003c001c001300df0004c0024002708fb0009c19b40027046b0009c18a40027011d056a4002601be000985aa8002600320009801080026002200098007800260026000980038002600120027801b8009e05fa002782ad8009e0ab200278013800b60bb6002d8338800b617be002d8235800b60c52002d83ec800b615aa002d80cf800b60eda002d83f8800b6034e002d84d0800b603b601c48013c037c004f0b550013c0064004f00210013c0044004f000f0013c004c004f00070013c0024004f00370013c1564004f066b0013c0bf4004f02ab0013c156c004f002d0013c009c01ab076d006ac285c01ab0629006ac18ac01ab0445006ac0ef401ab0367006ac1f6401ab07dd006ac274401ab066d006ac067c01ab0c2f006ac03ac01ab00e5006ac069c01ab00d50073c185401cf01c50073c2f0401cf01d90073c077c01cf060f0073c039c01ff0973007fc12dc1415) (ReplayFast.packedGroup 3 0x9230021c206c008702870021c092c00870acd0021c2dd400870b830021c30ac008702630021c0854008705430021c1cec0087065d0021c09b4008707ed0021c249c008707890021c0b940087085b0427400de11820037817b800de10c208708016c21fc005b00850016c02ac012d0029832d800a60cae002982b3800a60ad600298003800a6115a0029830e800a616aa002984ee800a605ba00298463800a6117e00298310800a60cb2002983f9800a6009a00298043816aa004f02f90013c159c004f056b0013c09f4004f02590150400460c16001184e88004608d6001186288004601e60011801180046056a001183948004616aa001184ee80046000e001182b2800460ac6001182b3800460ab6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e90014c1ca4005307410014c2d54005309dd0014c0b74005300070014c1594005305670014c156c0053056b0014c15a4005305590014c22b4005308fd0014c187400530bd70014c1e440053000d0014c1dbc005308490014c009c00530b5b0014c152400530b250014c08e4005308ab0014c2b54005300290021c0bbc0087002d0021c19640087) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc510014c03d4005300f30014c0044005307450014c119c005307270014c186c0053065b0014c195c005306530014c27bc005309d10014c11ac005300fb0014c008c0053) (ReplayFast.packedGroup 0 0x53046f0014c182c0053))))))
def a15 : List (Nat × Nat) := [(3,0x4041e608a), (4,0xe0657e08003f01e60e103f81b80bc05501b808002200e), (7,0xe0617e09603cc10007f03701900bc03c01b80c005a00c), (8,0x7983c41c208a02a814409e011), (9,0xe0617e07982000fe07d03701900bc037), (12,0x2e804781e60be05d82740fe04f01d008802200e), (16,0xc900f305702280fa06e035812806002f016803801800b), (19,0x2000fd07983c41c20cd), (20,0xfd07983c41c208a028813c02200b), (22,0x2b00fe06c02780f006002f016803801800b), (27,0x1dac2000fe07983c41c20c903f81b80bc03e01e00dc060020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb83948002e0e82000b816e8002e000e000b817d8002e0ef2000b80218002e009e000b859e8002e0c3a000b800580146105a005185ad8014600a2005784ad8015e04c6005785d68015e17060057839d8015e185e005783c38015e0f0a005783b48015e0fda0057802b8018613ea0061855c8018603520874802bc1fb400af0779002bc0bec00af055b002bc156400af0ac1002bc2d1400af09eb002bc069c00af018b03384014616b6005180cf801460ef20051817d801460cb60051832b801460ca6005184e68014605d2005182ad8014604e2005182cb80146149e0051812880146049e005182a1801461866005186178014616ea005183b5801460f920051814380146132a0051832c801460ee2005183de8014600a2005784828015e11e6005781068015e1406005781028015e0cba005783108015e0eee08708028c1de400a302fb0028c156c00a305590028c2d1400a30c310028c069c0ce1000b83a08002e0e52000b815a8002e0046000b807a8002e01e6000b80148002e0c16000b84e88002e08d6000b80cf8002e0ad6000b82b48002e000e000b86288002e167a000b84558002e15aa000b80218002e0022000b83a28002e08ce000b83938002e0c36000b832d8002e0cae000b830e8002e105a000b807d8002e05ba000b813f8002e117e000b82ca8002e0eae000b832c8002e132a000b84ad8002e0ee2000b83de8002a008707790021c1ebc008707ad0021c1eac184d000b829f8002e0c16000b84e88002e08d6000b80148002e033e000b856a8002e0ef2000b807a8002e01e6000b80088002e0e8a000b82338002e0e4e000b830d8002e0cb6000b832b8002e0ca6000b86288002e0046000b81748002e0e52000b83a08002e16aa000b84ee8002e05ba000b80038002e0ab6000b82ac8002e04e2000b82cb8002e04b6000b85eb8002e0ede000b84228002e0016004380218014617c6005180fc801461866005185678014610de0051813c81952009f060b0027c2744009f046b0027c00a4009f019f0027c2b54009f07790027c03d4009f00f30027c0044009f07450027c119c009f07270027c186c009f065b0027c195c009f06530027c3144009f00fb0027c008c009f02e90027c1ca4009f07410027c0b74009f00070027c2d54009f056d0027c15a4009f07910027c0034009f07950027c013c00a30bd70028c1eb400a300570028c018400a3073b0028c1da400a307ed0028c021400a30b670028c09b400a3095b0028c021c00a3053f0028c022c00a302530028c30bc00a308710028c197400a301fd0028c212c00a309450028c08c400a302150028c1ed400a306590028c2a3c00a3005103104022e0ca6008b82ac8022e1866008b85678022e10de008b85f781952010f0b5b0043c2e0c010f02510043c21bc1865008583058021613a2008582358021615aa008586288021601ea00858079802160022008583a28021608ce00858393802160c360085832d802160cae00858329802160f22008580278021617ae0085801480216033e008583bc8021600ae00858030802160e76008583f6802160ed20085806d802160f5a008583ca80216001a008585318021601f600858011802160e52008583a08021616aa008584ee8021605ba00858003802160aca008582ad8021604b6008585ad802160a920085811c80216010e008582cb80216010a008b81288022e132a008b86198022e10de0b828043c2d54010f0b5b0043c08e4010f0ad50043c1fb4010f07690043c1c9c010f061b0043c196c010f06570043c194c010f00070043c256c010f02690043c2e0c010f086f0043c30cc010f01e70043c08fc010f02770043c30bc010f07850043c21c4010f0abb0043c1974010f02b90043c212c16910085832b802160ca6008582ad802160ab2008582cb802160496008581708021604a20085812780216050e0085861980216185e0085832c80216151e0085860e8021600a606708030c1eb400c3060b0030c274400c3046b0030c00a400c3019f0030c1e5400c307790030c03d400c300f30030c004400c307450030c119c00c307270030c186c00c3065b0030c195c00c306530030c03ec00c300230030c0ba400c30b550030c277400c302dd0030c001c00c305650030c156c00c305f50030c098c00c30bab0030c096c00c305970030c2d6c00c305490030c094400c3024f0030c08e400c30c330030c30bc00c3024b0030c1dac00c307c90030c0a1c00c306590030c1ef400c3087f0030c03240f2d005783d68015e001a005783058015e13a2005782358015e15aa005782378015e01ea005780798015e0e8a005782338015e0e4e0057830d8015e14c6005786288015e0046005781748015e0e52005783a08015e16aa005784ee8015e05ba005780038015e0ab6005782ac8015e0c2a005784838015e164a005781808015e0ce2005785ad8015e0a6e005782998015e04b6005781388015e11b6005784f28015e0c42005780438015e11d60057802b81bc2009f060b0027c2744009f046b0027c00a4009f019f0027c1e54009f000d0027c2b54009f07790027c11bc009f00110027c298c009f09cd0027c3144009f00f50027c03cc009f07450027c119c009f07270027c186c009f065b0027c195c009f06530027c27bc009f064d0027c2e1c009f00fb0027c008c009f07290027c1d04009f0b550027c2774009f02dd0027c156c009f05590027c0afc009f076f0027c010c009f00610027c241c009f06710027c013c010b0111046e401860f560061832d801860cae006183298018605d2006180038018616aa006182ad801860bea00618131801861756006185278018617c6006182a88018603f2006180ff80186117e00618619801860cba0061832c801860f9e006183f880186140a0061806481e5a0087076f0021c0afc008707790021c11bc0087065b0021c195c008706530021c27bc00870b550021c156c0087073b0021c2ecc00870c250021c1fb4008709270021c2b44008700670021c0b1c0dd5) (ReplayFast.packedGroup 3 0x60b0005c298c001709d10005c11ac00170c510005c008c001702b50005c1ca400170b550005c2774001700070005c156c0017056b0005c15a4001705590005c11bc001700290005c067c0017000b0006c2b54001b08ab0006c2cbc001b06150006c241c001b0b250006c1e44001b000d0010c1e54004305790010c19c400430b2b0010c1964004300210021c255c008705110021c144c008705df0021c2614008701bd0021c13fc0087050100db4002e0c16000b84e88002e08d6000b80148002e033e000b82378002e18a2000b807a8002e01e6000b80088002e0e8a000b82338002e0e4e000b830d8002e0cb6000b832b8002e0ca6000b84f78002e0c9a000b85318002e01f6000b80118002e056a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd8233800360e4e000d830d800360cb6000d832c800360f4a000d814280a92001700f50005c03cc001700110005c1d14001704670005c1c9c0017061b0005c196c0017) (ReplayFast.packedGroup 0 0xd83ce800360ac6000d82b5800360ad2000d82ac800361156000d830a8003617fa))))
def a16 : List (Nat × Nat) := [(5,0x7983c41c208a028813c02200b), (6,0xff07983c41c207e027813009002e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x621001cc02f4007307f303cb4009601ea00258079800960012002583a28009608ce00258393800960c360025832d800960cae002583298009601f2002583058009613a2002583148009601f600258010800960fc20025847e8009617ae002582b3800960ad600258456800960c3a0025800a800960f220025853180096139a002586288009613de0025832680096170e002582358009600460025815a800960aca002582b1800960c2a00258014800960af20025823d800960902002582598009614020b808008c182c002300090008c298c002309cd0008c3144002300f50008c03cc002307450008c119c002307270008c186c0023065b0008c195c002306530008c27bc0023064d0008c2e1c002300430008c002c0023000d0008c03ec002300210008c03e4002309d10008c18a40023046b0008c008c002302b50008c1ca4002307410008c0b74002305650008c158c0023019f0008c27d4002300110012c1854004b0b3d0012c00a4004b05790012c0b24004b07910012c12cc004b0aa50012c05741701001184fa80046139a0011832d800460cae001183298004613de0011832680046170e0011832c800461036001183f080046056a0011845f80046050e001185bc8004605de00118008800960c420025855c8009613c2002584d480096137e002585528185a002307790008c2734002309ef0008c193400230b870008c0bec002307f30008c06a4002301c50008c073c002301e10008c06e4002302e50008c23140023073b0008c2b7c13a900098021800260016000980068002605f60009807c800260c16000984e8800260c520009807d800260042000983f08002608d60009862880026004600098394800260e820009816e800260aca000982b1800260ab6000982ac8002609ae000982738002609620009826d80026095e0009826a8002609d2000980088002607d2000985c9800260ce20009840d800260cee000984be800260c360009832d800260cae000983298002613de0009832680026170e00098014800260b060009806d80026117e000981438002600da000985bc8002605de000984df800260c42000983f980026004a000985eb8002611fa00098004800e6033e0039859a800e603c2003984fa806d2004b0b790012c26fc004b06210012c196c004b06570012c14ac004b04e70012c211c004b00710012c0b14004b0025001cc2e340073074d001cc0b1c0073061d001cc21dc00730015001cc027c00730791004b400960cb60025832b800960ca60025840e800960ff6002583a4800960cba0025839d80096133200258012800e6007206e88038c196c00e306570038c2b2400e302270038c1d2400e3021b0038c00540c39004380058010e01f2004383058010e13a2004383148010e01f6004380108010e0fc2004380068010e08d6004386288010e01e60043807a8010e0046004383948010e0e820043816e8010e0aca004382b18010e0ab2004381658010e0ee2004383de8010e160a0043802b8010e12fa0043853f8010e14c60043830d8010e17260043826d8010e00220043832d8010e0cee0043832b8010e0ca6004384f78010e0c9a004385c38010e0052004382c18010e00a2004380368010e00120043802e8010e10f6004384f38010e136e004380388010e0086008585c080216080a008583da80216011e0620802ec196c00bb0657002ec194c00bb0bd7002ec13a400bb04e7002ec13ac00bb02fb002ec15b400bb056b002ec029c00bb01bf002ec21dc00bb061d002ec2cdc00bb019f002ec2cd400bb0845002ec1f5c00bb005d0042c1884010b02bd0042c087414910009817d8002611fa000980cf80026166a0009800480216038a0085820280216035200858310802160f72008583da8287a00db052b0036c0b0c00db07690036c1dbc00db09050036c2f5c00db05f50036c080c00db025b0036c2e9c16b5006183fe8280a00af055b002bc156400af00570030c135c00c304d503384015e139a005781658015e160a005783de8015e0ee20057817d8015e0fc20057815a8015e0aca005782b18015e0ace005782b58015e0e8a005782338015e0e4e0057830d8015e0cb60057832b8015e0ca6005784f78015e0c9a005785c38015e0b06005781558015e00a20057802b8018615a6006184568018611fa00618013801860c3a006185eb8018616b6006183b78018610920061800a8018600c2006d82ef801b61726006d833b801b61182006d83f7801b61186006d84f4801b6038a006d80d782e0200c3009d0030c02ac00c30aff0030c121413cd005783de8015e05960057817d8015e0ada005782b18015e0ace005782ad8015e0ad2005782ac8015e0ef2005780e18015e038a005780278015e034e005780d48015e0ce2005783108015e0316005780ca8015e089e0057832e8015e107a005783da8015e052e005781198015e04f209ec8028c196c00a306570028c194c00a307710028c073c00a301d10028c279c00a300710028c121c00a300430028c197400a30aa10028c1ff41209004f83bc8013e05f6004f80e18013e038a004f80d38013e034a0be08021c15b4008705690021c0b14008700710021c01b40087065d0021c22640465000b807d8002e0c16000b80108002e01f2000b84e88002e0c52000b81578002a005300fb0014c182c005300210014c03e4005309d10014c18a400530c510014c03cc005305590014c185400530b250014c0c04005302ff0014c2bd4005300cd0014c14ac0053000b02c14003601f6000d8305800360042000d807c8003613a2000d83148003608d6000d86288003601e6000d807a800360ac6000d82b5800360ad2000d82ac8003615aa000d83ce800361156000d8006800a60c2a00298165800a606020029817f800a617fa00298582800a6019a00298233800a6164a00298393800a615ea0029830d800a60a560029832d800a6002200298005800a60cae00298531800a60b0600298329800a6139a002980678183200430bdf0010c10cc14c5) (ReplayFast.packedGroup 3 0x15d03884002e16f2000b8131822020007060b0001c002400070a630001c273400070c510001c03d4000700f30001c1d14000704670001c1c9c0007061b0001c196c000706570001c194c000709ef0001c193400070b870001c03ec000700210001c010c000706590001c206c0007000b0001c03e4000709d10001c18a4000707e10001c00340007046b0001c008c000702b50001c0b74000705670001c15ac000700110001c22b4000708fd0001c009c0007061d0001c2f5c00070b5b0001c1e44000708490001c0054000700250001c22fc000702870001c2de4000702ef0001c2e0c00070bad0001c2a9400070c2f0001c160c000706170001c1fbc000707850001c000c007309bf001cc2bfc0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4670001c2734000707270001c186c0007065b0001c195c000706590001c194c000709ef0001c193400070b870001c000c002302c30008c2054002307690008c1dbc002309050008c2f5c002308fd0008c067c0023000b0008c1854002309070008c2cf4002300290008c15e4002304b30008c2bc400230b810008c18240023004f0008c02240023) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf90001c03ec0007060b0001c03d4000700f30001c274400070c510001c11ac000706290001c00840007000d0001c1f84000700430001c0024000707450001c298c0007) (ReplayFast.packedGroup 0 0x1c1ca4000707410001c276c000705650001c158c0007))))))
def a17 : List (Nat × Nat) := [(1,0x79814409e011), (5,0x78838419e0af050027c05c01e), (16,0x34d83cc1e0070), (39,0x6c50bf03cc0fe07d03701900bc03e), (40,0x19202fe0f303f81b80bc02f009004401c007), (43,0x3819b141e60f107081fc0dc05e027813009002f011004401c00a), (46,0x3b59c0cc9012f07983c413808b03f8154040011), (48,0x1bc0b704f827411c01e), (54,0x2e804001c20d6068033c1160700300084024011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30041c0cfc010707450041c119c010703230041c304c010706530041c195c0107065b0041c186c010700a50041c3054010703410041c15ac010705690041c008c010708ab0041c0d34010700dd0041c1ca4010707f70041c2034010702cd0041c00440107081b0041c20b40107087b0041c010c010703350041c020c0675006f8001801be0e52006f83a0801be05ba006f82b5801be0ad2006f8161801be102a006f8410801be1046006f8412801be104e006f8014801be01ba006f806d801be00de0085819f80216068a00858191802160e8a008586098021608ce0085832980216182a0085832b8021606820085832d802160c36008584be80216014a008584d78021600460085845580216069a008580428022606520089847e802260696008980278022603a2008980ef8022603c2008980448022e064a008b80438022e0fee008b84068022e0022008b840d8022e105a008b843d8022e0086008b819a8022e0106033a8044c0c8c01130c130044c194c011306570044c196c0113061b0044c197c011309d10044c11ac0113097d0044c0d040113033f0044c1d14011304670044c0d140113032f0044c2084011302c30044c1564011307c50044c0cac011305f50044c098c01130bab0044c096c011305970044c0184011306610044c0b84011303390044c01ec1781008781a08021e11fa008781a58021e068a008782b28021e0ac6008781918021e1826008783298021e0cae0087832d8021e0c360087832f8021e13a2008782358021e17260087833b8021e067e008783a28021e08ce0087816e8021e057600878043802260cca0089839380226118200898128802260992008982658022604de008980da8022612b6008980c4802260b3e008982e1802260a8e008984268022603ee02008043c0d04010f08fd0043c0d2c010f02dd0043c15b4010f05630043c159c010f02d90043c12f4010f04bf0043c2d6c010f025b0043c2d9c010f026d0043c256c010f02530043c167c010f03490043c2d3c010f01970043c20fc010f01890043c170c010f080f0043c07dc0455008580018021600de008581618021600520085819180216067e008583a28021608ce0085860a802160682008582b5802160ad200858609802160ca60085832b802160cb60085830d80216004600858052802161156008581a680216135e008584be80216068a0085806e80216104e0085841080216102a00858394802160e820085816e802160ada008583e380216105600858192802160656008582fa8021604c6008582cb8021605c2008581288021604a6008585ad802160cca008581a480216004e008582a880216097e008581a580216117e0085802780216066e008580e88021603be0085843e80216141600858162802160672008580fd8251200df02c30037c00a400df00030037c0b7400df006f0042c2ffc010b0c010042c2ec4010b00710042c16ec010b00f10042c01ac010b09d30042c186c010b07c70042c196c010b0c330042c195c0ca500718161801c600e2008580428021e0712008783508021e06f6008783e18021e0f8a008781c88021e14b2008785d08021e0fc2008782fa8021e0aa60b5a8042c0b0c010b07c70042c20a4010b082b0042c0e14010b037f0042c2e84010b07e10042c17d4010b055305ad401c6070e007183e380e4a00df02c30037c00a400df00030037c2e8c00df00dd0037c209c00df08210037c205400df07290037c1d0400df05650037c158c00df055b0037c156400df07e70037c1fdc00df080d0037c207c00df08390037c20bc00df05a50037c2c1400df00430037c01bc00e3041d0038c003400e303d70038c1a3400e3044b0038c00f400e303db0038c246400e30b930038c171c00e305f70038c11ac00e301d10038c06cc00e301b10038c070c00e306270038c19b400e301910038c1a2c1711006f8161801be0052006f806e801be104e006f8411801be1042006f840a801be0e52006f83a0801be0ab6006f82ac801be1842006f82dd801be01e2006f801c801be0c36006f84be801be135e006f8485801be0ce2006f8233801be09ae0744801cc27440073046b001cc2b540073065b001cc188400730657001cc19640073061d001cc00e400df09790037c020c00df05f70037c137400df04d50037c02ac00df01d10037c269400df01b10037c298c00df0be105804010e0aca0043850f8010e15960950801cc196c00730659001cc2c14007302f5001cc159c0073055b001cc15ac00730559001cc188400730979001cc020c007305f7001cc02ac007300bb001cc05fc007301d1001cc269400730b09001cc06cc007301b1001cc06a400730b01001cc1c7c00730bd9001cc10d400730517001cc0a7c007302ef00bb400a6000600298394800a60e820029816e800a60aca002982b1800a60ace002982b5800a60ad2002982ac800a60c2a00298180800a605fe002982bb800a60b6e002985fe800a601b200298233800a60012002983af800a60fee00298406800a60fce00298008800a6059600298582800a6002a0029841c800a6105e0029841b800a60516002984fc800a600460029830d800a60cb60029832b800a60ca60029832a800a6004a00298610800a601e2002984e8800a618a200298592800a608d6002984f7800a616b60029857a800a615aa00298326800a60a5600298298800a60a6e00298299800a61596002985a5800a6163a002984a8800a60aaa0029845d800a60c42002982cc800a60352019e8012c0084004b003d039b4008e0cbe002384d780082002b0559000ac0cbc002b0323000ac29ac002b0c13000ac193c002b0653000ac2df4002b0657000ac01bc002b061b032d4004600060011800680046135e0011830d800460cb60011832b800460cb20011832980046103e001181918304a001b000d0008c0d1c0023081f01f9400361036000d841780cda001306150004c0c04001302ff0004c03340013005f0004c2d5400130af50004c0abc001305410004c227400fd) (ReplayFast.packedGroup 3 0x8782b48021e0046008784558021e069a0087816e8021e135e008780428021e0656008783f68021e01ba008784be8021e065e008785358021e0c9e008785be8021e0606008780378021e0e52008783a08021e039e008780e88021e03be008780f08021e0106008784ea8021e14ba008780438022600ce0089844180226057a00898537802260f66008983dc81782010f03450043c1594010f05630043c0c8c010f0c130043c194c010f06570043c196c010f061b0043c197c010f09d10043c11ac010f0b930043c19dc010f03410043c15ac010f05690043c22ac010f08fd0043c2cd4010f07ad0043c20cc010f08350043402160f5a008582fa8021604c60085812d802160b2e0085812882d6a0107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8780528021e11fa008781a58021e0ad6008782b48021e0046008784558021e069a008784d78021e12fa008781a28021e0e52008783a08021e05ba008780428021e0656008783f68021e009e008780018021e067e008783a28021e08ce008781918021e1826008783298021e0cae0087832d8021e0c36008780528021e182a008781a08021e0ad6) (ReplayFast.packedGroup 1 0x8780018021e06460087819f8021e0e8a008782338021e182a008781a08021e1826008783298021e0cae0087832d8021e0c36))))
def a18 : List (Nat × Nat) := [(4,0x3cc1a00ce058028009e010), (6,0xf305881c005c010), (8,0xd380f3058814409e02e), (10,0x34e03cc1200560278120020004), (17,0xd3867307983c00a204f), (18,0x38e0f307801c009e004), (20,0xf306702800a204f), (28,0x69b32404001fc0f307802f01740ae05602000e206e02f013c09804801f00f006000e), (33,0x1e60be05e02ec15c0ac), (55,0x79814409e021), (56,0x3cc1a00cf04e026012208d038013c042010), (65,0x4b81e60cf05882400a204f), (66,0x100070834019e09f04e82640e0060), (67,0x3cc19e09d04c82400a204f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6530023c30cc008f0c510023c27bc008f064d0023c156c008f05590023c1fa4008f08050023c3044008f08090023c30ec008f05a50023c287c008f0b870023c2414008f0c2f0023c2b54008f06210023c307c008f077d0023c257c008f0c310338400ee105e003b8124800ee113e003b83f482bb2005300170014c01bc005307410014c158c0053055b0014c1564005306150014c00a400770301001dc0bfc00770577001dc16dc007707f9001dc201400770c11001dc1ea4007707b7001dc2024007700cd001dc2edc0077061b001dc196c00770657001dc194c00770bd7001dc24140077003b0023c08ec008f0b550023c0abc008f0a1f0023c03ac008f06210023c243c008f00ef0023c2be4008f0c510592400ee002e003b8014800ee1016003b82ad800ee0c2a003b82bb800ee0ac6003b82ac800ee0f6e003b82db800ee176e003b830d800ee0cb6003b832b800ee0ca6003b8619800ee0ad6003b83fc800ee0ad2003b83f4800ee0f52003b8404800ee1676003b854b800ee1876003b8403800ee0ec6003b8180800ee00de003b8001800ee0e82003b816e800ee0ada003b85ad800ee15ea003b8331800ee0a66003b8298800ee0a6e003b84e8800ee158e003b80f9800ee0b36003b8235800ee0c52003b8010800ee0aaa003b832e800ee1872003b8617800ee15aa003b82ca800ee0fe2003b80c6800ee0216003b81758258a002f0003000bc156c002f0303000bc0cbc002f033f000bc0c8c002f0a6b000bc1d14002f0c13000bc193c002f0467000bc194c002f0657000bc196c002f061b000bc005c00770615001dc29ec007705b703324005e0006001781a28005e0aca001782b18005e0646001786098005e0ca60017832b8005e0cb60017830d8005e0cbe001784e88005e08d6001785c98005e0cee0017819f8005e0e8a001782338005e0046001784d78005e014a001784be8005e182a001781a08005e00de001783948005e0e820017816e8005e0ad6001782b48005e01ba001784558005e069a001780298005e06520017800b800ee0f5e003b801d8011e0656004782fa8011e04c6004785d58011e0b2e004781708011e04a2004781298011e16b6004783328011e0692004784308011e004e004782a88011e097e004781a58011e117e0047819b8011e0f7a004780278011e03be004785058011e0672004780fd8011e0ffa09fe801dc15ac00770569001dc22ac0077034d001dc0c8c00770c13001dc194c00770657001dc196c0077061b001dc25f400770345001dc156c00770559001dc0b04007707ed001dc016c00770027001dc0d2c00770c2d001dc013c00770671001dc073c00770067001dc1ccc00770047001dc00ec00fd005b82b58016e0ad2005b84558016e069a005b83f68016e0582005b81a28016e0aca005b82b18016e0646005b86098016e0ca6005b832b8016e0cb6005b830d8016e0cbe005b84e88016e08d6005b85c98016e0cee005b819f8016e0e8a005b82338016e065e005b82ac8016e16b6005b83308016e1182005b85e08016e0fde005b80c58016e0386005b80e78016e00ce005b83998016e008e005b801d801fa002f0003000bc0cfc002f0745000bc119c002f0323000bc304c002f0653000bc195c002f065b000bc186c002f00a5000bc3054002f0341000bc15ac002f0569000bc008c002f08ab000bc0d34002f00dd000bc0d14002f0565000bc158c002f065f000bc2744002f046b000bc2e4c002f0677000bc25f4002f032f000bc29ac002f064f000bc2df4002f0303000bc01bc002f0729000bc1d04002f0325000bc005c00b702c1002dc00c400b7034b002dc009c00b70b5b002dc198400b708c1002dc0bdc1851001780018005e064a001780298005e06520017819f8005e0e8a001782338005e0646001786098005e0ca60017832b8005e0cb60017830d8005e014a0017860a8005e0682001782b58005e0ad2001780118005e1156001781a68005e01b6001781a28005e0aca001782b18005e0cbe001784e88005e08d6001785c98005e0cee001784d78005e065e001781818005e00de001783948005e0e820017816e8005e0ace001782ac8005e06560017853e8005e0bea001781318005e1756001781728005e0b2e001781708005e00f6001781a58005e115a001780138005e066a001785ad8005e0cc2001784248005e002e005b84608016e1782005b83f78016e0082005b80c58016e0672005b83fe8016e10a2005b81068016e0572005b815e8016e0e06005a803dc000c00f70323003dc0cfc00f70745003dc119c00f70c15003dc0d0400f702dd003dc0cbc00f70303003dc29f400f70c13003dc194c00f70657003dc196c00f7061b003dc029400f7032b003dc098c00f70597003dc26bc00f705f5003dc0c9400f70053003dc0ca400f7056b003dc15a400f70023003dc22ac00f7034d003dc25f400f70345003dc01bc00f70729003dc1d0400f7055b003dc156400f702f9003dc1de400f70845003dc293c00f7053f003dc154400f70acf003dc22fc00f70337003dc1ef400f7004f003dc075c00f701d1003dc020c00f70595003dc09e400f70333003dc1e0c00f7078b03cb4014e00060053819f8014e0e8a005382338014e0646005386098014e0ca60053832b8014e0cb60053830d8014e014a0053860a8014e0682005382b58014e0ad2005380118014e1156005381a68014e01b60053806e8014e068a005382b28014e0ac60053832f8014e13a2005382358014e17260053833b8014e135e005384be8014e065e005385358014e0c9e005385be8014e0606005380378014e0e52005383a08014e05ba005382ac8014e11fa005383d68014e06960053859a8014e010e005381928014e0062005381958014e0bea005381318014e17560053812d8014e0b2e005380308014e0cc2005381708014e06720053803d82f020063055b0018c1564006302c10018c1fb40063004f0018c073c006309710018c019c006307330018c19c4006300310029c014c0b05) (ReplayFast.packedGroup 4 0x29c196c00a706570029c194c00a700170029c00a400a70b8b0029c037400a7006f0029c000c00a707290029c1d0400a702dd0029c305c00a7090f0029c03dc00a7046b0029c008400a7082f0029c2ffc00a70c330029c014c00b70761002dc1f8c00b707f9002dc25ac00b70ba3002dc07c400b7097f002dc151400b70547002dc079400b7061d002dc195400b70b21002dc2dd400b70b55002dc1e2c00b70781002dc30bc00b70287002dc14f400b7053b002dc1df400b70659002dc260415a10053832d8014e0cae005383298014e105e005385ff8014e1866005385e88014e18a2005384f78014e0d42005383268014e0a7e005385c58014e0ab6005382ac8014e00a6005b85aa8016e000e005b80f28016e17f2005b82d28016e11ca005b855f8016e0562005b856a8016e0e76005b86088016e1876005b82fc8016e0fd6005b86188016e170e005b859b8016e183e005b80cf8016e185a06708029c196c00a706570029c194c00a7082f0029c2ffc00a70c330029c2f4400a70c510029c27bc00a706a10029c2e2c00a700470029c2e8c00a701f10029c07bc00a7097f0029c187400a702b10029c14f400a7053b0029c0ab400a706550029c212400a70ad10029c1e2c00a707810029c229400a70053002dc0bf400b70799002dc1f6400b70ad5002dc067c00b707f3002dc06a410e9005382d28014e15260053856a8014e0cb2005383f582602008f065b0023c195c008f))
def a19 : List (Nat × Nat) := [(11,0x7982400a204f), (20,0x7983380a204f), (24,0x6c52aa03cc0fe07d03701900bc02000f806401c004), (29,0x3c41a00cf064831c12204f), (35,0xe0669b32403cc1c00cf05f0284138098048822c0dc06102f013c04000e), (41,0x19201e60e006481840a204f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1180018004605ba0011816c8004600220023830d8008e0cbe002384e88008e0046004985d08012617a2004983148012601de006a8011c00440047061b0011c25f40047065f0011c0b640047055b0011c1564004700230024c0084009304670024c03c4009307450024c242c009304d70338400460a7e0011800b800460052001185c58004601ba00118037800460006001183a08004605ba001182b2800460ab60011832d800460cae001183298004600a600118174800460f52001185d0800461746001184bf8004616c60011830e800460caa001183c0800460022004986108012613a2004986288012608d6004980338012617fe00498600801261382004980f7801261866004985eb801260562004982a2801260f16004984248012600b6004982fc80126161600498172801260a7a0049829d8012612b6004981318012604da00498568801260e760049817e8012617ea004980248213a00cf065b0033c195c00cf061d0033c159c00cf056b0033c1f9c00cf07f70033c203400cf081f0033c169400cf05990033c196400cf00430033c2b5400cf019f0033c188400cf07f30033c200c00cf01a902fb400460cb60011832b80046002e0011800180046005200118029800460f52001185d1800460c3a001185c58004605ba001184bf800460caa001183c0800460a7e001182b2800461742001185b18004605b20011806e8004600de00118394800460e82001182b1800460ace001182ad800460ad6001182ac8004600420011850a8004617be001181e0800460896001183078004608d2001185e0800460992001182668004608ce0011826e800460c4e001185c4800460aea001183478004600b6001183af800460fee0011840680046103e001180088019e15b2006782d28019e0b32006780218019e0f0a0067859a8019e13020620802dc1ea400b70ba3002dc196c00b70657002dc194c00b7053f002dc2e2c00b70559002dc300400b709c1002dc07bc00b70bd7002dc17e400b701e5002dc14f400b7053b002dc2b4400b70af3002dc22c40e750053832d8014e0cae005383298014e05b2005380148014e01ba0053800b8014e0006005383948014e0e820053816e8014e0aca005382b18014e0ab6005382ac8014e00a6005b83148016e0876005b81de8016e13a2005b86108016e0c1e005b821f8016e1782005b82668016e0996005b84178016e09ba005b85ff8016e0c4e005b86198016e0c56005b85c98016e0cee005b802d8019e0fd2006783fc8019e10120067861f8019e1876006782d28019e0e76006786078019e10c20c30802dc196c00b70657002dc194c00b70bd1002dc2f5c00b7082f002dc0d9c00b703bd002dc27bc00b7064d002dc2e1c00b70313002dc14fc00b70b8b002dc159400b70ba3002dc07c400b701ef002dc25fc00b70bc9002dc17e400b70547002dc0f4c00b70849002dc14f400b7053b002dc2e7400b70781002dc2b4400b70287002dc196400b70887002dc02ac1435) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x49831480126105e004985ff8012605b6004986008012600d60049830d801260cb60049832b801260ca6004986198012613a600498235801260046004981798012609aa004980808012614c6004980248014e0aa6005382aa8014e117a0053845f8014e051e005380cf8014e0cb2005381418014e0eea0053808a8014e15aa005380968014e0f7a005380ed8014e0382005384228014e131a004e8026c1e4c009b07bf0026c01340c05004985ff801261866004984e8801260c52004980808012609be004986288012613de004983268012608d6004985c58012603e2004985e58012610120049861d801260b4a0049839d80126185e0049860e82b52004700070011c07a4172d0011801480046002e) (ReplayFast.packedGroup 1 0x29c04b400a705d70029c04ec00a701350029c04e400a709cb0029c069400a7087f0029c1d3c00a705df03904012613a2))))
def a20 : List (Nat × Nat) := [(8,0x7983240a204f), (17,0x4041e60f10678334122010), (36,0x69b07983c41c00d0067833412206e02f015c09e048023008002000e), (38,0x6e02500ec05e02d00e803801800b), (41,0x7f038010007f03e81c80dc06102f01700b004f01f00f006002f016808804001d007003000c004), (51,0x70332403cc1d80cf05882b012207102f013c06000e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1589 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1589 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1589 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1589 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1589 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1589 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1589 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1589 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1589 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1589 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1589 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1589 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1589 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1589 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1589 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1589 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1589 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1589 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1589 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1589 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1589 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1589 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1589 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1589 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1589 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1589 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1589 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1589 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1589 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1589 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1589 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1589 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1589 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1589 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1589 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1589 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1589 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1589 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1589 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1589 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1589 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1589 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1589 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1589 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1589 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1589 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1589 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1589 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1589 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1589 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1589 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1589 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1589 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1589 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1589 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1589 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1589 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 25, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1589 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3673) : outRef i%2≠0 → outRef i/2<1589 ∧ newAt (outRef i/2)=i := by
  by_cases he0_29 : i<1856
  · by_cases he0_14 : i<896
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
      · by_cases he7_10 : i<640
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
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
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
        · by_cases he17_19 : i<1216
          · by_cases he17_18 : i<1152
            · have h := routePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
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
      · by_cases he21_25 : i<1600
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
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
  · by_cases he29_43 : i<2752
    · by_cases he29_36 : i<2304
      · by_cases he29_32 : i<2048
        · by_cases he29_30 : i<1920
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
    · by_cases he43_50 : i<3200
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
      · by_cases he50_54 : i<3456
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3673 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3673 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3673 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3673 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3673 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3673 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3673 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3673 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3673 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3673 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3673 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3673 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3673 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3673 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3673 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3673 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3673 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3673 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3673 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3673 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3673 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3673 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3673 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<3673 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 53, newAt (1536+i.val)<3673 → wantedMask (newAt (1536+i.val))=get4 s21 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1589) : newAt i<3673 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
