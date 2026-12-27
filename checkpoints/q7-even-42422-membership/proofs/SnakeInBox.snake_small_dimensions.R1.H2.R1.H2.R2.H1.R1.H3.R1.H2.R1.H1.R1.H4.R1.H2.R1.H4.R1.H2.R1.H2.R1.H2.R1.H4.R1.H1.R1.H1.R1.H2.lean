import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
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

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s693418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123709890928797) (lf 57349) (lf 57349)) (node (lf 48929945329673) (lf 16980549821) (lf 48929945329673) (lf 48929945329673)) (node (lf 11142328842320922066958) (lf 3228021) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 116561924366468)) (node (node (lf 110512261111943) (lf 1013431976446263456) (lf 110512261111943) (lf 110512261111943)) (node (lf 85837127663781805736280076) (lf 3522821) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12148056213) (lf 51132458639373)) (node (node (lf 95118293082253) (lf 16980517037) (lf 95118293082253) (lf 95118293082253)) (node (lf 35736342732825) (lf 3244331) (lf 35736342732825) (lf 35736342732825)) (lf 1531963) (lf 8855446076609906966672)) (node (node (lf 114910844559501) (lf 136355885252788) (lf 114910844559501) (lf 114910844559501)) (node (lf 1035927981128999046) (lf 3260747) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 34638576082975) (lf 136904298930391))) (node (node (node (lf 13221568645) (lf 53332689936415) (lf 13221568645) (lf 13221568645)) (node (lf 101715631349909) (lf 140204310388927) (lf 101715631349909) (lf 101715631349909)) (node (lf 8781505959783715651726) (lf 3391869) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 113812943986823)) (node (node (lf 7379454317793767399556) (lf 13208400242012120989734) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8117414157133615939724) (lf 3490065) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 16577405111) (lf 14832738445)) (node (node (lf 43431850270731) (lf 69826572574767) (lf 43431850270731) (lf 43431850270731)) (node (lf 123708011454623) (lf 3162419) (lf 123708011454623) (lf 123708011454623)) (lf 16845856923) (lf 7852433477)) (node (node (lf 46732801187861) (lf 140204310323415) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879653513) (lf 3227987) (lf 11879653513) (lf 11879653513)) (lf 140200686117023) (lf 8265118743802991411352))) (node (node (node (lf 10134560903) (lf 123710025162911) (lf 10134560903) (lf 10134560903)) (node (lf 50029725442059) (lf 8523620417) (lf 50029725442059) (lf 50029725442059)) (node (lf 132504104607917) (lf 1572928) (lf 132504104607917) (lf 132504104607917)) (lf 119310502125705)) (node (node (lf 11476787339) (lf 16712081609) (lf 11476787339) (lf 11476787339)) (node (lf 88521357615247) (lf 3162395) (lf 88521357615247) (lf 88521357615247)) (lf 35737953542169) (lf 122609573945487)) (node (node (lf 96216999387271) (lf 140203907735759) (lf 96216999387271) (lf 96216999387271)) (node (lf 55528357437477) (lf 3391803) (lf 55528357437477) (lf 55528357437477)) (lf 68723570745373) (lf 5973401623)) (node (node (lf 1237015) (lf 16712114361) (lf 1237015) (lf 1237015)) (node (lf 129204361732267) (lf 3318163) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421857) (lf 14967070923))) (node (node (node (lf 40134925950983) (lf 1843297) (lf 40134925950983) (lf 40134925950983)) (node (lf 981886983952629915) (lf 3187075) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094107701) (lf 58829979607051)) (node (node (lf 24740957921293) (lf 2056427) (lf 24740957921293) (lf 24740957921293)) (node (lf 8191075032088930599054) (lf 3178789) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136901614297241) (lf 114912858316945)) (node (node (lf 7600842271574581174406) (lf 16175194289) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1368103) (lf 3260741) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 1777753)) (node (node (lf 118207768879239) (lf 140204578660539) (lf 118207768879239) (lf 118207768879239)) (node (lf 12684992683) (lf 3539301) (lf 12684992683) (lf 12684992683)) (lf 55530505183301) (lf 68725987057741)))) (node (node (node (node (lf 1138821) (lf 139103053717709) (lf 1138821) (lf 1138821)) (node (lf 84628054144109948558278664) (lf 2089087) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 97318524477583) (lf 3162487) (lf 97318524477583) (lf 97318524477583)) (lf 43435608825863)) (node (node (lf 92919001325701) (lf 876647) (lf 92919001325701) (lf 92919001325701)) (node (lf 88521223397517) (lf 3457287) (lf 88521223397517) (lf 88521223397517)) (lf 1499191) (lf 1495245658989871116)) (node (node (lf 112710479093893) (lf 138554573144236) (lf 112710479093893) (lf 112710479093893)) (node (lf 35736342700049) (lf 3375405) (lf 35736342700049) (lf 35736342700049)) (lf 4228341787) (lf 745557)) (node (node (lf 6493974569610265067656) (lf 69827109511223) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 22542605918217) (lf 3391821) (lf 22542605918217) (lf 22542605918217)) (lf 69823216672799) (lf 136903762043033))) (node (node (node (lf 11074183301) (lf 69825364451359) (lf 11074183301) (lf 11074183301)) (node (lf 119309428007049) (lf 1148555360443547838) (lf 119309428007049) (lf 119309428007049)) (node (lf 106114751783085) (lf 3383707) (lf 106114751783085) (lf 106114751783085)) (lf 1035941177416278150)) (node (node (lf 5033271307) (lf 1892519) (lf 5033271307) (lf 5033271307)) (node (lf 34636696870935) (lf 3277077) (lf 34636696870935) (lf 34636696870935)) (lf 12282290327) (lf 61028197556295)) (node (node (lf 43432789811215) (lf 61030076637231) (lf 43432789811215) (lf 43432789811215)) (node (lf 106113677893777) (lf 3309875) (lf 106113677893777) (lf 106113677893777)) (lf 35738222026781) (lf 14832836821)) (node (node (lf 99516339658901) (lf 1144050110474928310) (lf 99516339658901) (lf 99516339658901)) (node (lf 32438747504683) (lf 3473749) (lf 32438747504683) (lf 32438747504683)) (lf 105015642808479) (lf 6376104027))) (node (node (node (lf 11208351879) (lf 140202699612367) (lf 11208351879) (lf 11208351879)) (node (lf 10404369013426366930954) (lf 8389533793) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 132504104607889) (lf 1835104) (lf 132504104607889) (lf 132504104607889)) (lf 14564335817)) (node (node (lf 13624500363) (lf 136355549855944) (lf 13624500363) (lf 13624500363)) (node (lf 105014166282383) (lf 3375389) (lf 105014166282383) (lf 105014166282383)) (lf 66524279119897) (lf 131405532717199)) (node (node (lf 113811198713999) (lf 140203773485231) (lf 113811198713999) (lf 113811198713999)) (node (lf 29140078338053) (lf 3211583) (lf 29140078338053) (lf 29140078338053)) (lf 106115557187741) (lf 5839052823)) (node (node (lf 30238247673863) (lf 2056315) (lf 30238247673863) (lf 30238247673863)) (node (lf 129204361715851) (lf 3440993) (lf 129204361715851) (lf 129204361715851)) (lf 106115557171377) (lf 14698504347))) (node (node (node (lf 22541666164741) (lf 123710025212121) (lf 22541666164741) (lf 22541666164741)) (node (lf 33537051025429) (lf 3252619) (lf 33537051025429) (lf 33537051025429)) (lf 4094074917) (lf 129206509478091)) (node (node (lf 42333143932933) (lf 16040943819) (lf 42333143932933) (lf 42333143932933)) (node (lf 1318945) (lf 3326245) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 132506252353743)) (node (node (lf 10035172900632860393480) (lf 16174948529) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239321546759) (lf 3211591) (lf 30239321546759) (lf 30239321546759)) (lf 9298023808194401697948) (lf 48934106505241)) (node (node (lf 819742003801809030) (lf 2072701) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11879686285) (lf 3211631) (lf 11879686285) (lf 11879686285)) (lf 55530236715013) (lf 51132995575837)))) (node (node (node (node (lf 4630585349) (lf 9298167940976811344076) (lf 4630585349) (lf 4630585349)) (node (lf 84628054252200188107194376) (lf 8523735135) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015105904807) (lf 3342711) (lf 105015105904807) (lf 105015105904807)) (lf 56630687948871)) (node (node (lf 110511187435657) (lf 7852564517) (lf 110511187435657) (lf 110511187435657)) (node (lf 121508719730843) (lf 3391755) (lf 121508719730843) (lf 121508719730843)) (lf 4228309031) (lf 14832738507)) (node (node (lf 7526974222789667537028) (lf 1957999) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 88521357631633) (lf 3506477) (lf 88521357631633) (lf 88521357631633)) (lf 12685107371) (lf 1794261)) (node (node (lf 7674638256168252850312) (lf 13798732086666477748310) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1333096278779019272) (lf 3539277) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 106115691405487) (lf 136903762026697))) (node (node (node (lf 1105927) (lf 69825364353055) (lf 1105927) (lf 1105927)) (node (lf 7969822186296669536392) (lf 8523849841) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97318524493969) (lf 3342721) (lf 97318524493969) (lf 97318524493969)) (lf 48933166964805)) (node (node (lf 5033385995) (lf 16577781927) (lf 5033385995) (lf 5033385995)) (node (lf 52228882882575) (lf 3211543) (lf 52228882882575) (lf 52228882882575)) (lf 1515577) (lf 61029271330831)) (node (node (lf 25840603750407) (lf 69826438094895) (lf 25840603750407) (lf 25840603750407)) (node (lf 123705863905425) (lf 3473717) (lf 123705863905425) (lf 123705863905425)) (lf 35738221977645) (lf 14832804037)) (node (node (lf 117110136316053) (lf 13872496543863466033208) (lf 117110136316053) (lf 117110136316053)) (node (lf 58827831877675) (lf 3359067) (lf 58827831877675) (lf 58827831877675)) (lf 7084410014100092207262) (lf 6376087579))) (node (node (node (lf 13356032135) (lf 122609976598687) (lf 13356032135) (lf 13356032135)) (node (lf 120407194837147) (lf 8121098305) (lf 120407194837147) (lf 120407194837147)) (node (lf 450613) (lf 2080894) (lf 450613) (lf 450613)) (lf 1663051)) (node (node (lf 24740152582155) (lf 136355549610152) (lf 24740152582155) (lf 24740152582155)) (node (lf 122606218076311) (lf 3490077) (lf 122606218076311) (lf 122606218076311)) (lf 66524279021593) (lf 8781650092566125297862)) (node (node (lf 96217938911367) (lf 131407143362735) (lf 96217938911367) (lf 96217938911367)) (node (lf 10773348927599370608644) (lf 3375425) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 139100906021021) (lf 16577667287)) (node (node (lf 47830836371463) (lf 13946306041455445884986) (lf 47830836371463) (lf 47830836371463)) (node (lf 33538124898341) (lf 3539297) (lf 33538124898341) (lf 33538124898341)) (lf 7121298999747529801888) (lf 53332555817037))) (node (node (node (lf 40133852274697) (lf 123710025179297) (lf 40133852274697) (lf 40133852274697)) (node (lf 51131384569883) (lf 3318163) (lf 51131384569883) (lf 51131384569883)) (lf 93091568025198314593222676) (lf 129206509461643)) (node (node (lf 95117487743115) (lf 15772246187) (lf 95117487743115) (lf 95117487743115)) (node (lf 53328528793629) (lf 3326247) (lf 53328528793629) (lf 53328528793629)) (lf 136902151184553) (lf 114912724066449)) (node (node (lf 1224996691971768328) (lf 13724918087123332661300) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 56628540137479) (lf 3375433) (lf 56628540137479) (lf 56628540137479)) (lf 1564735) (lf 48933972287513)) (node (node (lf 1253401) (lf 68727329235005) (lf 1253401) (lf 1253401)) (node (lf 1433647) (lf 3408241) (lf 1433647) (lf 1433647)) (lf 11953940565910847266820) (lf 123709890977997)))) (node (node (node (node (lf 78582687194285503361908741) (lf 53332690034767) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 119307817394327) (lf 140204578889919) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015105872015) (lf 3219847) (lf 105015105872015) (lf 105015105872015)) (lf 12027736550504451858438)) (node (node (lf 7379382255801213173892) (lf 7986864231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 121508719730829) (lf 3375377) (lf 121508719730829) (lf 121508719730829)) (lf 93696104730989123407757334) (lf 14027432077)) (node (node (lf 7527046286980976582788) (lf 69826572574823) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 106113677910169) (lf 3440943) (lf 106113677910169) (lf 106113677910169)) (lf 12819325083) (lf 5973385285)) (node (node (lf 29139004497941) (lf 140204444672215) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524455) (lf 3490127) (lf 12416524455) (lf 12416524455)) (lf 106115691372703) (lf 123709622395033))) (node (node (node (lf 4764917767) (lf 140202833862875) (lf 4764917767) (lf 4764917767)) (node (lf 17044376608779) (lf 8523817057) (lf 17044376608779) (lf 17044376608779)) (node (lf 106114751766697) (lf 1294366) (lf 106114751766697) (lf 106114751766697)) (lf 1477229061188665352)) (node (node (lf 10403029131) (lf 16175128745) (lf 10403029131) (lf 10403029131)) (node (lf 86441664369572614550798358) (lf 3424537) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 31339772715033) (lf 12322920488879339945998)) (node (node (lf 87420906365067) (lf 132507192090799) (lf 87420906365067) (lf 87420906365067)) (node (lf 8264866511433774596240) (lf 3473719) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311901) (lf 16443416725)) (node (node (lf 810733705035423876) (lf 16712130777) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 10994736881380184383498) (lf 3277149) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 4362592313) (lf 14967087323))) (node (node (node (lf 22541129293831) (lf 9371954918371161194654) (lf 22541129293831) (lf 22541129293831)) (node (lf 102815008776331) (lf 14167666970339759095872) (lf 102815008776331) (lf 102815008776331)) (lf 1532085) (lf 58829979623499)) (node (node (lf 42334217674763) (lf 8255266891) (lf 42334217674763) (lf 42334217674763)) (node (lf 122606218043535) (lf 3440927) (lf 122606218043535) (lf 122606218043535)) (lf 106115288719513) (lf 8781650092566125265038)) (node (node (lf 6420178585566483398790) (lf 1974385) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 98967590600869) (lf 3506497) (lf 98967590600869) (lf 98967590600869)) (lf 106115557073053) (lf 14967038103)) (node (node (lf 87421443301511) (lf 140204713140411) (lf 87421443301511) (lf 87421443301511)) (node (lf 1351104630041640972) (lf 3260771) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 869299194036617376) (lf 68725718605853))) (node (node (node (lf 92918464454791) (lf 1013431976714764496) (lf 92918464454791) (lf 92918464454791)) (node (lf 51131384569877) (lf 3424517) (lf 51131384569877) (lf 51131384569877)) (lf 16443187381) (lf 1053962173398212746)) (node (node (lf 112711552835723) (lf 16980467917) (lf 112711552835723) (lf 112711552835723)) (node (lf 35736342749201) (lf 3457321) (lf 35736342749201) (lf 35736342749201)) (lf 9150449853405433594024) (lf 132506252353737)) (node (node (lf 114910844559503) (lf 136905641074869) (lf 114910844559503) (lf 114910844559503)) (node (lf 100617059377319) (lf 3490121) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211743) (lf 66526963769369)) (node (node (lf 31337759301641) (lf 139105067245757) (lf 31337759301641) (lf 31337759301641)) (node (lf 61027123585063) (lf 3506545) (lf 61027123585063) (lf 61027123585063)) (lf 117111478853765) (lf 121510733389981))))) (node (node (node (node (node (lf 90119) (lf 139103322218701) (lf 90119) (lf 90119)) (node (lf 48932092846101) (lf 139104664395965) (lf 48932092846101) (lf 48932092846101)) (node (lf 11142328850567594852366) (lf 3277173) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1630279)) (node (node (lf 84122371432581) (lf 1013430876934635680) (lf 84122371432581) (lf 84122371432581)) (node (lf 85837127663780156267462668) (lf 3547567) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 16443154597) (lf 1495245658989871172)) (node (node (lf 112710479126669) (lf 16174915757) (lf 112710479126669) (lf 112710479126669)) (node (lf 53328528777241) (lf 3260715) (lf 53328528777241) (lf 53328528777241)) (lf 4094124075) (lf 8855446076609906933904)) (node (node (lf 97317584773257) (lf 138554908508340) (lf 97317584773257) (lf 97317584773257)) (node (lf 1035927981531652230) (lf 3293515) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823216705583) (lf 123709622509721))) (node (node (node (lf 10000375941) (lf 69825498701855) (lf 10000375941) (lf 10000375941)) (node (lf 101715094446217) (lf 140204310257855) (lf 101715094446217) (lf 101715094446217)) (node (lf 8781505959783715618958) (lf 3416479) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 127008023109831)) (node (node (lf 1138699) (lf 1958119) (lf 1138699) (lf 1138699)) (node (lf 8117414155484147122316) (lf 3522833) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12819292327) (lf 8117504253868195217548)) (node (node (lf 17043571204103) (lf 62129856700463) (lf 17043571204103) (lf 17043571204103)) (node (lf 88521223381137) (lf 3195187) (lf 88521223381137) (lf 88521223381137)) (lf 9224227824150619963546) (lf 5704818709)) (node (node (lf 10182981059645284720644) (lf 140204310323383) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416524425) (lf 3277139) (lf 12416524425) (lf 12416524425)) (lf 105015911243935) (lf 9150593986187843240088))) (node (node (node (lf 11208302727) (lf 140202833862863) (lf 11208302727) (lf 11208302727)) (node (lf 50031738724379) (lf 8389599345) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030833297) (lf 1638472) (lf 132503030833297) (lf 132503030833297)) (lf 13490512009)) (node (node (lf 13624270987) (lf 16712081577) (lf 13624270987) (lf 13624270987)) (node (lf 88521357582479) (lf 3244315) (lf 88521357582479) (lf 88521357582479)) (lf 66524816023605) (lf 131405666967695)) (node (node (lf 113809185431687) (lf 140203907735727) (lf 113809185431687) (lf 113809185431687)) (node (lf 29139809902597) (lf 3473723) (lf 29139809902597) (lf 29139809902597)) (lf 95509714830349899919687724) (lf 6376054855)) (node (node (lf 17044108140551) (lf 136905641107641) (lf 17044108140551) (lf 17044108140551)) (node (lf 102815948431499) (lf 3342687) (lf 102815948431499) (lf 102815948431499)) (lf 106115691389105) (lf 16846151899))) (node (node (node (lf 13745036271621) (lf 6510338141) (lf 13745036271621) (lf 13745036271621)) (node (lf 981886983818403978) (lf 3195139) (lf 981886983818403978) (lf 981886983818403978)) (lf 3825639461) (lf 12175328519691929477130)) (node (node (lf 42333143965709) (lf 1925323) (lf 42333143965709) (lf 42333143965709)) (node (lf 8191210140627843104918) (lf 3227941) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288703145) (lf 123709085573321)) (node (node (lf 7600842271574514024582) (lf 132507191877809) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 30239724216359) (lf 3293509) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971869) (lf 53332287348809)) (node (node (lf 118209782161559) (lf 1144052860663447770) (lf 118209782161559) (lf 118209782161559)) (node (lf 11611234445) (lf 3457383) (lf 11611234445) (lf 11611234445)) (lf 42336097181701) (lf 53332555702301)))) (node (node (node (node (lf 1138823) (lf 121510330736797) (lf 1138823) (lf 1138823)) (node (lf 84628054252200188107210772) (lf 8523833439) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 131403519221927) (lf 3252619) (lf 131403519221927) (lf 131403519221927)) (lf 56630687899719)) (node (node (lf 110511187370117) (lf 194620672491620) (lf 110511187370117) (lf 110511187370117)) (node (lf 103914386186389) (lf 3490055) (lf 103914386186389) (lf 103914386186389)) (lf 4228325431) (lf 1495245658989821964)) (node (node (lf 112711552835717) (lf 131957100478636) (lf 112711552835717) (lf 112711552835717)) (node (lf 53328528744465) (lf 3391789) (lf 53328528744465) (lf 53328528744465)) (lf 3959775259) (lf 745559)) (node (node (lf 7674566190327676371080) (lf 69826975162423) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 10920724715757726105608) (lf 3440973) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823216607263) (lf 123709622493385))) (node (node (node (lf 13221666949) (lf 69825364418639) (lf 13221666949) (lf 13221666949)) (node (lf 6789122479188201341064) (lf 1148555359906676926) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318524526737) (lf 3178881) (lf 97318524526737) (lf 97318524526737)) (lf 1035945575462789254)) (node (node (lf 2885804043) (lf 16577847527) (lf 2885804043) (lf 2885804043)) (node (lf 52228882915351) (lf 3293461) (lf 52228882915351) (lf 52228882915351)) (lf 16577388711) (lf 61028197556239)) (node (node (lf 43433863553039) (lf 69826438291535) (lf 43433863553039) (lf 43433863553039)) (node (lf 123705863938193) (lf 3326259) (lf 123705863938193) (lf 123705863938193)) (lf 33539064438813) (lf 14564368581)) (node (node (lf 117108525703317) (lf 2039929) (lf 117108525703317) (lf 117108525703317)) (node (lf 25841543503883) (lf 3359063) (lf 25841543503883) (lf 25841543503883)) (lf 140200551833775) (lf 6241869899))) (node (node (node (lf 13355835527) (lf 122610245034143) (lf 13355835527) (lf 13355835527)) (node (lf 10404369013426501148682) (lf 8389533761) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8855301943827497320616) (lf 1966192) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14027399305)) (node (node (lf 7453250302387237781643) (lf 136355549855912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 122606352326799) (lf 3391773) (lf 122606352326799) (lf 122606352326799)) (lf 35737953443865) (lf 131406606491847)) (node (node (lf 96217938911371) (lf 131407411798191) (lf 96217938911371) (lf 96217938911371)) (node (lf 55528894341157) (lf 3244351) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 103367511432038939215052822)) (node (node (lf 47830433718279) (lf 69827243630651) (lf 47830433718279) (lf 47830433718279)) (node (lf 1053944578930204810) (lf 3473761) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 106115557171361) (lf 16846119067))) (node (node (node (lf 40133852209157) (lf 123710025212113) (lf 40133852209157) (lf 40133852209157)) (node (lf 51129237069845) (lf 3260675) (lf 51129237069845) (lf 51129237069845)) (lf 4094074901) (lf 113813212455051)) (node (node (lf 42334217674757) (lf 16040943787) (lf 42334217674757) (lf 42334217674757)) (node (lf 18144022470681) (lf 3211559) (lf 18144022470681) (lf 18144022470681)) (lf 136901614280873) (lf 123709085573265)) (node (node (lf 1224988445433233416) (lf 16174948529) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 56628540153895) (lf 3260743) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808194401632412) (lf 66526426882073)) (node (node (lf 963857191877664902) (lf 8389615677) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11611185293) (lf 3244399) (lf 11611185293) (lf 11611185293)) (lf 55531042086981) (lf 68725718556701)))) (node (node (node (node (lf 2483200005) (lf 8265136760400524181660) (lf 2483200005) (lf 2483200005)) (node (lf 84122774184073) (lf 8523735103) (lf 84122774184073) (lf 84122774184073)) (node (lf 96218744414351) (lf 3424633) (lf 96218744414351) (lf 96218744414351)) (lf 47834057990151)) (node (node (lf 110512261177481) (lf 6778560549) (lf 110512261177481) (lf 110512261177481)) (node (lf 88521223348365) (lf 3457291) (lf 88521223348365) (lf 88521223348365)) (lf 4228309015) (lf 13758980237)) (node (node (lf 7527046280383705464964) (lf 69826572574827) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106113677910173) (lf 3522861) (lf 106113677910173) (lf 106113677910173)) (lf 12685107355) (lf 1794263)) (node (node (lf 7674638256168252833928) (lf 13798732086666477748278) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1333096278779002888) (lf 3359055) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 106115691405471) (lf 119311307448473))) (node (node (node (lf 4764803079) (lf 105785658228184424664186958) (lf 4764803079) (lf 4764803079)) (node (lf 7969822190145161576584) (lf 8523849825) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751783057) (lf 1179664) (lf 106114751783057) (lf 106114751783057)) (lf 1477229061188665412)) (node (node (lf 5033517067) (lf 15503777959) (lf 5033517067) (lf 5033517067)) (node (lf 52231030431767) (lf 3277079) (lf 52231030431767) (lf 52231030431767)) (lf 35737953558569) (lf 12322920488879339946054)) (node (node (lf 43432789794823) (lf 110621361574202983892762670) (lf 43432789794823) (lf 43432789794823)) (node (lf 123708011454617) (lf 3359031) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977629) (lf 16443482325)) (node (node (lf 99516339626117) (lf 16712130805) (lf 99516339626117) (lf 99516339626117)) (node (lf 58826892337163) (lf 3391835) (lf 58826892337163) (lf 58826892337163)) (lf 9371806279240076607646) (lf 8255135819))) (node (node (node (lf 7305658333200028598407) (lf 140202699579551) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102814874558603) (lf 8120967233) (lf 102814874558603) (lf 102814874558603)) (lf 483381) (lf 50033081294923)) (node (node (lf 42332338626571) (lf 1925227) (lf 42332338626571) (lf 42332338626571)) (node (lf 122606218076303) (lf 3522845) (lf 122606218076303) (lf 122606218076303)) (lf 94300641436780481776877608) (lf 8191291231262545068174)) (node (node (lf 113810124955783) (lf 140203773255855) (lf 113810124955783) (lf 113810124955783)) (node (lf 99517413531813) (lf 3408193) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138605) (lf 14564384919)) (node (node (lf 47832447049751) (lf 13946306040904549089338) (lf 47832447049751) (lf 47832447049751)) (node (lf 24741897609229) (lf 3162467) (lf 24741897609229) (lf 24741897609229)) (lf 869299194305118384) (lf 53332555816989))) (node (node (node (lf 40134926016521) (lf 123710025113761) (lf 40134926016521) (lf 40134926016521)) (node (lf 33537319477269) (lf 3326211) (lf 33537319477269) (lf 33537319477269)) (lf 12685090997) (lf 1053962173398221003)) (node (node (lf 112709673787531) (lf 16980517099) (lf 112709673787531) (lf 112709673787531)) (node (lf 18144022437905) (lf 3375401) (lf 18144022437905) (lf 18144022437905)) (lf 136902151184537) (lf 132506252353741)) (node (node (lf 79724190736521) (lf 13724936101521842143284) (lf 79724190736521) (lf 79724190736521)) (node (lf 10847144912193109426215) (lf 3408201) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 35738356244527) (lf 66526426865689)) (node (node (lf 13745439023113) (lf 14020088513050675216444) (lf 13745439023113) (lf 13745439023113)) (node (lf 61026049810471) (lf 3441009) (lf 61026049810471) (lf 61026049810471)) (lf 11953940565911115702276) (lf 139103322218715)))) (node (node (node (node (lf 9463472261) (lf 53332690034719) (lf 9463472261) (lf 9463472261)) (node (lf 101715094462601) (lf 140204578824415) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010555477762724118670) (lf 3244411) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12027736550504854511622)) (node (node (lf 7379454313395251101828) (lf 7449927751) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6936696433977169445004) (lf 3408145) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819308727) (lf 14832738501)) (node (node (lf 1171471) (lf 62129856897103) (lf 1171471) (lf 1171471)) (node (lf 123705863954585) (lf 3457327) (lf 123705863954585) (lf 123705863954585)) (lf 16845889723) (lf 5973385237)) (node (node (lf 46731190542357) (lf 140204444672183) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318121808009) (lf 3539279) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117047) (lf 136904298930329))) (node (node (node (lf 4765048839) (lf 123710025195679) (lf 4765048839) (lf 4765048839)) (node (lf 32437673631771) (lf 8523817025) (lf 32437673631771) (lf 32437673631771)) (node (lf 97318390276241) (lf 1376296) (lf 97318390276241) (lf 97318390276241)) (lf 1477229061188648968)) (node (node (lf 11476770955) (lf 16711999689) (lf 11476770955) (lf 11476770955)) (node (lf 86441664369572614550798350) (lf 3473689) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 66524279136297) (lf 12322920488879339913230)) (node (node (lf 96216999387275) (lf 140203907735783) (lf 96216999387275) (lf 96216999387275)) (node (lf 1351717) (lf 3506487) (lf 1351717) (lf 1351717)) (lf 33538661785629) (lf 9003002018649834291348)) (node (node (lf 954848893111279748) (lf 16712130745) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 10994736881380318601226) (lf 3342685) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 11806208975238779568160) (lf 14832853195))) (node (node (node (lf 40133315338247) (lf 9371954918371161129118) (lf 40133315338247) (lf 40133315338247)) (node (lf 120407194820747) (lf 14167666970339222224960) (lf 120407194820747) (lf 120407194820747)) (lf 1532087) (lf 50032947060747)) (node (node (lf 15944059559941) (lf 7181262891) (lf 15944059559941) (lf 15944059559941)) (node (lf 122608365592727) (lf 3473695) (lf 122608365592727) (lf 122608365592727)) (lf 136902151184567) (lf 8781650092016033906830)) (node (node (lf 7600770206283894702214) (lf 24696987758) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 94569275629700) (lf 3522881) (lf 94569275629700) (lf 94569275629700)) (lf 139101174472877) (lf 16577650887)) (node (node (lf 100615985504407) (lf 139105067163835) (lf 100615985504407) (lf 100615985504407)) (node (lf 1351112876580225036) (lf 3309923) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 869298094524989600) (lf 53332555767885))) (node (node (node (lf 110510650499207) (lf 8302034753247350751392) (lf 110510650499207) (lf 110510650499207)) (node (lf 85835946946058649289785356) (lf 3449251) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12685058213) (lf 1679437)) (node (node (lf 86321394720901) (lf 16980467885) (lf 86321394720901) (lf 86321394720901)) (node (lf 53328528793617) (lf 3506473) (lf 53328528793617) (lf 53328528793617)) (lf 9150418326558640242840) (lf 123709085524113)) (node (node (lf 97316510998665) (lf 139104664330421) (lf 97316510998665) (lf 97316510998665)) (node (lf 96218610196615) (lf 3539273) (lf 96218610196615) (lf 96218610196615)) (lf 35738356146207) (lf 66526426767385)) (node (node (lf 48929945346057) (lf 16980599005) (lf 48929945346057) (lf 48929945346057)) (node (lf 61026049777679) (lf 3539313) (lf 61026049777679) (lf 61026049777679)) (lf 117111747289221) (lf 139103053766813))))) (node (node (node (node (node (lf 141837671120900) (lf 123709890863261) (lf 141837671120900) (lf 141837671120900)) (node (lf 48932092911641) (lf 16980353213) (lf 48932092911641) (lf 48932092911641)) (node (lf 11142328850567594819598) (lf 3309941) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 47834058006599)) (node (node (lf 92918464454789) (lf 843877) (lf 92918464454789) (lf 92918464454789)) (node (lf 85837127663781805736230924) (lf 3358983) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16443154581) (lf 12249052438445024641036)) (node (node (lf 112711552868493) (lf 16980222125) (lf 112711552868493) (lf 112711552868493)) (node (lf 35736342732817) (lf 3309867) (lf 35736342732817) (lf 35736342732817)) (lf 4094124059) (lf 8855446076609772716176)) (node (node (lf 114909770817673) (lf 2023543) (lf 114909770817673) (lf 114909770817673)) (node (lf 1384489) (lf 3342667) (lf 1384489) (lf 1384489)) (lf 34638307647519) (lf 136903762043081))) (node (node (node (lf 11074117765) (lf 69825364451407) (lf 11074117765) (lf 11074117765)) (node (lf 119309428007061) (lf 1148555360443678942) (lf 119309428007061) (lf 119309428007061)) (node (lf 8781505959233624260750) (lf 3473789) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 118211393151111)) (node (node (lf 1006739467) (lf 2023655) (lf 1006739467) (lf 1006739467)) (node (lf 8117414157133615890572) (lf 3178773) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12819292311) (lf 1695823)) (node (node (lf 25839664226311) (lf 69826438324303) (lf 25839664226311) (lf 25839664226311)) (node (lf 106113677893785) (lf 3227955) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 7852433429)) (node (node (lf 10182981059645553156100) (lf 140204310192311) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 6789194545579406164104) (lf 3293523) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 9150562459341049888920))) (node (node (node (lf 13355786375) (lf 123710025097375) (lf 13355786375) (lf 13355786375)) (node (lf 32437673615371) (lf 8389599329) (lf 32437673615371) (lf 32437673615371)) (node (lf 106114751733905) (lf 1671244) (lf 106114751733905) (lf 106114751733905)) (lf 14027399365)) (node (node (lf 11476885643) (lf 16174882985) (lf 11476885643) (lf 11476885643)) (node (lf 105014166282391) (lf 3277083) (lf 105014166282391) (lf 105014166282391)) (lf 31339638497305) (lf 113813078204559)) (node (node (lf 96217938927759) (lf 132507191861423) (lf 96217938927759) (lf 96217938927759)) (node (lf 55528894308389) (lf 3178813) (lf 55528894308389) (lf 55528894308389)) (lf 95509714830349899919687708) (lf 7986733143)) (node (node (lf 30238650343447) (lf 16711884985) (lf 30238650343447) (lf 30238650343447)) (node (lf 102816082649227) (lf 3375457) (lf 102816082649227) (lf 102816082649227)) (lf 106115691389089) (lf 14967070875))) (node (node (node (lf 22541129293829) (lf 6510321753) (lf 22541129293829) (lf 22541129293829)) (node (lf 981886983952621706) (lf 3219847) (lf 981886983952621706) (lf 981886983952621706)) (lf 3825639445) (lf 12175328519692063694858)) (node (node (lf 42334217707533) (lf 1925291) (lf 42334217707533) (lf 42334217707533)) (node (lf 8191210140627843104910) (lf 3260709) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115288703129) (lf 132505178595529)) (node (node (lf 1187857) (lf 1974481) (lf 1187857) (lf 1187857)) (node (lf 25841275035655) (lf 3342661) (lf 25841275035655) (lf 25841275035655)) (lf 139100905906333) (lf 53332287348761)) (node (node (lf 118208171532423) (lf 1135045110511911098) (lf 118208171532423) (lf 118208171532423)) (node (lf 11879686309) (lf 3359083) (lf 11879686309) (lf 11879686309)) (lf 55531042054213) (lf 68725987057693)))) (node (node (node (node (lf 9262121092) (lf 139103053717661) (lf 9262121092) (lf 9262121092)) (node (lf 84628054252196339615170568) (lf 8523800687) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015240155279) (lf 3277175) (lf 105015240155279) (lf 105015240155279)) (lf 47833655336967)) (node (node (lf 110512261111941) (lf 1925351) (lf 110512261111941) (lf 110512261111941)) (node (lf 121506572230805) (lf 3522823) (lf 121506572230805) (lf 121506572230805)) (lf 3825655847) (lf 14027432139)) (node (node (lf 112711552966797) (lf 138554170245292) (lf 112711552966797) (lf 112711552966797)) (node (lf 53330676293649) (lf 3440941) (lf 53330676293649) (lf 53330676293649)) (lf 94905178124558541550600218) (lf 185823505596500)) (node (node (lf 7674638247921714299016) (lf 69826975031351) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1333096278779019300) (lf 3457357) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 96114251527134608856891438) (lf 136904298930389))) (node (node (node (lf 13221798021) (lf 52232641437727) (lf 13221798021) (lf 13221798021)) (node (lf 7969714099905612644488) (lf 1148553160883421374) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030849709) (lf 3211649) (lf 132503030849709) (lf 132503030849709)) (lf 1035945575865442438)) (node (node (lf 5033287691) (lf 16040911015) (lf 5033287691) (lf 5033287691)) (node (lf 34636696870927) (lf 3326229) (lf 34636696870927) (lf 34636696870927)) (lf 16577388695) (lf 61029271330887)) (node (node (lf 25840603750411) (lf 69826438291503) (lf 25840603750411) (lf 25840603750411)) (node (lf 123708011454621) (lf 3391797) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860077) (lf 16443449557)) (node (node (lf 99516071190661) (lf 8121131097) (lf 99516071190661) (lf 99516071190661)) (node (lf 58827026571307) (lf 3408215) (lf 58827026571307) (lf 58827026571307)) (lf 140200551833759) (lf 6241869851))) (node (node (node (lf 11208417415) (lf 140202699612319) (lf 11208417415) (lf 11208417415)) (node (lf 87421711769739) (lf 8389402689) (lf 87421711769739) (lf 87421711769739)) (node (lf 8855234388183685070992) (lf 2031736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14564270217)) (node (node (lf 1155085) (lf 131956832010408) (lf 1155085) (lf 1155085)) (node (lf 87421577519247) (lf 3440925) (lf 87421577519247) (lf 87421577519247)) (lf 66524816023593) (lf 122609439662223)) (node (node (lf 113810124955787) (lf 140203773452495) (lf 113810124955787) (lf 113810124955787)) (node (lf 55528357404677) (lf 3277119) (lf 55528357404677) (lf 55528357404677)) (lf 103916399599773) (lf 14967054551)) (node (node (lf 47832447000599) (lf 69827243499579) (lf 47832447000599) (lf 47832447000599)) (node (lf 1053944579064422538) (lf 3490145) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 106115557105825) (lf 9224371956933029609626))) (node (node (node (lf 40134925950981) (lf 123710025212065) (lf 40134925950981) (lf 40134925950981)) (node (lf 33537051025421) (lf 3285391) (lf 33537051025421) (lf 33537051025421)) (lf 3557072917) (lf 129207314800843)) (node (node (lf 42334217805837) (lf 16846250187) (lf 42334217805837) (lf 42334217805837)) (node (lf 18144022470673) (lf 3260711) (lf 18144022470673) (lf 18144022470673)) (lf 136901614280857) (lf 132505178595473)) (node (node (lf 1224996691971784716) (lf 2007157) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 56627600613383) (lf 3293511) (lf 56627600613383) (lf 56627600613383)) (lf 9298010295745849426076) (lf 53332287332377)) (node (node (lf 963870386017198214) (lf 8389566557) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12684992653) (lf 3285391) (lf 12684992653) (lf 12684992653)) (lf 46734412128261) (lf 68725718491165)))) (node (node (node (node (lf 4630683653) (lf 9298154428528259072156) (lf 4630683653) (lf 4630683653)) (node (lf 101715094462613) (lf 8523604031) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015105904783) (lf 3449251) (lf 105015105904783) (lf 105015105904783)) (lf 56630151012359)) (node (node (lf 110512261243017) (lf 1603345245796859940) (lf 110512261243017) (lf 110512261243017)) (node (lf 103914386137229) (lf 3490059) (lf 103914386137229) (lf 103914386137229)) (lf 3691307031) (lf 14027432133)) (node (node (lf 7527046286980976582794) (lf 62129856929871) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 123705863954589) (lf 3359023) (lf 123705863954589) (lf 123705863954589)) (lf 16845873339) (lf 14631485652)) (node (node (lf 1220629) (lf 13798732086115580952630) (lf 1220629) (lf 1220629)) (node (lf 101716705222823) (lf 3408207) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117051) (lf 136903762026649))) (node (node (node (lf 4764852231) (lf 105785658228184424664186910) (lf 4764852231) (lf 4764852231)) (node (lf 7969822190145161560200) (lf 8523849793) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607919) (lf 1245208) (lf 132504104607919) (lf 132504104607919)) (lf 12101460469257547055112)) (node (node (lf 80396297311661228071944203) (lf 16712081639) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 86440483642843358226989070) (lf 3293463) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 35737953558553) (lf 12322848423038629232654)) (node (node (lf 43433863536647) (lf 140203907735787) (lf 43433863536647) (lf 43433863536647)) (node (lf 123708011454609) (lf 3408183) (lf 123708011454609) (lf 123708011454609)) (lf 35738221912093) (lf 14832803989)) (node (node (lf 117108525670533) (lf 136905775554777) (lf 117108525670533) (lf 117108525670533)) (node (lf 32438747488267) (lf 3473755) (lf 32438747488267) (lf 32438747488267)) (lf 1581121) (lf 6107521051))) (node (node (node (lf 1122313) (lf 140202699514015) (lf 1122313) (lf 1122313)) (node (lf 120407060603019) (lf 7584096321) (lf 120407060603019) (lf 120407060603019)) (lf 168229171806260) (lf 58829174317131)) (node (node (lf 24740957888523) (lf 7449960523) (lf 24740957888523) (lf 24740957888523)) (node (lf 122608365592731) (lf 3359007) (lf 122608365592731) (lf 122608365592731)) (lf 94300641405253634983526424) (lf 8781587041621250719886)) (node (node (lf 113811198697607) (lf 9372026984762366017742) (lf 113811198697607) (lf 113811198697607)) (node (lf 95119098552453) (lf 3440961) (lf 95119098552453) (lf 95119098552453)) (lf 106115557138589) (lf 14967038151)) (node (node (lf 10256777044238889312262) (lf 140204713140459) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11068316684945203691532) (lf 3195235) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 869299194305118368) (lf 68725718605901))) (node (node (node (lf 40134926082057) (lf 123709890961617) (lf 40134926082057) (lf 40134926082057)) (node (lf 33537050976269) (lf 3350935) (lf 33537050976269) (lf 33537050976269)) (lf 12416622757) (lf 1053955576194228362)) (node (node (lf 95118293049483) (lf 16175161549) (lf 95118293049483) (lf 95118293049483)) (node (lf 35736342749209) (lf 3408169) (lf 35736342749209) (lf 35736342749209)) (lf 136901614182553) (lf 123709085556881)) (node (node (lf 114908697059465) (lf 139104933028053) (lf 114908697059465) (lf 114908697059465)) (node (lf 10847144912192706764806) (lf 3424585) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 35738356244511) (lf 66526963769417)) (node (node (lf 31337759301653) (lf 16980599029) (lf 31337759301653) (lf 31337759301653)) (node (lf 61027123585067) (lf 3457393) (lf 61027123585067) (lf 61027123585067)) (lf 117111747322053) (lf 123709890977949)))) (node (node (node (node (lf 10000343173) (lf 53332690001999) (lf 10000343173) (lf 10000343173)) (node (lf 119307280507017) (lf 140204578693311) (lf 119307280507017) (lf 119307280507017)) (node (lf 8781505959783715651750) (lf 3277179) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559)) (node (node (lf 7379454317793297612932) (lf 7449927719) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8117288054694580748428) (lf 3440913) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12416639143) (lf 121509793800333)) (node (node (lf 17043571204107) (lf 62129856897071) (lf 17043571204107) (lf 17043571204107)) (node (lf 106113677910161) (lf 3506479) (lf 106113677910161) (lf 106113677910161)) (lf 12550758555) (lf 6241820741)) (node (node (lf 29138736029701) (lf 136905775440055) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879653541) (lf 3162451) (lf 11879653541) (lf 11879653541)) (lf 106115691307167) (lf 136903761928345))) (node (node (node (lf 79187223900077411688054791) (lf 123710025162959) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 50029859676187) (lf 8523751521) (lf 50029859676187) (lf 50029859676187)) (node (lf 132503030833321) (lf 1409068) (lf 132503030833321) (lf 132503030833321)) (lf 13490512069)) (node (node (lf 13624254603) (lf 16711999657) (lf 13624254603) (lf 13624254603)) (node (lf 86441664369572614550765582) (lf 3490073) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 66524279136281) (lf 131405666967755)) (node (node (lf 113809185431691) (lf 132507192058063) (lf 113809185431691) (lf 113809185431691)) (node (lf 29140078370853) (lf 3522871) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810925) (lf 1761367)) (node (node (lf 954862087250813060) (lf 136905775325369) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816082665643) (lf 3211615) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421881) (lf 16846135515))) (node (node (node (lf 22541666164743) (lf 9371954918370892693662) (lf 22541666164743) (lf 22541666164743)) (node (lf 120409073901723) (lf 14167666968140198969408) (lf 120409073901723) (lf 120409073901723)) (lf 12483739828) (lf 58829040082955)) (node (node (lf 24740152582149) (lf 13355992209000575352874) (lf 24740152582149) (lf 24740152582149)) (node (lf 122608365592719) (lf 3490079) (lf 122608365592719) (lf 122608365592719)) (lf 101717107875993) (lf 114912858317001)) (node (node (lf 7600842263877932630150) (lf 1974511) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 98967322140804) (lf 3547567) (lf 98967322140804) (lf 98967322140804)) (lf 139101174472861) (lf 16577650839)) (node (node (lf 118208171548823) (lf 140204578791643) (lf 118208171548823) (lf 118208171548823)) (node (lf 11068316684945203691532) (lf 3342691) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1613893) (lf 68725987057749))) (node (node (node (lf 92919001325703) (lf 1013431976714764448) (lf 92919001325703) (lf 92919001325703)) (node (lf 85837127537679366701088780) (lf 3482023) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12685058197) (lf 51132458688581)) (node (node (lf 95117487743109) (lf 15772262573) (lf 95117487743109) (lf 95117487743109)) (node (lf 53330676293663) (lf 3522857) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405433495704) (lf 132506252353681)) (node (node (lf 114908697043081) (lf 138555110105300) (lf 114908697043081) (lf 114908697043081)) (node (lf 127005338443943) (lf 3162443) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956079) (lf 103972048137830297584173080)) (node (node (lf 48932092846103) (lf 16980598973) (lf 48932092846103) (lf 48932092846103)) (node (lf 11142112669538808283150) (lf 3178869) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 112163609419908) (lf 123709890928845))))) (node (node (node (node (node (lf 1106053) (lf 139103322218653) (lf 1106053) (lf 1106053)) (node (lf 84626873552489231146975240) (lf 1139548161054572732) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 97318524510375) (lf 3342709) (lf 97318524510375) (lf 97318524510375)) (lf 56630151028807)) (node (node (lf 110510650499205) (lf 876645) (lf 110510650499205) (lf 110510650499205)) (node (lf 88521223397525) (lf 3383707) (lf 88521223397525) (lf 88521223397525)) (lf 9002857885867424645268) (lf 1495237412451287052)) (node (node (lf 95118293049477) (lf 138554573144268) (lf 95118293049477) (lf 95118293049477)) (node (lf 53328528777233) (lf 3326251) (lf 53328528777233) (lf 53328528777233)) (lf 4228341803) (lf 712789)) (node (node (lf 114910844559497) (lf 69827109511255) (lf 114910844559497) (lf 114910844559497)) (node (lf 31338833174565) (lf 3375437) (lf 31338833174565) (lf 31338833174565)) (lf 69823216672815) (lf 119311441666201))) (node (node (node (lf 13221601413) (lf 52232909873183) (lf 13221601413) (lf 13221601413)) (node (lf 101715631349897) (lf 1148555360443678910) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524526761) (lf 3506557) (lf 97318524526761) (lf 97318524526761)) (lf 127007486173319)) (node (node (lf 1812045835) (lf 1892551) (lf 1812045835) (lf 1812045835)) (node (lf 1302559) (lf 3195157) (lf 1302559) (lf 1302559)) (lf 16577454263) (lf 52232104534087)) (node (node (lf 25840603766799) (lf 69826438324271) (lf 25840603766799) (lf 25840603766799)) (node (lf 123705863938201) (lf 3277107) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026797) (lf 102762974726248130400518164)) (node (node (lf 86321931657349) (lf 1117028512710705334) (lf 86321931657349) (lf 86321931657349)) (node (lf 1400875) (lf 3342675) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 1794139))) (node (node (node (lf 10134610055) (lf 140202833862815) (lf 10134610055) (lf 10134610055)) (node (lf 50029859659787) (lf 8389599297) (lf 50029859659787) (lf 50029859659787)) (node (lf 132504104607913) (lf 1687630) (lf 132504104607913) (lf 132504104607913)) (lf 13490495625)) (node (node (lf 13624369291) (lf 16711753897) (lf 13624369291) (lf 13624369291)) (node (lf 122606352326807) (lf 3293467) (lf 122606352326807) (lf 122606352326807)) (lf 66524279119913) (lf 122609439694991)) (node (node (lf 113810124972175) (lf 140203773485263) (lf 113810124972175) (lf 113810124972175)) (node (lf 55528088969221) (lf 3244349) (lf 55528088969221) (lf 55528088969221)) (lf 106115557187757) (lf 6376054807)) (node (node (lf 47830836387863) (lf 1121531563521802424) (lf 47830836387863) (lf 47830836387863)) (node (lf 129205167055019) (lf 3408225) (lf 129205167055019) (lf 129205167055019)) (lf 106115691323553) (lf 16846119115))) (node (node (node (lf 40133315338245) (lf 12986944728738600517664) (lf 40133315338245) (lf 40133315338245)) (node (lf 1286173) (lf 3227907) (lf 1286173) (lf 1286173)) (lf 7852204085) (lf 120410416455883)) (node (node (lf 24740957888517) (lf 16846282987) (lf 24740957888517) (lf 24740957888517)) (node (lf 8191210140627843072142) (lf 3309861) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 136902151184565) (lf 114912858284177)) (node (node (lf 10035172900632860393480) (lf 1974449) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 56628003282983) (lf 3162439) (lf 56628003282983) (lf 56628003282983)) (lf 7084401006900703232156) (lf 66526426882121)) (node (node (lf 118209782210711) (lf 1144052309766652090) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685025453) (lf 3391851) (lf 12685025453) (lf 12685025453)) (lf 46734143692805) (lf 68725718556749)))) (node (node (node (node (lf 1089541) (lf 139103053652125) (lf 1089541) (lf 1089541)) (node (lf 84628054252200188107210760) (lf 8523800671) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 131403519221903) (lf 3309943) (lf 131403519221903) (lf 131403519221903)) (lf 56629748359175)) (node (node (lf 92919001391241) (lf 1917158) (lf 92919001391241) (lf 92919001391241)) (node (lf 103914386186381) (lf 3358987) (lf 103914386186381) (lf 103914386186381)) (lf 3825655831) (lf 13758980293)) (node (node (lf 6346382602072256233604) (lf 138554572898476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 88521357631641) (lf 3457325) (lf 88521357631641) (lf 88521357631641)) (lf 12819341499) (lf 1761493)) (node (node (lf 7674638256168252850316) (lf 65427854778423) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1333088032240467976) (lf 3490125) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 96114251522628260181950494) (lf 123709622493337))) (node (node (node (lf 7231862348606289805445) (lf 69825364418591) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7969822190145161576596) (lf 8523849849) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751783081) (lf 3244417) (lf 106114751783081) (lf 106114751783081)) (lf 1646665)) (node (node (lf 2885902347) (lf 16577781959) (lf 2885902347) (lf 2885902347)) (node (lf 52231030431771) (lf 3162391) (lf 52231030431771) (lf 52231030431771)) (lf 9076653869361651826838) (lf 61028197523471)) (node (node (lf 43432789794827) (lf 61029808201775) (lf 43432789794827) (lf 43432789794827)) (node (lf 106113677861009) (lf 3424565) (lf 106113677861009) (lf 106113677861009)) (lf 68723570860061) (lf 14564368533)) (node (node (lf 117108257235077) (lf 8120901689) (lf 117108257235077) (lf 117108257235077)) (node (lf 32438613270539) (lf 3178841) (lf 32438613270539) (lf 32438613270539)) (lf 140200551768223) (lf 6376087627))) (node (node (node (lf 13355901063) (lf 140202699579599) (lf 13355901063) (lf 13355901063)) (node (lf 102815008792731) (lf 8121098337) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827363070096) (lf 2064508) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7969930299079227113608)) (node (node (lf 15944059559947) (lf 136354878521512) (lf 15944059559947) (lf 15944059559947)) (node (lf 105014032031895) (lf 3473693) (lf 105014032031895) (lf 105014032031895)) (lf 66524816023577) (lf 131405532684431)) (node (node (lf 113811198697611) (lf 140203773452463) (lf 113811198697611) (lf 113811198697611)) (node (lf 10773348927599102173188) (lf 3350935) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 139100906021037) (lf 14564384967)) (node (node (lf 30238650327047) (lf 67627146502203) (lf 30238650327047) (lf 30238650327047)) (node (lf 1417261) (lf 3514795) (lf 1417261) (lf 1417261)) (lf 106115288670369) (lf 1810525))) (node (node (node (lf 22541666230281) (lf 123710025179345) (lf 22541666230281) (lf 22541666230281)) (node (lf 51129237069837) (lf 3293443) (lf 51129237069837) (lf 51129237069837)) (lf 7852171285) (lf 120410416439435)) (node (node (lf 86321394720907) (lf 16846250155) (lf 86321394720907) (lf 86321394720907)) (node (lf 35736342749213) (lf 3309863) (lf 35736342749213) (lf 35736342749213)) (lf 106115288604825) (lf 123709085556937)) (node (node (lf 1224996691971784712) (lf 13724936103172250566740) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 56628003266567) (lf 3342663) (lf 56628003266567) (lf 56628003266567)) (lf 9298023808193998979228) (lf 66526426865737)) (node (node (lf 963870386419851398) (lf 8389369917) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 6936768500368374268044) (lf 3375473) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 55530505150469) (lf 105181121531399715726983196)))) (node (node (node (node (lf 4630814725) (lf 1826911) (lf 4630814725) (lf 4630814725)) (node (lf 119307280507029) (lf 140204578889951) (lf 119307280507029) (lf 119307280507029)) (node (lf 131403384971407) (lf 3187075) (lf 131403384971407) (lf 131403384971407)) (lf 12027736550504854519879)) (node (node (lf 6198790635083801870468) (lf 1892455) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 121508719730837) (lf 3522827) (lf 121508719730837) (lf 121508719730837)) (lf 7986405399) (lf 14832771277)) (node (node (lf 7527046286980775231620) (lf 62129856929839) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 88521357598865) (lf 3408175) (lf 88521357598865) (lf 88521357598865)) (lf 12819325099) (lf 1744981)) (node (node (lf 15944596496389) (lf 140204444672231) (lf 15944596496389) (lf 15944596496389)) (node (lf 11879653543) (lf 3457359) (lf 11879653543) (lf 11879653543)) (lf 106115691372719) (lf 136904298930377))) (node (node (node (lf 2617434119) (lf 123710025195727) (lf 2617434119) (lf 2617434119)) (node (lf 1269787) (lf 8523817073) (lf 1269787) (lf 1269787)) (node (lf 132503030849681) (lf 1277980) (lf 132503030849681) (lf 132503030849681)) (lf 1477220814650114056)) (node (node (lf 9597722763) (lf 16175128777) (lf 9597722763) (lf 9597722763)) (node (lf 86441664234464075638292494) (lf 3408153) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 66524816023607) (lf 12322920480632667160590)) (node (node (lf 43433863667727) (lf 132507192090831) (lf 43433863667727) (lf 43433863667727)) (node (lf 7084274890716363292816) (lf 3424567) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311917) (lf 14295802005)) (node (node (lf 117110136348821) (lf 136905775554745) (lf 117110136348821) (lf 117110136348821)) (node (lf 58827026554891) (lf 3244381) (lf 58827026554891) (lf 58827026554891)) (lf 4362592317) (lf 104576584825608357357895706))) (node (node (node (lf 13745036271623) (lf 8265145767599913156766) (lf 13745036271623) (lf 13745036271623)) (node (lf 120409073885339) (lf 14167666970339759226976) (lf 120409073885339) (lf 120409073885339)) (lf 1499317) (lf 43435877294091)) (node (node (lf 42333143932939) (lf 7449960491) (lf 42333143932939) (lf 42333143932939)) (node (lf 105014031999119) (lf 3408159) (lf 105014031999119) (lf 105014031999119)) (lf 106115288719529) (lf 8781650092566125297806)) (node (node (lf 113811198828687) (lf 8855513644349823500462) (lf 113811198828687) (lf 113811198828687)) (node (lf 99517413499013) (lf 3473729) (lf 99517413499013) (lf 99517413499013)) (lf 139101174472885) (lf 16577716439)) (node (node (lf 10256777044239291965446) (lf 140204713140443) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1351112876580225060) (lf 3228003) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 869299194305052832) (lf 51133398229021))) (node (node (node (lf 84122371432583) (lf 123709622460577) (lf 84122371432583) (lf 84122371432583)) (node (lf 51129237020685) (lf 3416479) (lf 51129237020685) (lf 51129237020685)) (lf 12416622741) (lf 1053962173263995018)) (node (node (lf 112710479093899) (lf 16175161517) (lf 112710479093899) (lf 112710479093899)) (node (lf 53328528793625) (lf 3424553) (lf 53328528793625) (lf 53328528793625)) (lf 7084382990303170461848) (lf 132505178579089)) (node (node (lf 97317584773263) (lf 139104933028021) (lf 97317584773263) (lf 97317584773263)) (node (lf 10847144912193109417990) (lf 3457353) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 35738356211759) (lf 53332287234073)) (node (node (lf 48929945346069) (lf 139105067245789) (lf 48929945346069) (lf 48929945346069)) (node (lf 61026049810447) (lf 3482023) (lf 61026049810447) (lf 61026049810447)) (lf 112713432342661) (lf 139103053766861)))) (node (node (node (node (lf 11074084997) (lf 53332690001951) (lf 11074084997) (lf 11074084997)) (node (lf 119309428007063) (lf 140204310388959) (lf 119309428007063) (lf 119309428007063)) (node (lf 8781442908838841073806) (lf 3342715) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 127007486189767)) (node (node (lf 7379454317793767399558) (lf 6912794663) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8117414157133615939732) (lf 3457297) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416639127) (lf 13758931085)) (node (node (lf 25839664226315) (lf 69826572574799) (lf 25839664226315) (lf 25839664226315)) (node (lf 123705863954577) (lf 3522863) (lf 123705863954577) (lf 123705863954577)) (lf 16845856939) (lf 6241820693)) (node (node (lf 46731190509573) (lf 136905775308983) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416589993) (lf 3195219) (lf 12416589993) (lf 12416589993)) (lf 140200686117039) (lf 9150593986187843240136))) (node (node (node (lf 9597689991) (lf 140202833862871) (lf 9597689991) (lf 9597689991)) (node (lf 32437539397643) (lf 8523751489) (lf 32437539397643) (lf 32437539397643)) (node (lf 106114751766673) (lf 1425454) (lf 106114751766673) (lf 106114751766673)) (lf 14564270279)) (node (node (lf 10403045515) (lf 15503794345) (lf 10403045515) (lf 10403045515)) (node (lf 86441664369572064459407374) (lf 3522841) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 35737953542185) (lf 131405666967751)) (node (node (lf 87420906365063) (lf 132507192058031) (lf 87420906365063) (lf 87420906365063)) (node (lf 24741763391493) (lf 3178809) (lf 24741763391493) (lf 24741763391493)) (lf 68723570810909) (lf 5973401671)) (node (node (lf 954862087519248516) (lf 16712114393) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 96218878664843) (lf 3244383) (lf 96218878664843) (lf 96218878664843)) (lf 106115691421873) (lf 14832853147))) (node (node (node (lf 40133852209159) (lf 9371950412022486253726) (lf 40133852209159) (lf 40133852209159)) (node (lf 981871590655615114) (lf 3162371) (lf 981871590655615114) (lf 981871590655615114)) (lf 1482805) (lf 58829979639883)) (node (node (lf 42332338626565) (lf 1958123) (lf 42332338626565) (lf 42332338626565)) (node (lf 7010483411371519295630) (lf 3522847) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 136901614297257) (lf 123709085573325)) (node (node (lf 7600842271574581174410) (lf 16175194321) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 98967590576260) (lf 3178821) (lf 98967590576260) (lf 98967590576260)) (lf 103915996946589) (lf 9076798002144061472918)) (node (node (lf 100615582834823) (lf 140204578791611) (lf 100615582834823) (lf 100615582834823)) (node (lf 1351112876580175884) (lf 3391845) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 46734412161093) (lf 53332555767837))) (node (node (node (lf 110511187370119) (lf 1013431976714698912) (lf 110511187370119) (lf 110511187370119)) (node (lf 85837127663781805736280084) (lf 3514795) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16443220149) (lf 42336231399437)) (node (node (lf 112709673787525) (lf 16980517069) (lf 112709673787525) (lf 112709673787525)) (node (lf 18143888220177) (lf 3162411) (lf 18143888220177) (lf 18143888220177)) (lf 9150449853405299277976) (lf 8855378520966094717072)) (node (node (lf 97317584773261) (lf 138555110105268) (lf 97317584773261) (lf 97317584773261)) (node (lf 127005875364007) (lf 3244363) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956063) (lf 123709622509769)) (node (node (lf 31337759285257) (lf 139105067049149) (lf 31337759285257) (lf 31337759285257)) (node (lf 11142328850567594852390) (lf 3195253) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 116561655931012) (lf 139103322218709))))))
set_option maxRecDepth 524288 in
private def p693418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xde6213842308420de41de845c9c0329546254dff933231426b8c63b0c721c8c3048d7a89ab135422a8d71167d24164828c3c9bdf31146f78c3c9af735ec0d14dd5861e3752674cc5110a633a2632c8bd18c937f622a8a75165537ee61d8a5514a6329c6254df998a231e45154ce39042314461f8ce3188d37de3b18df59aea068a6f9cc29172537c63a381d49bdf240c6254ded8c1237ae3028cc29a3f08bc69f8457095a347a6f4ca55149a294c6f3cc4b189e373e62688b5195915be6e78077032515ae2b784590ad53796453862a9bc722f447d888e87830f0461f4de191ca223a6efcc1717a523f647e8c3c9bbb1b4c6234ddb8e46069268cc0771a31375e6eb8d3e9bb3375461a413f827e00326a8c0791aa1375e394871498b728a451588ab18b537563c481dd045d374e58a8c2917dd374630686389b9f063c0c981391a31267e65e84db133d36de6ce89a51b6d348e19685991a4537366a18c3c9b9722d44474dc98a2a143c5134dc791ea223a6e2c16f0806355454c4dc39172370647b888e957b2f3c55e4ac797822b1a6dfc12902dd36f637c8c429b771d843bd88810df6310a6dcccbd133236d46db8d1188e6143c6884db7907e28a428a8d329b6b347c23f89c69b6730a456a4db1946a31426d7ca87153136b647d8caa9b0f09246c3870c9b5730ec1bc8c3e9b5323dc61e4da790ce2f145e48a8714f62b5455c848a9ad329246258a451ad23132689c8c11a25364666a85631b2136961b283fc9b47271c4fc8a269b43299c0024d9f82de34e669c85ba9b3b16542cd845c9b0b00141248d8514cd32566228c4b192a310a49bc937127a223a6cdc5490aaa1172245c1c5057a122c1074d9998162e826cbc1cb041d36564a18cc90839364e5c98c2916e136464cd8cca9b1f1ddc3bc8d839b06310a6c6cc4b099e132c6574d8b920230f26c4c075041d35a63bb8d689b0f2e846c2cc0b1585360e4608c4c918f30ec4638d129b0330ec4638c429aff29842808d7d964211526bdcaa91af331fc0024d53989e354c6244add94fe2b724a0c84f12821b426bbc579039e0af26bac70d154a305c5ce4d73845a127c11a4d71982e2c8249cc93f1272223a6b7cc171581025604a8c3a9adb230c61d4d6b98322ef26b4c8c11885359e3b2876d0e1935963ae875705c5358e5fb8a9e9a7334e454f4b5b95062d6a6b0c05d06ca083c6afc3911abb2aec6adcbf715f1356668f8c4c9aaf29845ce870c9a2f24ec68b4d499a92312a6aacc291629354e5268c409aa302140064d4f849211546a6cac31a97302c59248118e1e1c4c4084bf597ee2fd26a4c8231042314462389411455351e6238941189535165268c4e9a87157c2a6845c9a830b8c172813f03d934fe1178235008207ba69ecb59179b2f3c5e64d3b97ea34e65fb8b569a6f305455c4d35945e3142699c83f145228b447389e49a6332f44cf4d2f95062bf24cfc99f1a3d34b626c81e31a4d34ae5178c4c9a5332f468f4d278f0608ba692cc231841348e3fa88010e2a079c42082e2810f021c6214d219452314268fc9c70e66260a68ec59903b61364171822f1a371ee4394874d0e293466041800c9a2f24d44474d15948e3132689c63b1885344624d845c811f023c61d4d0f8c121ad2686cc171549342e250849b1451342622c845b09ed341e51f8a4b18a2313c41f8cec9a0b175c2ed85930b32139c22e4d039a06220443f87f31979340e41d8841197a33b44414d01910221fc3df8cbc99ff210c4a981490dd61b6267ec3ef187933ee198823299f3265c4474cf792ea25dc38a845d129e20fc4cc85ab145933d6503897719b633262d28cc899e720fc6604cf198aa19e4064842499df289c4cb8c6499b3275c66c4ced8ffe1fcc38a4ceb907e33a64cc8a2899b7336c4a78999144d339e37d880706563172672c84319c7254c5154ce18a6a32ec1a88b21182e2b8266fc94f144933762d289d91451336e4ba8715129e336641c8a2a99af210c375887899ab158c2a8845c99a707040ca81f319a308ac61a4ccf929227545134ccd997a21bc4eb8a28997b1e0465e4ccb944a28b44ec8cc98b56117250dca1d1436108a663c5750b7533160cb819b1901330e2f185df19030014640870c998326643af4cbf90fe220c3a68839197b1e3438a4cbb8a6614a422a4cb9828204ec0064cb78236052415d8831188d32d61da812d080532ce0378071187623146214cb1918a30ea657cca7187532b6479888e995722ec447494f9292253c4474ca9948e329e4618c4c993323044618c98994b2b3c651cbf7161d32862cf8c3e993f219c3458bc7193b308c5c44c9b917222dc64ccc3b00ea310a64bcc4f11fe311264ac8f5192722dc4474c91874e0f6a647c82110cd32365ed888a99170ea42014c89982e2ff2643c7f10e29321644883de990700145388a6e99032e8c63fcbed14d531f65128c5098f71f8c3f288f9988a23e46274c7991be31de451888e98eb135c271845c98e7313c638c8f318df22e44474c6d927230fa635cc23159531a627584df08b9319e32788a718cb23e44474c638efe1e2c38a4c61863e30ca62fc7970f36310c61a8075042131763cb888298b712b40ee89a698b31ce4242898086fb30ec1be8c3e98af206440e870c98ab030c33c4c538da21b640618676806718ec31980330c35) (q (ReplayFast.packedGroup 6 0xd0419e83610c0e394435c8925141a222c4d88bd912e629b46014e51823604ac61f859d12be108a727c17102d60bfc0958c37187e15742ce85d69c9b2a6454e8a8714f62e4c57b8b75072618e431d83410c0e18243028cc30e1a195c0908ba30d7229b44928e4597b2222a6b6c435088230fc61e812b126203940b58a99153a2a1c53d8b9316ea1aec35c8e450c7534b64ba8e3909ce136c22e854b12d23412691c0710e2e314461c8a2f189a34b461d8e471a0a392c6b684b109ce348c22e4e4b8b32136c2ec4e47886a110461f8c3d025624c4072816b15322a6c5438a7717262c2c5c486bb0d72182430286530cae330c386868b174627bc53683df14d60cfc0024d2380e2366c61b80e305fe1fb40b88a9b14ee2e2434486551a4537b65eb888a9adb01c46288e3912f211742c985d50bb2366c61b80e305fe1fb46534d2d888e13c42ec8e390b32164c4bc845c984330e44238c51108a311c41d88410e2a205c622832111061f3c4008ced0e6630dc6278a2f189a23046218dcb11a630844e384b109ce136c22e8d6d1a47140417f80e3187201bc6538d050a4a151c61e817115362a7453b8a7b15962c2c5c48af705020a141ed868907221ed4058819704962b0c5628a6914da299c581800506ca0eea653c43502e230fc54c8a9b025624c47234c21916a26ec4d4845708b616642ea85d9088215b2437c845188d08ae115832109de111c2ed85d90b32164c2d0845d18a2155c6278a2f194d08ae1908c45186630ec1158c4f10de1c4c41d8c2110fa21fc3cd87990dd231346218a2f00e631442d08d230f9628ac514893b12c6269c26c85d89a471e6c6268a2f18a21684623879918861d8441d87a70e260c846198d2305ca07640ed821f023617542ec8d9b086a30dc0ae80e30fda028c0b58a9b153a29dc53d8b8916ea1a2c6f68638984320ec3d387130456313c19087cf0fea1ef43df8c371a46076c696879b09e62204610845d0b2639264b585d89a5b31345178c510b42316a610c22b189e348c69684e503b230ec1908c33110208d437c86e900aa026c6218c470012308417285d9086a0572610c0e30ae216742d08c3f18a204ac4988a2f02d6313454c8a9b1c722a1c53b896d08fe2c545c98b891842176c201840508820d9461e854107561a2c4f98cc31416390e30286ba9a5b1394190821708fa390c4404d2386420b8c2cc85930b42117462884e5145e31343cd8881045e121471c486f988a08ac6278c3b064230cc724886f0e2a1e0c0ee887d102a26b469681a9051a348c22e4d2d9a5a349c6f5c4e508b926b62c9824f05c521be6198c3b0456313c72483210f1e21f444087cf10021be43748c37188621bc25884e509b213cc22e8c4d0b2628bc62889ad0bae144c28a8c5b05c526b65178c510b2630cc03980e3188e10d42208963187e30f4515812b0a822724290816b05ca0b8c54d8a9d008e057453b8a7b01462e246108af716ea1a2c34489f30722194c4d683651bd618e2437c735045e08d40ec809b001221bc6268a2f18a2168462d85d90baa145421a826302ba0b92437c70f10de25ac2d085d89c930c8440b8841108a211c38a8c4718a21e3c5178c4d09e621bc44186f9188601cc71c89790e7208bc0ed82db08ba17642ea8547086a152461e8c3f186e039409589310fda05ac54c8a9b1c8f2a1c53b8b9317121aec35c868b1c8b18243028e418ca6195c6614e39938e22d44b589a91c1716642ec486f8e6a1ccc11789c7116a382a115c3211c7233b4115888310fe1e3c41d871484570c8411584e509b211742a5859312d6175a115c6e90df238e41908e3d1c821e3c43787150456076c22e85571c8508ae71e8e450456391c23e8e429c8f11742cc85d905c60b9c21a825104b606fc003815c9c8b38f4721855708ba16642ec82e305ce10d412d803f02b9390e4b485da9c830c8471e8ced10fa20ec38a8e411c7e08ca720ce3d03b60b6c22e85570ba938fe117801d035606c404d800b007e38ea71ec54b0b26175271dc26308ba166416f4e3986421c3c38987831082077443e8881100e1be43748e39046608bc00e809b037e002c01f845904c60b8271cc4e509b211742a585930bae0b8c173843504b20574003803f037e08b271bc18f032604e46a8480990121fdc38a407f80fe022c0064e3594e22aaa719c61b000a2da460c8a62919b0e144664e318c0a18e2717c07302dd2cae595870d14ea2e9a716cb2708a938067168b609a8b0ea428648ff9c02311447f8d449c5b29b45544e2b9c0a2a72714ca2d18a1378e6f18c3a98ff31fc22a4dd5861e375414e82a504a2350c38a81db0f2a08ba713c97706a615842434e259aea069209fc139027d388e4a58c3e9c432a0c56f4a73800a29d45394e1f8c1218e24a6c94d18a116a62d4845c9c3b11544458b271c372fb45ec4e1994fa2dda70bc5af10aa0b9a63fc00518fe2c9a210c421187d385625681ec98e331046388a551891384e5138c509c231b847044dcf94de2f045ed4d538f2a25d439d4c719aa631046258dcf18e230ea6e7c4cd1b9d37266e48c509c1f2b6c706cbf7172d382e0ed89a89c130c5c0a3818a9c0f0c5c0a281888adf0c5c2b74e05982a2dd2701c513064609341288d19046a08ac0ec81dd03b6003438a845d0e5611ec0174ce98ae215ec2be8ce91871) (ReplayFast.packedGroup 6 0x29ec57b8b7518260e4c31d833d1126177c5578c510b42296a557c4471876110461e80e5025605ac54e8a7b16ea18e43028d6d104a396252dcc5114b628b4616898514ca26c45ff897293db110461e80e5088e30ec1908a2f18a2211c2d0887f0dd2258c6238a2d025626140b58a9b153a29dc53d8b8915ee2dd460983910c7618e44d883650c0a27b47204935989a30e4620832110c2312c724887f18421ba46238aaf13d228bc62885a10bb2175c23984fb08b612846858a2d126a2792557cc4d187630d42688071188230e46258c4f120230f40728e4f153a29ec55c8af716ea0e4431c836306ca181472d8c5114b6168461585d714c215745578c3703ae0bfc1074e5b926204ac03880e51c9e2a645438b931cb2209432986b89cb32a7453d8b750c76177c57b839106ca2a645438b15126204ac7268cc3142a395e1d584029c9330d40388c4d0642205c4208845108e1c546238c510e2e04ac5178931189e394c61d890109a230f40728e4f15323934543865317261ae26efc761186a0c842ce84350bb2175c258899f189a34b46318c4300e2377c40b8841108a211c38a8c4718a21c5c5178c4f0aba394c2ad8c37187630f40718e4f1c9a2a6c32987d71c7329dc5c486889bbf313421a859d0bae17642398c2109f6116c24f84a105c60b9c05f82630aba313c5178c51128628b2696c7110e2620ec3d286f910fd267e19085d70bb211cc65e8e4b0f0220ec22e85131a5926664b58c35187231041908c4510c2312c3e7886910ea26644cf89ab197a34043cb8d051c961e043d387f51886149461b8071141a30f45348c3f0b3a34b617182e5008e07b2534c2ff01c605c454c8a9b150e29dc5998acb16162e241408285032e06640cd83df07b61a2c44983ab0752092c5608ac314c229a45708c2b14ce2c945d08a5d000a1154386898d0b0e0d3c653c1c906ca283e25c8498941b151c2a9845c933f21a461a8c39064231346108d2d1876175c2ce85a1187e31445178c4f133e362a4ccc72910d230e46208321188a312c21a8447088230fc61d8c3d133231344cf8c4f145e31442d08a0d0e2a1ef43df8a2b14520b8c49d84ad134d28362d0872910d20c8438987530ea220544d68d32933f1344072806f0ec233b4403873d0efe30dc62182ff02e22a6454e8a8714f62a3c55c8af716ea083c10883910c72125401b819703360d9c0eb8ab1156629945368a63173e2dac002870d0c36090432b8121075602d24cccc4b1882110461e80e5088e30ec0378435187e21d43e78c39064221844d58d03197a313c3d387f5186e0bfc2a0817115322a6c5438a7716662b2c5858281050a0f6c057850b0496065c0cc819b15822b0c5308a691856299c5928ba114ba001422a870d06ca12e40e4898d0b0e12624b5cc35187231041908c4518962834440887d0df21ba43e78c43188e01c44b5899f086a111c2208963187e30ec61e812b01ca05ac54c8a9b153a2a1c53b8a7b162a2e245ba8a0f189a26646288a15142220944158403080a0eac1b28ca69913222c6ef8c2a933316844cc4a0f8ef618e43538688933f30d461c8321141a220437c8c4300e21ba4623887d188a267c626877b184230ec69684d10bae176c2b885990b3a168427d8c3f18a2117c0958931145e283c4158c4f100e30dc07182ff02d62a6454e8a8714f62c5455c8af716ea304c2028211041e0e4c31d89b106c60d940cd889303ae25cc6448aae933f34147258d9b133e11742a585930a260b8c172804703da1c3c3898814933f392c68284e708fe391c2ec85a11c7125ae6258c3918820c84506888110fa311472b8c4d133e16642c985a108ba139c4b58d0508fe38e4723c7130e1e366c2ab8814933f312c6228c3918820c84506888110fa395c6268c350df2310c03886e9188e1f3c7248c51133e313c67688070e7a30dc07182ff1c8e34142ab854b1c961172723c43502e230fc54c8a9b025624c45438a7717262e2435d86b90c12348e3298657194f330c345499f98722834190888110fa311472b8c4d1c92314461a86f9188601c43748c470f9e27a4653870f0e2620544cf8d9b1a0a10d42238441187e30ec61e812b1c8e03942ef816b0d16327454d499f8e26115c4cf4ca798720c84440887d1cae31347248c51186a1be462180710dd2311c3e78d230e2a1fd43df8c3705c60b9407182ff008e329c72581ec9c930c844cc89631a0a392c2ec84e708ba14542898a2919d639624ccca2d1456266c4cc8e4909ce11742908e5985c60b940238e149caf1be462186e9188e25ac72b4e419c821a2272bcc350ef601c41908c21187634b42eb85710b3a168461f8c51025624c45178c4f19da201c39e8c3701c6393c54c8a9d150e29ec58a8b9316ea101435c863b06ca3902696c9ab1a5a16642c985a108ba31442ab8e55945e313a696c5d908e613ec22d849f05c60b9c3df8291017e098a610c9ab1ca2394c6278a2f18a216842ec8c7509ae144c28a8a2b145224ec6b289a6941b311461c8321186a205c4208845108e20ec38a8c4718a2308437c8c4300e2348c6278d2d189a1dec6b68a0d1876394e72885570a96117463a8e0a9ca3176c2eb859318e9283661a8c4d189e240461e80e509a23144038877b1ada313c38b8e4f15322a747268a8714f6194c5c98af716ea304c1c983910c72))) (q (ReplayFast.packedGroup 6 0x1f6411e828096f329fc5bc4bdb88aa35341254baf950e2eba115ca4704552ebe5068e50950f135c7054a6f85da0c1417f8c39188230d47288e4514cb16645064373825205a454c8a9b150e29dc5428ad517121a2434586570caa17842f1888b18422f545ed882d0c0a29945388e5f15d629bc00281d1007a0af424883f906e520d638688351ad62e7a480c6070c711be62f0868a8133370c3888baf0132318c37c8882813339ec04f86fd175e220c3888cbd189a21fc04c884318a2240472a49038e1a2e8c5f681c314d6001204cce7b013e1bf45d78883120631146218711197a313461a876110fe110c04c8c370e2e01546238e1b0b3e006c0b9809d0062010c1f188ce9a6b1aec6c9863887db181c3028e5d184238e45ca43e3819a205c44b88a307c624041f68c3f189e175c3f685711cfa3a0c69a8c389d070bac09b8e7f0c7218ec3028c210d122e1c5438ad505763a0611e8239198539fe5b88b73150e29dc56a8b89057a1a240e38c209cfb1784734868b144f32745b9459f989a027c22186fd0e221c3c0c7803f013a0024467888d1152228c4528901189e39f40a2885f0b3e289a73ec1631a6b211c69a4e5d8d72397435d4e1b9cf631043888baf013e1bf44418cbd189a240470d4a27883a289c1de89e49cf72ebc3c7896511050b76388870f05ba217c73cce7709b213945068d9d0bad39de2ed85d90aa6367271fc6570ca618146404e3b940e313a16ecd430f1e1c442208e4505ba0b6c2c98e3b09ca38fa722c5d7157213645064cbb807e056a5d7ce451b82027c1998e408efb04a40b78a9d14f62dd457b8a99150e2b542bd841f057a08f411c8e750e1a2e745cf8ba3174a29845328a6d14e22ebc5588a6b165239dc3be84cd1b3e0e441b18cba9cef39d431c863b0c1200140ea801709660e4a73ac6050e8218e2735c423187d398652f80049c8b0cd4720cc4111ee24046278d159b9634526eac01d08fa06e26c2c009001602726a1c0090016026a49cc939187d16a661f85a30b51230e2eb8c408c8f1384276845c883f0be4730408d95062a8a040c08d01020032117c41f187d02666e1809881431b4c36c88e90ced026604c822f014206ac143cdc1013d028604c822f050e028439d8647118510962128c3e9187028404c822f050e1cec01089030bf90a1e3888c630f1e027a117c101050d026604c80a10e2200fc00680210036007439d8cbd189a08bc18a82a50aca15646278a47188108be0508099007e0034010801d0e761c44631801b045e0cac438815b02b221dc4a287110e1e240c6f288f718a508be14e82a50a9a099204cc0f5045e026419586fd053a1cbc441409981ea08bc461809892ff0af415d81c31b0923160e281c318fd230e19381ab053902660058009118a0262117c90301ea02fc14387111186318c11748c5918a025a461c00b0012028404c878f035617f439d42878dfa110c735422f80160024050822f0e7606ac14388830df21bf404c422f80160024117888306560c9c3238098845f002437c85fc81431c4439687391c820284193829d054a350c2a68e450df21bf44bf84e1045e37540ef82650012230c04d4e59924a24ac4454e4581420c9c3968882918329b472240a18e5a028472c88830656230c460809e9cb31be437e88c3013d02864b38e58813f0284003809e9cb3390439c871112fe3962739c1d71ce31c345588e6f98322e7a6e7c88b1b9e0012735c32b031d39661518e6b018a0fbc2418e589cdb04a44188e5e9cd70a8c152831504ca116472c4e698ef618ea720ce41003604046e180a11b8322dc6e04e6789060d724bfc47f0aca25fa578ca710c6a29bc2f1800494eb29d45784e6588aa075c731cb2318322ac272fc16915322a1c5c986bb0d72181c72ec6051841396e1de841a9c83006c07a800d007e01040808c33019a1ce4396805500fa0c9c6ef8e5b1a86153414785590936138416f8c411c82313272dc3270e720a7c11b84790e5a1c44441887d0dd2205c6238e5d1cb611042168171188230fc54c812b150e2b5472f824f187239862bd82ba9cbf117413284e1108e313451d8c509cb71cb4193887d11061ba439c829f08f2396c23c87110e1e116c28c8521049e175c42f84f9136e257c5134e5d864e1ce414f87111cba30e413282f90a32310422085d69cbb0c9c39c829f08f2093c72dc45d09c23966480897e9c9f1ae46d7c16b1b5e2e4a724c37708aa2bac60c8b229c831ccc39c872d0e22099444186f30222044c14f85651c37291c6274ddf845e08d40208d6d80360032696c07d01120032615c22f18690f8e1f1841e908b0c6c422887a9843194c32a8bff8e1a222c70d8ba295730c842ec4a69908e28aa4cfc92312b5266640b883112d728ac6284935913e18e2115cc39188a21846258c3318820c841158c3512d626646ef8c3f126a26ac65e87970f4e20ec621887f00e225a44cf8d051c96164c2928d9b141a117461b8c3d0aae313c3f68a6892d325a4625453d8a7a0f7a557c3630b0e101252dcbd914d6100c20283ab075a0d941b3800511160d341c949ed8752160c2014935989630e46208ddf187e1d8461a8321189a34b46318c4300e224d42238c3b09a227b44228847188e2abc62849ed989631044f68441187a03942238c3b0642218443f86e912c6311c095816b153a) (q (ReplayFast.packedGroup 6 0x30e20f3c1e71871077661c81dd186924166228905189d0f861f08c3c8ab3310461e8559186d157e61b855f1879159661b8c3d0aca313a2adcc4f1882156c61e4107987a041c61b4101820230da082cc451866041461e443b987a30ec21d8c32884f30fc61e84271875110661e8c410882312a21fcc41186610fc61e4429987a31042148c3e821730f40858c4481fb30cc07e8c3c885730f4619842b187d217e3528a09054e217a0b1c3f10d4a0a9c0b1416187e20a9c352816502c1063e0c78c32831b06346194193832630ca682cc4d1872341462046978d2e3112084cc45021230da370cc4518661b8462346df988a312436f8c468d2b1a5462246998d32311207ccc4501f230f2079cc4501e630ca07fcc4501fe30ca378cc4318661bc462246f5988a312437a8c32992f325c62546f3988a312c3798c488def312c61986f7188932f66268cbd18911a863508c44901f203c61b46918d22311234ec69d18891a6e34d8c448fff31243ff8c4e901b313c4068c36900f30dc6278807189133b66278ced189121d643a8c488fef31143fb8c4e8fe331143f88c48901731144058c36900731146248803189d204e133867b10c2204a3fdcc4f0ff630da3fccc450ff230da402cc45186e2014624484f98a2213c623483d988e20f4624483f98a220fc624485398a2214c61c483998a220e4624486990d23122435c86b189121ce4398c4890db21b4624487190e2312242bc861054e1a9442b45a38d4a218450482a70b4521664308a09054e2162425cc391096311a428cc3910a2311a42acc4718a2215461c484d98a2213461c42cb859630e216cc2d91871211e6248c51108e30e2437cc4910de30e2420cc391082312241dcc3910763122441c883189121ee43d8c4890f321e462448819102312240ac9e904ce19ec40a4d03987231346278d03189110d661f8c41086a312a217c42f188110ce6208c33086630fa190cc4118720c8462444479882312c2238c3a8893312c619844918810cd66198c49066a3102609c6d510e61b6a4a5c94b12a2223a080cc33020230f2515cc151825289651584a71449203e627880f188928a65148a2b132e237c4474e938aa23354634899b138d3646403884312a6364467a89d913ae31a467b8cbd138e28645164e9185fe05c40b6806f025610be61d842f187d3a3e3c787830e293a36039806f18861e663cc8c34945b28ac51689d519f13a2e4ec84ff0baa155c4ff845d10fa26943c787149d130bfc03881709d0f27544a38a2a9d0b1e6c7228c3505fe05c273dc6e30f2e2202737c6e306661e6472dc881110620f46764e5588da068a722c7970f36310c0388c349b47152c2ab845d1336368a720c2ed025205b271cc12b13d936be6d786ba9c37139c26d845c9c1739bc5b44deb89d206a411a4db199da21fa550c11d1b6129fe348888f11461b42536c2ff00de03842a0816714da29de550839114fe2bea538cacb18462ada536c2ff00de059c54d8a7715960a04142823d0476066c0cc870d17462e945368a7114d62ca4002836908a936c6067823902ce02d454c8c29151d35b61b383651b9d34ae09482ed02dd2a0e5418b1e8da71874369422d845a30d2686cbcf1541321e05b8d6c8ffb1ff46434b7d911a232a595c6ef10fe22043f88c6285bf22fc02682de94cb064c07f813f0321281e4c08a0694c30a0413e853f033623de5958454917f0b7c172875903d921766e9840290b70ef42c8841c8baf22fc44745a390b61c4c42e4423911a0dfc20e842301820f2a2cfc3db07be0ea41d6833d0682387227fc4d91bd513f616f8c38885b052c12c85a305c902664b2809887c7396c61f431f9cee31d42a385950bad0a1e2ed8a650bb1027e1f68d3481330c7c6868d2b050e026427f845709f9026638880990ffa34ac2168db111ee298444788a716fa311c454831f186a37046218287189a1dec04f8c33100230dc62287290e2e015419a88810b3e006c0b983e3006202726d8cd1714c1364e5418abe9ad7136c5064d2b8746343604f8c33085a02643878ced0e22390419a8e770bb617646288a0d0aa6129c6948d0d1899345611d823918fd343604c870f19da3952604c1c712052df64218c5294fb305c604443d97461c3218fc09f186610b404c870f19da1ca468c833101e20c7c0c7813d189e1c44387888110be39e421e43ef87de11d41ae42e185c230e2171c2e31871027e04c870f19da313c04f843d887a310253dcc4d050f23dc6e5409f813e0264394888102ca0a1a3bec32111010a1e6e18333050d027e3be8c41013e298662880990e1e33b462788f71b9634aa16ec665034634345be409f813221b44008165085a37044218dc305ba027a3bec0990e1e33b4627843d91ee3452216cdc1188602644008c370e1e33b462787290e2e0154220843d088610b46208c3b1866027c61f81f114c222046b58c471b62205c1828861108e1df461c4a6180aa11046208443186610b461f8099100230dc3878ced189e14e418287fd188a038c6e08c430f9e05c454d8a7715960a041428a9f14fa2d5c54e8a7b16ea10f404f81f118761c5c18d8c390af608f411d85bb08ca12cc22a8b21165229845388aa5174a068c38685e30c761cfc31b4d6b908636c204ac09518690c7e18f8139031d1dae0e3876b041d15be2b78c389a9b) (ReplayFast.packedGroup 6 0x30da3f9cc4f0fe6312265ccc4b1b16313a4b1c963189519163228c428c97192c62146e7988630cc3738c468dc7312462386e318851b063608c468dbb311462186dd188d1bbe6228c490dde310a37dcc4918861bec6194c61989236f462546e59896310c3728c468dd3312c62486e9188d1bf66258c490dfa30ca375cc49188e1bac61946ed989630cc3768c468e0321840b2867b0d4a25643804313988230e41898c36863b30e4619831d18810c666208c39063230d218dcc39186a0c6c6244317987230cc18b8c34862b30e461b831518910c4661b8c39062230ca187cc3718720c3c61a432d986e31041968c48864b30dc61a832518810ca661b8c3306523102197cc33186a0cbc6204333986a31041998c4898b331246308c3890ef21dc6244221844230d2144c289186d089e1138c34864f30dc61a832718910c8e61b8c35064630ca198cc49186a0cc4619432b989230dc1958c32830b06146194a09935631624bec9e9135625f23d2c9ab0c5e07c43d248c98c5e26ac4ac88c886bf0f3c1af4119879e099c0b2867b02310446133867b02ca04424d4cc3f197230ca227c3cf070a05944ac85b5089d045613383cf0cf6059408a433984ce21840f882a702ca0ce24aac6a512b228244aa4957941226a2466c62f12b22332315c62f0c5518b6352862c8c531a94317862887e30fc44ac86a512ad32b66258cad189d253e628894f187d243e1e789e912b219ec487490793d2256433d8906921b27a41e7867b121924264f483cf12b224224c1c9e913050d661c283cf06b117f633d862f0bf926064d589808dab1b546234cd9989e314466c8c48883b107461f42a5854a30da655cc4d1956310a629c67b18a6311a67ccc4d19f23142485c3cf0cf6256448549e593d227924f1c9e91412278a62ac6a518a9279e50489e699d731346288ceb189133966288c3f188e3394624426384ce098a2b4c9e904ce16d42b4426184ce0a9c130425f854e099c12f41b984ce07c40dc4ccb989e31446658c3e99bf314466f8c3e999f30fc6278ccf18a133366268c4f18a2333462442a3854630da14fc29f186d0a6e14d8c36853b0a7461b42a1854230da1e3c3c7187d0f2e1e783ca87830f0461e4417882e30fa1dfcc3d077e30fa1e2c3c5187d0f261e48c3e87870f0c61e43cd87e20f32677cc45189a31446778c4e87330e6461d4413882630fa208c411187d101e2038c3e86f730fc1bd8c3a87030e141c04397872e30ea204c409187d102e2058c3e87070fc41c1437f86fe30fa1cac395187516ce1f882a7141216ca4d3c9ab134d07be15381ee83db07c40f641e983e20a9c0f4456d84ce27a41e7856c999331446648c3e8ad727a42da8267079e15aa27bc1f10b6a0e1427b44fb93560e140f884fa89f326ac1c285b509f1153e627854f1879151e61e854718810ef661f83bd1879152e627854b188133766288c4f19ba30fa4f0c9e118a1095e12b8c3684bb097461c459b9882166c62842d585aa30e22e1c5c3188116fe2df8c408b4b31442d28c3e8b7b16f46204415882a30fa2cacc410b2a314220cc419187d10362068c3e8b2330fc2c88c408b2f31042cb8c3e85b70b6c61c42c5858a30e2164c2c918710b5e16b8c388b8f171c62045c58b8a31022e0c5c1188116c61f885b5054e16c22d7cc51187216bc61f45a798a2169c61c45a1988230e42d08c50994331046508c508b3b310461c859d187d166662085991871164e620859318710cde13385b503e20594153833699e731346288cf318911b463688c468db31b6462346db8db6311a67fcc4918a230cc61f8cff188d1a7e34f8c448beb31142fa8c428bf717ec62245f98bf2310a2fbcc450bee310a31ec63d188532de6198cb7187d32a66258ca91875271e4e38c4c846b08d461a4231846230d2119c233186933ee61a8c4919f630ca2e8c5d1188117662ec8c4099eb31346288c3f189e33d462445db8bb631022eac5d51881174e2e98c40813b07c4317838501391bfe35289590c5e19ec0b286fe8e0721840b286a512b218bc38148d1870a26ac317895911a11c1643089590c5e19ec0b287048127310c6198093187505ce0b98c3282fb05f4619417582ea30ca045cc43011630d2111c2231869087610e8c348123310c61980911869021e0438c32810730cc0418c34811330ec0448c3482f705ec619439b873630ea04ac0951885021661d8085186501e661980791875060e0c18c32830f061c6194097870a07c40b28096889b0fc44ac8165070a0f3c226444b870a16d41f883cf12b2112a1aec38506b90d6e1c283cf06b5233e4d5862f070a233a465c385135625644654c5f9892317c62646718ce2311a33ac6a50cf619d233bc67b0ced33c63528cf1187d19e635286788d1f1a3c622466f8cde311a349c693188919ce352867b0ce519ae622866b188d1a363468c44813705943178385013507ae0f882a703d5045e1e782670cf6045a087c267079e05940874113879e19ec0b2811282b71a940b282a702b505661f882a702ca05620aec3f10d4a05940ae415f87e20a9c0b286a502bd06260c48c3285cb0b9461c42e785ce30e20c5c18b186506460c88c328daf1b5c62346018cf618020dfc267037d06f60f881bc8377099c0f881ba8bff18bc2ff478598861e14626478198921e0462641e583ca)))) (q (q (ReplayFast.packedGroup 6 0x34a64f48c4d1a5231226acc9e91ab136d64f48db5189937366e68c369a4f30d46938c489a8330cc0f88d411871342e6858c509a130e140f885b51a1136566258c3f1b2a3142683cd0718912046430867b13d22042659ccb3189525364a68c4692a3311c4a88c3e9277312c49d8c50927f312c49f8c3e9b7b388c6234947988e251c6284949987e25246284c6d98da312a4efc9df18a127764ee8c5093b7276c62749d5989e2754628428b851630da14bc297186d0a361468c36836706cc61b41b7836e30da0dac1b5186d26864d08c50942f285c6284a1f943e3142510ca2118a1286650c8c509347268c628499d933a31324cbcc51132e3132127cc37049e30e2128cc3704a230e24dac9b5189926ce4d98c4c936f26dc62649f993f2313a4fbc9f7189d0b361668c3885a30b4461c42cf859e30e220dc41b187d26964d28c50933731344cd8c508ac730dc2b18c4e92ef31344bb8c4e92f725ec627497992f231322aacc410aaa30da132c2a704c906be0d78c34834f30d40d38c36835730d40d58c36835330dc0d48c34836306c461a41ad835a30d20f1c1e31869076661a81d91871084e1098c3483b730d40ed8c3889bb30ec26e8c348433086461a46cf8d9e311a365c6cb188d1afe35f8c468c3f310c30f8c468c47188c6234da99bfe313266dcc51189e31346248cdb187d275e62889d7189d254e6238c3f12a6314267bcc4d18a230fc6248cf7189d286e6288a1b187d287650e8c509447288c62849d998a2276462745ad98a216b461c45ab98a216ac61f49c3938631324dec9bd1899136662084d9186913be61a8c4109de30ea26fcc4d09be30ea270cc4d09c230d2275cc4d09d630ea272cc3509ca3102274cc3509d230ea276cc4d09da30d227acc4d187613d461a421b843630d2273cc4d09ce310226dcc4d09b6310210ac2151869087e10f8c3489e7313461a84f3188126e64dc8c4c937f26fc62643a3874630ea45dcc431176313245ecc4d117a30ea4e2c9c5189926ee4dd8c4c938327046264c999896326462648b5989622d462648b7989622dc6214c9b9936312a2b0cc4f0ac230f22a9cc3d0aa631022abcc4f0aae310266acc3719aa313a2aecc4f186e157462049ff93fe313a501ca03189d0a461488c368b931724620454d986e153461e4551989e154461b4549986e152462045cb8b963102673cc4d1886313c61b8c3319ce3122321c64318851e766218c4d0f3a30d26c1cd8318950d5e1ab8c3c873b0e7461d464f8c9e310a6c0cd8118990e961d28c3a86a730ec1a98c3c86ab30f41aa8c3a89c730ec2718c4089af310426b8c3a98eb30ec63a8c4098d331346348c3a811f30d40478c3289e3313461d84f1188132be6578c4a9963310c6588c4a917330ec45c8c4a98e7312c6398c3a83bf077c61a41e183c230d2313c627188d01ee621807b186501f661a807d187501de61a80771865094e1298c3684b3096461c425b84b630e2126cc37049a30e2207c40f187d1b163628c4685a70b4c61c46cd8d9a311a09dcc3f027630ca0a0cc3f028230ca0a1cc47028630ca09ecc47027a30ca361c6c3188d05566238155187d053e61f814f188d04e661981391871052e61f814b1871054661f81511871054e623815318710b061608c38829b30e40a68c4685870b0c61c4145987230fc0a28c32858f0b1c61c48019892200461b4975989a25d4627479398861e4c61a4795989a1e5461a478f986a1e3c624456784ce16d41e78566908731246288843188d1876623861d188519b63368c468cd3311c3348c448d8f1b1c62346c98d92311a35ec6bd188d18866218621188d18963128c468293311c61f8149186524f6623893d1895351e6a38c50928b311c6258945187d055e6238c3f02ae30e20a3cc471866051c61c494398a230fc4a18c4a82f305e461943a1874230ea0bbc17718650e7e1cf8c3a886330fc61d84311865110e61e8c330886312a21ccc3d188210e461d4437987e312c21b8c32888b310461984451875173e2e78c408b9b173462047f598921fd461b4667988a199c623484998a221246234837988e20dc624425584aa30da351c6a31889335e6248c511866335c6234c67989e31146338c4298bb31246268c5d188532fe6288c4d197e3122660cc4d1982314243ec87d189134066248d01189921fe43f8c48844b089461a479998861e646244217842e30d2324c649188508a61148c348f0f30d43c38c428f1330d43c48c4c8f0731243c18c348eff31243bf8c4298c7310c6318c488c9b193462146418c82310a3cdcc4d18921e6c61a4791989a1e44621478d98921e34626463f8c7e310a3c5cc490f16310a3cbcc4318921e5c62647a190c207c431787a08f4707c443089ab0f451e7e430862f13561e7a47ec8fd18890f9e1f38c3c940b281462749fb93f6313a500ca01189d27f64fe8c4e93eb27d462748fb987a23ec62743e587ca30f24aec95d189523d662588f5188923ce62588f3189d259e4b38c4a92c32584625496592ca312a4afc95f1895362e6d48c4a821b30dc622810d1879040e61b8c45020630ca14cc299186d0a5614a8c36851f0a3c61b43eb87d630f21f4c3e9187903d661e80f5186d03c661e80f1186506060c08c3285270a4c61b40fb986e03ec619417f82fe30ca077cc3701de30ca07bcc4501ee) (q (ReplayFast.packedGroup 6 0x3666410881f194f19945cec70d1b322dfa560cb5f16c6305c5e08bd314be2c845ce8ac115ce222c00284550e1a092c1a78585131e329a77ace891b0537de6f387e50a820c1c0708caf1b0601cc0b88a9b18462b2c5858b8905020a141ef86890d161ed43918015067a37dc77a4ef792ae168277ac30701c201cc0b88a9b153e2a646118bf718522b2c5858b8917962a14140828507be0f6c344868b10ce02c4391801506820cf41d68df51af635b43a18747024a00f2779c12702d93a5e20283ad1d2d3bc661581bf1ddf08cc00e8c2a9ddb0ccc4414eeb8f36220a770c8370e290dce094807102d20dcc54d870718462e247114d4b8b263b825a3c4551a962d1a774c55d0652176a773c31d0bb630e4619855708b93b964cb8c7c9dc71a244338651102e1b42770c59908b93b7e4ec8e129dbb0d041c94edb838e083a76cc2a1053e008c6234ed79c263b564bb8d9c9da7305457b4b1b97ee2c6a768ccb90fc237ba767c26505453b363e086d49d9716442cb845c9d9332847354ec7862631ba762c8ef0a3e0f32761c7cb04c903d607a81070019321e01f8c869d8331d42cb85d29ce339c40ea4ebf878e1072705c70d1c16186a75ec8f504553aee09486b89d7301cc037879d04652316179816715362a7c6118bf715962b6c1428281057a06640cb823911893ade45683809d6b38ec63e8da919d93ace5e08ae69d6322d46e34eaf86d60e42756ca4d18e53aae32886889d531de43bb8d809d4f351c36c4ea590aa1b62751c8550dad3a863348627111d3a7e6118b0a9d3b133c6c04e9b91f2223a74ccc2316160f7a74bc3ab1ad93a5639b81ba9d2720ec61a4e918eb233b2747c7610ef60cc44414e8d83ba0b8a745c24d05353a1e084800c9d0b2d74551816c9cf70a9405c829e9cf30934187829e9cef25cc4d84e6f8dd2399e095816c9cc720343fd87149cb71c4c3a68c529ca703bc07d800c88f711cc23d83a49ca3269c63e4e4b83523342723c24d05c9391629a8cb89c7b265c6564e3781fa26a2713c3bf01e233f25f1c37d074a228c6a8813b077e08ba450cbf717c62282358c2b50d620ae2711c68b0bbe3132312c62519fd386e46e8bf118462f9a70bcacf171b2fdc5c64e0398322c8c22a4c519cc61152627c6d50dae1d546f24c4d8d161a242f08c20989314d447d47858f0a1e4438a4c47890a1ce40de4c3f819a0394070880f054130ee46185db0b2231d2609cc491826311a4a5cc47129630fa512ca2518a128a66268a2918a130de6268c4f186e31447498c3a9b2331446268c4f186e312461d8c3f1b22311a620ce91188130d661a8e8f189137ae7468c48945b31446278a2d1899377e6208c4918a2313c7458c349bab311c6278e8718a137066248e851899310e6248c4d188e39ec6214db1986a313c6218c49188239bc6234da3988e313c72d8c489ad731347228c489a2f313c6288c4d1b463102649cc4d1c363102625cc37186a37ac61d4c45989236c46274a7f988a29fc62345d79896324c62142679886175c61d41f184ce07c46ea467b988219ec7234385870a399a61ecc41187a35ac6264099989630f404c8c48927324e46254647986a191c6264c39989a30e47258c408efb310461c877d189102066218081187531be6208c3b189e394c61c49ad986e31044d68c388da7311c3698c42926f311c49b8c4a8457312c6378c3a82cb059433d822b18910286623867b014129ee6258a7b1879281e6288d17189526ae4d58a07189d36166ef8c34917f07c445f8c3885bf07c416f8c388b5316a461c485b987e310442d8c3c87c70f8c61e4a0d9882283461e431f9882314461d831f18792ebe61e8c4118722ebc61d4a6f987a31245378c3a9a8730f46208e7718a129a66218c4b1b8230f2211cc39189229a462843cf987e0f3c21143ef987a0e141f7442d987e10b461c4287987a31041438c38950f310461c8a87187534b66208c391ca230ea03fcc4300fe30d2619cc41189e38f461c4ab99882312455c8c3894cb30e46228a65186513fe61a84ff188132ee61a8d2d18752df661e8c4118a239e461a4845989230e461a8845188d1ff662287fd189125664ac89ab070a2df2317c3850c5e07c46c246a5870a18bc0b28d42854f059415386a519752cae6228c491656310a6ebcc35187230cc7018c369a6330d41538dd693d331344f48d31189136de62889e9188236dc6244d53989a30d46a98c4e86f330f461f83791875385661d8c4d189e389c61e4dcb9896372c6264de3988e314461f8e17187135466198d51187534666198d19186931966228c4f187631946264c71989a30f46f18c4e90c330cc61d8e37187116d643085b518e133a66748c4c98b731444d58c3518b630e26f2c62f1bc915be61a856f186538460f88e149c1330cc61a8c391c12311a703cc35186630fc7038c389bff311461a8c471866384461c4d1f989a0a9c4f48d1f186937666268dd9187120266228809189d04fe619813f187134fe61a82a71a7d25066258c511282311a6e3cc4b1b8e3112689cc4b1a263132463c8c7189936b66268c43187a36b46274d1d987230d468e8c409b3b31046ce8c509b7331344f48c511b7231226cdcc371b363102699cc5113d234cc6244d659aca30e26ddcc331b7631226e1cc3b187a370c6254d739ae630d26c7cd8f1895) (ReplayFast.packedGroup 6 0x30be1758c2f18522b245798281072208e46b64c2f8b160bac56a8c2f057a24b40e28e1c9e53176479489c69e7732f43c088371e7337943684e979d2e100a571c2eb185e2b8c6148b089e53129c4ab4c2f95aa2c5415d8403080a08e41d68d6c95c701d41ed83ad075635b4560c405162a30a4579839092ff25fc6c18a5d85d615043f680711d122a6c54e8c23182a2b2c5858b8915ee0a04142852d07be0f6c3458689047208f40cc8197075a224c3328b7f18162c945718455069e12e4794497f824e0bac2a087ed1c822a6c54f8a9918462fdc6148acb16162e2455d8adb16722a1414082850a5a0f7c1ed868b047208f40cc819703360eb44498ac1193217c44bf8c0b185e0dcc4978e6d14b90dce0938e2306e61da44168f378916167a4bfcbd714ce2c94445800508aa0dc430381c300791f9e561832d0fce25fc1798f3512d2353c791859319253cd67988cbd0fea3cce41d887e9e63220c44088010fea376e420871492ff2b0c64c832d1bce112437e8d4f174632bc6c1857112fe220c4408b1f0f9e20043fa8ddb0e2a12c439e8841026e35146148af3170e3cbe1c883671c4535164988f2f102e2c545c98403080a2abc6a283671722167c5ae83d115fa0e4a797c81716122c446148bcf17262e3c6a2497f865a271465e8ddb1cdd1f9e5618c99065a379c3f384490dfa25fc786cb1f197a39be3fa883710fd2c7e441888110021fd441e871492ff0cb45d18d4f0ae2360c65789311bb6324c4e285010b2620c458f8b09162230a45e78ad5171e25fa6edc32d174624c46a785db1e4614942aa8d9b026e20c424484a71bb61d8469a86070c0a167c5848b0b162230a46118bcf17262dcc5c786b90c7619f47114ddb9ab2220a5d1cd4f0b3636746cd8b9789ce176a58fcd83065a353c2b88caf172e2e445c38b8916ba30a46118b1f15be2e4c5b98e6f1b06220c44087b910021c5439e8841026e100c15e82bb0d720eac0e186531746330c3b88d12972f0cb46ed8bf7172e3c34441888110023512786cb77172e39be3b089c50c7618e479185df0bc2181c09b8e5c9bb70cb46a7857115762b6c4bf8761138a176c7918525026e122c2cf86071a6925fe44188810f9e1ee4400868b0d121c542f186530cae210409b897e9a8b1f3c3dc868b0e2a177c2f08841026e3c023f3cac319320cb46f38ddb195e360c6a28883110205c43dc8801102e2a6c38a8c23107e20f45858b890fcd376e561832d1bce25a463086e91cde2a6c6118b0b1712353c78685db1e4615546ed8d9c9e1b139c6498d9d0b26376e41887e69a9f176446184db1b352e8e32986571b0d1f9e09589311b5e393c30386050c12194c32b8e230fce30843868ba317da29ac002834d13de0f7a6a2ccbd0f4e1fd40b88cbf10fe2a6c54f8a99102e20ec41b8c2317ee30a4093858b12622c2c56d8b151c9e2abc15d89ed0a7a195c6a74ac39bce2b0c45a8dc71e1a0ba41928329062635146574d678e4600540d24d4581ca3bcc54d8c23161614b43f08b890d121a2c54e8c1515ee2a646148b15153e2fdc5e58adb15762d04093806f0a7a359c22a84b906c6351419f838a9acf2c845928b271652305c6058bed17822a945af8b7f17b22e946ed83ad0756359c3d78f2d03fa219a6b3cd67191e1992796c7b50f5e0ada6edc3d9067e0d041c38ddb07fa3cb4104876d0eee17c2796c1fd0566219a296c52d1e570ea41ed4d458a7a2f645f68b2715522e8c6ed8207042207146b384550f6a1ecc29685811a892f665ec8a6b07260cfc1a0839106ca0d9c002865d11153ca61d683ab1ada0e4229ec33d0a793c366f38ac31e1a139c6498549146636744b388c29e4f2ca422a4f258f5e20846cc86650bda3c465398b849e1b2b0c78689671e213c8e2ed8c391b353c864e38c2b0356260a75cc0551d713c7e12882e29e3b36744cd8f1b9b36175278cc7b90f8a0a7a78bc1a918553c564c189c69e27238463e4f118bb617642aa8d9c9e1f03940b84f0d9466379a785c7130e9a3c2663e8e290a362792783c25705413c1639c8d3e958722d45614f038332066c4b84f0187da1aea77fc56d0ba53bde00d81169ae32f1c5e58c2317ee2e245bb86390c0e18147114c5790ce28cc40b85a112d52b0e6e38c57158611246f3895d12ca32bc6c18dcb1932234c47088e31ae23bdc18e8c93137634145198dc89dfb0cf4262853d1df70e4c77ccb0b18462bd277bcd71063a39842ec4ef589720e426b8c777060615043f28a331ae2219c40b882118fa1b5c3688da91afb050c3154d7181da2f1c5e88bcb18462d745fb8acb16162e2457e8b7705020a141ef868b0c7208e40cb83411ada0e4425c859f0c1e182c7404cd3982e35f262bcac30892379c2a087e509e60cbc2ed85d90ae2143c2b6845708be11f423f88b51b8e03b44ae8d831b96238462b89c70ec21e243ca87151cc20bc42d98c7d102e21244338137178e2f445e58c2316ba2fdc5658b0b15be2ddc140828507be0af411c80131ae201546694e61946616826fbcc171cc1315e19784f3137208d461580770eba07bc77b4ac39d620c1c0708de70a821f946fb8ef515362a7c6118bf715962c2c5c48b3917960a0414283df07b61a2434587b5016206640cb819b11260eb41d48ac10be21ddc4338d9904962b0c5628c0b17da2e845c08c570cc9))) (q (ReplayFast.packedGroup 6 0x3c8c2d0893b1dfe0c8442388c31c52268c5064f518ab23d3e18988c29e9b33f414d824d07993d2e1278c749d67362c44788971bde32e41ee82f31dfe3acc3f680e319663c8c49d89650bae08ac45384d102e23d2654d8a9f18462fdc5c48abb0d121dac3288e2310861b42794ca2f07b93ace77f82f31b16223c22083dd0ab20cb458788c30962126c2eb822b19361dec27d845f1e4632840938eb302dd3c8e1ee8f21945e32e2759ca9f153a2fdc60a8abb15ee2dd410883930c7600546b3889306a22aae7598aaa9dff32e46e0ca4507b90f8665083e11185352663a837d10b50f761ee8a7a99331a2434586550cae17842f18dce87df064c67e801f07dd31b61438c3d1a09315e4498392989b15641898d04961f156419685da93330ef421043e187c228341bf841c92730fb46498c3d116b164446143ed8bb617642cb8a0c87bb0fb421a893909e6379c587899907ba25746578dcb116a313447284211e42107257fcc1715fd31365198ca097af0c642ec499988b6115c2cb8efe931b31ac54d493987da10d44c68999063a16740a289391a0a17642108511192526661f68435131a3ac41ee8a0f0606379c3f28999127225946c18dcb19321ddc47188e51b82299e4108d7110cd26366f383ed07ba26641858435131a299c49c859d0fca360c6e58c990eee238447a88e518ae10846b88156931b0fb421a8a6713192e4e5a4858c94cf0f74185899907da379c6c18dcb193205c43bb88e111ea2a7c3f08bf71796219c5198817194235224ccc99914cd2c3e19284f31a9e176c56ac5971b35299e1f68435141e03b47584a0f86522e4a4ccc0e51d612636189859d1a9d0f761f68435116a371c617898d01da0f724c6c3ed086a22d4190859d1a0a2ae42788c930a22257479143dd87da10d46178de707ba13cc3cd83330bb2176c2c885970ada11f423f898b985634fc495c75d138d0f7665783ed086a0f7408d892b02521ba44a28d831b96238c4728c4c92570fb421a8c2f116a371c19a86fd031e064400d81170c5e360a1eec3ed1272372c47283dc8b1301bc0b343dd87ba2b2c6118a9b159230a456a83ed086a30bc1758de70a8222d44b28dcb1932234c4718167066a1624791823b047215c42c885971942117422f8acf17ee2c3c5648c2916660f6c1ef83bb067e0d045808c0b17ae299c592888b000a11544c581c306da283a2c4c3351e4615c465082bb196e205c41886d687bb0fb421a8c2f05d6379c2a088b51b8e1fb414282810332065c0cd823b047208f44c68dcb11a631b447088e311ca16244b28d831932302c5bf8c2f047a08e41758f2907ba24ac4188ca113310f762f083410d160f747a3cb911e772d745894f298cca1a245c88b5d154605a46e0c149189b08bc36a8051189d24ae617819b1b823c047948b5d16f62e44344868b0d5218e43b48e81189a00c44958ca11c26266c1c0841c9e5330bc0cd82eb15be2a8c0b483351e4615c465082bd1256070c0e381f71cfe3a0431d4f238bb2107421084db1e4301241c04dc1972a308c58583da9a030f6c561ce9f153526361f68435185e379c2a082eb116a371c3f68281047a08e411d82850336065c0cc83a70b12302c5808ac311a6372a2c4c43514ce2c945d0800508aa1c3401881c300ba0da424484b90702263420e8943128a16244178613057a00f456d8bf7151126362b88ca1105e263415e849915b2305459b4c2f865a2e4e6a785910b2e324c6cd85da95871fb4140823b04720eea1f6c3ed1d6125fe2738d9c8fcf1a8c14e802b0bfd0fb656187e707da033407280ed0656112437e81931e6a063c4ae8caf1b06372c317803f11c6058c79d8b1e8fcf2b0c6f384f30f360ccc3f3897f12ce34142ec85a10b2615b423e847f1bb222d4794497f866613cc4b38f228fcf2b0c199879b09e6379c3f389671a9e2e8c2ed850f0b66155425284a71e411f9e56183330f36379c4b384f30bb61764287856d08ae11f423f85b31a7e36a44e343ed9586379c3f383ed066a25fc19043ed92ce1f9c4b28c2f195e379c2a087ed158630e4682895d1b06372c45a8c991dfa234c47183ed0bb215c42d085930ada11fc5c9887f1102340433d8dc10da21b5c0258f3a9b831d844988dc11e8e046c09f800f1e92308c58b8b730806101431d83ab0bc235b27a4cb0b17120f7c1ed868b0d120d041d585df1ada101458a8b1d18522f3c5b88b990c721a9c7804f4785c2064402081ec9b8324c465e87a705fe37040958a9b153237146118c2907520eac5658b1505022abc5ed4b938bb2168441d8841197a3ca21f6cd05187215043f684b1192627144dd85bd1df6144c44188811b920d0440b87b910de24c440a871707da046c095819109fa010445f43ed87da3c0469a8b9517261da46118c2917122bcc7974f4586ce0e42617c9650fce2b0c6f3897f089230bc6c18f431e8232ba7a1c193032202dc08b800702c53d063178ef7031e3cfe01f8162985f3cfc02a8ac312ca379c3f3897f1b0611242a087ed12ba32bc6e588b50c5e234c4718efd1dee063c08d8143013a3cec0078c2e9e7f2b0c4b28de70fce25fc6c184490a821fb40c98191016e046c0a18117001e25746578dcb116a326446988e31dfa3cec617c8831102205c41b883d10861c543998f290962324c2808c2f1e7b0d0477dcefb07bd) (q (ReplayFast.packedGroup 6 0x326c3bd84d110d23d5c51c8a9b153e2a741968c2317ee30545f38abb15ee2dd4108820f0ed60e4c1c886390332066c0cb81c503860d041bb8b2315d6186c60c8e6d17aa39621b9c8b505ba0ba41f083dd1e5229ac522832d196615043f6812701ca059c54d8a9f153a308c5fb8c1515962c2c5c48abb15b62dd414082850472065c5368cb106e62972536c4d10ed629b21b9c77b12020dca535c3e11dfe0f746508943121a2384472896b1c263dbc2558f7094b72c9c5948bed178229ac5d28f4c916b0b741ee8c97116a0f846e388b9116e01cc45288a912ba225c47a8c9705ba0ba41ee8f610ef61344196854101c228bc434812702ce2a6c54f8c2317ee2c2c55d8f550b3d21a66508f6f1c2639ac060851f07950b761f083dd14b625747c482dd10d223cc2eb8f7b9f0636742728f8a90d33bfc48688e11ef6166c6ce84e5148a176c7c2847d0cf634fc4d3886918f93dee2ec896b1c2613647b8c757134d0b7616e8f70962b2b5427f85910a92230a16ec2dd10623e241f080e50252296c1ee88971dfe22dc45c807314723e0c0b5857115362a6454e8c23185230545c48b1516ea3e344988403080a36bc72783ab06ca18143298c9919863dea7c6c5970b2213fc22e8f8b8aae176a7c4c95d14b60f7464b8dc711ea22947b48f87948a3e143fe87f1107e3c227c2c87f11063e0641c8c349ef718ec3e7876111053dce20e80c102b50b7652d83e107ba3dcc7bd8f8101ca3e0c2cd8ca11b3a049c22f84e50bb614946cd85570fda0bb4486816d11a62a6c6118acb17120a04142868b0d1208e411e8723002a0b727c1c8c30bb213bc27f88cf1dfe152a7c0cf7b07ba325c6e388f5114e29147b64f7f8a220f2a7becb1f1cde30d27bdca5b07c20f747b48f631dfe3dde51c8da3186a1e0c41b8c449ee70f745518d47116e175c65688e31c0329147b94b77909e269a551c3dd116e3d8a52dc95d15460f8470080e505e60f745bb8f7700e21dec7bc812902d22a6c54f8a99153a308c5fb8c29182a2c2c5c48abb15b62c5457b8b750c7618e448085df0bc218143048e230f9e21fc40b848b14b632b444787d511a62ffa52dc5e107ba1dec03883e101ca0bcc77f88a9117213441088393067a296c13c859f07b60e9c7b74f79908621fc44087290f4a1c4c3a8874f18fa23846294f7796ee2a8c1f08e0101ca0bcc1ee88b70bae32c465688d311c6239403784d11dfa3dcc6df8a9b153a308c60a8b0b15ee0e441c9836106823dbc2968f7586ce0d8c70e4f73908639344404b779c022ddc7b8c3dd1ec728bc6564ad58bb62b542ec4e4d98c618fc41b86d096ef0f8407282f307ba225c45c88b7193613443bd817115362a7c54e8c2317ee30545c48be715762bdc5ba876b0422083c1c883930c7618e40ca801308da1c8c0e281c306822c8c30d88311cda388c72689310f9e1e9c3eb8f6296472da45b68c1917822f545318b2315de222c002845506ee0eb44e589270cba2372551c95d07ba2a8c5228cac95470f743bc83e105e638045518a3901ca225c77f88b9116e229c64d84d11eae2a6c54f8a99153a308c5fb8c29182a2e2455d8b1515ee2dd43b58211041e0e4c31d8639002611b40e1834114b61f8c6e78ee294b715746b388c3154a2aa42b88ca1182e2fb40938bd316ce296c44589290c352a8e0728bd117962d745fb8aa316ee3d5c45c822b196232b447180710fc205a431c8d710236180c36a4e0185e60f841ee8c971b8e23d444b8f611ed224ec45c8c9500de134445488a70ef638042a080e11eda04a42c48a9b153e308c5fb8b0b15760f6c10783a7038a167c7b7cca108393db64218a7e9c0301bc179880510fe20e4421883f0e2a04a438b816f153e2a745fb8c1515762bdc5ba8211072618ec009846d034a0d0470085f296c32fb45b04f6b955e167a7b4c3dd1ecf28bc64b4a7f94fe21fa7b2c29d054a1a8c2a4866b04c93d8e7b188c3053e0a942c880b904c93d8e6cd85490b2e0f3a7b0cdc1192d3c4609481231e2219927afc0070016044c1524f5780de05c27a6c0050cb61c3277fc88d12193ace2a4826487c311041f08f531d6632e41ee8eff148a1bf277fceb307c20c746c58def197211041ee8f4d1e463d7c77f80991eae376e41d8dda9eaf21fc4408f5710293c8e0c88f2303253d7e03d8087027e0034078818e9e9b0c742ac81010326063c0a2813f003e007467e8f4d0a3a0a6a791c0fd027d0f8622083e11d660cbc7918b7c9eb703f40064a6181e204f40c7441597821dbc1f7cba50e190f864b28eb319720f74522833507ba32e46f78d8b111e225c6e184d11d6610547918441127629a464d8a450ef6229c45282eb0fda350c1f08f5b0ae216f42ca83ef0322064c06680f101fa00340188a6102850fbe2688a450ef60bac3f6862f079a0fbc06680fd190e00340188f5d14c339f464c8b9117122d746118ad3157e2dcc107876b042218ec0e2819b1d023a0c14088270a5e29827aec8430db13d6e4618e291c26151c41c89e49eb3126c27d84590b653d5e38987a4882b11042ac83290202176c461818f07de145c20a80c10799120667e829b09020d726e7c6890cae19546e74f55838a083a7a9c319050e13fc2a3859311853ace7598cb908820f747918b7d116b291419943ed87da13fc2a388b49d67362c44784411d66) (ReplayFast.packedGroup 6 0x9141f083dd02e606440c9811b019a02dc52e864d022e003c2de88f3195a31cc5038897114e22a44528c9b116e21a43bd8f431ef21f8c73685df11ea205c3688c7d0f8e314a2dec24502e6064c1f08021032202dc3268117004a001c52e83dd1dfe29ac7a18d47121a238447185bd119e38022dec67b127e31d426b85bd1b922ddc4b5464d94ba09140b98191032602dc066802107ba394c0a1895d195a3ba42ae88c31b3a165464d88b708ee11e4326877b0f9e201c6b882f7191d257612281730322064c72983e114ba012452f83dd009603ec05b80211dfe2574467890d11c22c842cd8d9d0b2a366c2ed8477148a2c4c40087f50c02318c3274b219186176470984a11b352c4e594829e95fb220c43f8af99072318a52fc67b08f6366c6ce84d70bb1297612281730322064c05b802107c20f745ba8af9022e003c79488f3195a225c52e8f431936297c2eb4a5d9e5232b444b88f315f20bac0b982450322064c066811b00420f740a488311936175c3bd8a5c95f30f745ba8173048a06440c98e5316260502571c7610ef2220a55fc069067e3bea20cc5d908320e9254fc281057636cc564493f8bb20e942518382874722e47b14173804209141f083dd00aa24fc1d188f3195a31cc5038897116e229c45488a50ef618bc434817301da3d0477b8f79031e1f8c08d8e6d0bbe178c47a8a5b902e31f44eb8c5291eb1f8c17580ed09a2219c6d38bc717a2308c5ae8b8915fa2afc54f868907221dac29d852b06ca296a0b9c77b1dd215744618d9d0b2a11dc23c864d0f9e27ec3fd8c7d04ca205c4038b2305ee05cc47a88668c9b0a7c7618e3a874724fc010824507c20f7477f8a6b15c60e8c467807b010e0034051864d16412bde46185d908e615b422d84fa9597065c142464d826e13442a087ed05d603b402a85d70c9a3bf477d88d3067e0d045228d6d110622041c8881710722bd457b8af9102a308c60a8bf70e2e2b2c5858ad915760a14140852d0ed608f4659870d03ee2e9415e8bc10b0a3c9a590c07b010e003409e818f017a2c821d1c95d074519ee2ed88c309c636721d1c02107c22b8c076824501260f7402a87ed127e354403c8e591cfa1dec5358eff04560e8c47085db0bb229142b8859b1b3a39fc40b887f18fa19ec4d34e7f826e39fc303892f1a6939fe73685df026e0bac7418e7f1c3d39666a38c4f827a313c05e818e95c7008449f83e11dfe09141ee8ae3119e3962736c68b144f289c31d4e599aa203bc0c780bf164632de6cd84d717cb166c2ec4ae3927e2b8c1ee4b238bb6230c14d84771b392b8e3268a4511062b7e44088010fea2a8e41f8714927f0154010824507c20f74551877b1e5232b444b893f01da0bac5ba862f1dee063c08d803f001a003c52f8f41106229765718d7110ce29745028ced11861cf42b88e2317222e245ae8c2315be2dcc65b82bd0c76070c7404a5f89a20bac076877b0292297c29285570a963cf477d845d067a12242cf8b09161630a46118be5156e2bd45b9876b041e0e440e18b230c3618e25bacf2918e52b8e3e787e314b924fe7948cad11e62a8c12283e107ba3ba42ae88c3093639643178ae309f624fc2c88477079622a41178173054a1fec5ba4e598aba35440428c7509c603bc28c82a1053620340de4d238a1e16cc22b856c99670bac1078211038a070c0cc819718fd3256691868897b3177c31d4b7591860a6c2c88264965321fc3e28264964f23cc2eb4a5b94b61152590c95d0c861b52589ca2f15c5297e52f85da95c73ba42ae8a5f9eb2230a47acbc718462e2406686890ca2015472980451ae21b52010c24507ba325c6e388f500420cbc7b4893b114a3e1a3f3cd1903211a860c9818f02763462010cdc7112e23d464b824507c20f7452f8f69117224ec2688c95114e229464d877b1ec20cd47b687e70d4200840c946a18a820bac09b80cd0d423bec79e887f067e205c41c883f0e2a1c5c54f8b5d16f62c4c57185711186384c6e489e4962724a44458bd3182e2d7c2f9863a953f2c4c56f8abf1e6d29fe5228c9694db2f4479d859e8fcf371c7b488a7192a22e452f82450206064c0c7862f007e1f9c0b1880b0d221fe44a08714804318bc0c7803f013a058c0108a7f107a1b1c3fe86a28fcf00fc3f38163001a0074010829d0d461f247b247e7818602fc35187e70e6e0a7252fc8f51b8e0f8449f8f6914bd297643f8883116b1d343d282dd8e22217a122c3e107ba0b7417488b501ca091419283330fc629747798a9b153e308c5fb8b89179628e45228cad140e22dc453877510ce20847714a5d916a0f8452e8a6b128623cc6568a5f915222944344a5d85ba0914199837394720f72122c3e1116a039416e82e907ba0dcc656889714ba049c53688b9127601bc268858915362a7c54e88b7114e308c5fb8c150ef62c2c5488abb15ee2dd41078211072618ec0e281c308da004c2cf83d1048a359c19c82791e9109165528aa9182e2fb452f8b2117b2001422a8245016929b61f08a5d024e0dcc6568897116a039416e82e907ba22dc45c8c9b0ef613442c48a3915362a7c54e832d18462fdc60a8b0b17122f9c55d8af716ea083c108876b07220e4c31c81c5038606640cb83410b3e2c8c13c8e230c3529761b98cad112e23cc1f088b501ca0b7417483dd127e22dc45488b9114a))))) (q (q (q (ReplayFast.packedGroup 6 0x27fe2ab854b13fe289422e4dd7865e299a6d0c9d9192530a60a1813d00192fae4998ba117d52c4e2a5855708ba266c2798d170f2a2c4c7144c238e3e0fba60ccca11a2e174a60bcda9109e31f260ac32503c2077c38a8d9b1e0e1172129c25308b9302e1528eb30539300665e8bec97ef20dc3338ddc97db220c085888097cf063c0c98143027a2f86043800c97bf063c0c9813d1aa12f7645188ca97ab1e5c43c4bd3997a22025e7c8bd111d0d1e1f7843d191a0d1c6bc410b907a1ff207cc0f902160032016c02d0bfd1e1e3c987870e292f062fa87930c9d1f9e19787e6976b19a46554bb38bb230f44614bb182aa39ac02886d8975b19ac1e54bab942e377a5d4c88d1d0527a622b89e8934322344d04a6f860e29ba0b2ca4302c92e9e1478dd6969f10bc7604aad969e2ab2574cb4f15d12c1e5a78b0687df2f041f74b8397822e0a5b6cbc116d92d8e5e08b62956b2f0455a4b8197da2e025b5cbed16d52b965f68ae496072fb45814aed97da2bb25d0cc0b1bd92cd66058b3488ab302c22a4b9f981636825b3cc0b18012d0660c8b4096673064599400598320012553cc19154d2cf660b8b3c96bb305c5b3449996ba126205acb5d016900f65ae803c80332d7400c4ad396ba2b4a547cbcf151d2a165e78a84971f2f3c5c74b99979e2e62568cbcf15a12a365fb8a8c95032fdc5404b25982a2c92548cc151521298e60a8a6291bb308c46e4895984622523dbcc230f6d1436611850c88e3308c2384a8b98462a2a59ccc2916711d2e614874a952f30a454b4a8998522a2253ccc2914f123765f388dc912b2f7c44a4b4397c22252445cbdd11152d065ea888a967b2f4c44547b797661eda59dcbb50f6d2ce65d887b68e972eac3a54b37975a1d2a393cba90e4d1c365d3870c966b2e843864b33973e1c32286cb410a192cc65a1850c89332cf424c4b2f96761262596cb3909312c9659b8498952f2ccc24c4a95966a1262238cb2d08e12a4e598847095232cbc2384455964a115205aca9701692a3e54a80b4951b2a4c05a4a8b952202d2544ca8f016900f6546803c950b2a2c01e4a81951200f253cca8500790066540801894c729e400c400594c600120b0c56f01e20c5c68c8f2282bf0584005815e9b4f0bdc6d34e839d0615724f4c71313d136de22b8db693431c4c4d04d338e2634ca6dcc7131b7129be1748a6e9c7324c471c4aa185da2a826ebc28b1bad317e3b08c5e94d70bdc5354f379f1a23d2726c6e31c993c460568f109a93109c6a44f0b8ea23c2a6ccc7af1b31312629c8c489d1f1dd47474ec188b63b025f1c43117c5107e093841e879f116c1e74d1d863234726ddc7791b7532d62c08cb499c311a46704f35949632a273ec3191cf92e9636f8ba496ef1b8c5bb4173885e05ca61dc42f18752c561928b1487db10a41f64939885224e2507c433141d3cc618a8f349c4f0c54798431f88720c7a5d7c439175d378e0ab8de290b710a442d4cf38f0233ca4d6c313135938562158e2689d713ac70a4e5580263952683ca551a0d3a560158e949c231d747084f2b8b3a108277ecaf711713aae2b780f31a313a361278e8790a63a32741cd9b0a92268c7098e291cff1f0c4f24e7d9186176c2c984fe9cdf05440064e5982a6003207bc0f71d0d202e0d587148ff3202c3fc87149c030a9415081a7049a00326a2c14d001932de10881950549326e33586d4813f259c04f4c8f8f721c5252fc33314be368c3f98c34989f1b5c368804b0c552f961b18390974b0ccc52f87fd0f0620f444049a1907e26847844a5f8666297a5c4c9d91c752dde58f8e6f18c52dd6397871492071dac481820e9653182402f8638964714ac7954b219cd603041e54ad5867a0e4a535c1c7103e0af2533cb0b11ea155c6ce4a5d83a20af233dc67b0aae152c6ce8c750bb1296e65b867a813f259404f48f5918617642a584fe8833070415e437389360a84152851908ee11720b9cad51876135c6cd409f87c20f741228021013e0ba4197833506521de43f180ed02e60dcc4798cad18e6281c44b88a5193622dc45388a910d239b42ef85e314ce296c07687e30ef2219c47a8bc70236308c36a8b891d550dce122809f1b820cd20b9c245013e0dcc19a409f82e6027c4ae8b0b083216f62ab854b08b9106612285bd03260f840108191016e05cc04f895d1616366c08b8023004e009400383dd1dfe29ac7a18d470832233c4868a5d11c61e4c3c3863f0da22c4e42487149617176c46184e51b3916f604f8173004209141f083dd012216f47bd495d89b22f9204fc173004209141f083dd12ba3ca4656809f116e2c4c7a18f7694bf3bb443f893d906e30d204fcf29195a225c01083e112ba03b40b9824507ba015403b808f1a320244051893d1062297c5858e6d0bbe178458981371262027a589c3e107ba3e347c14b0b9062015407687cf0fc61f5c77682290bb6176429285570a963e3422e81371262122469a859f0c1218145858cc318462dcc31d4a5f8eea3a3c3b3893f0f9e28143ff8e230bb6230c5c384b10ae23e3461481371a8924f649e8c4e927f1d843ba8880883313bc49f841894bb193c116861d03dd16f601083dd07c23bfc0b982450b7a023a4aec173048a0f747948ee90aba13fc46185190a36193451c88068c9b38ec504829e8b7b233c04841738042) (q (ReplayFast.packedGroup 6 0x52c737505f829a417a812c0b7204a34760038112852f366c14b8d1c9fc7019419f8fe302d542ae6ad8b2ca153428c79350a78f0e18fc3dd86d0a14b2f9482950a396c617c224cc36309311e8e39487a2a143366c2e844bb89760d8c4c48b24a13f31647b3509d89960e4a84dc87920821b5a84bc8790f1a32f433390970d453e9e43f8fa7110542663c088810eae1d646158d29090a271a565c0db1595425e2ff86d7000e00240ac509586623e1249ec33110fe24f44415093866230d4440501986624062848c0d504720a02492c92511b9423e1939018a11b0c54713908b90fe42263c58ddaa10f011c0064dc790820c6c6e34d4582a63512206c2e3081a0b827cac3211f2942161908c96a06316bc81850838b4240c2840c39107260d9c1a08c8ca0ff345479385e707dd41f60cb8d78a0f725dc7f350798b4e191a83bc8190fa6219a83ac57706c61012839c1db0b7941c67f38e28a0df093c649506d87560ff2835c31903b20b8a3e0c7c10f8e31f2834c96b0eae384a09ac13506ca1012833c4ff0ba9419619281a90aaa0a92831c24f0a45418612782a0a0bf09341704be180f62f8282ecb831919416e0a78c9aa0b33f540a981e505cd415e30f888ea0ab161c1b18ac0a0a70e4c1c8905186ca4002827c9750e2925e66648a2312f213b44e3504d914e223a825c6050ed218e2824c23b0b020aea823c7fd10da40f66d48e28965740f4595883f0ff941163038daea08732fc3fe883f0f022202820c667197940fe7c2887f110620fc3d2503d96562be444144c7867a131c1c9503b824a047c6bc456788ae159a81cc23b1bf940de4b5903593aa175a010c967004140ce3ca871493c327843e1845d133638a26efc2bd0386377a818c8531c512f9625d8be4a05f1484131502d8c061b42815c8530e2940a642682511e3e011c1724d73845a35cc0f75027909a3c7a812c0b702b9025e00d80969bdf37bc793492d925a3232811c1c1056940861d683da9fa70d041ef4f91902e0b8a6f7c3ab190500860108dee87db0ccc1f64f339a2a09ea794c7b105010ed600283b51c053af67e988c29d633ccc61a4eab950e366c6964c9790de21fa53fce9f162d00867588f910041072653981c91bf91bce0ca8c2a848b1a8c36885fb1dc1008664b8ebd14fe1bcc7948eb10042091419088470b4221fc4028af71d55407e5b185f2a03b2e7c6bb84549f7f3efc1ba4ee1907a3b8280dc2e905da0bcc40290198f32220a80bc3211656210441d87fd18c6220a80ac0a314e53a960ab8ea4977f2cd45df43c980160f2405b822f0842404e2518380a0231084024841ca01f0e441b08e6aa01b155427281a9090d402e17082e70a32098a628c1d50a62149c628500987260e441a08d6ca00f2304646843d048e320a802ccd3154a068a801c3f3071d400619f833d18fd3ffe2028ffd96362b6a7fdcfb31f7232027fcc4f10ba53fde4bb89b31992333a7fac0f71c013fce3038609191a0d041c9838f091a0dda7f8ce5507a93fbe55881d49f3313147cc4fed84720eb43314feb997600340d3823494ff29fc7584b9d973a198a7f4c3ab07a93f9e2d385ad08b93f967df83769fc70e4c7698a9c9fc302bc1404e01861e38027efc23519a21d4c0f74fdd86ee17cc5b18aee9fb715744614fd984c613f2428c1dd10a20b9a7ebc1d900193f5642588510e293f4e16a829e9fa313fc2e84fcf863223d473e8fcd8b3216f27e5c1bf000e05727e4cb6108793f1e127845c9f8b0b9c28c82e09f8738b47e0cae5069d340608f80d1075634040b64fbf800a2baa7dac1a908b924ee3028bfe90b31ee442c46f78cd61b5a010c0210dee3ed462c893b1ecf3d9c3fe8781108222027b3c88310fe20ec65e493b9ece24ea7deca831d2d3eee0eb837715da2aca7dcc0e715953ed67da8eb086230c440c74fb78a3a0f2a7daca3912753ece0cd87df05093ec60c9818f010e26a27d7c3310d413eb60978fab84720aea7d4c32b100a2c7c43f8fa7906e32f2395c6a30e5617fa03bc33100ee06427d2c19700d608427d1c3ab01aa0f6a7d0c32b100a21fa7cfc23919893e766ab8aa51caa0f7a7cdc4c91f3306641084163800e00240b1402192761bdc64b8a350041029e1d580a707b53e5e19f83de9f2b211c43f4f939bfa30444ca4ea3828e3a8a49dc93b1d623e465238c969f1f064c0c7813b1aa13bf619f83929277027c49d4eab8ffa20fc6e3c783110124ee37b8eb10b420c7453288c31d56325c6f78dc712763bf45d44f8d865a296a7c5c8791f1320fc7c3c8390e29217e1998f848e571c3c388872b10be21ea7c1cb8316093dee5398b850cc53de664985d29eef17d463187151ee320fc43c4e6980e239a27b6c88310fe1f0465e4f698092011c257495598ee345a33cc41b084222b44aa40c98842032421088f10cf21f1c3e0896a8da71874369874d0c9d3d9658e84009ec7247448b8c8c9ec332846d58f598b7a174a7a6c7df0fa61c32087c0070016043a7a4c0070016043c370814300f206427a0c0ff01e60032549c15506f639aa4b7c3ef180a3c9c4b7833d033213145498d5b07253c8e4ad859f1e0f3cec5fd4b138a96324c2ab8d9d1a2e1e245894ec193aa2f3a759c94d128e223a741c5db0bb2152c253845c9bdb0f641eb80d50a5631fa6efc2bb057a08e411d81c518fd) (ReplayFast.packedGroup 6 0x2552021c0bb008615742ab85bd0a4a0df42ce8deb093e076c25484ad1cde0384741842f14ee0b0c20d8e6b11d632445888d0d21993a0e0708303147a3d5c54d8d0d1d3e2fe423c8ccb19220b642124e6f8b3a10cc18e85d89bd7010c2de80bb0a96167451e8a4f1926266c2578ccf06fe223a620ca4f0f2902ee021855d0b7a152c05d88471bb620ec6f58e6f188228dc3c64e6f864216740a2843309fa2ae4131849d018a106a620c0bb108e28dc021855d06fa038405d884119da0c844418deb108e21bc48f883b0b7a29dc2a5859d192630e475c895b17f60234620816b0466046c32586a51fb137ae05d883b1bb6211c02185bd093e12b451b8cbd03cf25d44e340bb86fa010c2de832114ee15742ce80bb0382127c0f381db095a2ae4676843310fa21fc070806f05fe1d847ab8a9d1a1a34dc7698e0517f20824107819b09a21e5c6668cbd0c721e9c5d686031bd6055c17287c912b6244436d4deba0960fbc168caef1fe502ee02185bd064229dc2ae85570a96167417382e30296098c3f987cb10fa0b4405d4a77885e2a1a168c157123e010c2ae837d028a038408d8deb058340ac0b540bb864216742118d211a16103c74140438b3a29dc19080bb0582010c73782e6808729dc85d8042858329dc02190bb001202ec16082d114ee0c842ce804305ce0b8c2078a37201f108c66c902e81770b041688a77064216742ea842f0086127c05d8007001242ec62384fb03da384422c871304c60b942078a372061311e0ee821f03cb33b443e40bb94ee010c85d8a77064216742ea849f05a20b04217804308660df40f2800b029610b417284ff018a01bc17f81ed0ea621f44018f0f017634342128bf908f324444ad41e5893e00340a881d903ca0b9427d8ced08b211e4131840d8f9638ea168ca77064216742ea8043058210cc217837d100e403c206824d188e0a94831849f05a221f443f875303da347434c506394ee201c190859d058210bc02185d5201e10341269063001a054485d82e6a0c729dc40383210b3a0b042178433008617548078c47054a1034128810920c642ee51b8846a0c70b9c43e887f02ae1bfc6314c47881a0944126824f100e11dc27d84a1093e311c0da8ddb0e2a0b9c43e887f02ae103c3bf90310dfe26ac47c89e6988f311c0068e3b02a2238417389e7108d10364038ed905420a7c71d84770046238427d81bd08b6127c38889e7108e1032807c59d09fe093c14f81a7042a39bc27e4a77949e010a38fc11506b200ba380cad317f5102608d816a880f0d6c24343c78e3e084205dc361216e03841e383130baa127485e40438582167405d84090086101c85d90cf0baa324c26d852105bd101e02182c10176101c1b0842f08661674867806f06fa1c0407082ff147a0c842ea84b114ed1c0618985d520c6324a205c4ab11621d5c4ab4043858202ec205842f08661674867806f06fa43444b58e1320d2108c4268855095622c438a900f07021f3c40688090e521cc4018805100860384620870115362a743278c9d1c0a412c64a50d193aa22a4447500f945238ec429904e9d4b3b6471d4e65864221bc1724e498dfe30fe437887c878f03841898c3e81770f1c2ce90cf058210cc217837d201e02ec2e78c9313b6276428f85211c92399418582ff1a06201c150890b0d31399661f902b1ead3926488891f02ae10925d6c91312b51c0e24a80371cc90b2e1078935092a00dc72440bb878e1674867900f058210bc219807306fa17541748313064203847448777153a358c6868e0517962fe431d86390bba28f44ec89d713aa256c4888bad10ce1f3c3f188cd132e38a41658855084a1c0c67883cb01761a8a5d6c9110c06205c35681571d4a109436d87051759433e27983190ba9403e2ce82c1085e403c865c8cd129e265c70950c193663fdc85fcc771c25403e2ce837d058210bc80789c10baa42ee51e8320a01f38ec4668a3d111a242c40143c7858210cc217837d0b3a32ac80785d51926136c27989bb078e276c667852311be093c85e842505fe055c7ab90b9923e40ae6868bf912b5403e655859d0642403c51e89d4a01f32ac51e894f12d60b2c4728424882f213481542c18b3a42e486582c121823de480782cb217e147c20b8a3d12d5403e2ce90c11ff2432c18c837d21760c4c07082e921723d5c54e8ed30ba612c4037900f147a253a863c4d1218d43367448266858316741608f792183430486542c1a1960b0428e8c791e5529de53b8f56a197167446150c988363adc79550c780de0c2c3bc81712187083c69b8a9ca17b033407080e5049e203c22e8477054942ee2ce90c29f6f002c45f4475818a3eda1bec59d0ab610a4861837d0852167485e90bb08363cac45683610ab6174c7a8849d0702001c005847508b23f44088890487173b4c19d838a9fa30d7467e44758ab611747e88475019a33f285dc4290ab616741de90baa18b038c48250c3863a230a7e8cf791fa2230c17490b789a201bc85b839086fb42f42ce842911f6223c1be88a31cd542f6214855b0b3a42f485d50c1949e0c8285ec4290ab616741de90bd06420b0485fc523147a276285ec55b118542ee85d8f789fa30c647e850bb949e42e619088c2a16f2bec6868170a16b1f3c44150b3838a070c72450b18f7619da857c0730c7542b6394879e9cdf))) (q (ReplayFast.packedGroup 6 0x8ca241c4831301470e3e48264a383031476140cf81c6038401080cf149624127f2c6090c0e3f927c3cceb1f0e34828dfc99b230946f62b8857f129210728ddc88d119946de48891b7129d46e62ba85791c5946de4188ebaa36b07bc11847d98fb21fac1f751b3897a132479351b183860af28d7ce1915b546b641686051a6946ae6db8714a353302415a51a7960638b28cacaeb06e9033e07180e1120a033c8ca48e79336348471488e718ed467e8be816e819f038c0108a43019d2cae3778b2aa2f3290c010408b8bee022c327509786a22ba44454c3d8ed60fba067c0e3004228c406740db8f2e1bbc19984f31dda1ff43f89098819f45e406d80e1019e038c0669097108620e461e919f025200841768e2f1a1a2fe44cf84291942174c2a390cb2337233444689e4987b00842588c3d09e6324c0378d2b153a34347698bf907260cec4cf91a2a12f425c8cf5183a30633aa84bd19b00420bb47178073153a34347698bf9212e12c461e8c9307220e4c280833b23460d941b18c831af238b44ad83451ec5468e21483bd19f9425e8d182ed0042466c7178d0d17f2256c4cf89110dbe425c3fe89a11199469659e8d6d15c2462a8d1c4291942174c506899b2343253c714519f91fa32aa8cec69710f9466e08d8129024e460436f89391942411c84d5195804223f48ca8904a3330db4460519787fa101446b83b8a32b290c5e751939c422fea8c8c02112462e9229fc52f0a7e3c9a8c7c5290a663c9a8c6c8fd179d124e15d8493056d462e1c8838f08c60d428c4d0691b4336842ea51879b5213cc3c489c712ee36748348e2913aa27643ac8cab08ba41fc25751858a9e11728c1c8e719554606094812712a5431607090c4a2ff219c13782b6a2fb34348bdcbf9133d075615d849303a945e607180e122f138ce44f803b1c651a3636d868d0db145e60108a4912093fbe202840306c60d9486d83b51fde0ad20d0cca10852230a0cfc285050208f411c823b087a06840cf8e2d1ada45de2c284049beb1c8c00a8df4a2eb1334265879aa2e724544ad4c23991a2304716823b224e0aec13d8827105a308a8b8c31b22df211c43e516d929e2334865907f111a2764735841d02760f2a83fc8a91199159e22d85669277181c49d4899847641fa3a2c74511322ffa8b5c8231042254a87fc30f05ca0b9c12890fe8e3f002438f43119ca60c42723c98d050105360a68e46a1c3084c8705169906e1fd443d46cf90de0c6c44046cb8d961b3c17084a505c932de2928cb69d8f111c7635167859a0a6a542c1c300ba0d940988a84a2cb112418e8190a2c73e8c591824aa2c30c548b0887b0fea1c528b0c315100221ea8acc7f504a245628afc3311ae545763e387c1144a269a8adcd8b111d3b3676686d8a2b30c5414e51578fc61f3c8958313054945560038e53034e0c8c14e51538c3e32b28a8c1a70012001c68c8e5306463f7c152829b08b61efc1324e1f80c2387a4b8c53d190a25c28a7cf272002320c07583dea29b019406f8170a29701bc873513d9186176c24d913ca29312e47aa5147888e296a8a2c5d5035236726c3c0af0a16361a8a1c34107b1450643387190d153a0e0918e82a27f2c0c1dd513d8a2e16ca89dc5e30c75204e3dc8812a06302cc81851398c36178431b513784760ad289ac0e30e1a44ce3298688955b2ab45398239050209f429d81a2a24f08ec89342ab84fa0aac1045131847a0fba897d049033207dc15b82bd047a161447b5087846a08cc05b8023210d01ee0c8818f00f6394a896cbe71ca601ec0a18190a2571f843f1855ca25308f421e474b8c0a071c3a54d4f8652353a495c4f30bb630ac11a8041221212940f7847f1255449e2958280a24b0cbc891c4f30bb1448609b8e96a22b0a0488a8284a1cf049c0b750ad902242b25bec44116f94396703859d01e243942e890e70529447e6f78deca23b3acc58950738baa41cc1734fff9ffe0af288dc1c1095d4466485866d11be1b5288bcbfb12b5441e6f99106a22b119468a5113949216f2888ca3d1b390a5666882330e5e11f401181bf0529443e65085d8a21b37bc09b89230801442e21f85db0aa64422647ceed191e2202884c5db0bb2143c252845c92af22944ab4c8f8eb2323a883cbef12b544166e9895a9e0f03b44cf8f0707bd440e2ed85d50b6610ca4c3c7670c0a261c3a55101801a097c0ec50ff83ba1c5287ec9c70eba1c543df87c510f943ee4e390f9914a233287bc79b00421bf48778e9111021ee440a50f5971e2fe2879ca4b1d231e6c7758e91110143c64018eea83bf095412b81dea1df1bf444150ed947e43ae41c887ca1d3228c4664e078856381a7adc0f11eb5439e0ec82cd001a03f40c450e5828a381c27e80f101fa3f5a871ccd104661cbc3c48714a1c30a6c0ed8dcc9bdf0ea46f750df8c0a1ad286ec1ab0f2a08d20efc00d03be117286dc50b015e31fa86cc1010aca0a8286bc57b026e0aea86ac81f0ec6219a869c81b07dd43465688b58928331f44768940a19b295419850bd91360e4c1c7848d0076186c4918376a1771ea438e870ca0c71bd4595903fa07e32fa818c8db0cca3e0c1dd4ff394761e6a7ecc6e918893a0e08e8d789bd73a4c1704a779c2641a44d346c190921b0442787f90e2a17ec351437d91fa223a161cca1085e174a05dcc191292) (q (ReplayFast.packedGroup 6 0x181c3028717191a24ec55a8f2d0f6a07523eec6e311011726527809e89cb13bc3e787df0fba15742ea85711b3a06a473d829f197608dc8118e4a85f7244420e42f996da320c2f186370c761d9c30d42ed813e10bc277910f085e28c479b422385d20bb417c85c92396088c0b942f38a4a3242111c2ed05f2088c2ae85c923960bcc58a8a310869088e2e491cb05f20bb417982fb044636143cd422385e60bb479781a905f2139422b845904460ba469f82350e261a941328f1a9e5f17248e582f905d23b2c79785d4a4531b7c43d4f2f85f20bcc27985c923960bb46c2cb15146e10d24d5c265053525f64be900c8b930be417482fb05e63cbc17685c9186a1fd47c282231b0a48a417d82f905e60ba417685c9186a1fd47c2878f0f36008491889d713561a64832523185f60bcc2e4922f94861e6a914cf2f02520bec17c82f305d20bb42e48c350fea3e143cd8761044614942ac855d1b3612244ae91790dfe039421a914700e605ac54d8a9d1d3e3814480859e9e5f0bec17c82f305d20bb42e48c350fea3e143cd86e91e5e47b6521855c9e5f0bcc2e482fb05f20ba41768c350fea3e143748f2f02e6049c5d2831f01ca1e6c3c1883923da2fec046816b00aa13bc2ea8d9d0b3606a48328e7b1a3a3f7a8f6c95b14862444833c9d7144a31f44d3901b911a242a797c2ed05f20bec17985c9186a1fd41748f850dd21e6c797895b148624445338cd91942367422683e920c93cbe17d82f905e60ba417685c9186a1fd41118073174a20e43b08bfb17e6023470286390c06406c797918102d603948f6855904ae419a797cf2f12d5406e17d82ed05e6172461a87f505f232846ce812720ca03340b54f2f8f961f1c8f684090db5361637f809e8b930be417482fb05e60bb46c284ff0a922c2c2e48223096201cc916901b0f9e20148fd873d245204a437f843516fa03940b58a9b153a32747698f2ea453406c17d82ed05e60be46c282e9245a201c2798a430dd1406e17c82e905f60bcc1768d8509fe1524916922310fa210c41f871503560a9411182f9013e1bfc34c4d858b920ba417d82ed05f2488c11182f31ae61a947af901b100206ac6c28c0aa037366c9118715107e21f48d588069ebf17542ca8d9d04ca06a478dcd850535172617482fb05e60bb417c8a5b09de0e846b9422385f20bb417982fb05d21e6411192291ae613bc17c922905d20bec17982ed0f32088c6b984ff0a922c2c279922d18c2488c2e4844d1e3647ec38a81ab07d20a9278dc2e9245d35ce9118235035206ac0d391c51b3a3c6a2e4c2e905f60bb417c82f30f3248a491182231942172411a85d5035206ac0d391c51b35172617d82f9013e48a417983ed20360bb458a82e90f32488c11185c909e648bc8fd871503563d7c6b9522f907e21f45218806a45b2b7c776501b85f6406a914c2f905e6027c914922b946e13ca80dc6ef203548a617d82f92396027c17682e905e6088c3cc823503523b2c2ea8a310ab94896371883d0c3a2f744ac8c52a39b1804327422385f2027c11182fb05da4734912422385f6088c179879905d220fc913c64b1101489632582fb05e61e6417c8eeca3db033407291eca3f71fd4913422385e601fc17d879905f20bb417491fb0aba201c73d81a90356088c38a85d521d6472c76551fb85da0bec17482f3244a47ea913c8010e2948963cc8a3124461c54400864b211d488e3fa90eaa44306542a08284a43f1a1c344871d0be141160399044a43b0da453c5213867e178c53149278bc6177c74b83ef124d472e8f5809f23d628ec578ca351bcd297625f85ba905f472c52e9213105e0aec15e82390e821d245784a5da396484c4178a5ca4373c9c6468345898a0d141c95139990629cc6468b6f22710ee628587b5077124b6292859e924f249c49652198fd2066c13e5217a4263c9a90acdf50d15484e1f787e90bbe1a2a908c5e10d0d48268f59209195d483e3b8863aa41b130429885baa4170fbc5ecc77117b148268f592079476027a902c6e91efb0c9c7be4a89848e2a22124c2b50a160922901cc831609480629d8e02a3ff14ec1ef51fda3d6290404f51fb85f2027a8fcc7cf0d1220128fbc233046a06ac0d3871503c200328fac8df121147ce1968b76a3e3202c6b951ef835608d2124c2b504920af28f6c559054147ae51b8027804e477c5fd808d05e6452c87380711b0147a61358208976f236c34386890e3a2cd45db87eea3cf17c434251e5902e20c436f887ea3c7066c0cc88f6a3c324d431c8b4116d2186a8efc92112b5009e0938921004e0bb406791daa3bb23e465551dba05605b28ecc457036234fa013ca31004d474e2538956804f28f4193879b100e21f48e98837107a1c540d58d53147e15748e880270549475e06680e50aca0a928e9ca3d064e201c3cd887d05ba475c51f91d2a3af28f451f8327100e1e6c43e87c51dd613cc2ae85db05421a641f486ff23ab11346c051d389e615742ed88071dd61c543ac90e30742192c22686ff12090b7638782dca3a3201c7758b770dbe20dc41e8715035617f46a951cf947a28dc518879b100e21f28e6ca31100d09264148248a0af23e482b51cb847a20a415d4f83891a125410343b991b60ee47c1866493c3278467b51c98a3a031413251c5837a1c5461a91c4a38f2a0c5cd51c583c6) (ReplayFast.packedGroup 6 0x458439a87bf10291b261ca807100e6137422e825d186a1b2403880731e5d0e560388073108a0e542778f2f94a213d21cacf2f00e20c6c02a839504693cbe422886f00e20c6c3cd8f2f03b6087c22e8a51148630ca797c2e31fce28ec6a5484580e21b243c188450f35396618d84ef1a96378e22385d8908b008443786e900e20c6c0b28c448d931ba403886ce872b0154038851d10de0c6c1ca8fd919da21f4038831b10de3c6c10b82e314a2352a1cac07110de0c6c1ca879b042e1b24171439580aa01c428e822510de0c6c11981db03b211741ca8715108a21ec3dd8f38908b21bc374884510fa1ef435eca3112d50e56437831b0d790896437807106360154112851d072a30d438a82350d7b1cd443e439580aa01c403982250d7a378c18d8711072a09743df87c908ba076c6688233037e1e6c015802302ca258636f86a2872b015403882251bc621bc18d839504660b8c3cd86c9945e3f9a1cac71100aa01c403982250d7a378c18d81db08ba1b2411a81bf00e601c418d8055046a00a40ec81db072a228c1c183a512c221bc42282e50d861b3a422ca4b0b251b26038879b1146232449b46bd8a3a21bc18d91fb1e0a094472c81db03b2117436485a9042e0944437831b108a3fac35e814d0a361f3272cccd120be0b840d38e589e0b30d48f787148d93145428787cd0d920b926f1c05500e2089428e886f063633b478281db08ba3c6c6f18c329e3735ac43e4de380e20c6c4378055044a378a782c071188e015418d822504661e6c4378de38a3a29447ec4c4790de0c6c6a58a5f10a31b0c173451d863607743c18232844b21bc039807100aa137427784f508ba14743618851188e08943674c47863608b461a825d05c628ec2d34851843e1b3a28ec86f00e20c6c7e2821f042a01c403984ef09ea0c6c02a851d045916a68fd829e8a3b21bc523842d8636311a1cac86f00e20c6c039805502ae378c2d4885105ce0b940ed81d908ba10b428e825d001a30d438a81af046a252c21083950849378e0ab886f00e20c6c039805509d23c146f182e704663fcc2ce4f0590de055c03881dd03b23c1403881dd00e613a418d80551e3608d478881b10cde1c5278dc07102ae21bc18d879b186a1f24172859d147616ba788c235046606b47eb4f059296379436d4ed58b520b9c17281db1f8d3aee3d587b504f939c6111812300ae05a26f0ce1319423dbc73580c111de0f2a671c81719c5073e1ec83db08d20d3a0d1c1a30666027c52781ce989f32941ef4b079e2219942f7905c93b71f8c482495d87762c1c44541cf839e068c19982ed947a027a0e7c1cf0e26068c199809f09de088c4ae89d713b60b0c7798d631a1a2f2c5fc8de112ee38ec3e787b905da1d843ce8867189e20847594de19b3a3c6c648c9d712d6384c3e28997133611746f0852293b7073c4ae89d7034617042de899b18f2384a4aec1a315560cca088c007001604420e7c1a30666027c51e837503460ccc04f84ef039e10bc1618a490177328405d41cf8446068c199809f1de634345fc81cf14920dd427782ed12ee25d46ce871511ce36a422e8bcf13b63482176c9c7133636a45e78d810b7a275471d880911be238c382899f0dae1b440258de4839f088c0d18333013e3bcc6868bf91ac62f2c54c8db315363274093837505da29240e743758f1240ca176c1a30666027c52482231de634345fc89751daa1c520e7c817013e13bc4e3899b1b52285c5118bcf1b021c5446987170b7a174c71d83a10f9e1cd440490d504621a2c4ad81c103de178c2f0891d056e00c480341a389de088c1769209063e068c0e7809f1de62a646b18d0d1b6635546f98bcb17f232441ba8e711daa1c548ec895d1b3a271c2ea899b2225257638a84ef1d761ce44ae83a104693b564cf884e9d773c1438a4e71933e21221bac817013e482409384ef04461d843ce87890f2a219c38a8a490f9e1e9c3e1884912461aec75d86090c0e18141ba85bd09cb175476a8e3a86eb139459a8b7f16662bac27784890b3639c41ba85d5056e10042ae912b1fd932469048127044632443ce87890f2a1c545558a6713ae3cbc2df85bd2047266c6904f2f813e313c78dc8df179d313e4eb8761044631f44cb89b51c761f3c3dd880910ce1c144108c4e9b7336140f74c9189de2aac53383a1179e08cc0e08c910ae236742cd82bd12ee20844e388df11c636146d481ee9b0b013c02386da9923175447385bc9557292404f41cf85da48240d18223024e0c7c277879b1de62a6c54c8d0d18d632746d98bf9155621f43e781cf1922347c91091fa99231e6c277870f1b7236a458583a11e2a271c2428234839f13bc5338447039e256a555c4ef03460bb4904883f10721c54421879b04463bcc8ec8d9d0bb245f422349ff8f3633b439a8d1e83470bb49048223063e13bc7798a9b18d63a7c64e89ff0042111c8a38cb10cf617642a087ed1b3a0f7c142868b0df2117c0098723069e2aac0d149ff84460bb40939209063e3bcc54c8db31536327463585c909de290c64889112322248c42181cf10fa30d43c19066839f248c6d88843123a245c8c889110f9e201c67689ff224e1a2c344873d0baa178c2ef85e11b3a3d8c44588c108be0fbc5568e2d039e3cb2648c2ed044640ac77941d5844643ac43e8817107e1aec75d87150c12)))) (q (q (ReplayFast.packedGroup 6 0xe44e3849b1a22191c655845d08ee1e84401887910fa1bd436f86990d2a1cec4478715114e1d7c16286c903d20a8c00582648f4323fc01c46af8a6200e401086af138e344471d8a5510051abe47c80390042223c4518c7d14aa101a2ffc9d5128e384a298c0390bfe287c4e384b10f42191c6348021120a23e44478cab112e228c03a8e291c26205c3e189fb14aa210c42382f50a621abc2bd899f164334ec2dd46af804232ac52a888f114622a403a82f5112e14c459086f5197e2174678916d02ee05fc21286a3074e0f2c2ee80a319de16ec5a98b5116aa2d5c74f8db31c0a2fd41ed83d70c6e256c073833d0d5e377a677c5790aea33bc57a8afb1d3e2de41eb86370c124002677c39307220d0419f833d1fca38b431b88c11c0a2fcc8b94b218252113c6cf857b15e72c8420e453185ea00842db85270a6a14c442e812902de2a6454e8d0d1b663b4c5fc82bd0722267c859485d86561bd482147a1943e276470988a31d3517fe01c80210bfe275c360ca55197917fe47c8c7719dd101e41c8cbc807323e450f8039195616f42cd8bcf13fa101a2f2c5811e4d101e01090e91c250b1e19e8d5c807300e4163438786c612e46af9148858f3c6c6554039911e22f43b0888f143e32ac4e288a3114e3f1c7eb89c913ae32f41ba82c70e1e1cf43a690831c5215c46508d9d120a117c01082f700ea00e43468821124604dc69a8609070e256c5fd8bf317f2364c7108a831c0a2f348a482bb080618ec43387ad1bde179c6c34387826e117c1c3800f1bbe0e3e710810997f6267a01cc45f05ee223c44b86c1021200e41c3c1bb080d00e60cd811b00420bdc03a80070012003c0b181590dc21b44328803906820e1c1b281c304122adc55d8e9f1ab62c6c1c883fd09720f441e9859e870f0bdc3ef819b070e29cc641888b1ec60eb470d895a870f0eac06a8239151a2b3c13e415f86ca070c0af838e8073066c03a8ff316f62fec31c863b12b6179448b8f6311162db453a861b217a00e40afcafb157a0822084c80f02be00240d981091d9d057e08d845f004201d42ff835b15e6057c2438abb185206548a48209042238bc0e18a9d070e38142f3863a8d83046c22f802105ee01d43d081950d8206cc2ff8af315764524104821103860e1c19f815f185238bc06e8a9b153a343474f8ed317f23faa0afc80f02be31540818ee902f21a8a1c3c11b1bde0e1c4cf892310b90e1e08d8c291c5e2a6c54c8a9d1d3e355470283fd0c7238cc1c380d107b12bce6b18bf521ce267c61446c1823601d40dd80070012003c0b181590d821b8470c86d10c7219447b4836315e53da66ad838f0682400a3d0c11b08be01d4243833b06b6001c004800f004a058c0ac82650dc21b4432887a1101e1b046ad8e1907260e3c31c84b915e70d947198def1a2a035454647a195e60a8a163ccab143e223c4518fd713ae0dd403a8cbd13923f1c45388a9138a1d8401088090f42241438b872f058e38a42b885a11942367417b845f090e0cec1ad8009001e009413282a31fe62fec4cf868d02362bce3608ca31ab60e4c1c784b91fd91b0617b8abb15b645246ef8a6b10360fbc79383a90a5608ec59842c7804201d44eb8fc7102e28742ea85d305d21b0422e8489095e070416381eb001600c47b483cb084a11341948af306820cfc19e8d1520062b6c15c82b70b0204b4800500380422fd470c895b0c76407c7b14af3889a0ca4174807520062bcc6aec4c51f3235741c9500381ce065c1048ab715763a7c5fa8d5b1fd70f64801895a95e70ba440b8feb15e6219a360c2e9102e008422f848706760d6c004800f004a0f2c7f5886715e610cc02184250672215c36386c095e70ba403a844d063a0ca47f98b7b17f618e44ad8ded071e2bd45798afb1d3e36cc55e9149223e00e4098820904d60ada6f6c36306ca0fec1f983f91bda377c56e8b109fe7364c79d8d2f22920e3c7f6c365223d3fae174881700ea2f445e5808d1c4234bc5fa838f12b63fac49183fb07f2113442a8ddf06513fae2198425023638ba7ebcc7d1c761d344044fc793b216547094f1b943e008463289c7192646ec4ec8595217d287e4cb8e9a8d93008451f8a551e36133c258833710fa1b244e38a1f142e288c6774f1b804229545258803060201c40678021149604a40b48a9d1a6e2a646d98a9b18d60cdc5288a3f20863ce46cf85750af23f1c36490ed10fa205c41f87150e2e3c6c3b48fd7040e0aa413d4fd7833207dc7939131056d3f1e3b08cbd041e08443d381c723c53ce629a89049e5f275c65e4f1b8422065434a873a8d930cdc43e8839107e1c540678071060204a40b48a9d1a6e2a646d9881712ea1dec2458a510d920082422c84720e11b2603880e306020cdc094887d02d2205c41f8a9b15322a7438a8c9d1b6634dc38b89750ef6133c7cd8fa50ed6377c2ba8f271bfa44d43eb83ee872b22a41d2422580e20c6c0398055044a0e5436484ef1a9639647828f390e2209743df87c908ba076c1198cd10f3606fc015802312c2059451b8cd88d930e54437807106360154364851d108a3cbc6768a511e353ce6782851d063630d438a8235046606bc0ed910104b21172782c51d063609447824f2f80aa01c41ca86c91496211628e886f063600843748c45108a30d43df887e908b147418d823510f6) (q (ReplayFast.packedGroup 6 0x1b847a086211bba1c447ea8bf71d9a00841cb8bdd071d0e5e029808b0dc23d043108ecd11be099a029c78709f21a7c3c386e1012213e42fa87150c3a17dc0458021031606341978ecf0d2200340f08053072e112c4a58bc08d231b84045809103160cc46ff878709f217d438a861d004219ac36a838f11be2f7413344f9873a022c04886e10042193c3108f41031a1a8c6338ecf11c624221cec0910dc21b143c3839d1e821a74310864e873b1b143c3808b01221b840108dff03160634197833106463b3c348869b0da6193c40487150c42187c39a890911c2237c47286d710b20e74017800d0196098428c845908b607bc118839f09f21fde4dd8e12873b0d64465839c8d8b022c04886e10cce1ee43fb86d71bba18847a0818d1d9e47d4010408b8dc230a407f85f70d8a022c3c386670d461ee463c90a68d8b30a42fb80ff0dc2008430e86c50d461ff4524880886b336041ac845709da46d25e0cbc10db21b5476687150eb23a6a767c021087e1b840828091219a062a74dc021176a19ac006862100a622a44654e1d99a23f7c25483a49c37205c4108d879d6631f26afc9d90c8d33c64a78e12915b27dc63e45b393f2384a256c431011e06221c7ca5501b724ac2198449088a10fc279832f01b616cc1c7879d06ea33c425691bb13ae357c2ea85bd133612bc7098d21115a0fc442444ad86ea1e743b084f3237612b46afcd9d12ee242c01c44ad8382275c2ea85250b7a157424484ad05e2384c6908911102e21244ad813707e22fec5fc88971c422f348bf8f2299e324ac2248a3d0b65280e4df8e3a871f036c4958449088a13cc197838f04663bbc61580911406155c2ae81bf144325d487d4a039256111422484f3065e0e3c11980910b66036c2ea8a3d0c4f36744bb91bb0b4733e44e3438f8b66036c4958433089213cc19785a305e20e3c50185bd0c4e175422c89772206271c50c8e3a94070cbc27980db095a12944e38a010ba9189e2de845d0baa28f42ca438f8382189c2de85d5071e44442de85d508b225dc88189c71b52288c5108db911c633e21c7c5bd0baa15c44108137071e0af2313c4ad094a271c50185d48b4716cc06d892b089213cc197855d0baa168c731875d138e25dc88845a389e60cbc06d855d0baa12948a8892b089210fc313845d0b46146461482a102f606040778e53020647dc02791188c4f0cbc0d4906502f608d22d1c4f3065e036c2ae85d50b6624ac21f845d1b3a146428d85a3054205ec0778e53020647dc31387cc8b6724ac06d8445089216cc19787570dea10fc60ad1bb12151d5e3cd84f31d223bb444088070ffe33b43ab8ef1131725dc4e345b38f3613cc19780910df63a4411940db8b66305467884f30f3a0cbc04882331abe35dc3ae84ad03de011c0058007125610fc4c586fb01b6045c0c54d77938e1ce478a466391b60eac3314c1592561114224843f237624224c5c79b125613cc19791fb1106061c0c08cfb21ba3c5460a84ad03dd16ce495844909e60cbc22b85b30baa11fc23e8a490f36262a6afc4f3065e1e7404882348b67115c22c892b0866112419785b31abe061c5248d7693cb0dd422c8715237636a463b89e5138e31f42428759185535de279879b1dda220441f87b923b21c526afc92b08921114279832f19e21e6c67d82350362121464789c721f21bea678c92b13072924224492b89e60cbc4c18cf1013e44942ed847d12563576524879a930744946ce809f130634f651e879a9a7704dc35c4983a24a3b2c279832f0bb6143c6ce85b3094e442449589c70e72260c7788ee899e3115c22c84f3065e299c2de910299df1da41f74c9f87be3d1c3454c05835606a47f390fe96b30d8c1b38f9294db25cc1f78c04926f15e470e471b9aee35ea308c01508da224c7e145b589e20b0c21780ba83a704dc178882101da1f8c0e9857b0b02027c4918d3b1be61ae432986110e360a145678c6b171a2f1c8a041d399e20bc43f180ed16b2208409b8a9f047208ec0e98365200229b41ef8e9f16a616d20e9cb590fc603b441082f1026e2a7c11e823b126e074c64f828515922b3c6aa8ca3080a24bc2cf4c9f85e2208407687e30e371c6c3918c9e96b329b404f87e301da20841788137153e08f411d83630d9224dc5a98b5116b231ac6d98bcd050a0af4433871b03a529b63f180ed10420bc409b8a9f047208f411d892314da0d8c2028b17163a31ac64e8add050a1a2c15e872319dd29b64918d3b1aaa04d48008f068c2304dc178882101da1f8c2c2857b013e248c69d8df30d7634f439f861114da219a69ec70d1bfa0cf47834d3b97de267a678c13705e2208415e8adb1b662fd45a8899f0b6b0bc42da809e83a704dc178882101da1f8c1548cef080a24bc491809f03a60d041ef8e9f16a616d62da85ba83a72304445843d03a61d046fe88671a7a2972677c2f101da1f8c58b8b1d18d63a7c5e6828510ce1d040fb8f9c943f1f448994937875a19d48e383fc8ceb195449486b88c4f238c447890b0cea189c49b81430dda3b323d0c5770b76123420246c9896615dc2dd46c187aa414420046af8dce1b5c08d8e97122e24747b1888b170637f4332836320d91a5611d88f68a6301c47878e2b0c710b168b9893a83d32e0c332403991f233e401c80210d5e275c36085310d5e28744ec89d711f2) (ReplayFast.packedGroup 6 0x288c4cd8f5882ff007442788490e2a25d437087e310aa036c17b88170d8e1e1455f89851446266c0bf89970eca22844854a8582622a141b28f64914303b4424884f0e2a1c5c42a881711a6238c47286d50c0618841c0842504022b245678c6b171a328c345868916462cb434888a10b0a12e40e28363152922866fe8f271c5a1c3432d8c830bde23047ba891d11411a4602e813103860d9453c420181da449c59c8b910d161a241008691165f14ec55ec199050908062c284b9038a0d8c3e98b2f1ab62af456e8a8504020af415c812d047a29cc6628069040d1a466fe88d10d22080259cc0ed224e3cec7108d2f165a12646fe8c1f0e1a08044e8823d0d1609f45c3912f167204c446844998b0a12e40e2849884032d94386823d04fa065c101820118ae17c2596c33d23fd23466fe8e2d0e1a3aec32d907c8fa7161425c81c506c62cb20bfc849109e1c544ba801d102e215406d86e10d8e1e1455f899b0b7a288c07687e305ee219c5e38bd1179631ac74f8c9d1c422fd434586890bba194436a86030c42187c468873512c20e0465580ed130a036c46988e5084a26ec2e985d502fe256c3e9852301961174006845f090e003c19d8bc107b11f4e0769127046e097c140827d014614ec0cb87d322862f061fb83f51bbd2afe7e38a819926271a4b0c9d5111d234607689750e76065414285251c7620de4ea890a8d8f04f436346e18652398c2ae8e3b143a3682363c07505ee1f8c07682c710ce39b45e38bd1179617846358c9d1b262fd470c91270d1245244ad86391bfa235444d888a8c4701d4268876b00a747841c8401d8042007452a80528217188c3af40538216001c029801d18f21b843638836915f25dc01c4837804228f452788370072313c4bb87151b3a20f6427903c906f2124389866713ae1b4463e88af0c551b1e00e86699492008209ec7750eee036a085c021003a29246148053004200743348c9b147a008442788490e2a234462740d5909e21248278038803b1b8406a880506562a0406a801d17ba28ec5e0401d81aa201419586e1192e03540818c790dc20074614813d0d9a1b1c085413d8dc203547d0401d81aa2014195810318f21b840c58837027a1b5c36c8961008a007400648378dc203541958103031631e44028ee1106e20f44b0872f17d92586152829d0a26470a41ec6d512c201142fd800c906f20f477086e101aa0cac081818b031e20143348c7900a60084005862f0cd606ac36a82a50c5620dc1f3493d8ee2066c108444b8ed23b6a06ac0d5089624265258020906f2234484444b8dc20cd45df917901ab014c01086690dc2035419a88d1177d03563708c79100603540108a3f14a20916421909a81ab19a4029893d00ea132c40188370896008408d8c290292091400789050a6a03542dd8b5116aa3554769839320120d0448b8e96927b0cc437090f114a2008241bc6e1060224f2225cf39120a19a40108abf00a61b8441b811b18520524122800f08962f7c26580750b762d4c5a88b551d3e35547698f3d07b60e441f98e9697bf0cc40418192906f1b8463c883700422944010880317bd2afe0108abf14a2008463c80ff18522afc52588030dc220dc5efccbd147e335a55fc6e118f203fc6148837157d19a63708669088a3a6c6ff833517be2fdc7a48f409d3719a4370810306522fda6ffc021149e37fa726c4a3095638a26ffcbcf0042292447c48c9911a23225efc6e1020a10ec5ef4de59bde3efc1fe4245828e15ec0a4410b848a042c3684d61947e0082334c021147e19a241bc667106e1b5a64dcc790dc204f436b86d91d420032334c8ff0cd2050c0298c67193637943a78cd69937210c63c86e100421b443338cd714a232f2633c0210def292c401466991fe210c3708c790dae19a48268f5c827b31e4370813d0ded313e4ba803898030e3c18b4bf7888a2f7a5eec8050652040c370855d16f22c7c349872f1dc12f063708fa8977f300441b87f110fd2de6401887e806b00ec01a840495f713cc8714abf8dc2008419a8c01148628dc546c8031503210c43f4a7586ee298e53a888a91970e441c9836708da004c84b4859977e20ca404c23d11ed09c65bc8bf884df364c5fd426b84d609bc138859f14c62c32369c53b1e4d1a4e19482a484c3032c130851908b60e04212468d9b3a25aa31ec1c31ac1014e63c86e10042014c369863d10121a4c5da88e30316223c30f868d0c9e293c438439d838e0e72073c0e7157d202602986d30dc231e431e80210dae1b54310861f1e82223c0c586a311f2292443647d39eea24747b188c11116320c71681c9150a12e42c28b2e8f470cfc0738c4f1f7118f631e868f0da91b4e63c86e117c2190c64d439d9bde3454641812d01aa0e72105c269041513e6527802080a731e43708c29010e03fc029866911f200842fb86a3149213e2362c61d0da11a7e02e8a8089f31ff4726861d0c9d014e61485f701fe021c63c80530dc20084655888f0c3e193c27c8667149e318a34ec3ef1ec51a6e0cc820a8d232a1457d44f98da21a8c726874d0f450e7615b8a8d15b50e5e58d83fe831b37f460f408b847a1f4c14040538dc20084048808b073a014c333839703160634351832f1d9e17dc27c88df1296112c13344f99d9a1b5c310861f0f8a003444788e501950e5e029808b0cce))) (q (ReplayFast.packedGroup 6 0xb744ec45a786621e6c681813f03b23f14116886b1bb61ce471d84a38a42146c27e443b8052295427943eb9a4200ae4cb86ae805300a406d802b14aa29ea18bc9d513ae2764655888f0e2a117483f88a703c6330450e84ae83bf2294357402b83be1e6c1988cfb046a00ac877873521ed00ae198879b19f600a406d90f30052036c51f83830052036c37d91bb14961e6c67d833100561d743ac8c77138e22b443e402b86621e6c11a81df03ca20e438a81af07d62282014c383062e00a43cd8cfb03b23d6c251843b005646ec37d402b911a1e6c67d81d9062e08d428e8e09031618b409f802b2376193a251c4430dfa064a21dc029062e1e6c11a8cfb03b23d6c28e843b09461bd42d3813f031228fc21f45a78f360c5c0d78ddb120e0792251c3171462340a21dc0290f3633ec28e8317108e442c43e888119da292c37e43eb914a223a014c31703be00a409f83eb094623aa1f5c3eb087628f465c443b94660fae014813f062e10ec1f58f10887700a409f831708763344251c1d9001a0fae07883eb031110ee1ba884d042e0b9c17087cb0f7e11f424285a1149a38ea1f3c3750e2a0f360d8823484a73f9c22e851305c900a612983e70051094e7a98a5504a50d5e3f289da84a703f418b844312ca064a014c0fd1c0e0c5c12984430312064c7a98a41079a33f44af915b06ae00a44cb8fe719a20b6471443cd80123b144af8d8b22b60f344cb85a71c25094e07e831704a6062452a85d11a960b5c1c7c1ad19a1094e52a843e83bf0c8c1c78443087e077c0d3823514aa1e6a0efc38f07ce040421d832321ba1e6c67d82350352077c150880723f61d746ac41df846a06a40ef91f7238a094a21dc38f07d710fc52a8442871f0c8c080818907d604fc61489a901b60e3c02382330ec21e243cd843b094629342b244a390420bf4150823721ae36cc5e2886714aa3b4221dca4d1cc50e3e1f5832302020624006838f017e06a42af829a87d70c8c0808189034e08d4668879b07d61594526855887d7069c191915122cd0e3e1918101032606241c1813f001a036c060835d19fa15945258964870732bc45e80db219a128c1c180f1001a13d4047843b071e1e6c1f58232871f0e3c45e43eb809a0faa475ccd104661e540df48bd8706128c078800d09ea023c21d831703b20a54119879b14aa3412251c4a311d622f458d48eb865e0c7a251c383011e10ec5c48189027e28fc06d438392c213d4047843b000e0d541ca83a50706116c22b84ab094612a44758add171330041984add9a7a3bba475c08f09ea10ec1aa8bcf072a03f456e831f19a2438c0d389dd0ad223ac7094add86460cbc472856999fa15a4357496195ba0cc452a896095bb13d44b0808f08762b740c489a906aa0e5458dca4b0d5d2b7627a808f087603c407e800d06f60fae1f583a492c313d4047843b12560cbc87248c792563b9a450c79b0662271c11a897712ea06fa41bc3350bb51f4e18188668e4f177c3b8819b0e4d1abe47d888e8d3f1bac19a868d9f4e368c3f98cbc840338ec470890a82ff36ac2de403d82fe295401e89771b3a04f201ec03d0dc229540bf803d106e266c6d489850dce00742ff87e301da3acc4b5868d0ae2168467c8ca108be036c17b88d311c61b4436b860f0c06046c614800f1b021a7c17b87e30e161c2440d8ddf15ae36cc6358bc50402219a34fc6af11421a243328b7f170a11545cf81c906c61a7c3e948a197222e1c79d84990d22400488f46af8dce1b5c08d801d01da1f8c11c83ab0d5e02d45c886888d5f007407687e305ee183c37386d702360eac4638239000630a400788a107fa1abc1b18341228637b4588881f15a2486446848a18472000c17b8b17163a2c6c6358add0fa62282463c23900060bdc1cb8403162e2c746358a8b15ba228690c8a6b11a10e5e2c28363072e1f4a41bceb3106d17fe73185fe906f31f4370c9d5195500f60bf803d12ee228409eceb31c52375467c403d8dc2295401e8eb3157d00f64cd85bd007a04f43bb85a1219d00f64cb8961003a05fc41b86e101da1f8c48588df119a234c6ea868d088a16d42b885a108be375c178803d17222e2c64e8ad31c0a2f1c5f8886721aa256c40d891d152a231c019805f00d62da45b78a73166608e490c4a958bc2177c34e403d8fc603b4178860f0d161a242f085df0bc600f40e28a9517122fe44ad891d11162ba41a783d907560fdc5398d9900be369a5c4c2f115ba2f344338d99047204b415a4a9596223a7c5e68bf110ce43544ad881b0d39183e5918ca5224d00f66fe8cd311162b8448e834f12b62fc45fd8e9f223e04c402f81c30c1e0dbc01e46e193721b824dfc9d91a411b8600e817f0dc1228652a8d9c906f05fc41b897712ea3acc3e68e291b3a3f9c4df810a8f9b25d44bb8da9132e266c38a8e63111e238c4fa845d04ae1f32085ceb31c5231f466589d513ae27642d8888f0e2a12940854837803a05fc41b88a10dc1289e5138682914336a44cd87151cc633544eb8e3a906f20343708997133633544b08e3a8dc320dc6c3417f94aa05fa2a8c55117111b1e50b899b0bff335471d417f9092213c38a897510aa205c00e80db0dc217fc36387851d661b9c0bf8c290d9a021c2fc864e8bff2124427871512ea13c4222867b1142271c68d8bcf13aa17fc2e08e3a9143) (q (ReplayFast.packedGroup 6 0x21f46ed8847036228c472c4dbf8b7a21f416d85d49b4f13bc28e8ced1b4e31845218d809b6f00240ae4da789de0ccc11a87351bb622026b2c59d085e13bc55c473990de152c19085931186376c3ff8847107635948678969008604ac226890507d2267c39c8bfb05fe038c7424d658a960c842c988c31aca211a6b9cddb0ffe21bc423883b0aba1ce46b9845b0b26093c461829f035606d439788830d3225a41f48181008640947db81129ae715746ed87ff108e20ec4f38d731b1725ec6a54d739bb61ffc41d88470aba279c39688831ab2230c6498d65946e25a239cc2a1054a093c39c89e79c7623844f34d598aba34f618985d496cb166422d831903b60b8c3df8aac960f02347334aad85c60b9c05f82628d9b219c40b8a4f2045173e11180e1224e0a142e78a9b1d3e0f7c596833f2009173e111909101c20a148938f0f02da45340398059200a2ab48008b2d16ca327c58885f1171e22144438b070d11147e8938281050a08f48f144ab86663cda0f8c1f106420cd428f89c7114a0f74357888f11be23e447282010b9a16f42e0899b095647ac20e451f86660cd4038832d0642033c25885cf09e2172c64985c51c76147c4ec83dd23963a2454e8d0d1da62fe41c8895b05f70d8417d41f19b020c841968335019e0ccc1ee82e900de07c401c81711a1a2fe44ad8911157e265c4cd86af0b7a08020f8c335066601bc1ee8321065a033c17491cb02e234345fc895b1222247c8ee86e319ba2f5439d88bb19561abc47282010b9a17040f884210d9a193a674cd9d107228a266ecee112a31b8c43c494d929a472c4a84ccb853e39ec0624ca59092413a1e9c3d30d15326e32a8688903b20743b2886694f3359469040618c12018453c4c979cba20b441383ee989b11046264c8f9b52211263cc6e90d9d30ce6d5845c88d70c5443e82e504a232f208cc27d03360a0423588f6822b04540048118924f1784493426b867e09aa130c00b04c1307e1818ffa918b033c46242ab85d60aaa583c129160d24b6496855893c325dc4f04c01a1323baa1f1c45b07c52fde1898ebc97db0bac6ef4bab94322eaa2d3c0070b4d2f9e036921297bf0ccc6b949798e2645723cac79512f12f761998c8e978b1bbc7bb44a394aa128a393c7e90e4d2f06193922c85e30c3c76a408b85e2022a411c8231c352efe38791d897131d3c72d4add8446452a565c0e323ad2a8e2bd91bc951b46dc4a549e9904647924c3c82b130d12ee2c384ba92c3200c831495f85fe2b2a495c31b1bd523ae11190e6879322341e448e9885e3d82463c3031f6522f61118ef2915b033c72048a18e2636da435c2231b7d08a652882288f131b7c5464569864230ca2a7c32d2445151e2a391a28953321c84343c38dce44b21dcc6f5213d0e0e37d9018852f1c3c82c429185220a5a1b9c6ef202d0d7636f8bbe864710c47c742558dce2f9a113cd1106e50596522816483c702bc1dc4185818e470a0b0c51f238103162908ec28123178431d402994f602445248091005205840c3822714aa231a048c02902c205d40c28187044e3464078808307061e6c048832303c6231c12a83c3018a0afc22e81db09fa3bc425381e684ab0afc7e882550a9e271c1ae88a50ad10afe4bb828783be271a0f1c1610052089c0488185030e292c143409182c21bac0148175030a061c0488383044e3464078808301b6078c51f8a4b0f3600ac4e3897512ee0c5c7c38ef1094a09541e1845c84ab28047e841e38f3609540f181a9057e292c2b24385902e21f215fc2a11fa247ec40383c313d2117212ac0c504aa06a41458fd084ab031412a82370f3630ac0e08789070a39ec6e684a50952106c4cf813717f638842bd82be870b200414890fd070a33f23c4c79b102e20c443e91fb1002201c3ae89e51e29078e615829b053a37340f191fa86470c8c68c80f1010604fc12690e118560b840d58dda82c30584866822902c11d6642388808ce71e6c44045178caa1a1a0b0c43f12560582114ca550f3619ca113c02909e608a411385170886061c339ca551dd6341c440451789e60e0c01480831a32191c27683c301e23f442a78a4b14f510ee09f84fc87c70f8c75b8420820b10748088997070100a653d802909e6292c082425791be0fc20f0c42b06623ebc71b8190820b10ec198879b0052191c27684f309620e0c2a7810504ae22040f2887d0df61bd4375870f0e261cf44038a3f13b236a466e8c7d1f0e33a47f385190a2e1d640f08789001e3f440068179019623a43394789826e248c88b82ef1c422a0c5ad8fef0a6616ea3acc70f045a33040df88a7000e18a212bc02908760cc43cd84f309c2095c0038789045a1d640f78a3f108d1e2612b843b06621e6c01484f3035e128e68384a28bfb247c49185d193b233d2251d0ed147e2a8a12bc0290c8e153c21d83310bfa085412b81ab12ea1ffc2e88e3b027e128a12bc0290bfa0414323854f08760cc427984ed037e201c150837304ae148438a8a3f19d517f6014843b06621e6c279822d0eb23a4467686fb0bfa1bd2082c02908760cc43cd84ed020203f47ad85a7020a07922d3c70f03c206fc1164105805213cc08086470876153c07e8f5b0b4e0414198879b0ba208b43ac8e9119da1bec2fec5fd1aa643b438a45d1866213b432381bf0e6a1ce47758e3b0dd6) (ReplayFast.packedGroup 6 0x349c6e38c610d4a098c0d441b192d231120d7cd4b0aae39f418c802f09fe0774676887f1bfe25a2065c02f09fe0c64839402f8632164c45581b1035e032c01785690a9613bc39c842d05cd00be01780cb035e06c475b88ab0b26116c22c8319042a13cc3cd90cf1c6e144c5068e6501c2092c11a861517ba0e8210aca2f019706c4455859308b6116418c884704a60b9c17290cf0a42316a017c1b11156164c22d84590632448c017884704a62c2a017c1af03623adc45585930a02116c22c831911863d4c2ec85250a26144407084b109de399417284fd102e376c0e081d904360854864812b04ba0b343f681150d1228c434586510bba032c00685f9005e01cc19d8efa859b24c4095802106e601cc82285871e4509760708b911716023479d84bb02d60f7c7d18059200109661de83e2843f234c1dd41af843e22ac0d788470b260964517912484b306bc10f88ab108e28c4224424b88b611644ab8d76843f22ac0d788470a96262473e8a37089106be0d888ab0b260c6417382e503ba097438a8deb0632164c0d882e51156097412c8d19186a092c17381dd0d7a1c540ec800d035e144c75b8e7d10fa220421f84330e6206043758541005e0cec78341b1915606c412e851305a630d410f83191cfa05e4440424b8dfa1df210fc8ab0362097461a82cd05a6144c12c85211d6e164c22c83190baa21f4277821f07da092c7278ced1c0e108c6238e410b4d092e455821f0b260c640d8825d186a0b4c43e85211006386c1be421f8b260c640d885130baa13bc867821f1cfa290c72d421f83620b4c455825d186a0c6443e85131cfa0b3412c8eb708b231e421a8e4102ba08b40038735037d06c60d8821f0a2a116c2de83190b2622ac74982e31c7e1e6a0d8c8ab063206c416c824a8d7b1ff437a887a85b3376c16c8ebc849706c410f88ab0b260c64171824b110205e42ec424b88b616f428a85931c7e13ca0d8c45b043e16f4506852502363adc45585930a02116418c80e10d9e376c83582e303ba1c543d3887d11021f3c3fe81b118f2185472c8c6100e605ac54d8c6b1d3e32741ed86890496393c11a41b191560c643678ddb1102164c17181dd10fa1ff43e787150f4e41ac22d821f141a3adc07085bd0a4a140422c8e4f0bb206c454d8c6b1d3e32741ed8689049608d46df81571a8a1134044424b91b602cc0ca81bf050600241258ac516062e041dd815d0cc906c62c983190236116c2de8a0d1c9e176445588811d6e038428a845902d601544f181b1089a103c35e4e4f82ca13ca4f1c6ff04491b3e22d821f0a2a16f4455859313c621bc63c86cf0d861af24f1c8ab0b260c644f18e4f0e6a30ac11a82d91b7e2202727c8ab0b260c6443e888305b236fc11949e388b6087c2de88ab09e6278c39a8a2f22e1278e22d821f09e616f428a85930632278c1718e3f945e316a4f1c4f308b6087c5068eb701c222ac2c98319108e0b6451b86150459087e45585930632087c6ed884710de3a4c16c8ebd0baa433c27789e3045a38fc51b86149c7f00fc75b88ab01c2038c1f683730d4a05724f1c8ab043e211c18c8ddb1d260b6475e85930baa13bc39c90cf096239f443787171076205c08d8eb7035e1cd444189e3001a00c40a88931146e0084630844101c601cc7f18e4f1c7e36ba75ec139027e34640d7822c843f22ac2c9831905c63af410f4ec38d4a390210fc5d5043e21f275ec59306320b8c0ee88ab19da1ff475e8165219d3af645585930632230c0bc85d5043e22024f1c0c113c53ade455859308b60c646cd824f1d6e26b417281dd23f616a41508215042e12a275bcddb108206ac2d44ea1914a269a4c4c59313113a6e52480429b8328f401049898a96433a2c3c3631312161c8558be493c7278c29148ab8b263704748854b11553a465248dc09baf055c4a28f2a9b8337044b38fce970f37cc5c34c818ca6195c64047f983ba1fe46eb49e391c2278a455ca4f219d0df64b58d2111560df238fc911124225aa2fcc021035e17e438f4e5b889a010a720c03f02b938de38781dd1de1386e7a98e0994621102703c55b1ea6110421f922b1bfd169e2d3815c9bff1ce46ff8a370f3537fe199888110fa33b440188070fe6077428e8eef1bfe36c46a286a5201537fe37f864a9bd71e3c3ff887c8e730ccc6ed883b1d261ffc441873909fe362e4f38d8b0ba92f761998a310086113455c8fcd0bb518566df8055066600846f581db043608745ee8de30bb217543be8099086a14942de8817108e04ac498816b1b5e393c54d8a990cae3a7c6aa852d0a7a2abc7b58615229d37ae6df8dc706660b8c6ed88471d26220c6768735185628bc2794dbf866636fc6308deb05c613f44238e931bfe13bc6f14dff807e1a9404d815d1dde10d42798a2f1f9d37ae6df8333043625a42ec4dbf866636fc17184fd108e3a4c01f8deb09de0e842ec4deb946e13cc777809b0c9536fe19981dd03b6086c10e8dbf0bb2175450685bd089a37ac03f814b05ca28c44234deb8dfe1ff46f54deda4060eea6dfc095043a0ccc27781db03ba1bfc3fe8dbf1bd728c48b843cd8e2a30d41e64d6589de0ccc1198cd11d2630d43cd878f1aca377c2ea82e305ce11f412d8fca9bbf28dc2d04dd783b607646cd8ff49b4f244449085a1084506c619984ef0466076c6d38dbf046a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c2d08319005e13fc10b85d5108e020c063887d16ca283404a82cd08ba11f461581dd121e1ff205cc2330a3a02e40ed814b08ba0f3412d883b05c902e61198f1101710a363e787ed2451085e7488094836324ec31b40c7859a025452180c6835f019c00b863a818f0b346ae809481070b3404a8a3105ae0b640d78307059a020c04a802f06320a340ed821708ba366c86780c70f0e1e4c128884d05360df4089802512f9031e16c8319005e025404182cd060e06bc16b828d03b6366c8678217036211740ec81dd215a1e7c7008e790e5a031c08942d785b206bc166809506321fe4146ca490425086e00b821a85170b5c166421b81ba0f7a109ce931e3e30d20d8cc350f0609442d441af859a02540d78319005e13fc0d8830701060a2c0ee81db03b21fe4109845d1b364284146821b001239ec399900d06b60e6a10dc3070106086c0068e01003e0b6a1bec24d053602dc172428d8e2a094478c829b21fe02dc10d428b863200bc27f81b1059a025461581ab007e29246ed403f98560b9c17184a9007e0a2c1468e00860f156418c802f09fe0b642ea42db8e66403216cc2cd0b420b5e5188094859f2dac30d42cd8042020c04a816507b90a464d29082843b30d443e4125824a016c0b541b1846a08cc0d480b983b61172041c02f09fe0c6405c808308921762041c1b10172020c10e8029012a00bc27f8319149228c42ec85d50eb215b40c3847d046906c610e80950f3602e401784ff0632260c2ec40b9812a398418c802f09fe352c0d885a1012a28c405c41bfa3a6271a0d7ca310b41020e01784ff0632020c6a581a90aaa06bc7258d1901de3a2a0d7c1d9059e394c14d4083843a00bc27f8319035e020c0ee81db03b2117472981a9053609441268d1907cd020e10e802f09fe0c640418cd1037e2bea0d7c02f09fe0c641488d9a8107020c0d78d18843b0254521821c852b3ac444141b1827234640d8421d805e13fc18c8449059a16846a582950dfa15bc05c8c87036102e66a5802f09fe112441b847d0dfa15bc18c91650fce02e410e892b1855087616d821d11010b36224802f09fe2f5a148c291174e076c8aa843a852b28cc04a42259ade458a056c0ad1cad06fe0d38251087506be126843a81971c4c80540c7804a403204ac1af005e13fc18c8fcf018e08946ac85d5060e16f42ab855b03b6038416b87111de21d8404a87e30196205c3e2886709fa2f4408d8e84819706bc01784ff044a356404a87e31f9e031c18c85d50ab603842de81db0a4a0c1c06582e3023608dc723816c812b06bc16b8713005e13fc18c82250baa155c6ac85bd03b61c4477882cd0f3e3f3c0638a050ab600840218e5b012a0a5466881bf000e00242fb82d901960b8c0ae87c90dba1a8a16cc7c51096057427e42d7859a3f3c063802f09fe08946ac83190baa156c07085bd03b614940d78aad05ae44ac27c42d7902e0c1c16987610e9a219c38a8bd10e5e0234668805502e10b4e6158233032a0154142898d02e10b367e780c7005e13fc1128d59063217542ad80e10b7a076c29281af060e0b341ba90e3185601540ca817107422a6c72d8c6b00421f8c14242cd863200bc27f82250baa16f40ed855b0aae14946ac8fcf018e06bc3888ef10ec2097414182cd0042396c63242cd81c20c1c3f18a3d088e3ae40b88a9b1ac631ac5e5828110ce08dc7c8428393362134690425d8f961f0c171424b947a0f72112c1af1f9e168451e89668437006c0894215825605aa063c02f09fe39bc0d78319087e112410d8d590baa14942de855703b608541258aad10a6089442a8715188230ac1198eef032a1cdc0c38d1902f610ec11b80c70d461f8c07682830e02267a125c215063200bc27f821b0baa16f422484451cde275c4268d2112d6032c4d1899b028e25641f84215842a1122112cd1b18561cd4778421b8892168410aca3d035d06c616b838f027d06be18c81af0362376c10d822502f208542d080ca844b06bc01784ff063223d47e68836842b00bc27f81af1cde0c640d88ddb04361bac37e89230dea1bec222843f02f206040c380cb0a3a267c2b88d4b0b7e33b438a8bf117f62fbc5f9845f20ca21f43d38e9f193a2a0c076879b164604d410a81c1130e12ec64a8f270fd20fba10accd105c2121420641b1835e00bc27f83190e221e3c3ff91711106362c2de859903b623d40c38cfa835f00bc27f8319035e376c41d884710de3a4c3ff88831ae6362c2de855b0b32076c47a82331dde36fc131800b0362396c12541b1805e13fc18c81af1d26376c41d88470ffe362c2de81db046616641d088f4835f0c6401784ff036217540d78c6f088e08540d78319005e13fc637887d19da0e8428e421b9b8e311210acddf0f3506c618c81af18de10bc2238deb005e13fc2de855d0aae16fc0ed90c51de2032c1718aad0f32046c05f87cb1976369c6b28225058106be01784ff063206bc2d08a671ab2175406585bd0ab628140ed8e5b1f0a0b8c4b180bf201d06be18c8deb005e13fc10a81af0b7a15742ab855b0b32076c55688f505c61c4c12d8e5b1fb210d47e5821a835f085401784ff0632175473e8d4b0b3a06bc6ff821b035a06c428e8dc7007e092e04d8c608437349c6158cd11fb23b0c3cc4215805e13fc18c80cb1a96155c73e81af05c237fc0d887130a3a) (q (ReplayFast.packedGroup 6 0x1392146c325005e366c8a28d3e851700bc1768014818f22bc6ce4095805e2aac00a40839cd6030420e4015805e00540d180cf0106472c7c683a1005e00540d180cf0106472c19984ef019a0c7c072880520ca36742ea855d228e48bc5ef4083805e00540d180cf066605ca00ac333002a1e64041809510861f7204ac02f018e02540e8ca43013d0256063809501060ccc00a8b2b005e299c4568d0d17f2074427f85c309b2276404f899f129e0fb480d8a76842f0ccc42f81e99102075641f8cec83a300bc1998083012a22b46868bf9153236cc54d8e9f18d6033c094822303a2027c65083ed0baa45cc4ad8b2d0a4a16f448d8fd307b612244608c230a0e38b20e8c02f012a22b46868bf9018e00540e8899f0bad074644689591959031e04a8333010600543cc802f09e6031c3ab8c61195622b46868bf9133e06b665089491a2e1752063c4f3005e0254067808306660054595879904461fb40638235032a360c4568a9b1a1a31ac5fc8285133e15041f640c78f320ccc0638839244d031e2798333165600bc325885f180227fc40a4095810600543cc8bc1018e0254279864b17bd031e00a87990106153c1998b2b005e299c403855d10fa20fc38a81ab1cf60a9403f83e91a3a47c204ac01501061e645e08a4318c1020e0178015013e020c04a8a311b610256017891f205622b2041c01501061bbc402908e810700bc00a91cb013e0ccc5bb891f02520fb411180e523b50056017809f010600bc00a91cb066602540948a31146e473c2ae84f30f363b842ea8bbf1d95025601782231c5e34345fc8a991b66020c00a833312b628445098a31146e473c15e84f30f360704777891f23a1020e0178015239601cc11180cf010612ac1f6843502e234345fc8095018e2e940a5c91f12b5031e0678073044605c46868bf9175a2a747028a991b662a6c64e8e9f2396256c5088a1312320aec417823b04722c1464683bb2285025601780152396020c25583ed086a04a460a8ba48107005451882cc802b01cc199802f044606b40518095019e0754041802116fa1fb42a0817115362a646358e9f193a449c6a682850a7a1a2c14580150e4635ec0e890050246183490e408383aa00bc04a80cf035a028c0398333044605c454d8a991a1a31ac64e8db317f20b5c4218ba5018e020c0a5828d14861be409385710d12256c279821711aa3d8c11e81e885af01cc0178223012a033c0b88d0d17f22a747028a9b1d3e31ac0ea82d907da096e2a083df07b63f4c19f831883ab02540ea825a812b06b43528333005e088c16b8ca1018e2c5421a81291c5e34345fc8095100e0e6c42f409592b62444521809505b50b5e0d686a505ae052c12d920514860b6e2798bde85af01cc01782d711d506b60398333005e088c0d6812906fa0e3c403885f02de34345fc82db073715745338ca1086a175437f869909fe13cc1528a090aa10e3e1be802f035a04a41998223059a38bc6868bf9133e32844ad8911148613cc2ea8ba911990df601781ad025201cc11180cf02d22a6c54e8d0d18d63a7c7028bf905b20fb465081d50a820f7c1ed833f06820e9c18c8943086a1084808815a863315046a6917312b6246c59e8ba116be2c0418c912721220eea18cc7ed0fd624ec2f9863683ab0b64650802f025201cc11180cf02d234345fc833314ce10d40ea8c3508f233620eac2d90666299c21a8307107220fc0ea4307910221f437f880283ab0b641f6802f025201cc11180cf02d234345fc833314ce10d48b98ca1153a28ac7698a991b661c5467687171bd6217c40b86ff189e131c0ea85d5096213fc4ad894f072614044ec8fc712360d0471d8985118225b44d88e2d0ece44a424941d585b20fb4017812900e6088c06781691a1a2fe41998a67086a45cc54c8df31b662a6c74f8c6b0a4a16f47e9848903aa246c59e88c118462a94716823b0a0e3fc413d42db933e027a10ec9d704390b66017812900e6088c067816905af34345fc899f059b027c017428b80422df429e9214835b01cc199802f0446210c5d280c7024e23ac54d8a991a1a31ac64e8db317f2020c2b885951b3a13fc0a5887d11022efc3e786e904b6290c4f2895b0e26153c68f80cf035a1be410b868b001a3d8c11c85e30062320a12dc3331086052c44086e910fa1f3c0418d9d08be165427f857100e600bc06388eb153a3b4c54c8db3153632746358127174a088c6768627100e1cf45f280cf042e08ec11e9216842f0ad413e81c10de5052e0418d9d0b3615c4039802f018e23ac6868bf9153a38147698a991b662e94421833304461d8461a8783215e02443d385e30c72052c5338fd913ae33b42de844d1c7612141f486af054a256c44b8917152a46943a4874304720ae20a5cba500e600bc06388eb153a38143cd8761215e177c61a87a71da62f9454d8c6b0666290c9028b7d0fda15042e74083818e210c0a5879b186a1e0c10b8a430dd2351c041896a842f210c199802f14ce3f6466c844d129a1aba0a5c073005e031c4758d0d17f2210c199887d11021ba40a58a43140a175427f89d90e3e256a0a5c33309e6448c47385d5089a2832063c843066600bc650895319ca38a404f809510fa1ef45d58a4309e636a44ff8714812b1e6c61a8a4319b1020e5d288430666297c42f8f7d11021ca43de8814805f) (ReplayFast.packedGroup 6 0x2403a8137124646b44cf8bf117de2fcc64e8df31c0a325431d87cf0cfa21fc40b86b8834700540048329013600bc26881370326112449181a30ef601d48d68a37133e2fec5f98d2f1506381451584c717ca3bf41c983911c3e18ec6f78341080616045ac8dfd1362301c521872112e5068e194809b0012062c43f888318c61e2c3e282a1053a15540de418ba3f62004402877f0346220204dc0fb02c6062a017c015065200bc224809b0f2e220c44091fb100220140d1c7552399026e04d80db997e47ec3fa883f17a5026e004808b933e01262c58075124604dc5fd8bf31c4234bc5418e0513da2abc09a840508060e6c1d59053098a3dd46f78f270bd22b1c31d820503fa0922017c3290322064c729804b0062040c0668ba30b1624c400a8137001200bc25889c511061f3c8fd88010e7a473403a8c9515822e441b383631e7634bc541859f07260f44201402f820603341948ba30b1624c44188137001220dc2928d9b0532122444187610f2e32f403a87a7235a34d43038f23125a2c245868d551c0a249c6894015865211140c8819302c604047298049005e13c400a402f888a3e3451b809e802b111441b83a50aaa0d7a004c02f013e005401780091486036a036c82d1c85018635081e101e2346200ac02f013e00540178009146e036a00ac02f0012036c1978a670892293c00a401991460fc200ac0150aba022c004832f14ce201c2a78bc110fa060441f880b0d2500560458009065e299c00a80190fe643aa00cc009065e299c00a808b089200bc2228433087e00646f5888110fa1c544b086fb0dd61f3c39e80ed026e248c4cf8bf117f62fbc5f98c9d150637cc7028c950d161be41b281351c3e1c6478082b300c100560048449002a00ba00cc009065e299c224802f01b6293c40b808b00120cbc5338449005e1114219843f1086085c41f813712461bd437d871501da1c5c4ad8bf117f62fbc74f8c9d1be61ae433a86bb0ca6195c30286090c0e24ec6618c9519020d1c7e9806d04f20062045c009065e299c224802f01b6022c5278f80812b332c71d408b80120cbc5338449005e036c04589d7149e30d2045c009065e299c224843f005e036c6fc859b011637ac3c189611216223446f8e50811700bc0048015949e036a004c02f0446005404f8009019e068c04d808b05b6025451e8ca104c21d843ce837500e6275c0b88d631796338c433426181160054017809f147a328416d809509e6002406781a305ae0dfc4a98b1301aa213c4248c190e2a10a44ba8115138e22944cd8a171c76432c44788e511c61cd41ac848708ba148c12f80bf04c10d661ad8007003e0d621bfc2d701160054017809f147a328416d809509e6002406781a3129e461c68b8c1910ae10a464887b9115e25dc10042d781160054017809f147a328416d8095057f253c516408b805e005404f8a4f0115067e47686d08117022c279802f002a027c00480cf117a358c5e591cb0136068c1118a49057e067c16b81df06fa3f1a16bc45d13360b5c4e38975062e384c1bec8fb18ed0b5e3b0837513ae1b3215fc08b09e600bc00a809f0012033c45e8d631796472c04d82231b3a067e16b82be811713cc0178015013e002406788bd1a1a2fe46b18bcb153235546d98a9b193a3a7c63591cb024e026c0d182231492113404586890d162cb40cf85d30ae236744bb835706fa09f475d823907360dfc43382bd0e321d0421e8b81133e19921cdc3ad122e100a1bfc8210cca36645c185eb0bda3d8c74b437d84d20aec40d881f1be90d5e74f8c6b050a0f7c0ca833b090d067e74f802f0012033c0d18b2d0136088c63591270a4a16f4142821b09121c8c802408b805e005404f8009019e068c226809b044622f454d8c6b224e29242798d6317962a646f98d551d3e472c09380c70072174c4fc85250b7a447404590911fa61224366882112461b0435c86bb075a198c39f8b81033d026e0178009019e068c00a809f0fc61f9416d84f306ae026c8e5844d018e00e410cca010ba5026e00480150fc61f9416d802f013e0df404d8a3d194222bc627894f0e2a16f4648409b801200543f28c7b111e0b6c279809b005e027c2cb837f133a12bc10c89c713ea28f4860438f8072266c4a785b286fb00bc00a8009019e068c04f87e505b628f465091871b52333c63b4357802a0d5c004409b805e005404f8a4f01350a2e11d827a8137025404d84f3051632842ea85bd1336333c4aa837513ae33c2192c123023a320a04dc02f002a027c524809b005e0054004809f019e472c0d18a67089a156c2ea8a4f09e5026e01780150012027c06788bd1ac62f2c8e581a304460a34585809b089a29244ed82d78ec2219c527837513ae077c411428da396367404f8a490aad026e01791cb0b2a13fc00a809f0012033c0d18b0b089a292452782bf1b3900260178015013e0c9416b82db09e60dd41be91cb17460e3c2cd8d9d0b7e0a340d48f5f1b5208d4004800b1cf6271c1d0809b12ee1134655881111f90e3e16b82db09e600bc1be91cb064a2e8c1ba809f066617542ac8555089a3c741d090dd1e290df616d84f3064a0054017809f149228f465083338aba175216dc0150b9200ba16cc54706760e344a7836110b50b5e00a802f013e293c192802f002a027c279828b14920b362ae87fb13ae))) (q (ReplayFast.packedGroup 6 0x2764216891109e2363c410808506061db43b28039129e25b40fd9107075a22240f0840d026e1de41f184f110420214649850109621ddc3b687650d761ae432f81ed1666303c5b489910c320e5c1b28f270802066419e853b08e22c5a0fdc1fb12b510b64b58c9120d2215a0f0c40d0ef2363c3bb80bf04aa0782206c7770ef232ac3bc83e31926139c6a583cd13be237c3fb4139801604e445f438b93b2398c20688531a4102161e68d8f14921de41f187770ec202141c5440d936e36a42ff438b992627642738d9d09b60fc483489b70bfd03d61de885b084240441b0811b01ea05bc67e838b1539102e2d08d3c87c7363c52487770ef232ac6c7876107c628f44ea840b11be0fc2205c99b1b5226cc2ff43e38eee1de46558ea91b1e1d8418183e307ce23e446f88e101da28f4206899f17e22fec74f8c9d08162cb45918a1f03da3c9a206cd8f0eee1de46558a3d11be1d8402181ad18320ce4219440b87e2266c2de808d1eae0fc44c2840b0baa174c18e84990865102e2d0849919410fc676b8abe83f704dc5fd8bef1c4234bc6f986b9209207ec15b8f2d04722e720fdc1fd03f609221f6c3030eca3aec28f81ed0da50f9e3bc87771b590f8e3bc877711761abc3bc877719563aa46c78761079a00f41e88339035a11342ec828d0bb50f462d088551ba90f3651e8d8e83470c4c2d081a28787246c48a8c8c8743252c0a786710db5018e03180d101ba40ec6bc805702dd018e0b8816d00c640ea1bfcb5f0be1092614c839304920e421afc4411ea10d66713908d0efe47ea197c2ff1f350a6e3f682850c221a2a130cb631609095604f8aab066a28c452188431885081607580d9190507b63b6876507dd068e2ea88e71b3505f619483c3089205f45bb80bf0346078651e803c83470ca41e1844914922dda0a6c5a110aa05320bec32916ee0ca41e18a4f089105ee3328109832e3aea081c8e519f902fe21f80bf066a0c7404f8a4f087e02fc18e809f066a29246d640fd8816271a060c1c7057102fe12a86e714c203f45f08c290321026e31081ec8093366c00485d51926139c12782a1053622fc39a80070379005600a809f005e248c4108137065200245278a3d174610fc024877700ea34d4303809b133e2fec5f78bf31a5e2a0c6f98e0505ae19d4048888a813700bc004804900ea005404f87771492157451e8a4f05ee0ca4081880f018e1a4c2ea819509620844045cabb010f2fd44cf4049802a027c524855d147a293c19480090092040c378880f115e313c34981bd010e026a024c015013e292451e8a4f06522e8c21f8049192615740458201136e242c46f8fc68117005404f8a49147a293c1948ba3087e012464989d90b86398c834808591be32aa024c55d0baa0b346ce878512ee271c1008da91cc500be00a809f0652111451e8a5a802b027c00a802f087e0214024892300aa04dc004899f17f634bc54182d6805f021400a8329001200bc5f086fb010e01ec07780bf01160a8414d8801037a11dc41b408b8aba290c6cd855d0df60ca46a7879718ba136c2538db4810b0054194844500f23e340428d510126394c06084450652068a024c0150652022c0248079010a394c0d180150092024c0458f8d00f2394c6a8808506520306130818f01860784402872a8093022c00a8329005e2f8437d807b01de02fc024880518ba47b415040498652022c00a802f010e2f8407786fb00f602fc06080490146248c02a81370012267c5f88bfb1d3e34bc54182db06b20d7c5d140498ab21202017c01506520024317802f0dea05f4024855902122c3c461822709361fd427d845908ee26aa084c55917462c3c89e84e719fa007c7e84049801208144cf8049174500be00a80090c5e3cfc194818f020200bc081408b821200540bd8187087e11144918055026e0ca40048f3b1a5e2a0c16d808b17c2028c197835901b60d7e26890a486b304dc49182db0012162c557813507361014201900106ce222c1a2899f19a637bc8a78bf1168a03ac2f78545193a22544f8868a865f0b6c004880516562abc82984d118b9022e004862f005e2014045888310fe40fc41c872f181500be0048205133e012406d4015826e002400a86fd0dea1bec491802f088a10fc03a899f17f62fbc5f98d2f150637cc702806d042e0b5c5ec870c85af0b6c14c82d7097237f216dc58119150b5e1c9839106820cfc1b18e97053b16046fe4299898a2b5210bc653104e1ae2102c99f17e638145f78df317f62a0c6978075124604dc268877b098e2f947a28efd0122085c31d402f802a1bf449186fb0dea04dc1948009005e098403a899f17f62fcc0248d2f150638145d184d10ef63bf404882051d2e03642c090a484c31bf437a8f8d03c328dc278890f1dd100be00a86fd065215640808189005e3e3451b818a834715640048b0f118631d427182270a3220040de829a831713c441b402f82c604042ac8329005e2e8c587913d09ce3f42017c1010ab20ca40048b0f1186089c24d87f509f6116423b829b017e099200ac329002a10fc0808192802b0ca404d8015005e068c0f0809f031621fc4418c63146e20e2124c3411ee9078672980310206033400483290ef6078404f42178bbe3a5c64b85e4840b00242688bf117f63a7c6978a831e8a2f941c9892d067e230c2b88e9683c3) (q (ReplayFast.packedGroup 6 0x59c54e8e051a6e1dec268876b216e024431e91e080a7245c4918761197a318c268876b012218f4029415f90860cd400e86eb110221fc0af8ced17121d444ea8c7c82bf1ca400e800904aa205438987bd0f761e9463e86d70da2265c6be403d94920a34490892303f615c40af8a4f0079057e491828d003a1f8c00481e10b9e247448b80bf00ea179c43390d510362a547368a270c7603a406b8b7b1c3236643328d2f0e4e1c945bf91a51122057c5cf45e780ea247448b892317a22f2c7108d2f1c3213640488639234a3d8c001812d16da29ac30d41fb92460a344908911149e00f42f3855b087e3f1c2e989bd03f5179e01e8c930ab610fc2e9447193b23de2146c00903c2173c490892312222b746b18bcb1492293c146883d07ca1c5462787e308e2219a1f2c921124621244eb871e851b293c00481e10b9e2b746b18bcb14922a7469b8a9b18d60ce4067806f1242031c2ca8d9d051a1f8c649897710ce176c155844d032a0f9424345cf801224842d085c90642173c52785e59242248c42a85a10279173e00489210b42172452483208b932484491885512221c7c714825d1c22002c6c281530f8e40bc172425d85c609742908aac8b8712c42ea452f8a5e08ec14045b38f2e2014377832d1105166626684cb09620c5c26684b10b1e305c2cc8cf9237629542d3cced12a1166652a88428b1f305c4e38ca518f90c5e4ea888f114a271c4ba8977062d12fe15a82b9026620b4662426b93fa1e6c25f826b080e145c2c78cd5060226e42928d2118fa15c446f84ad179d163e4cd8a251b0e237c00c45178b7a266c2cd8d2084d727f425f826b12b5102619a84450bb109ae29289fd097e28fc2de855d0ab6145c24485570f2e32f43d3879b0ec22fc45fd8bef17e631ac74f8e21150637cc7028fa30b1e15c46a591eb0d3e102409b883105760e6c202806d0d7600ec44f826b01da13642cf8fbe84d723e47bd8b9d179e01ac7dc85e704d5163e5fd8e210a4a27f425f8a3f0b7a15742ad851709b612243c08ced0f2e163c07080ed0d3e0cd41dc89e911f2162c09b82bd13722f3c83f911a8b1f2fc474f8fa317e638145fd808d0f2e1e6c3b083df1d122c8c34f83350bb2111470f90008a2f12243cb879b0ec20ba417f82eb18721a7c1dc8445133e03b403a8f2317e6181c7028638897f32f4491892110921192256c4cb08cf2c844ad44659372361a14acdc719da0a52230cdc7052a33b451a8a470f361d62229c7b10e1910264188d3a80c726a42564011802212fc2618063195d05b63f683050509018e525801188c6119c230845308be12c400484c9098a00440318a49195d018e6a5832115722ebc6f1842f088a03941ef8b11194634345c78c25146203946a58321108e018c3e787ed10fa11ac6b5840880c70394004868913e623643d989c913a6348460e8f1d05fe018a008c009098a1324231846708c21194229845f0962145c555816d1d9610bc2ec8c2f05d20cd40718285159e2b446b18b8d184e32bc4f98e710d161a2451889c911b21ecc67289d30252195c60e8169002235e20b6c009098a132465784b100122aac262816d088a0cd42ec845f146236720b6c46108c6002426484c50a2e119455591cb024e088c2c780e3050a2b3c6b180e3044605b22c7c32d063e161e072856f87be2b0c0b645178f9e1f843f6832d02e6145c8e591471b02002403891eb11d60c7c54d80e51d31145e1968173005e1bac7d3436f9c920a520d8c02101ca0c240b88a9d1c0a2a646f98a9b193a04ac72f81b10bc6145c1b786530f621adc3048607111629cc1d58a8a86df37cc6aa802112761adc8258835184232042be836f0809145e09580e502e22a646f98a9b193a326c32a83ad0f521adc6e286050afa20d20d8c56f0a2e06c22b7c6530f521a12277c32109dd15b61c8888b06ee17842a2c6090c6d0f1e3b883c68a331e6c87744ff81d62f9a279c449063a13be6828c390b7913961898eaa89b301ac89d44bb94a6027a255ce13202210744cb899b0701129e26084b51bf912667018b490b1d0de66648378890b246c48a88c089033acc60b43cd83c21de43bb83cc88e3205c09e443b91822cf421e8b5f0f5e479a206c561237d1006210822f0db222cc80943ed92ee3f9c09e43e798d63a7c64e82811f720f7c3458689112617c43da8fc887c703ac7cb43cd94aa360a1cbc33923fa24e20f0c0850ef20f8c6c78a3d1492270401c40858ef20f8c27881e100de363c04283031926140425887770eda1d943b087e301c605c454d8a9d18d63a7c64e8ed31ad20e5c596868b0d12315c0848f2706fe3abc646437f91b619641ec8d57067e0dfa084cb6307de04242f8439781c605c46868bf912b6244451e81fb9926276401583f083c3363c52481e083db27644a7842c83c30f9c3bc83e309b616f420681e11926139c1e68d9d13b210b44a781fb0ef20f8c273840d03c2136c2de83cd1b3a324c4ec842d122213c441080850606140409b81d30a760e5c10b81ed1e4e07141b185851ffd0e5e0f0840d104221940fd808501da04dc1cb877907c613c40e9853b09ce136c2de83cd1b3a324c4ec842d12220c0c28087770eda1d945ca8b9b18d632747108a8316721a248978b5922ee0fb21cbcc9b170e19d20fdc77907c6139c20681e109b616f41e68d9d1926) (ReplayFast.packedGroup 6 0x40218223001201d408680cf02e234345fc8d6317962a747028ed303c20ce431c89390c4e2084825907722e60b443e987df07dd043600080210086088c0048075101e1574086832d06ba04a40b78d0d17f2256c488891f0bfa328401c89e119e9043600080d18aba00840218627147a328401c88af129e27d421640018042290c010866901a219a40108001001201d4086844d0436002401083211a0a30e41ae8d9b02560542086c66900420004004810d0437088c56e8a9d1a1a34dc7698e0517f2179c4ad410d8cd20084000800900ea0c841ae812b021a054617f919e821b0c84402810d0ab20a84128824f197a324c43e82d50ba900060108a430001037655481a4800319a4010800101a31bd419a8a31208500063348151001201d401082230a7e28c46508001065a033c2a08e8915362a746868c6b1d3e38145fc83db07be3f4c4ad833f12220c6482386df10861b3c1228e29009618aa000c53f02a2088c0108669001201d41ae812902de2a6c54e8d0d18d63a7c7028bf90002033c12d4001804214fc0a88223001201d4334835d025205bc6868bf912b624448b98a9d1da60a647028d3714623284000863b0c720b4471a8d67042212c42e185490aaa3c747098e290f86466a000c80500420d74111800900ea04a40b78d0d17f2256c48d9173153a3b4c14c8d37153236cc54d8e9f19421d8443e8385107e1b7406880010c1203741c8839306ee0d0453140dd8012170c0fe8525056e0f6c1ef833f21b500060048021044601d4094816f1a1a2fe44ad891b01a21dc48b98a9d1c0a412c7698a991b662a6c74f863701ba000400186f281bb328406e839118ae29d206ec2230012170c0fe8525056e086c7e9900681a300841118075025205bc6868bf922e62a7476980dd01a21bcc3048c8305a11bce3b88075044604a40b78a9d1c0a412c7698a991be636cc31b86b5173a3cb40e181fd14e6315c44546dd801212240e284b90926366c369c207046e1a560ca85a88a7f054411180210cd2002403a8939065a033c7448a9b153a358c6868c6b1a6e3b4c7028bf90d2a45247cc863b0c72180c5188ca10d9e387c825895b0a7e1c2438e8723113209f229fc6a90d5a245406782230a7e35341f7843d12762bbc5b58893217914fe4f789eb0a7e0fbc11e8b3a8d9f1b7c42189530d8a41043684695801205443348939065a033c0108e891a1a2fe454e8ed3153631ac214822300ea1d843b4877114623284362895b12221b3c34a839106c2020c735885b02b6324c02385d3141a266c2574695801212c426282030ba614946a6869504f51b3e2148009091212e450683910ba60d8442d8c928d8b1b7c4218953208e21e20a8d17902a11b0612e8d2082a319a4190800900ea008449c835d07721b04518815105fe03842a0817115362a746868c6b1d3e3b4c7028bf907be0f6c31c8e1f209645cc0d782d10fb23f846414151908e16741908009100a30bc43e846b197a103c0a890271c2238a2360c0210cd20c847b387611462211c8ce40f58ba612c407a8c928d4b0d8c77a469790061ff401086a50d2e1fc440180211462290c6508bd30d7b253c82346a5946220fa350cf0313e50da625c836907210c3614082851a9a3e7a185c30b061a002234fc91312322302342c84f198118ae4cb8da90c5519c60718e888cc7384c6888e3a8cbf066423182108cb3295474d462794aa28f45248a4f0c33031c2fbc0d50279004e23680131c4917be6b387231ae90d161b2805d0721059e03780cf02cd0a3615d82b5038e20ca0bdc9d50b4e31f451289a70f2d014e4908923122200242e7803d1086057c03780cf024e059c54d8a99153a31ac64e8d371da63814029828d0bce1fb4344868b0a5e194430c86e30dae1b4430186210d220564051817b068a315c2f784b918fd05ee4888009124624842e7803d02be01bc067812702ce2a6c64e8053153a34dc7698e05051a179c3f686890ca2210c30c86e30dae1b443108159014631ac54c891d122e222c7b185f7170605ea30cc5cf1222248c490803d02be033c029800900de049c0b38a9b18d62a7469b8ed31c0a0a342f387ed0a5e327434586891532247448b86f90bc6222c7b185f90c6218567cc91491bf917e6348863914e61da432d920a8bef1b5c368860300961a4480a81588bcf248449188430012244436f85e703f621e43f887fd1b5246ec78445e78dbe2f543fe8bb50d890a3652180538012244449189210b9e00f40af806f019e049c0b38a9d1c0a3b4c69b884300a6200c36f887903f62f54631877f13ae199c63e8a250da2187c4d341fb8ec2248c36f806f1242210c48b89110c7618e430186d11eba19ac3338159197a00c42688c570c45014e2e789111246248401e815f019e210c004891700a60a340fd8997133636a42de85e70e2a25d475a89d914321abc2268f788bcf275c67489771d690a362e7803d1222248c490815f019e014c421828d0f2e36a42d3428d8b9e00f448889231242057c0678053130a0024037812702ce2a745158ed31a6e13443b58393051a1d846318f99042226c43d3819b112229b2146c9231242210c2d387132449014e004806f024e059c54e8e051da634dc49089231086245c4888c7d1c5227544eb8d9d00a60a340fd86e30b4e1874629428d92ee2afa0fdc06f024e)))) (q (q (ReplayFast.packedGroup 6 0x34345fc8a43078a256c0948541019e088c038817115363a7c1ed83a707be31ac6a68a9d1c0a2a646d9891120221084825815b014613a43b887eb16520c32274c915166a0fbc58083c307760d3411d850723510f160548ca1000210bc27885d912a6210c3678a930c5638a21dcc9050042290c27443758e261c443d291688517380c5c94213887a38b40cd828a81ef33242108e6b078a30ca070c21300020384222831d18de084c00080e1088a19a407b421381c20ee207bc6f518b2299443080791e810386000802101ee084c1ba8009064214145d780e11d1234345fc853f148628dc4cf87888a7f0dd4109832106ba000400480f7004214145d780e1090d14161ba82130002008426ec043148610b6217859d09e22ae21bac02114a20dd21c7c6050c650dd610980010042292c51f8c4f007222bc7f38ec113663e1a109c021037a23fc004807106160b7431341bd8cb2008207bc001004202a410980f70aba0e3c51b80a90426201407b80010aba0e3c18984f11a0615a419986991a960a844bb825113cd03de109880501520024189800100420c3c2d0838f02e610b42aa8a43100a211c43e81bd197a40a407b430f946200820dec87d08d632f43c691591e3e06f40238db6801b0a84152825100190a5e65e887c842702a400080210cd215746e0840b149e13c20edc99b199900fe423831509ba076c2d682e3042600fc78240ab861e076c2d6902721c60dd461580ab007d06ce4238c04815324240108a51015100360db81b30e2a0a5c0064317862a0a841268cbb062d13a6000918c8947040c5e743b9804223fc52883b8890f45f4744438f900a0c4c2d08847071e1752216c6df21090e3e63a83130b26093c4d682a105ca011c07b435b84a21a5218cc25105410c5e18a82a1062e13747824317861e0a84152824f1f690c1e26e84e908b9086e48b891d111502a663280018042000452880a8815706ac20b40a98042000405580a9003a292c51f8a55060e00e4457821b10ba05bc2bd89231e7212b2183c2fd05ea086a16ac039115e05ba10dc6f5066243c206acd5f062d02a60558021000201cc0548a3f14aa00e4457816f11d634345fc80d512b507ee52a84a3060d03560108073015602a40008a3f14aa00e4457816f11d62a747028ed31a6e200c111892301aa1b7c43c81fb0f3505be664894f043504364bb89d919922782079c5050f5a23da055c001004205bc00080ab05aa0c0403a8021149628fc079810d05bb04ac8cf42d5800200845258a3f14aa3cc44078039115e211c18a87cd1fce333443e416f94aa0ee2086cc4f007216bc20b89f5145103ce4578fe70bed02ae0548001004202ac4018a3f004d02ae0108a55000102a60108a4b0001029601686b9015602941ed402d815202cc1ed40278f3645c2000c02100120004013810d01e6007401688030dea0cd4441887f0e9a1e9416e88f9120a223c0b782d505af2fcc4cf42d5804e03cc000802d066a007440186f510fe043400488830e9a1e9416e890511f2223c0b7877b00ea008400a82eb070e04dc49191ad058e225c38b84d11a6e3b4c7028a2b1f4a0e4c31d83410be62d7c5b08a7d1806265473b416f801210cc650894f0bb20f3c461847309f503ce0868009004e13443bd80750042088c079863d15ba0e1c54c8a9d1aaa34dc7698e0504220e4c73481af08da315c39185f316be2d8c6fb8cd31ec632d2079c10d0446002401384d10ef601d4079812902de2a7469b8ed31c0a45241088393072239a44808e1f035e315c3918fdc81e700b40798ca10002200c08682230012009c268877b00ea1b7c4a9878910860cb47148879019e3a244c287510f4a42dc54d8a9d0e2e34dc7698e05145624143b5820f1f360b2c7d283930c7226c40e1823b068238cc5368623023a0ecc3308a8a84b716442cb85bd13cd04360138001004204345278a3710061bd47ca410d80020084021802d064203cc2d08847120a11342ec88c30b7a157424f825d1a1503ce0108a37004d00b60108a4f004f0004010802d004e0074079810d002a06ec627825b066a258212dc009026e248c03a81e1104246b412d895a84d741247fe82da84b70bac5fd8bf91a5e2a0c5e682d71e9a219a0ddc021147a200c37a833510fe220c65e87c304d6280a086c02700020c7408685a1189e00e420b81bb0baa27e428b41bb992626dc4df410d804e37041dc4027804200b4000800900ea03cc226810d09de009c56e8127018e2a6454e85f71aaa3b4c49182d718622962086c021005a0004004810d004e2b740638d0d22f617da086c30b001200b4010800100ea1794313812b205605ba079c001120900b600080090042010c086801d0866283c12d8803048a1bd419a887f1eda0b74079802d1d2a0b4446180ff8bb2152c64940f3920a283c219801d0012008435188f91e8203fc079814103760d6c16888c31efe19e2168c5910b2e3b2c64985bd12ee121a12dc021008628f465088af129e05447bc89d908590546650838f0b79043600080210086002403a8223021a033c0b88a9d1a1a38145fc815102aa052c122c94f0489055636f835d02aa1d8465e88710c72199c301894b0da105561ae86df100621e4770897503e217742fd86371296180c82d868f001a055436a4245994200e410dccd919b6276467b41518042) (q (ReplayFast.packedGroup 6 0xb920ddc00102a2201c18a8f3104a21bfc65e8c3e82a3201c18a82a0821f00b41dd4079800201c41848f0e805f370c017804311f629445e7402f8002370c017890711922924216402f9496370a010c16900022a6c54e8c9d1a6e388c6cb8c98803b0c5415240018042000401781510376007419a8244803b007401080790516054400081bb06e645f4456407982a2000416a807903760cd459540e1890a46e203cc01d051600840de88ad1a1a2fe403c895a819f32841dc407980f20e740178021003a0a2c0de88ad153a3b4c16a81bb0012134403783930682131c6868bf922e6033c11190b702523f8c54c8db302a20d744018ca100021bbc488891b090a33645a68c6310f2205c5f6849114ea16340e1823b056d01e616a894f05aa06f40dd842f073a328400e828b00f2043c07083b99ee63b22070c2d503760d741cc88e880f3054416a81bb00020d744018ca119b22f1400e86ef00f2038435141bd82a200040dd8372803b00040a88021003a06ec1e0835d06e606f48f58eb307710f060a8835d05aa210c4a983b982a2200c00086ef10f2318c33390570da10e76482835da2f200ba197c19904f50b5616a8020861f0f6c1ef834d12b90bf611d82391bd90bde29485331c050bce08e8faa85ab28dc017428b805e00840dd815100020cb4122ca37165506f60a8801d2396210a0ddc02114a200ba0b3c94f06f1054627c802e81f30bdc17e80088193252413340c79c1e1ae204bc42f0cf501e647186a2807341246fe402f8042032403c809700021bbc82183350b6600e400480c705d600bc02982eb024e40ac0b340878fa6021c5e540c9800219a48ee4079812e000403c86f111fe1e5c4848c4f019101e604b8001004201e407c8a550dde410c19b80970042295400087970dde201443c883f10721c545258c4e81f3008404b80010f3a292c6278a550dde03264018f8a81571354246848f1ffd01e647f80970002008437787970dee01e2054c4e10155025e01080971b8228c440140978002025c3788dc11ac20cd462e4097807200848e58d61147a031a01cc001007205441228b2b19421af401c815100020914595879719421b140de85b300121bbc5ea883f10722f140548d810192043c04b864f117618b2064c0390002091437781bb17a902a601c8151048a00043778bd510722f140de80a916561e5c65086c5025200242d982eb085236040b38a991be6032407c8cab12920f0480840c98d4619444718c55151a0322122c151001206f4187802f00de02a401c80010b660084377880317aa091477090b91a55091600080390dde200c62e81510f2e17d44ba81f0837b054400080390dde0cd434b8c5c82a300846b08a4b02a106ee41c8bc50d46238c655415180720b52068cb01077500e601088ff01a210cc5248a3d1942054401c85d31ef2253c4db8fc681a323fc00480a90042034419c8a49147a054462788af1942253c64891890e2905562178c3b0bb2165c2de40d191fe008452480d081c3315406440a9837a02a4063c00106e502a600081bd0f2e1bbc0108c67147e01e64238878805f3604000c021000203840548009005e01e40aa81bb018e091422283350cf50916038917d11d508666fe89950992084423789b0818f02a4004802100f2038400e807111d634345fc895b004202a4004801d00e2031c3bd80e100f223ac54e8e050c72180c7348155005e06ec3c4832d044634dc7cd8a991b662a6c74f80cf024e210c36f83b91222247436c86d10ca219ac0ac8031164608643a1861b16d22db470191b31ea9086648e848b1c0637f47938b690436186c2f4839c8377031c0aa8079005e02a400480e12396007437a8335043222d45bc40c7837600bc06341bb80f200bc05480e1239606ea10cc0a9005e055440186f5066a220a0aac021149e00bc6e080c7807202a4063800109e218640aa84450431055607080790042248c054800900e240ac475407981520004217815506ba01e20aac001015200bc1dc800901c20084111807106ba05cc0678e8915362a6454e8d0d1d3e36cc69b8e0517f2055409482450ef60cbc51b863912b600243bd842f12221ab4245828b11d20b0c1798f6e851700242588c751f4a14041458bec848b03840aa800101520d7401781730012033c7448d0d17f209140a5802082ab0004054835d005e0ee421788f902aa32844a98ce513b231d44748af282ab008451b8154878b0c945f6415586ba0004054802f02e6002407080cf1d122a74702807102a905ce196817286bb0084054802f000228f4527815109e20b0a017c021148602a41ae802101c20ee400e83c5000200bc52483350dea1114278818b2086348c20440798dea0cd41918f4100f205040c843c5a2f20f121facc8307850f16054800106ba111427886690dea062c19a832308123d04765807906f611ea1aec0a9001203840108071078a23ac6868bf91486267c1878669015203840048071078a23ac54d8c6b0772088c1ae832d019e15046a6802107720384054800900e223ac54d8e9f06ba0cb406783df07b62c8c00086df1a1a2fe44ad807111d62a747028d37024e088c1fa84210c7606bc449821b15d2197c1a74421908601c43b087690ee221e442c87cf11890f161878021077202a4004807101c2088c000842f194229247c680cf02e2) (ReplayFast.packedGroup 6 0x1fcc631417f885e3284421895319ca375437a89d902fe2bca37acca1169e0b0c63a89d914ee22342f646f38ab62d3c65082c318ea27644a78d4914ed1bc6631846f0c3a169a2c3cdd504cd00062c3800080230044000416d82da0002102c20500010a6e14d800087cf0f9c000443b8876000227fc4ff00010dfe1bf80008bf317e4000456d8ada00021b7c36f0001085e10b80008ddf3d0c00044d989b20002338c67100010f8e1f180008dbf289c00043d387a60002048c09100011b7654a80008d9f320400046c591a2000235ecc9b0001044608880008d6f204c00042018402000208ac11500011a8e48780008d33287c0004697a432000234ad20b00011a3e90880008d1744e400046758cea0002344c82f00011a1e90f80008d07327c00041d383a6000217cc2f9000114c629880008d032e24000467fa2ae000233ed14f000119e656580008cef1be4000466b976e0002334cf070001199e85880008cc344ac000465f9e4a000232ecd710001196e77b80008caf3c3c00046559dc60002329cc95000118ce77f80008c4f373c00046239932000230cce6d0001180633b8000822f045c00045fd8e0a00022fdc6ff000117de40a80008beb388c00045f3920e00022f6c90b000117ae48680008227044c00045e99d020002050c0a10001179e61080008bc7397400045e19cbe00022efc67f0001038e071800081cb039400045bf8cfa00022d9c681000116b63f480008b2f177c00045938fb600022c8c653000115f63eb80008aef1f5400045738fa2000206cc0d90001035e06b80008ad3196c000453f8cae0002069c0d3000114162f5800089f3178400044e98cba0002272c655000103ae075800081d303a400040df81be000226ec5e3000113262f6800081db03b400044c38fc2000225bc7e30001125e3418000890f1a1c000447b8fda0002237cc5300010d7634480008543330c00042258c020002042c8250d7100be000802f003a0024112830b010a0a8407187e306ba293c5248a3d1d12168454d8d631a1a32745e58bf910ce0ccc344868b0f5e11464ad8001152a1d0c29844478a4a16f41ef828509121842199c4390ab63fe2150c31308f6293c5248a3d09e21684199422580020074004802f06422ebc072822505423a246868bf923be111c4ad42a1844a00741908451148628dc403855d05423d2c20544518002089400e84f11e621bfc2288a3108dd089600e800907820bfc112447b86263b1c519914688df15740dd445190de068a18cc32110fa11ac65e85bf0631111e2d085c8844b0004071801d06420024038802f088e31bc5d787ed0a823c3c54d8c6b1d3e32744af828505020f7c37c868903320d3c3da822515c10f0622384e4803b007452a83c0884300ac4e343c19d5a00721dac68b00010b7e108820f1ace1d2431a419d800238b457283df0c7613642f0834e803b00bc00e819d05be0ed42db80010afa0c1407183c109ea0c6c3cd80270f9e0b4c0ee83ed949633b21e0c57d0ae615dc525800101c63a246868bf9153a381454d8c9d00e20fb46fe83c0862f04ac18b43ed8002038c7448d0d17f2117c210895a876b0b7c0ce801d005e0ed46248bce8773463c6fe83b8876b000418280e3149628fc42383b509ea0c6c3cd802703ca1f3c0ee82d2876b000418280e31d12358c5ab85bb1a1a2fe454e8e051536327474f8071147e211c52583b507da256c488841b164610842b08ec11d6910864238ec11fce1c7a20dc4b50982129c1e0cf27077300044ad821b0df217843eb87e919de18ea1dac00101c6121a18bc001153237cc54d8c9d1116195433a86870d121adc3a190ba85bf067400e828b862a292c51f8f31100e06ec8b782418ac633547f381da833b294400eccaf051600bc00e886f0dd2370c01f83050a6a057402d85710afa3754115415d86360a5202dc079099e34e201fc315100e21fa00ec001051600bc1e080e5003a0c1429a8e67153631ac51d8847007e15c42bb857300b60c6c033887d186a281c66c406786361f3c6768281046e3a1a02dc305099e0ee201fc00101ca0c147338d6316ae2a747028a991aaa2a6c74f8535025616ec26189af096e00fc02d80671bde0f6a01fc001120218ec31c85e10bc6177c3028609184237bc16f8de512522a2c12081bc803b00041e080e5005e04ac1458315100e28ec423887d0ec200fc038830900f2133c20d8a9b153a15c42bb85731d3e34dc10782110382065417182e7003a0934292815d0062067455883b503ad0676701819d08da3fa4002403f900e0c5c01f8cd4883701c41848079099e2a746cf8d37196d0f061458cb88773000454e8d37153237cc54d8c6b01c604ac038877b1f3624f41078dfd1c062ac41da870d03ae194c3eb86091e521ad21daca9d073b38148254399955a1c4c38887f30f4a21f21b9c79b18f105960b2800085bf100c20283b5232906f600085e10bbe2ffa017c02f06e6008432c84dd004332bc639800101ca291400080090ef601c42ce842f064205cc6968ab9150e1fb417f84b118ea144c28881bd05be046c01081691c56240216fc2df08350dce1ae865907320dcc1ae8a3f057f16bc42382be873329441ae437394960d7645c828b19590b561cc8ebf060d0a2e0008165195d09166468b3d156a2ff40eb8451092e39da0dec86f02ae))) (q (ReplayFast.packedGroup 6 0x109e6d491a0882732842ad84291272104c7bc886d19da27646d48cde882732842ad84290ba23de2207c79710861b8c43c85a70fe61874759848113aa11ba090c1210a7e1ad21eac04b1b590e5629b83de86bf210c41e91fb10f10d66423916f034647ec2738c93191e093c20782e486af2d9c58042e986361d62170c5250a8210e47fc42dd9b02012e0258165948e07440b242c9884e36ac2098dcd19f90a9e11c8696844b1b3c1b685e681371eec3df809a83bf0c845d7409b8dae0b846ee86cb0135072e1ab8b5283433a7c06883df0a7a0f8c44990a881a33a7c64e853d07b6121c22a802d09ca0342023c0471c2105ee3cc832715be423a0acc77f1ee1012e0258b2682272bbc1bb40cf86160f34037821081870f34107404b94a2012a03fc41721fd012e025855d018601fc174830b0446201c0bd8a37108e21f4631825113ae193203fc0c3019e002403784d1009615740ac817b03c2027c1898a390b420d7c0728f57140e431c54d8a99153a358c0e08c9d1be634dc7698bcb204e08447a2819503421f3c2b988630b2619fc73d8113001e01fc09586751dba32344458b6307de1a1c0e5853f14e501fe42a83d100fd06860bd809f062616840e090270aba281c1af80e5081600240f08867102e1d1c4d68e2912d612844ea845d00fe117c40c85ef076905ee403832d18c20d6443f888323962be20acca4f019e030c004806f00960b748f940cf8096033c174830b0446201c1ac8d730c91033e0258159149e033a0acc0c3009647cc65880c982560cb44918a37063e03948ed40c381860c2c11180430191030e02580c3149e157404f84350b3a3d3a061c009018601bc268804b0aba47cc403832d0192010c4358a9b153a343464e8d371da62fe43b58393146e32840d080e51dfa0d042e3895b16c6244448d868719b2179c63187171f1221f2061c04b0186033e04f8ec68187012c040ca4f02e5012e0258a53009612dc18583950102038c00481e100de293c04f85a102e2358c5e58867140e205c81b407f8dca454c237404b81c602041ca804b03be0c1403f8a5118c2030c7338a9b1d3e358c5ab815d00de133454e8ed31e8a32e418280e30a6a1b242cf40c398c2211c6a380cf0de20b2475385d7116e18740bd407f8102077c266830500960e54071857b14a201fc7338d6316ae39142dd407f98c2351c42180cf066e1e642d3870f0c3a3d7436880c300fe056432780070449033e63080ce83bf02040258065164d04260cd87730421033e7ec877f1b450196004806f05fe038c02cc053205605c2025c3950102038c0258305099a033c6308109197214d40ef815d115a2a6c6b18c6b1d3e32745ab85bb0af215d4153806500b20e7c2d683df067a4014799439f8502424435e900105fa0f52153c8ad153a3b4c54c8df31536327463581290f32318407182a70f9e16b443c8817098e0e441c98fe31c5a40141a0827b1a2a0db401d88c11b5e235435a42a7a1221af42638391072638b41a091992001077e0258395019e32e429a8081099a250c18280e300de05c46b18b570b7615c40ef90350845077e025830501020e5426680cf0212038c0378171153a34dc6308cb9128604a43b58337060a038c0b88a9b18d614d46cf85710af2336428f8c63216904264a18c61060a210c2418a690b1214d42b885bb16ae358c084879910f2169c3f9861d11e611ba084cc61073d033e528804b872a020407180090192328417f84d100de010c0b890b7153a34341b08d371da62fe43b583930b1204242be85ad07de171c2ad81a1009621cc4a7800905fe038c03781711a1a2fe41f785c703bd012e4a780c900120bfc071806f02e234345fc8ca10b120fbc2e38429153632740218cd91d92020c0678c63054e00c4025864f0d5e17744ad8897090e245429f83468b8f0d041e1895a82130e5407180810012032417f806f008605c454d8c6b193a2a7469b8d0d17f21344769839319421624084855b0342171c439894f03bf32840ef8e288b8f02041ca80c900120bfc07190b700de13440b88a9d1da60e4c0218a9b18d6327469b8d0d17f232842c4810906c2253c2148ca10b12032402180e319b23b2404180cf18c60a9c025864f0bba0ed2084c4d10ed6449c1a0835d076a256c1e1853f02121dcc659458992a61bc22c3c6bd0491120e630894502ae21bc36c861d0c7e169a1cfc30501c60cdc2c48da30236318c31f8ecc872b28dc59340c998c2027c21a859d0642230c502908b11050206658839f0f9e0324528800905fe28dc52780e304ce1b8c421808110fe17042c34267a2fa399a040c6e3108621fc43c8c630f16275c71d84831d662604378826709c6171c4bc866f01020e521cfc0c914a228dc527839f140a1bd419088471f2a1926324887c8deb156c00482ff01c622f43078a9b18d63a7c64e844707690e7e5288a37149e1bd419085a11a5a0e7c2ea46f58192038c45e8a9b1a1a32745fc835d0ca2267c51b8a4f1d66099e42186e30da2187430f817b04cd03265288a37149e038c3798043085e05fc4568a9b1d3e1bd429285bd07b636ac1d380c91edd1bd637a86f28e0b294451b86f30086293c0bf88ad1536327474f8c6b00120bfc0719127076a111c37ac94f0de91bfe2b091848de3210c3718dd519b21bc237cc3210dc621bc84286f79102) (q (ReplayFast.packedGroup 6 0x1c52141c78513ae1fec71d85ed12ee237c6ce8c9084af012c02c8dac83a736b437080cf900e38ec4ba85ed1f12237c3e68c7c817715ec42385711a42108c037c99704ad015e71d907b0055005e02580590176038c00b830501fa2954133840e805738ec51489751f11005e02c80fd0096005c01585a100ae01bc2e98e5b1b0101be02b8009009603f402c82dd03c212dc17f80bb01c612c4278806f1eae2a6c54e8d631d3e327469b8ed317960d741da80cf041e3d143e98c570336065c3a3837f0875015e07e802b0b42012c02c86e100120b740f084b705fe038c6c0806f02e2358c5e587d3102e0faa015c04b01fa016405d82dd002e00240f084b701c622f419c8d6317961f4c01580570b2a324c8ea85da80af012c46185d5089a13c2015c2dd0dc200ac4114017809603f402c80170dc2002416e81e1096e0bfc05d80e30b7a166c26d86cd12aa345c5e88b07128d005e02580fd00b20b743c8878513ae074c1ac86b7002e16844dc8d20802f012c07e80590f0a074c1ac82dd0f221adc6d689d70f4e00240f084b70176038c09388bd06722a6c54c8a9d1ac631ac74f8c9d1aaa34dc5e5835d076a1f4c410881f050615c42ca8d9d0736324c22f85db089a005c1d58ca70cbe066c02b82aa802f0f64201801711260d3e1a78ae904350a0e69089bd0ba9074e07e805913ae012c16e84b7017614942ad85bd0a2e166c141884903a61bd21acc0fd00b2012c3c289d70f220b740048e3b12ee270c6ce85d514520ce420b42dd8f2e1b84130c261020a33b46d48ceb0b2a3674649898a84c316f428b84db1336079c7c441059c7625dc4ba8d9d1f1228a205dc0e300b203f402582dd0176196402184830b5e211c18284cb00de05c454d8d631d3e2d5c130844f0a6a0f6c59685bb074e141c24c8489129e0412187c47309ed04160828e2884c3253c0158e2881770b74071805901fa012c11180bb14aa103c09488ad15362a646b18d0d1d3e36cc5ab8bf90582098419b86e119ea14946d6844f07b63f4c59683a7061e253c1ac84ab0f2a3e221acc797129e1b8467a8525081e21e44b58571199216ec23e84b30c96256c1188485038244dc716430f9a2211e425542c194aa341c6768da90dc2337a130c2dd0096016407e80bb14aa103c4568d0d17f22a646d98a9b1d3e04a43cb80e310fa0e147c48dad089e14d459683db1fa60f8c1d381a117da1b843ca8259929e12aa0d0d1b9090a256a0adcf8902b636b205dc22305ba038c02c80fd00960024037817115362a746b18c6b1a6e2f2c05d84b703c20ce43e982ab1272206c40f819b224e185438640bb99421e5c0d080bb04b233b443684268177172c2e680ba84b3104c67a81ad929e043410041a1994206b42ea81a119261ffc67689d91b523e1a0d6cca10b7a136c0d68954834332846d08cf482970f6c1dd895d061e2c041a5901c82230a1430883b480b303f40258a4b14921e5c0888059065a2e8c6c0844d0ab2052c2d0916f081647ec2739183191d052e5258059009629240888d8123e6248c004902b15b90166525800905fe038c088804b1b0201bc02c4111809629243cb8a4b01fa32840a5832d185e0d6452580091492052c0b9806f009603f43cb854f23e604440728ca1044604a44358a9b15323a7c6d982590a4a366c1ed848911ce46ac40b87170342141c28582ba84b3044452480fd1496052c8f9800902e601bc4358a9d1a6e2a6c64e8223065a039465085c304c21f3c1da82590e461c6410842618096292c07e8ca11492052c19685d5192614040b985c3022247cc004806f10d62a7469b8a991b662a6c094822301ca1e5c43e8385107e3e2438b825913de06840e286d30925096652580fd194229240a5832d02e6170c08891f3001201bc4358d0d17f22a747698a9b193a04a407283b518ae256c7f190a30785052e08880e51496002423d82ff0a82052c16e8f570f462a6c6358e9f193a0a1414083db1fa60ed435e819b0a1602bc1dd82610be1052e08885411496002417f847b01ca03f40258a491086310c1908d811eae2a6c6358e9f193a14bc6a683db20620d72088c0fd149632840258a490012169c49c8d8101c611ec17f832100de05c454d8c6b193a14bc1ae8651022204a40a58525141a0a1424488e70332205c22a88c5169616320a5c04b01fa292c6c084291942174c26d8c93077a253c2c941119b0210a4650895310861b8c3688e291762187c4cd8381141a216c7bc40fd809628c451e8a3f0f2e03f48e58d8109de396c2ad8111019a038c2e8411181fa24840258a31147a28fc8e58d810df204ac004806f058103f651f8a3d009603f407280e30b4d03f651f8009009628c46c0806f0086088c0b88d0d17f2052c0888a3f1462010c111804b147a1e5c6c0800900de05c454d8c9d1d3e1b8c6d182590a4a28142e085cd0b960f6c66e8879074e25d44a580fd083909663cb86e31b4632ac6de82590f9e33b4436835d0c3a194436842598f2e33740adc9750401044651883d4816f044412c80b702b50e2e2d0840b0626136c649838b20c1174640391cb062a054443e8251049e376c4ba89e68b4f10a46174593883a40441c0888d0be503d607180e5001215642148ca100de03d22c4c977040105ee3cb880702f60c9c43e8f89035619146a944838f2e0c6c42385af03ca) (ReplayFast.packedGroup 6 0x272c1d78924843b2514374886f02ae1b5c21a859d1bae399447884748433039400b8e890cae0c1400441e1862a211c3748d471c4e21fc8fd87510e9e250478541af802e01cc3b38e3083570c2400b877b099a01cc85b8171092a430a0bfc00502fe041a0bdc9430b5e004a083c00507c1032600280c9148e31ca064c081002e00bc0028321078204545d74081800a12ec00b810700e603244758a9d1da62a646aa81270446001404080e5098e06ac004817b0af613349028d9f1fc60e4476e85271d2e24a47ba41ab802e041c03980c911d62a7476984c701ca2f947028d3715363a7c6358a99024e088c3bd84d109b20d14298876b042218ec7a28def0b2e06bc0d5859e835f06942f78aa516ba37dc30d853f151106ae07282230a561b145508cb281030014040417b820e032400b807311d62a7476984cd07220d941c98223024e15ec6cf846917ca381454c8db3231e2ad40bd823d1a2a06bc3b3841482f715ec0938223083e37c415a4151864e00248e58817107e3e2420f81ab046e16a20a6c82d0e19032600280c900120534072817e829b03240048a53044603240048151002e01cc0b88a3b000a05344a184cd153a3b4c1c88e05153237cc0bd8327100e481409481e11b3e15c42ba857919b230d443e88171f121c5c65c8edd098e17848dc8dfd113a2bb42b6837709ca343a0f0c223019200240a8801700e605c451d8005029a05ec9028129100e0c9c2668a9d1da60e447028a991b66149465c85b703c20ad415e8237102e087432641e18012005c24a8e75006e31420e7c1bd0c7505ee064800914a603240048223000a005c0a88073099a05c454d8a9d1ac631ac74f8c9d1da638145ab83930722291c51d817b039e14d476e84c7067e16ec2ba85791bfa3c9c0e98e1f06da1dbc3b3888b07de15f435e41d3801214d41cf8d150b5a401413d41cf800a0324004817f948e32e20bdc009128a1ba465c88430a6a16ec2b88cd91baa38a461a846f10f21d6c6764151800a31cc0a6c0c9148e0022092c0170b2e1374004853904463c9c802832502da26340b440c9800a03240728081810232e2064c10709a2005c3bd8071044603240b890b7153a34dc7698e05229208441078393215e24d40e1846d06ee359c5538aea823f10d465089430bb2230c6cd85550ab2128424e8d951c2623bc43440c9820e134400b877b00e2088c0648171216e2a746b18d371da638145ab91491f363e941c98091059633846634107800a020463940c9800a027a046c23b057502060028a47013d00e671686bd118100165288a4f000a038c52180e50aca28dc01c840b0b420c4c0408009019a005c4038151108e19e47ca916f04a211dc2fd872f09f61c5424f8851052100e6004808109a200e400b877b00e2001407180df01a6088c475863d153a35e469b8ed31c0a2aa410883930c7611b46b340818072001407180e5019a005c01784392396293c7c64039800a038c52180e50aca03342148a4f100e0cb4587822711850016528800480270c6c4238deb084638a466c825d0eba1c52006cc7d144a3a82002ca4f001200e42688a43000a010c00b8071001a2dec702808d1a5e2fcc0b5839107f6256a006c005148600e400983130aba005c6b9803f0bf628dc2d088c31cb6053420583d1100e002426880430ef601c426c86390122180c006895b17f602346c98d2f02d604941c9811b023e0b9c64181c115ce08342368350801b24441f28e290c02128436d84fb1a8a041c0064065802e01c40b88a9d1a1a34dc7698e0517f20844048895b122e232a01cca4f1486004c2ae8005062600244038a3702f6102c76c855118e9004e52180050086005c032802f022a156c21c8a4f064234b2002c01700121dec0388a43044605c454e8d371da6381473484d90b2e00142ae803909a245243b582110726293c0ca846d00260cb4403829f1cf606943d382651afe2a9201cc0392396001400b800900e2088c0b88a9d1c0a39a427c877b0c7213646868bf9145634dc54d8e9f149e0cb418f80c912b6247448b8f63043623045748c0d039e0eac1d482f90386183410784bd043100e652180050aba005c0048071044605c454e8e051cd2165c7698d370ef6020452784d1216e0cb4403876b0422083c1c98935032a11b400990b3053e39ec3d3850104c9001600b800900e2088c0b88a9d1c0a39a427c877b0c7213646868bf91a6e00e403290b7229224d401d8a7506ee2bac4ad800511ae23545504039801205fc09391cb002e01c4111877b02e22a7469b8f9b1c0a39a42cb84f90c7234345fc8a991b662a6c64e895b149e267c10d81d3091600e20e9c74310b215f43d7835c82ff005c0048071044605c454e8e051cd2165c27c877b0c7234345fc8a43002e293c51b87050de615f4162817e82f7093c00b802f18ea0a3c205416f91362faa07ec11b23020de427185530585012e10481c3038e186a00bc04b002e360a02cc41720e1011e172804705c5005e02580fd00b21b8400b805903a6157402580fd14aa05ec184879719aa266c403840f0aca03942b181e104ce05ba0f0c9c70cc6237c2f641d3802e016407e804b03a60c2c52a800903c2095c07282830dc20d643e78e631b520fc4240894f1cce358c5e58867102e20842d08d2086b338ec2f6897712ea237c6ce8c9120d2))))) (q (q (q (ReplayFast.packedGroup 6 0x102c05b84e71926054c36189ad1c222112064c00500420c847048c6c816f0c842ea906f1cc9016e071800500420c8449c8009002e00ee7448d0d17f2173c4ad40218076001400480212396016c19685591746110405b84b10b8615c46ce8107100e0b344bb8105197a0322083c01715ba34345fc8a9d1c0a3b4c54c8db31536327409391cb044601c44ad899f123a245c421810701fa034c06f91a509f2024424b87710ed207f47968ca6820f049c111801700e21f3c2bb887d0ec218ec31c86dd038e1d0c15e40fd802e2b746868bf912b6245c48e899f153a3b4c54c8db31536327409391cb044601c433b835d076a2d0426e8bbd234a02c42b4828c816f00ec01091cb00b600141968ba30882002400b8add153a3b4c1a280711e8a34345fc8e0512b6267c48b80b701a6037c8d2868b0ed2024205bd1cb002e2b746868bf9133e210c4ad8a9d1c0a2a6c64e8a99044601c4032876110fa1f3c8fc8677076a3d8c10d84dd0c6217e202dc0090076008456e8d0d17f2088c0028a7b00a6256a010c00507ba002401d8021098a12e425880050b4e038c49c8429002e01c47448a9b15322a746868c6b193a36cc7698e0517f2016c2ad85d30ae232847658977016e1f3c12d8e3b0e261f0c3e3895b037e244448f876110ee40b431c40b781c6088c00b800900e202dc091811d01fa08ec13e820303ea18e431d82b90e8620a415040fd801238b46698e83168a150c4af40b7802e038c111800900e2020411d86891e4d020613e81f50569016e00b80e3044611ec33b852f06ba0ed44ad8e2d1bfa137446a8ae5111622748c54021800a0f7400285a701c624e421482230076005c00480711d122a7469b8ed307220e4c1b0833b0042156c02d85d31d960b444bb819518be0a1a02dc429000a1714649854710b602dc4a54021802e01c40718e89153a3b4c1c882231a6e24f46868bf91536327423d867700420d741da895b14621da426e889d11aa08945f5403b800a32bc00b8439000a13c45878a6f001201c4071805b03be049c0b48a991aaa2a6c63591cb063e020407e855b066615c46ce845f12ee13ac0ca8e9500761f3c0828f2f03e100ee142827d047208ec01d8543091a2d1457f919681fb005c004807101c6049c0b48a991aaa36cc54d8c9d18d6001423d80110a5e0d7401d81c50b0a123415a83fd080a248c0f1408180b610e400284f1161e29bc0718017001201c48e5812702d22a7469b80fd010232ba07ec4f100120ccc6ce897709d60654108876104c2032650c89c68103005c03880e3024e05a46868bf9153236cc54d8c9d18d611ec010835d076a1da44ad86dd1d7607dc796405b800a10e42788b0f085a00dc0648a3100b60202064c005195d0206002843909e22c3c01b847b085a29bc0718017001201c451880fd058632841708169141a2a6c0108dab133622846358769095e0c3401881ea80b700dc008847b087229bc071800509e2005c004807101fa0b0c0b48a0d15361224635852f0077334c59f84d2806f0014638402188f6038c00b807115362a746358c9d1a6e14bc1ae8211127a083c0cc81c50386071c36240058076294c01d830b002e1dd401b802102fe03940b88a45153a28ac7028ed3153632740408009000a13447a28091215e431c3528531068a165c3a48e7303ae09142b98ab30d7a0b3a002c03b002e05fc5228081000a00bc08a8ec6806f00ec00b807114a60022010c03b14a6005c01d877506160204002800900e2041c07280211eae2a7429890c7216e38143a48037126a12547dd403b8102001400b80c900e605fc072816b108e00ec02d84cd02ca047c18a8807007e45bc37487610256085454c8a9d1be63b4c7028edd035e42bc31c8597035630d43d388350cea24ea0d5c01701920594040811f062a05ac403916f0ec200ec02d807302fe03940028847007e1ba410a8a9d1c0a42bc2cb8e1f035e13347698f451dba28ac69b8309041e06c44948244823f032402d84cd007605fc072801700e6086429a8a9b153a3a7c7698be50439016e002816b0102211c19085a102ca016c01f855d12d2230a02dc00902ca032426880170ef605ac04085a10642211c0bf80e500e6086417f8a9d058e14c485b8d37041e07043a487030a020e6201dc00502d6020442380c902fe039400b8073128616bc714811f099a059466c805b062a201c8b78761186a1d44184807903561e9429890b7153a1c5c44f803b1a6e3b4c702837704220a6426c8aeb154e069202dc16501920014040817f02d6047c26680e5002e01cc0bd8219060a14d43bd81ab15362a74163805b0a6242dc24c8c6b1a6e142401d8109041e0a043a4857d1ce5047e42389430b5e38a40048321086a047c55c88c315ee12842de416b947605aa10ecf450b3d05ae0048243019213440408321000a08740bf80e5002e01cc0b28d73007e1ba4095893102d62a6454e8d551da62abc71c82991dba3d146fe83168487032426880170ef608740bf80e500e6020410c82ff153a358c1638531216e34dc01d836302123e941078def0e9239cc38189cd0b0614ac1218b30843b28ec0028165019205fc072801700e602040048321086a167410e877b09a2230c2ae85bd04320bfc2448a9b153a0b1c29890b71a6e3b4c70286070c1218140848fa51dba0b2c53a85e71fca) (q (ReplayFast.packedGroup 6 0x3f6421813c8163008452a80210446005c01b807302e22a74769909d099634345fc8d6316ae34dc54c8db3007602c42bd86a50b7611a407e8065078e1da4079841f0f52267c42c40b1807600140218017006e01cc010822302e22a7476984cb072234345fc8e051a6e2a646f98a9b193a02c42fd81292096041c403856519ea253c4ea89d7021a223c65e889710f2205c7c4895b0e2e24540a985dd09f21cec08e81951f05054e00b8123890e047e3548636823b005c2f38d0f14e9041e0218021066e025a058c03b000a010c00b803700e600841118171153a3b4c2658391213a34345fc8e051a6e2a646d98a9b193a210c47d8953020e201c2b28cf5027a223c4eb8a19021a15c46648897197a271c22f88a708ee256c05883c7023a221c27c80911266121c3b48be90f562cca08ec005197a088c00b8beb11aa121c2ee84dd0e760d4438a8ae715d21cf4679832521761062083c03b000a010c00b803700e600841118171153a3b4c26583911a1a2fe454d8c9d066e03d43e780b0820b42cc59e820715c2065c1a840b192b6227405840f5908621f405bccbd13ae1192058c0170cee0d7446a8bea812f008400280170bf632fc3ff87f3197a07ea044c84312a628b201bc0370087292c010403b947e0082017cee123a2022486e4021800a0f7404b802f0616001401d8021002e002403880430cae34345fc85e512b5025e002803b016200bc04f80970aba008400b80e5061600241e685fd00e2195c54d8c9d1ac62f2c6868bf912b624442988603016e1f3c064c35913aa17b205bc8671042195204bc021002e00bc185800900e2027c32b8d0d17f2358c5e58a9d1a6e2a6c64e8c6b01620f3401d80e5096e0ce489387d3076a435440d85970e1a18542288096816300141ee8a3d005f00141ee80050076008400b80b109de396c278802f022a15744038d590b12352a058c0210076005c0048071000a088c32b8d0d17f202c405b895b12220324029844d065a2e8a064cca119b232f4130810d13aa33e455f40b78162001401d8021016e1574060cec1019d02de002803b016202dc0938021002e002403882230cae2a646aa8a9b1d3e039459180c1075a0e6c52c83db0b0a480461640c1800a00ec05880b70042005c00480710446195c54e8e05019215f42d680c114b213e4616863b0ed22cca064c021002e002403882230cae2a6c0728005007602c405b8c9d0cee03060588021002e002403882230cae34345fc803b000a256c52c891d191102de27885b5058632f420389d70a2d02c60108017001201c411186571a1a2fe454e8e05153236cc54d8c9d01ca47ac05b8bad12b6247c48c8a11142602c4060870b0f5a1eac15c82bb090e070c08e84dd0d15030600b80211a1a2fe40b9895b123e2eb454e8e051536327474f80e501823f4c8a1868f0a0640c2060c919123e00ec00480170d3e32345dc8b6d0fde1c1c2cb8771006502c60108017001201c41118657153236cc54d8c9d01ca19dc1da835d191a13742cb832505760af405887b5181102de00b91eb0042002403882230cae34345fc8a9d1a6e2a646d98a9b193a3a7c07280b7165a2eb44ad891f1422284c064857d0b5a03047e991430d1e14ac81840c192321a7c02d843d04760302064c021002e002403882230cae34345fc895b142624645d68a9d1c0a2a646d98a9b193a039433b83b5191a13741928688816f005c010800900e2088c32b8d0d17f22eb44ad891f016e16b42be8021002e002403882230cae34345fc8a9d1c0a2a646d98a9b193a039406484f90d1e256c31d8a1114261da41798ca6819302dc2d6857d0042005c00480710446195c6868bf9153a381454c8db315363274072895b12321a7c5098c8d087a1a243b484d9064902de00b91eb085e00142788021001201c411186571a1a2fe454c8db31536327474f8c6b007603948938677076a137422385d30ae23b2c22f8bad12b6246450883c5191902067148da9008e47ec1288cbd22dd00ee002803b07b9016e646888b07de37f43b4914880771a8c010c009000a008402d80b70ab600ec1898c4d175e24e451e85a10716170c0668106807702dc02d8009002e038c040803b008502de0108a49010300141ee405b801200841e6830b002e01c4002809f0102016c06480b7020a03d456e8a9d1ac634347028bcb17f218ec2d9895b10ce435440d86dc81eb0414002808100b6032405b80210616253c07a4105802e008404f80050102016c06480b700120f34185807102e22a7469b8ed31c0a45240488105020e13140938017079a01c41858171153a381431c86030c7634345fc8d6317962a646d98a9b193a256c08f821b053a29aa08fc0170bfa0c2c4cf895b12221b742b98654820f0c2c1e68064820b02dc2ac8429127232847bc85d3077a2764258852305120b6205bc55908720ccc18f8d9d09d60d4c05b40c985da008205bc29309450206010809f00120f34185801700e2001407184b7067202dc258805b0ab60e5c49c85d51d120c7c093803d0ae22a6c54c8a9d18d636cc6aa8e050c7618e40408a6b006a17a205bc00900420ce4071809f079a0c2c00283971272019418f405b9556008600b800500420c84636844100b6156479885fb016e03240108017000a0c84636844100b615641f481ba816f21bc79880090b42) (ReplayFast.packedGroup 6 0x12d41d48455094e2dfc4cf895b043619dc34787ab0cc9025e0028caf044602c4072807d117a358c5ab80210af614d42dd8d0d17f22a747028a991aaa36cc54d8c9d1d3e049c8e58005000215bc5918463012e1354244848f0f420af44888923102e2f3c4ea8dd501aa16c42878eb4812f03940108b23002e01c420d407d800a00046f380b100fa0394111801700e605c46868bf91ac62d5c54e8e051da62a6c64e8e9f18d60014068879b0002008401d895b011a14d459683df07b63f4c46b80970b8e246c0a984851c6a222c2cb91b91caa16ec13d84b32071025e488859917d622741c8408d800a1e6c403832710fa025c421407d800a03443cd8001004202c4111801709ea32bc017853500762f3c4698ff700fa271c2fd8129115a36a454c8d0d19da36cc5fc887912b6205c7c4891b0e2e042c046810c8217005c01080b1115a2a646f98db31536327474f8c6b01ca14d411181290ade15d42bc8111029615f429f81210d1e24ea03ec0050002034427a879b195e00ec5e78ff713aa005c421808912a633242d58c170b1e3ad423e88e31b7208c465d807d0c560e82017c005002e201c193802f0bf63baa017c8070f360c9c43e84f5005d03460028001004202c4111801700e201e454d8a9d1ac6343474f8ed316ae2fe406884cb021616ec2b8857f023a38f46678dca823b0084072844f07b60e444ad83a705f5042e0858001021f00146f3410b800202c40108535100e1494002803b035a033a068c005195e034400880170162008403c8a9d1c0a2a646d98a9b193a3a7c038800101ca088c00283db147e3644094810b0b72043c28583af056a0aec0e181c7104e0a8424386a703fa18d2087c0170162008403c8a9b1d3e004408585b9098212d40688005000228fc6c880e507b6327425384551602053c0868827105a42ec335810f090d043609480b101ca008454d8e9f07b60f7c6868bf9153236cc111895b0576246c48a80af0295042e0108017016201e41118d6316ae2a6c74f8071002228fc07283df01a22a7469b8005000216ec2b8810b08da3b0410880cf19b61d8461b410b8042088c00b80b100f2358c5ab80110b7615e42ba80d1000a00046868bf915363a7c0388a3f1b22039454e8d37193a46e46fe8b031776053c1e387ef0b221a3c0d040d18042001419b8caf004200140008a3f012e254c5e780f513aa305c6764011800a32bc05880210a6a1494002800100760302000c0210162039411180170a6e042c0688127117a15ec0008a9b1532358c5258c6b1d3e32746aa8b5707b616ec008810d00e61b2419f83410b3e047474b892f24090346002810b0f360084058853701ca088c00b810d00e605c406f8a9b1532358c6358e9f193a36cc5ab839507b614f402180d10b7612c4259811d240a0c9c09481250a160ad415d81c1070a30ac8fd81a91b5235da092c10d01620394111801700e605c402180051ac62d5c010853701a216ec0858a9b18d6327474f839507b614f4259811d1b96234c193920506822a646f9879b1bfa11544458b010c0e053c1dd87cf070a048208ec0b101ca088c23d852f0239034608680b101ca088c00b807302e2010c010853715363a7c1f1853d153237cc64e800502161e6c2ba8579237237f45818e83024a481419380d10b2e053c3e785770b7e0e1486f870c829f0f6c1ae86bd021d049601085790aea02c40728223002e01cc0b88a9b1d3e14f429b83db072a327423d811d824a0f4a086c0050042292c657410b804202c429b80e50446005c038807915362a6454e8d631d3e36cc7028b570216049c2bd852d1b3e483425384b5099606740fe87710ed20af422982b4821700845258005195e008405880e5002e01e454d8e9f072a358c5ab8a9d1a6e2a646f980710a6e088c265853d07c60d042dd85750af246e466984551d062a945fe8c1b021603442cb810d1ace081c10881c3038e0acc31886cf0d69043600b80df0162008403c8a9b1a4a3274635853701ca088c23d8d4d01fa1af44e9410b8162039400b802100f22a6c74f853d0446358c5ab8537099616ec2bc857519a62ff45528f270ae20e541a08a4b00e2037c4a18a9d1c0a34dc6928c6b000a1ba467289c901fa0d7c3b08cbd05be1e9c34a40fd8042001423d86a102d9037e51a802081ab26cc4ba8f8918f902c600280b114f5034e23d8539061902c60108a55002e00dc039802101aa21ac6868bf9153a3b4c2fd80b101c6037c0218565007600140698807197e0c9c2658391133e005c010886b153a38148258d0d17f22a646f98db3025217ec002822319ea27544eb888f197a225c43c88171f12256c38b891501fa15e40e282bc81fb005c7f2811d09f218da06ac02114aa02c407180430aca00ec00280cd0042210c47d8eb3111e04f44cb8c7d13b2275c65e80d50b62115c24d81e7021503564218807132e31f44eb8cbd10fa2764664810d138e11dc45382a3030a03140a78c128163008452a80370446005c03981711a1a2fe402180b1007603f44ad8923000a23ec42189110f360354772888e81fb0014058803b006e088c00b807302e234345fc8043153a381454d8c9d01fa005c2fd804300e600144ad80971236054c2ee81650f9e33b439e85f482cb1e6c43c8f8912ea354c110842081fb23ec07e81078f36332427689770b45))) (q (ReplayFast.packedGroup 6 0x457a0c7c001062101ee000807a8313000486c4187800242520c2c0010705060e0008e6e83030004849417f80020c8a0bdc0011d4501de000807682f300047d741778002283a0bac0011dd1050e0008142828300040a0417380020cc20a3c001028d04fe000813e82e3000462c416d80020caa07dc00101f505ae0008d18820300040804169800210aa0b2c0010889024e000809282af00040c141538002394a0a8c0011a81052e00086ea8293000437d414580021b9a09dc0010df904ae00086ec825300040ba41278002061a092c0011d1d04860008cfe823b00040bb408f8002023a08ac0011aa1043e0008430821b00040c7410b800210fa081c001066903f6000831c81eb00044d440f18002335a077c00119cd0396000832881c7000421b40df8002110a068c001089102c60008624815f000470a40a980022f8a053c0010865025e0008148810300040a2407d800236ea03cc001027501ce000817880e30004078406780020602032c00101dd01660008188808700040c8403b8002064a01cc001020210ac0c489a906aa0b241d28c69179e153408140378b2e483a017c06b00be320a010c769235900760008335087e31b200bc0010df63ec2008c2eb17e22fec6358c9d1b260d748a486c4800b000419a8938800300440008005006e0c6c3cd80170086009c05491fb03ba01947f38e8d08b9005e00b801d00e6001401b879b00020c6c010802f01ca0c1429a8219153631ac0218847004e1f3c14281950072079403390791bb100e6010802f002e007403982191ac62d5c182853500b21b240728a9b18d6001400080370086009c3e78281193a3a7c01d83730a7a14b4053803880b300bc0728021060a005c00e807304322a6c6358535000a000401b8043004e1f3c1408d25193a3a7c01d83730b5e250c0bd842313920f6c1da89f30a16165c4b88357029d010e01d800501be379a01dc005006e1e6c000831b002e00ec01382e90bf6010c40091fb03ba1a146d480650d7e0162021c01d006e00bc01085350085007600280370f36000418d802f0042005c00e84f5022a12a40578847004e30146ec91fa806f000400280971e62259405880210102132c03e8001012e0c5400b802f00f22a747698d3715363a7c03880e514963d1440386a522de167c2928036810300146578097000200140578f31062a008400b8a4b0bf6201c07a407d812e02c403e8080816300840008097062a001451a8d0300762592057c005007632ba04bc017005e008403c8d6316ae2a747698a9b1d3e0c2403880e50002045429a801d0996025c364821c812f0084184802f0a6a005c03c8d6316ae000408a801d099616ec2b88d0d17f22a747698a9b1d3e01c4002811d012e211c4a18e290846272471e8021061214d400b80791ac62d5c0008115003a132c2dd8a9b1a4a327474f8c6b01ca11ec33b83db01fa0a041ae80af0a0e2ff446d8aff0775025e0108a35005e00841848535002e01e46b18b570002045400e84cb0b7615c40388a9b1d3e2a747698d0d17f204740874039802e19dc095800100722f6c49787b12089023629f8c828103000418a8005108e250c2d78080805f00140178a7a806f000418a802109960c240028cbd0f020d6c62f402f805e00dc0468097008700143cd80010636005c010807301c60c140b88a9b18d6010c01d8847004e07943e7806703ba3f9c27682d2811b00dc0468097808600143cd80010636005c403836e811b001401b879b00020c6c00b80210a720dbc67681dd007633cc45386ae80cb13b478b4037804200bc00b807300020014184803700ca02343388171019a0a2a046c02109960c2400b8073153a358c6868ed316ae2fe41c885bb07f2256a032c037004200bc2658309002e000400285250086023418a880703763cc406685fb10de21f43b08064811b008400b807301c63a24299852915362a746868c9d1da638145fc86a5077100de0008005002e00dc18a8043100e340c2fd886f02ae00ec2d7846a80fb000418a8021002e001402188071a0617ec437815708d628fc2d74037804200bc2658309002e01cc00080e314963a2454d8a9d1ac631ac69b8ed31c0a2d5c49e8391213a00dc01d85bb108e124403e85fb011a21e43e78281050a14242368498811b005c8258021061200040028761197a083c59487a71ce501f600085af108e001409e4037802e008403980e31d122a74769909d09960e447028d371536327418480010a6614a416587690e06081c0cb82790cee0d446708ae115d20da41b58df7111613a41ae402f806e370a008cde90041000600280111bce000452680208023000452a8020800302c40728005000201f48e588bd153236cc017879b011a004440383271c7a21f40a88f8919aa25d427089c68023023400880b101ca01f445e8d6316ae2a6c74f80210af6472c0008223000a14d43648a5d14ae30b45918e02811b0014017879b002202c4072807d117a34345fc8d6316ae00842bd91cb0002088c4ad808d133e244429a85990b7500be03e80b10042004400b807301ca22f46b18b57153a3b4c54c8d550af6049c0008223000a132c2dd85271bce0e6c12440118002001404b8caf005e0084058801701ca01f445e8d6316ae15ec111920d1a1a2fe454c8d551536327474f8127073600442dd83db1a02) (q (ReplayFast.packedGroup 6 0x2fc45fd8c9d1b26194c7d2820f0212035c60441e1803e059433d41d1803e058c0818ca1014e230c2ec855b0b7a128424e8ccf129e21a20bac90103f5021600f8103010a1fcc3ff8c631f1222020b1c1d1019a290c09d4151803e16844238103001205940d68c7509ae34b4289851514f205420aac01f0b42029c0c1808111860b9c239849f04a5033600f85a1108e040c0048f9511021ca404d85f70e2a1d4c3a889ad1a65026e00f87bf0f7a011e0238d20810b007c0818afc8077007c0818843029621fc440803b100e1fcc6768753010a007c2d081471f8a2ab2042c01f0076040c0a5884310fe201c04280008023165c0084085803e3aca01dc01f0206052c421887f11021ca4004803b0f4a1c4c2fb8a43013e078201dc01f0206052c421888110fe00240d88c630efe051c04d401f803e28ec14e401f8496007c01d8297126208fa01dc24b0206007c51b8a2f01a22c9c65c809f043200ec49880990b3a3f6a00fc01f146a021451f8de6808b0bd4265853501da16ec5a98b5116aa3a7c6d98ed30566408415d401f810a0f740ba8085047e00240aa8045003e033403a895b17e22fec5f98e9f193a34bc70282990d4a412c01b828b0aba201c00a825a819b007c042823f02aa01140ba8103001203bc0a48c5d01da340c3e78ced0b1604dc175860f0e7a32ac4ad88d317e22fec6358e9f193a2a0c10983b5080a2abc14585051ee9007e042823f02aa01140ba81030012042c2ad822718da2ecc0ce913d1062162c09b82eb0962139c64980c70a02146c6d6807500424154560836506ce0994151829f019a33f47e8801f02c60162151c7cf0afa16b471d8cc50e1a25b45398dfd12b60d0c5488bf2853f0bac0638a9f047a33141428ac9159a2b3c6f98d37171a1ae449e86770bcd0996004807504ba11a41c98ed305ad05d60428174847f0a0c0baca3107b905560428155147e32ba0aac085008a00240b284f1031606b4292857102aa0f7451884ef02ea156c2de8831026e0bac076848904d6031c6c0895b0cd22fc45fd8bef18d63a7c64e8e211be6044414482bd00da16b46048349051505560aa842d1462027a042c045146e28ec51780d10276040c14f82c50546099405e80850aba201c01f88c317ee376c0db8d4a810b28ec0048075008a28dc06882a3017a134413380ed023604fc00782c90596282c4158085075227b42958b1716323a7c2868ed3204208fc80442cb9476002403a84d105922b041b380ed0ef6011469a8605010a27b42958b1716322c745418e9f1c0a2e6411880370bc50b2651d800900ea1dec0228a150b0634d4302808484cb28dc51d8a2f013e0992162c29f147628dc0688a2f164e0b1404c859d0aba079a162ca37240d0a7e51d8103146e0344517809f18dd0116022829e857701d412190088567065c27f429380ea1a92022c293049628dc51d8045054728dc790429385260a7e14b829d947e2bc214bc24b07ba28c40654293946e0e8a125ca411472092a148c6050ec618e2147c0fd021631b2145c0ed164623dc144c57d0b220d72141c103014e03fc7658557172d03fe08180ff03cd09f60a581730f36368a0d0c5331579032e081814b0d19026609d815d02e202040718043021a099c04c862f0342376c02080cb188908c61a08c8509f22d0a0e1c1c314e902162688075126241543bd80ed010a3c9c19e853b1df502160768231126201d413e808507de165c30c40858b22021213ecb9517363274697858684cf0434021862f0cb5099609d810304ca1dfc420877c84cb04ec6768c452112220a130cf9914e2084a05ac0ed1c5a07ac11c812f00f614fc69a8b9b016a181c1d988c0844f0404072855b0216079c403822702e907ae0f58f2684bb2d1c2a141f1827607c212dc201100e05c44ba8ed91bb6094414b425782e2052c681425596da00ca121c12d1f5508c62be85ad07dd088e09b877b1a6a182417580c704462b6c56c8e0d1c3234dc10b84d90212240a111c2eb057641242f48cb30c76088670c8aba843b04c48d8421981fa31ba10ac11107bd084e0768b2e83f703b428f82130b5a23041f783b11e4d01ee29f807a83e305c468140c78a7e3eb409780c683d700bc6598abb1c322ca426c8c8280c305cc0304155821e040c0f581551a2230ea0a7c14f076a0d7458085970b222cd20f5c1030bb2079c26b85bc83cf040c461418f97e6381459441419d3e327429e91a7029d01de0a0807682ff05b4032c10f02fe01940a981150282010a00bc16d002d024e2588e9d021e05240b9879902f212a404940fb89f20d0434140bd801200540d4862f1e7e196c08640a181b20eac1ed40938292024c021407b825e1ae200bc149002e01ec07d80f4808b027c01dc0bd03be21bc0a3816d029600240be80d106ea00ec0c7862f008a02820f1c1311b49077e0b681d782963c320a1c7f5197902ce1ed835d0166257205ec86f02e2051c0a5800901a21df408680430cb602f431786411bb900ee01d80430286054a0dfcb29054106ee34882391905057e2af80ae800300040af41b18002095205fc001017d06be00084f28273000409c418b8002062a030c00100c105f6000817c835b000420440638002018a0d5c0010a31005600080148353000437741a180023d6a014c0010051067600088368327000434941918002) (ReplayFast.packedGroup 6 0x3a7c69b8ed3145608c48108163127a0d147a28244830b007c0c58085000a133401d809900fa04ec06f80e3028615ec3bd807505ea05440b6880710fe40fc441881710861c5c397872d026e025469a85250c0e06120a8c2f500ea15ec0a8419d8a4a08020c5c03b00fa2c9a09fc01f0316075405e4125803e06cc0d3813e8133007c002803b024a05c4423818b00fa04ec622803f052a31cc44087530ea2363404c8301197203b429a8267023604fc00781930ae216ec5a98b5116b63a7c6aa82311d2d064e00f86c08317052437b80bc82c71334180877b1b11049600f803b000a0214266807d02762c9c092857b028601d40b182f502da201c81f8883197221fc38b872f0e5a205c421813715820d9c04a8525030b16ec5a88b551be63b4c76e85e282c72c9c03a877b0af613341778cb902a303b429a80450b762d4c5a88b5516b63a7c6aa8d37056608c410782b11d2d050e00f81870fe61ffc7c48180824b007c01d807d02762c9c4a18cb9195a23cc45488a501fe3324092856302da201c81f887f12f6287471d4125803e00ec03e8943027632e44798cad1152229407f8cc908be15c459388a70242225c0428005099a0bbc07685350b762d4c5a88b5516b631ac74f8c9d1be634dc11883db05120e9c117811b00da17d43e78187024a01d48a481fa81ff007c76f8af2817b007c0a48afc8147007c0b981490f3207a40c24085807631cc03eca510009019e03683ee8093007c423817105c6093c699403b948e0012012c01f083a384c71483bd1cfd00760c391fb0fea20fc0c04011811e05cc03b8179008603d401180251c3a0c1c2d282d4800b007c004810300220014065828305ba078403a801d021603444ad8bf117f62fcc74f8c9d1a5e3814352803700760a648258d03108e0a2c0398067100e0c6201dc00900ea04dc00a80ed00422cb4145401d803e03fc2cd85950b7a324c0ce4005803e00440818009000a007442385a1019a05440aa813b0296052403a895b17e22fec5f98e9f193a34bc70286a50532412c01b828b174601cc03388e70091001600480050276052c0a4803b0216029c0b2801508f601f201dc01f000a04ec0a4814b0022040c0048ba3014611ec17580ed0a8200ec03a895b00fa2fc45f98c6b1d3e3274702852f2096053a01dc01f020600440518ba30a8203b400482eb08f6001409d8149029613c40d68571194204dc307895b0cd22fc45fd8bef18d63a7c64e8a831be60a6c1428d4d212240841da840500da33141b881bc800b007c0088103001232fc3e7803b000a042c06880a702ca01f400a8143163d01f603a895b17f634bc14c86a517e231ac5f98bef05d603b42a082b30c1e3c8c140851f1e4e182c0dd4005803e00ec0088103197e1f3c0048ba305d601f400280a301da150413380bd0f46046c42183dd17a6220438887bd01f6256c0428bfb0ae23ef2051c01f176625fc6a14085803e040c2ec89bd1f0d001600f803b001201f403a801102062e8c1758cbf0f9e328400283dd0bb203b42a082671926046c04b895b004214045f88bfb028231ac6978369061901f600f801102062e8c01d8009063e13c40c583dd01da06b46508d9d08fe01f409b81a900aa0454051899f00422fcc7028163080e02120b1c01f020632fc3e7800917a622043d38761037e186203ec01f02062e8c0008947179d00ee00f8011020632fc3e7800903620f743cb8881102e20fc7c491fb0e2e0bac6c08cab11a600ec08580a712b603b42a0813717e22fec5f7860f07ce1e8c3348e21150637cc0e38341067a1aec15e8f750c261614886403b803e00443cb8103110232fc7c48733010a32ac4698d81001220fc8fd82eb102e0f7401d8bb3026e267c0d4826b17f60154697807c810b007c2ca8a23150101f60048bb30bb212c4124403b803e040c6c08ca102ea176464985150a220962008c01f0206058c00888470b42022c01d855d100e230c8b7807300ce0b94173819304a21d4c5ba403b803e040c008884702aa058c0f0808b027600240428075007601f42d084d103a2042c03980ed05ce267c0e08bfb1b2634bc107820d1e8a1a941398f2283a3007c04285a1108e040c0048ab903ce16f42a5849f0731022e00f85a1108e040c7ca803f110233b43a987510d8102160a4808480230024081816303c2134401d8011027605243bd8075011605d400a813705d600841c381d102160b1c4cf8bf117f63a7c64e8d9302120a2a0e8c01f0206058c0f080090076004409d8149011605d400a82eb00ea1dec1c3813709a2079c2b88d9d1582117c1b381d101da3c8c4cf852b17f207ac1d582390a7e2a3a0e8c075026e00842688223104e0bac3bd899f17f62fcc6c98d2f150638147d2820f04220424201809118120edc4654175803e328405388c28117002403a877b09a214942ae855b0b7a0bac07682c70912256c79e8bf117f62fcc6358e9f193a364c70283db05121dac0ba4011813e002401d81d1002a0bac0b180850206078409b807500421dec26880110f9e15f42d6887f0e1a205c111858101161852008c1d10206058c0f0808500121dec01d801505d6134431e813700ea008410c810b01da0b1c30786190022267a10cc1d10206058c0f0808500121dec01d801505d6134431e813700ea008405e855b03ce15c41118827133e)))) (q (q (ReplayFast.packedGroup 6 0x3e248e481b7036a3f440b4895b2326435a01fc01f020205b40108005099600ec65e87f502ce15944eb82a519ea06544cf826f18bd00be010800509960bd401d802f01da14d4057881712b62fc45fd8bef1d3e2d6c6f983db165a16ec0528507237215ec01f8b03043e32aa057c01f015e0014010802f149600ec05a857b007e05241608878807f15ec2bc85750a6a03b452584cb00ea3cf401f895b0afa16b45f9839d12dd02d60028021005e14d417a84ac815f0014017853501da008426582f500761d8465e87970f4e01d42568f3d02a20b1c2ba8579007e02d479385ad105a0fba017c0050042292c01d802f018e342424d85b101aa27ec00f80210076001417a8a4b099600bc2b880f3018e342424d85b101aa27546558075143a13dc22f80af112e256c2568bf117f62fcc2948c9d1b2634bc7028391209642cc103827904ea17d206ac01f1376036c6838cde818f007c0798005149600ec063801f01e600bc0028021149600ec06a89d913aa275c50c8cab138e23344bb8975114e117438a84a50ebd035600f80f3000a292c01d828706fa0352079c01f000a292c01d8cbd080e03cc4dc89d7114631f2079cb1b000900be00f80050042292c01d80c1005e20fc7c48ced0e2e036c4ea8cab1636225c454801f00ea205c265895b17f62fbc6978df3072201ec07985790af605a450d811b01ea1aec0078fe481e701d44ad8bf31c0a412c2658bfb1a5e0e44710881705ea12b429485330222435c1a286a501e609b40674111803e205c0b490b31436046c15e40db803e26ec4e0837d0cc500be01d8005149600bc35740cf92b643d432940c1803e00ec01580c1018f3e244ba8420818300ec01580bb005e02ba05dc01f19da36a467589f7138d02be0108879119a0522017c01f132e228c714402b803e32f420387f313ae00ac2068d20804300ec65780210076001401780a19496095a017c01f004200ec002802f09ea009c047851d07d900be00f802102e200ec0bf802f1e62059c403916f197a275c12080ce805f007c0bf8005004200ec1808535149602bc0178bcf133e27545fd8b5b017616ea017c03b004205fc0028a4b015e05c409f8535060203b426084b5133e2fc45f98c6b1d3e327470280a116460a242538f2717b600bc34b904b0e1902be00f82be804300ec0108cae815705b406d4021807602ac0b680850042075a042c01f02da13d40604021803e05fc05580050076292c0578005010a15ec17a8467003e02ac0b6803b09620084060c79b011e43746258f8910fa201c8fd87f51b5234a2010c01f02fe02ac0b68005010a00ec525813f004202be29280c0804304dc010910505b5008626084b503163a7c0508137094e3c9c017899f00422fbc5f98df31c0a085c01b870c815700ec6c0817f000a14d417780850af6119c0bf808501da02ac5918e9f031502ae002803b02fe021452580ab04fa12d426080ed0a6a0bbc2538f27170a02bc0968131190613740c58c6b1d3e32747dc9021090e15f433240af803e00ec002817f010a292c055827d094e2f0c25a84c11e4e03b429a82ef0af6256c5f88bfb17e631ac74f8c9d1b26388470280a107be00bc08880370afa1c341468769038e47a2055c4b1000a05fc04280ed0a6a0bbc2bd803b026e074405781730f36023c11a8195031631ac74f828507be1f3c2318385015502be09b81d1015e15f42d680c683a303b45918a7f05b5031e2bd899f04e2031a0bfc167007631c2042c01f0076059c054808502da201c0bf81bf812621f47c489750d8e271c2a88c688127007c65e89d7019e33542d581da810b007c01d81670152001408782ef0a6a03b404981bf010a13d40b9879b011e08cc5e7895b1fee2fc45fd89c71d3e2d6c6d4899b07b616ec0f783a706f62a8a0dfc03b1b01021600f80930076059c05480050a6a0bbc04280890ae2119a0d9cbf512b5021629a82ef007e16b44ad8bf117f62fbc74f8c9d16b637cc2dd802d0366021415782ad0c0e1aea016c53501da0f6c28383df110e0d2c34791b9005a44fa042c085036703b429a82ef15a63cec13d83df0332065c7e091b8807f03b429a82ef034e256c5f88bfb17de31ac74f8c9d16b637cc140814f007e16ea0d3c0ed0a6a0bbc2ba912721a216ea0c2ce9f193a1af40594093803e00ec0b380a901da001429a810f0962024c0c281730f36023c1198bcf12b63fdc4a48bf1138e3a7c6d4899b07b607940f783a714464042049c0930009061600f803b02ce02a40c288430296025c4a986d70ca2069c0d4c7cf01e232f43e0866d19f1069e076835d193a062e5f8895a830b00142dc803b02ce02a4076853505de02bc2be85ad12b62fc45fd8bf318d63a7c7108e0507b6031c11d83af00da09ea063c4b509820bbc2538f270e1a20b482580c7005d02be25a80ed0a6a0bbc4ad8bf118d63a7c64e9127042902a600f807d0152137c63486ff0b4a0ef44ec8523005602bc6758cdb0f7e097c2ff40a980fa02a43574167949600120aec27f0552081a06fc00301ae188a04cc00301ae0a1470b8622810b0abc15685e280fb007c1aa835301ea059a036c1f5097d00fe156806c8077007c0028099031600ec04284cd030a05c4423807d0276037c071815d188a00fc49f888100ea0c0439e87530ea214d407681930ae216ec5a98b5516b6) (q (ReplayFast.packedGroup 6 0x48404486d70c0615c4328802d00431f3c0788021197900b629a80ed05d60d745c88b8b15a62d6c70282850b76080c0ff8638805700ec17580051246245448d8283015203b429a802b0afa16b46c0806718d63a7c64e83db00d615d4016848512ba46e411c832e80d714d407682eb00da2d445aa8db31c0a01c4035805f05fa09ec0f986b080e3412c0de812280db14d407682eb0b76483425a806d00d6017c0ff8f3280db14d4076806d094e0534038406d81da0bac11d83af04f6080c03691af003101c600f84b5094e01c4608870d16e2264c3b4874a80cf007c0028923122a246c01d8283015200ac6c085ad0afa14d4076891116e6019c2b885750af228b440b807100d6017c04c84f901421da41c740a187de1b3c793868f06962e4479d83de8133007c48d89150786121449d83ef181a1da40e38993166d01c682583ef037a3234793863706961aa41ef8f470d1d019e5a98ad70a6a0bac2dd920d096a019c035805f03f23454358406796e62b5c175904b00320fbc0de81fd1e4e18dc11d80498d5a0ae2015cd81003e001401d8923050602a429a891b122a0bac488804915ae2d4c5b980710ae216e42ba8579145a019c40b87070e1600ac82540718a6a0bac2dd920d096a019c3b481c7105a13645948d150571019e07682eb0a3e385c2fa404981da31ac74f8c9d224e19dc059403b803e0014488803b1496000201dc01f000a2444491803b1496040c65080a702ea176464985150a2212aa01dc01f000a248c5258ca109e206b2015c05f00d62adc56b803b14e600ac017403b85d608e4097809903e60ada017c2eb18121a6c0f5402b8ed21c32013c6df165213e41fa4021803e2f3c4dc89dd18f9006682581ce800b007c002803b004200bc0b88847003204ec0f88f310eb229ec65f853908f61d8465e879b0f2e45d403380ed0f4e0c043d1809b00ea09842b885bb16a62d546358e9f1a6e0a047d18b23041e24f45ed81cd03921c3200cc02f00760014050801f005e05c401d8019004e00ac092880723f637640ee8da909da3f9c024402b803e001401d8019005200bc3cd82e90292256c5f88c9d004e1f3c423817101da292c0f2873d03ba033c2fa8cc10062225c3144019803e00bc0b8803b00323cc40b3880722de32f412889d704823a9200cc021000a132c017817100760c04525813f00ea0064076853512b63cf42568bf117f62fcc74f8c9d1b2634bc70283db051224f41c8904b0a0e12444b74019803e00840178171000a0c04525813f0996211c038802b22de07943e7873d003212b4294853300ea256c5fd8d931a5e0e441a28703019e015e13a82068033007c01d802f108e05c401581e51b5223ec2b880191c5100ae00f803b005e05c46818cbd005621d44eb8fe70ac2015a038c01f007600bc0b8813f108e008400285af010205a401580c105ca45bc68487bf04c618bc0388058805f007c01d802f0276029442180af016f05cc33940af803e001401d802f014a02bc2bd8843027629ec055853501da0bbc01084cb0b762d4c5aa8c6b1a6e3b4c05b840f00ea0114149893d018e21e43e78ced0e7a147a063c01f0ec232f410787a7038e216205bc53501da0bbc265857b0b762d4c74f902116a235546358b5508f635341ca853d0a5a0f8c7d18285068235b40cd8e97181204c40698c830cfa32344c78b24815f007c6a388430276025c36b88e31b95029600f803b005e04ec53d8005015614d407682ef004202940b9879b0356050c44087cf102e20fc41c8f890e2e1ccc39a80af0af604dc54f8239016a12c42dd8b5316a231ac74f8d55050a0f8c29e81351af502d600f89c7133634c2057c01f005e00ec0b981ab02761e6c4408f890e6a20fc0558a7b0042038c4a1807702f2064432d83c91b95029601d802f027600140558021014a379a055c01f0155029653d853709960bd423d80ed0f46028c2bd81370b762d4c5a88c6b1aaa084c140813520ea3452051c01f14f6132c23d81a701da14dc17a80e31286360c6e580fb11c2239425585710b762d4c5aa8e9f193a06140a0814f038a263c1b58b2480cf007c4a18dcb13723c4a017c01f007600bc0b9879b00ce210c0a5888080cf007c01d802f0f3605cc010806702ce028c403887d1f1225d42a8864721f5019e01d802f0052008400282ef01da14d452580a312b62fc45fd8c6b1d3e327454183e31fa6029403387cf19da449c39e814e80cf007c0028021007600bc0148a4b0146256c5fd8a830a6a03b45f88e9f1fa60f8c0528c9d05122cb45f78df316b631ac177879b02e621f47c4871712ea43ec25886470b7614042bc81d31e4e04cc033402f803e0084002803b05ea00bc0ef80af0a6a292c25685710af60222057c01f005e052c4218021000a00ec525840f11f600fc0788ced0e7a01d426582f512b62fec5f98d2f1c0a0e4c1c8836100f615ec7a286a5068a12b417b8b690c3618dc26e84f919c101ee00f8169012e254c11786d7077e199a01fc01f108602da017c01f0042001426582f5007600bc0b6803f1496201c0778cbf00ea256c5fd8bef17e6364c6978a831be6381414c8393072200dc8258341067e08940528093070a01ec35986091fca35e406e8f82814b15ec890403f803e00bc0b6800505ea0084080803f02ce201c0c4856510fa0e1415282371072) (ReplayFast.packedGroup 6 0x1b5a00bc0010276038c0b680650156233c00b40138002027c0058a470145002e0008f35013d000e0008a7b1972291c1f04001800600140058923000200240a5817308c1002e00f80030002001448885af0062002c0094031803e0004001884702e616bc04082e703b20774172807f05e2093412791fb02a638043c7816b08e602e2001c00102e6002400280031246052c1144025803e052c42180b6800700040048a51003e000c000817301561e6c04281490016201c012887d0c8e3e244ba8550801700045258008800700040048a51000200240b98003029208a2001c01f001600043cd8003001214d407682ef02e600144888a4b028609f448a891b004a12c4276864709c233244ec8cdb1c2641a44cb8ced1c7614442558073024e10941b0838100aa00c40268c6b1d3e08b41f183db032a0bf413d4025803e00043cd81732376041c05d887d14423e22005c01f00021e6c0018173001213d4047823314962f3c7fb89c71b52266c0f780070016045c03140038002002452880288003007c002800102e2211c00181551246052c007c0cd0115000e00080050006248c528801f000a24440a5817b02e21d6465f87bb1979000e0008a51003e211c0b885af01020b9c17280051222108c71487cb0a4236a47088cbd0e2a002c8b782631001000600f8005122200040b6800f0006248c421814b163e21fc8fd87510e9e1a040cf8c7c8007007c65080a702ea17642ac8d9b0a9212742508de08003007c001800512220bac000800f0206014c0ba8ca1014e176423984fb08b612742508f6f0106384c47783cb004a156a016c2eb021230f2015c2eb050a0a040cb81ba8003007c00289110056003c000402b803e000c00289111246043c5288103194230ec0d68c7509ae14546e4851114ee22c47b7400f94a2000e00f80051222000c0b681df0156248c0a48177001e00ac5258807012621f47c4871712ea43ec3638663143a067417a8a4b099601d448d89151246244401c83c31c6a00b42dd8b5316aa3a7c69b8ed307c60e4414c81a5040e3e0c0e1402d890a132c2ba8579237200b419e80d91df500e603a83410402233483f909d19aa0f3c57a80731d3e10941d383d6805b246c48a8923090a2574716833d05323be41eb402b803e000c00281df124605dc0b6891102d2292c4038565031233d447d80c502c2223c03c88a9045d003e00f8003000a077c4918177015605b4488800f1496201c0df400f803e043c03e8039022a04a40af80f6800700ec001800f007e008600f80cb000a24440788ced1b5220f460b89d913ee16c424d89c6801f007c01d8003081e032c0a5884300420014488809702421b5c328800f0352007c29a80ed0c06132c48881a7005a0d742b88579172238a402b80310c55003e00f80970296210c002891111f600fc0b480f119da01ec41e80b108221002001c01f004200ec17580051222248c48a891b0506132c00780ed0a6a009c0018797029204fc01587cf10f23e240ad89750ace0c3c4e388bb1956285c51180e711ca12ac08e8157084a0d841c0803100a2193c2ee80551d3e32747e98487011a0f0a02acaf516a60e342dd8341067a15d449b402b807600144918283001e14d407680210996246c0d3802b1d3e3f4c0c2402b803e0014010803b12460a0c265800f034e14d407682eb004e000c0a4879712222bd45a985bb058215c42bc815910f2336438a815b12ea00ac02a805d00ae2e441da85dd0c9e1cec45d862d08fa001c0dc405785d62b4c79d9091042619f2015c4cb1df60a641a080e0804f08f42be82891c2e0a02007c03b1b5a008401d800512460a0c265891b122a0bac03a800f0afa00ac00185290a6609e40138c9d00e22dec6c98d2f040e42cc1c8400385d6132c03a8067123624544918003193a012617584cb00ea019c024807116aa2dec2dd8d931a5e15d42bc921b08960fba015c57d05d601d403380e901ae09dc60482071576356c70c8393209600aa024c0751da638141c9904b00e2035c015400380ea132c57a8b5316e60e441c985bb209600ac2bc83ef0006044a007c01f124605a400785330a52132c48a8027193a0124413823d0b221edc24b89d109f2121460e404985d601d4033891b122a248c0358b7b1b2634bc02d83910cee42cc02b40278a6614a403a84cb1236245449182eb156e2b5c57a8b7307220e4c08290b30b6e13e4103863704d20122007c0750996246c48a89231222003c6358c9d004e15d42bc808901be01b2044c01f18d60bac413823d0b2209fc3db8199031a2742036c2eb00ce01ac5bd8d9302ba32cc0cc876911ed01ae82581bd023e125a033c93d044200da013c915123601d426582eb0b762d445aa8db31a6e3b4c702893d0726412c2fa80e901ae00ac413823d0b2209fc15c81f7004d00ae0de8545068d003e03a84cb05d62adc57a8b5316e62e5449e83910b76412c1b085710aea15e4735811b01ea003c01585f517222b4c0d08809050100ae06b8fe50c6e177c0de88270d69008600f803b000a244401588430196103c6388067004214d407682eb00d631ac74f8c9d1f72084c1ef8677069d01ae17580ed0c1e15ec29a8b5316e616ec25a84a7043613e433b868317220d345699115050a147c02f82031ba1019e00f803b005631c420780cb0296210c0028911012e))) (q (ReplayFast.packedGroup 6 0x435440d80230c32165c36e870d12b62fec6c98d2f15060a642f78dfd04120ac416d40238002008403a8013079a03e4005838701b203ac011895b122e1b7431d86df16f619946978a8316fe0a6422a8b9f0b020ea40f140238002002c07580d900ea03e41e68bfb17e6364c6978e05053200dc31d85ef18120822010c00100ea0f3407c800b070e003425b80ed058e00f430c860f12b6165c7938bf9179a1f4c86a90d28027003400980148033000400f800f00ea002c00683cd014e32840bb84b701da292430c84f90026025c4a98ec9002e205c3e98bc7179632745fa8e1906ba256c31c88d502dd005e00f896b1c9a27642de8f788027000400580ed096e0f3441080118cba1f4a007cd8100022924005800d02ca001407684b709e203e400780110c1e005c5e38bd1179631ac74f8c9d1c422fd41da867709ba111c7fc85710032207c00980208033000407c8243043a29cc10d895a802f0004005800d09e22924007801102ca001407684b701f20f343e990d51036004c00b85251ff215c40108b91171600645698e05110a13e426c80330c322da45b7805f16660a9c53940218002206c07684b7076a0d742cb86dd1b32256c6e980ac80332e2c64e8e0517e2256c48e8f630dba095200bc0011036002c07684b701f20f3400c8b91002e2b4c27c9091183e017c30c40198002206c07684b701f20ed41ae85970dba36644ad87012121005e0008b91193a2b4c5f888c70d3a256a009c00b11a617b2008c01f02ca025c4a988e91d91003e000801f001600340b2800501da12dc27880f9079a20843e98bc717a231ac64e8e2104260ed426e800f1ff20b0c2b88012801f000425b800b01da0f3441087d3178e32741ae853f076a13742cb869901f231ac8938bcb1c322f446c98a49001a14942de848916524454017400b801e32e40008a4f14f6000400783cd001a042c00284b7001602fc41087d317962fd44cf8001003e156c0858ca11ef211640f6400b800200340858005001e002c07c8011002e014c00c801d83662f2a00cc001003e002c007800d0022005c085800501f2014c03a84b7079a1f4c86a881710361abc09e895b112e15c45fd8bf31506381431c8037006a382a00bc01f0ab6042c650809712a626647bc40118002007c0058075001a042c00284b701f20f3441087d3178e2f445e58c6b1b26388470c8f992292136470f8d15002215c46508013826e2fb2008c00101f2002c1e69149021600147cc84b7001e156c7bc85d30a0212c412e8cb301ae0a02007c00115562934000400b8002003c04f800b149e31c2007c00b18e6003652a80008017000c6e14005803e03945d140039492000600f80051222000409d800302e2211c43f88810016371c0c0879b0f7a0032005c01f000204ec0018171108e220443f80051222002c622875113f631f2005c0010276000c0078a47003e002c000813b0006003c29b8011099605c4423887f0f9e220400289111e6232f418080ed0ad6026c3de85711fce31f42dd89bd136a072a008c01f000204ec0018171108e21fc4408729000a2444658822b195e23843d2875118f9002e00f80010276000c0b8884710fe22043948005122229a453d8dc3119e1e944d08cb88007000409d80270006050c523801f002e0044001801301da009c177800b000204ec0a185370af6061c3e78173000a1e6c0128881125e04dc40b883f10723e2454f87170e661cd411c80b5096216ec5a98b5118d63a7c6d982850a7a0f8c38d859e802f000c000813b028632a40134013803e000409d801c8023000409d80030286009c52380288017000409d80030286038c0308633001600443cd88cf0f31004600f800101c6000c09d817900ee054c0308143000a24442f5800b0792045c011816b02e6220441f81908017007c00180010276038c0308143000a244400885ea8007007c013800102760014001801305ea15ec0058c73099600840b680ab100e005c43f903f11062b8c03a881710861cbc3968929125e025429285bb16a22d546d98ed31c0a435c0159009048e0062010c001001631cc0098003004e008459380ed0a6a132c17a857b0b762d4c74f902116aa3b4c69b8c6b02c601d40e281c7210200b42be851e804300c40098003004e00040058c7309960bd42bd85350b762d5469b8d830042011403a893d018d00c600180ed0026009c29a8001001631cc26582f50af616ec5a98e9f20422d446d98005125e04dc1f18b2d07be167c5f68341038a1ab464681bb056900ae0348efc8017009c000813b0016291c0554017803e05b4000813b017a47ec41f877f1101002e00f8003004e14dc009857b05ea0014076847b0016183c3d18017099616ec5a98b5116aa31ac74f8db31a9a084c142909120420f6c1ef819b18120fcc1fb8341057a1d1442c8743164a00ac79340278002027a00bc47b0a820bac3d180ed026e24bc494857b099616ec5a98b5118d63a7c6d98d4d04260a1484883db07be167c5f6819b18120fcc1a08745152d004e00f8003000204ec002891101c6027c0098de718e62c9c4798cad099e225c45288a71152048407f85710b56332400b816d100e21fc81f883f143a25ec2ff401785ea03b429a80270b762d4c74f8c9d07b6235c0244013803e000400289110276000c31985eb11c6005c0098843012e) (q (ReplayFast.packedGroup 5 0x3400188c308e613ec250849f0326205c3e98bc7193a001c07686bd15ee2f245158bcb1c322f446c984170e2e0c0c26880750522240459480c301220912003c001003e002c00785a1000a034407e8003118629142ad40058002293c001c00f000a004c00f800f07ba001c005828f0022105c001855d101a0d62008c0110029004e00083dd1492005a008c01f001e002c1278c930345001e000800f07ba0f3425b80070026000400f8005001e0f7452480170a2e004200bc01f0dc1004e40b80868023000400f800f07ba002c0038a490b4203f42ea8c9313b23484037896a800f003c005828f01fa02040538175030630e46498513000d001600f8001001e002c14785a101fa00341e68075002603440d788c3000a176426180ed1926144c28a8015102e004200ac01f0016003c2d080fd008d001e00f800b001e03f42d0813909fa22fc0038041022e0162009c001001a01d4007800b051e0f34009802502ee248c4cf8bf117f62fcc64e8d2f1c0a1a9414c86390c7613645948091052200dc3038def0d9e189c06c820505423c9c64689cf11b9004e000800d00ea002c1e684b7060603b432e86190cb241dc40e86dd133e063c067400f9bd20002006c001003e002c00680fd03c205942d085d9148a13c2006cdfb0001002e000800b013e294c0058de70002002c526809e80170004527800d0026005c005801502f9002e0008017001e003407c83cd096e00f4005801d0fa5002e000800b001e005c07c84b701da183c006803d0026206c40f895b17e22fec6358e9f193a364c54183b506ba0064010805d0cbe08e4056858502310086000881f1036002c07684b701f20f3430a82ab03361c3200cc00101f2002c25b8213103e03b43078889110e0eb4274837f07b2006434b8389055e0ffa00cc001103e206c41080f9079a452430a8f2716de1c3430b84c9150a320a00bc001003e004c007800d0016029c0bb84b701da005c5e38c9d06ba194400c81b1028a025c4a98ec90dae1b5442486210c3e1e141c084db18310066000801f001a05dc25b800b01da005c5e38c9d06ba03e4635912704262f2c5fa8bd11c42364c74f8ca1014e003c41086bd1492256c488891b0d5600648a18fd3074e149423884aa8033000400580ed096e03e41e6888b016637f425c81c50416124a00bc001003e00340bb84b71942029c1e687d31492205c410916b012e005c76440138002002c007800d01f20f3403a801900260084012802317a22f2c6c98d2f17ea386414c895b012218e431d891d1ec638d45b68d6700950096000801f0f9e130c33080c8804700040108075079a03e4005838710ce) (ReplayFast.packedGroup 3 0x3c004801f0016003400780fd0b42000c42a814705ce0004068812b1d4e0434021804f0c86006c04e40018002293c000801f0016000c42a800f0b4203f40a382e507ba00141278c9314923562002c001003e003c00183dd001629241e88cab0002007c005800f0b4203f400183dd10aa05542e4828f01da0c0c25b800d028e0b9411b82e7038201d44ad8bf117f631ac6c98281018614942e140038002007c005800f0b4203f40018007000a03444618a450ab9001e00f80030016003c2d080fd001a0014068800715ee2c9c00f8001079a12dc005800f0b42001406880fd0bb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok693418 : (runProg 6 (evenMask 217) (s693418,get4 s693418 0) p693418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h24 h40 h64 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s693418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2368,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z580,(R u118 Z3202 118),Z580,Z580⟩,⟨(R Z1171 u24 24),Z3845,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R (R Z1763 u97 97) u114 114)⟩,⟨⟨Z177,(R Z2486 u128 128),Z177,Z177⟩,⟨Z695,Z3338,Z695,Z695⟩,(R u89 Z1322 89),Z1942⟩,⟨⟨Z287,(R u118 Z2775 118),Z287,Z287⟩,⟨Z789,Z3521,Z789,Z789⟩,Z1447,Z2080⟩,⟨⟨Z395,(R (R Z2996 u114 114) u121 121),Z395,Z395⟩,⟨(R Z986 u81 81),Z3666,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1567,Z2255⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2391,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z603,Z3255,Z603,Z603⟩,⟨Z1198,Z3874,Z1198,Z1198⟩,Z1798⟩,⟨⟨Z193,(R Z2600 u52 52),Z193,Z193⟩,⟨Z721,Z3397,Z721,Z721⟩,(R u89 Z1371 89),(R u118 Z1970 118)⟩,⟨⟨Z304,Z2796,Z304,Z304⟩,⟨Z813,Z3553,Z813,Z813⟩,(R u89 Z1492 89),(R u41 Z2125 41)⟩,⟨⟨Z478,Z3042,Z478,Z478⟩,⟨(R u116 Z1034 116),Z3701,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1589,Z2271⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2415,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z627,(R u64 Z3274 64),Z627,Z627⟩,⟨Z1242,Z3904,Z1242,Z1242⟩,Z1853⟩,⟨⟨(R u65 Z232 65),(R u116 Z2671 116),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z752,Z3441,Z752,Z752⟩,Z1406,Z2012⟩,⟨⟨Z332,Z2821,Z332,Z332⟩,⟨Z896,Z3591,Z896,Z896⟩,Z1520,(R u41 Z2174 41)⟩,⟨⟨Z512,(R u116 Z3093 116),Z512,Z512⟩,⟨Z1072,Z3756,Z1072,Z1072⟩,Z1635,(R u105 Z2313 105)⟩⟩,⟨⟨⟨Z151,Z2435,Z151,Z151⟩,⟨(R Z667 u73 73),Z3318,(R Z667 u73 73),(R Z667 u73 73)⟩,(R u25 Z1289 25),Z1891⟩,⟨⟨Z261,(R u118 (R u113 Z2712 113) 118),Z261,Z261⟩,⟨Z772,Z3488,Z772,Z772⟩,Z1430,Z2060⟩,⟨⟨Z351,(R u118 Z2870 118),Z351,Z351⟩,⟨Z936,Z3637,Z936,Z936⟩,Z1544,Z2223⟩,⟨⟨Z547,Z3147,Z547,Z547⟩,⟨(R u118 Z1130 118),Z3783,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1724,Z2343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2372,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z587,Z3211,Z587,Z587⟩,⟨Z1180,Z3850,Z1180,Z1180⟩,Z1772⟩,⟨⟨Z181,(R u49 Z2495 49),Z181,Z181⟩,⟨Z699,Z3345,Z699,Z699⟩,Z1341,(R (R Z1948 u40 40) u54 54)⟩,⟨⟨Z291,(R u118 (R Z2782 u114 114) 118),Z291,Z291⟩,⟨Z794,Z3527,Z794,Z794⟩,(R u25 Z1459 25),(R u41 Z2086 41)⟩,⟨⟨Z400,Z3006,Z400,Z400⟩,⟨Z992,Z3672,Z992,Z992⟩,Z1572,Z2259⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2398,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z611,(R Z3260 u128 128),Z611,Z611⟩,⟨Z1229,Z3881,Z1229,Z1229⟩,(R Z1814 u97 97)⟩,⟨⟨(R u1 Z201 1),(R u116 (R u113 Z2605 113) 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z736,Z3417,Z736,Z736⟩,(R u89 Z1381 89),Z1989⟩,⟨⟨Z309,Z2803,Z309,Z309⟩,⟨Z817,Z3560,Z817,Z817⟩,Z1503,(R u105 Z2144 105)⟩,⟨⟨Z497,(R Z3051 u121 121),Z497,Z497⟩,⟨Z1044,Z3712,Z1044,Z1044⟩,Z1596,(R u41 Z2277 41)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2422,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z643 u9 9),(R u64 Z3278 64),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1247,Z3910,Z1247,Z1247⟩,(R u116 Z1861 116)⟩,⟨⟨(R u65 Z239 65),(R u116 (R Z2675 u114 114) 116),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z758,Z3451,Z758,Z758⟩,Z1410,Z2019⟩,⟨⟨Z336,Z2828,Z336,Z336⟩,⟨Z900,Z3608,Z900,Z900⟩,Z1529,(R u41 Z2185 41)⟩,⟨⟨Z520,Z3105,Z520,Z520⟩,⟨Z1084,Z3760,Z1084,Z1084⟩,Z1643,(R u105 Z2320 105)⟩⟩,⟨⟨⟨Z155,Z2462,Z155,Z155⟩,⟨Z677,Z3322,Z677,Z677⟩,(R u25 Z1293 25),Z1900⟩,⟨⟨Z265,(R u113 Z2719 113),Z265,Z265⟩,⟨Z777,Z3496,Z777,Z777⟩,Z1434,Z2064⟩,⟨⟨(R Z375 u40 40),(R u118 Z2882 118),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z944,Z3644,Z944,Z944⟩,Z1549,Z2232⟩,⟨⟨(R Z559 u73 73),Z3158,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u118 Z1137 118),Z3820,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z1728,Z2347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2376,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z591,(R u64 Z3219 64),Z591,Z591⟩,⟨Z1185,Z3857,Z1185,Z1185⟩,Z1782⟩,⟨⟨Z185,(R u49 Z2531 49),Z185,Z185⟩,⟨Z707,Z3363,Z707,Z707⟩,(R u25 Z1352 25),(R u118 Z1958 118)⟩,⟨⟨Z295,Z2787,Z295,Z295⟩,⟨Z805,Z3533,Z805,Z805⟩,(R u89 Z1478 89),(R u105 Z2102 105)⟩,⟨⟨Z404,(R Z3020 u57 57),Z404,Z404⟩,⟨(R (R Z1014 u24 24) u52 52),Z3679,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1581,Z2263⟩⟩,⟨⟨⟨Z88,Z2402,Z88,Z88⟩,⟨Z615,(R u64 Z3266 64),Z615,Z615⟩,⟨Z1233,Z3892,Z1233,Z1233⟩,Z1820⟩,⟨⟨(R u1 Z212 1),(R u113 Z2616 113),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z742,Z3424,Z742,Z742⟩,Z1394,Z1997⟩,⟨⟨Z317,Z2807,Z317,Z317⟩,⟨Z821,Z3568,Z821,Z821⟩,Z1511,(R u105 Z2148 105)⟩,⟨⟨Z501,(R Z3076 u52 52),Z501,Z501⟩,⟨Z1051,Z3733,Z1051,Z1051⟩,Z1600,(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2426,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z648,(R u64 Z3282 64),Z648,Z648⟩,⟨(R u25 Z1256 25),Z3916,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1871⟩,⟨⟨Z250,(R u116 (R Z2680 u114 114) 116),Z250,Z250⟩,⟨Z763,Z3456,Z763,Z763⟩,Z1414,Z2024⟩,⟨⟨Z343,Z2832,Z343,Z343⟩,⟨(R Z908 u17 17),Z3614,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1536,(R u105 Z2199 105)⟩,⟨⟨Z530,(R Z3127 u57 57),Z530,Z530⟩,⟨Z1100,Z3764,Z1100,Z1100⟩,Z1653,Z2331⟩⟩,⟨⟨⟨Z159,Z2468,Z159,Z159⟩,⟨Z681,Z3326,Z681,Z681⟩,Z1314,Z1913⟩,⟨⟨Z276,(R u113 Z2726 113),Z276,Z276⟩,⟨Z781,Z3506,Z781,Z781⟩,Z1438,Z2069⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z2970 u57 57),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z956,Z3652,Z956,Z956⟩,Z1553,Z2238⟩,⟨⟨Z565,Z3177,Z565,Z565⟩,⟨Z1148,Z3827,Z1148,Z1148⟩,(R Z1736 u33 33),Z2357⟩⟩⟩,⟨⟨⟨⟨Z61,Z2384,Z61,Z61⟩,⟨Z598,Z3250,Z598,Z598⟩,⟨Z1191,Z3868,Z1191,Z1191⟩,(R Z1789 u33 33)⟩,⟨⟨Z189,(R u49 Z2586 49),Z189,Z189⟩,⟨Z717,Z3392,Z717,Z717⟩,Z1366,(R u118 Z1966 118)⟩,⟨⟨Z299,Z2792,Z299,Z299⟩,⟨Z809,Z3539,Z809,Z809⟩,(R u89 Z1485 89),(R u41 Z2119 41)⟩,⟨⟨Z471,Z3031,Z471,Z471⟩,⟨(R u116 Z1024 116),Z3686,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1585,Z2267⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2411,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z620,(R u64 Z3270 64),Z620,Z620⟩,⟨Z1238,Z3898,Z1238,Z1238⟩,(R (R Z1843 u40 40) u52 52)⟩,⟨⟨(R u65 Z225 65),(R u116 Z2661 116),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z747,Z3434,Z747,Z747⟩,Z1402,(R Z2001 u40 40)⟩,⟨⟨Z328,Z2817,Z328,Z328⟩,⟨Z825,Z3577,Z825,Z825⟩,Z1516,(R u105 Z2153 105)⟩,⟨⟨(R Z506 u73 73),(R u116 Z3086 116),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1067 u17 17),Z3746,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R u64 Z1613 64),(R u105 Z2303 105)⟩⟩,⟨⟨⟨Z147,Z2431,Z147,Z147⟩,⟨Z658,(R u64 Z3287 64),Z658,Z658⟩,(R u89 Z1273 89),Z1879⟩,⟨⟨Z257,(R u49 Z2698 49),Z257,Z257⟩,⟨Z768,Z3463,Z768,Z768⟩,Z1426,Z2028⟩,⟨⟨Z347,Z2840,Z347,Z347⟩,⟨(R (R Z931 u81 81) u114 114),Z3618,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1540,(R u105 Z2209 105)⟩,⟨⟨Z543,Z3135,Z543,Z543⟩,⟨(R (R Z1118 u24 24) u54 54),Z3771,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,(R Z1657 u128 128),Z2339⟩⟩,⟨⟨⟨Z173,(R Z2482 u128 128),Z173,Z173⟩,⟨Z690,Z3332,Z690,Z690⟩,(R u89 Z1318 89),(R Z1923 u97 97)⟩,⟨⟨Z283,(R u118 Z2768 118),Z283,Z283⟩,⟨Z785,Z3512,Z785,Z785⟩,Z1442,Z2073⟩,⟨⟨Z389,Z2988,Z389,Z389⟩,⟨Z967,Z3658,Z967,Z967⟩,Z1559,Z2242⟩,⟨⟨Z573,Z3191,Z573,Z573⟩,⟨Z1166,Z3831,Z1166,Z1166⟩,Z1753,Z2364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2369,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z581,Z3203,Z581,Z581⟩,⟨(R Z1172 u24 24),Z3847,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1765⟩,⟨⟨Z178,(R Z2487 u128 128),Z178,Z178⟩,⟨Z696,Z3339,Z696,Z696⟩,(R u89 Z1323 89),(R (R Z1945 u40 40) u54 54)⟩,⟨⟨Z288,(R u118 Z2776 118),Z288,Z288⟩,⟨Z790,Z3522,Z790,Z790⟩,(R u25 Z1452 25),Z2081⟩,⟨⟨Z396,(R (R Z2997 u114 114) u121 121),Z396,Z396⟩,⟨(R Z988 u81 81),Z3668,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1568,Z2256⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2392,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z605,Z3256,Z605,Z605⟩,⟨Z1199,Z3875,Z1199,Z1199⟩,Z1808⟩,⟨⟨Z194,(R u116 (R u113 Z2602 113) 116),Z194,Z194⟩,⟨Z722,Z3399,Z722,Z722⟩,(R u89 Z1378 89),Z1972⟩,⟨⟨Z305,Z2797,Z305,Z305⟩,⟨Z814,Z3555,Z814,Z814⟩,Z1497,(R u41 Z2126 41)⟩,⟨⟨(R Z483 u9 9),Z3043,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u116 Z1035 116),Z3703,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1593,Z2272⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2416,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z628,(R u64 Z3275 64),Z628,Z628⟩,⟨Z1243,Z3907,Z1243,Z1243⟩,(R u116 Z1854 116)⟩,⟨⟨(R u65 Z233 65),(R u116 Z2672 116),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z755,Z3445,Z755,Z755⟩,Z1407,Z2013⟩,⟨⟨Z333,Z2822,Z333,Z333⟩,⟨Z897,Z3594,Z897,Z897⟩,Z1522,(R u41 Z2181 41)⟩,⟨⟨Z517,Z3094,Z517,Z517⟩,⟨Z1076,Z3757,Z1076,Z1076⟩,Z1637,(R u105 Z2314 105)⟩⟩,⟨⟨⟨Z152,(R u64 Z2438 64),Z152,Z152⟩,⟨(R Z669 u73 73),Z3319,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u25 Z1290 25),(R Z1896 u33 33)⟩,⟨⟨Z262,(R u118 (R u113 Z2713 113) 118),Z262,Z262⟩,⟨Z773,Z3491,Z773,Z773⟩,Z1431,Z2061⟩,⟨⟨Z352,Z2876,Z352,Z352⟩,⟨Z941,Z3639,Z941,Z941⟩,Z1545,Z2228⟩,⟨⟨Z548,(R Z3152 u121 121),Z548,Z548⟩,⟨(R u118 Z1131 118),Z3789,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1725,Z2344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2373,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z588,(R u64 Z3214 64),Z588,Z588⟩,⟨Z1181,Z3854,Z1181,Z1181⟩,Z1773⟩,⟨⟨Z182,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z182,Z182⟩,⟨Z703,Z3347,Z703,Z703⟩,(R u25 Z1342 25),(R (R Z1950 u40 40) u54 54)⟩,⟨⟨Z292,(R u118 (R Z2783 u114 114) 118),Z292,Z292⟩,⟨Z795,Z3528,Z795,Z795⟩,(R u25 Z1464 25),(R u41 Z2090 41)⟩,⟨⟨Z401,Z3017,Z401,Z401⟩,⟨(R Z1010 u24 24),Z3674,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1573,Z2260⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2399,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z612,(R Z3261 u128 128),Z612,Z612⟩,⟨Z1230,Z3887,Z1230,Z1230⟩,(R Z1815 u97 97)⟩,⟨⟨(R u1 Z206 1),(R u113 Z2612 113),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z737,Z3418,Z737,Z737⟩,(R u89 Z1382 89),Z1993⟩,⟨⟨Z310,Z2804,Z310,Z310⟩,⟨Z818,Z3561,Z818,Z818⟩,Z1508,(R u105 Z2145 105)⟩,⟨⟨Z498,Z3052,Z498,Z498⟩,⟨Z1045,Z3716,Z1045,Z1045⟩,Z1597,(R u41 Z2281 41)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2423,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z644 u9 9),(R u64 Z3279 64),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1249,Z3911,Z1249,Z1249⟩,(R u116 Z1863 116)⟩,⟨⟨Z244,(R u116 (R Z2676 u114 114) 116),Z244,Z244⟩,⟨Z759,Z3452,Z759,Z759⟩,Z1411,Z2020⟩,⟨⟨Z340,Z2829,Z340,Z340⟩,⟨Z901,Z3609,Z901,Z901⟩,Z1530,Z2195⟩,⟨⟨Z521,Z3120,Z521,Z521⟩,⟨(R Z1093 u81 81),Z3761,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1644,(R u105 Z2321 105)⟩⟩,⟨⟨⟨Z156,Z2463,Z156,Z156⟩,⟨Z678,Z3323,Z678,Z678⟩,(R u25 Z1294 25),Z1901⟩,⟨⟨Z266,(R u113 Z2720 113),Z266,Z266⟩,⟨Z778,Z3500,Z778,Z778⟩,Z1435,Z2065⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R u116 Z2885 116),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z945,Z3647,Z945,Z945⟩,Z1550,Z2233⟩,⟨⟨(R Z560 u73 73),(R u64 Z3162 64),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u118 Z1140 118),Z3821,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1729,Z2348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2377,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z593,(R u64 Z3220 64),Z593,Z593⟩,⟨Z1186,Z3860,Z1186,Z1186⟩,Z1783⟩,⟨⟨Z186,(R u49 Z2532 49),Z186,Z186⟩,⟨Z708,Z3366,Z708,Z708⟩,(R u25 Z1353 25),(R u118 Z1960 118)⟩,⟨⟨Z296,Z2789,Z296,Z296⟩,⟨Z806,Z3534,Z806,Z806⟩,(R u89 Z1479 89),(R u105 Z2106 105)⟩,⟨⟨Z405,(R Z3021 u57 57),Z405,Z405⟩,⟨(R (R Z1015 u24 24) u52 52),Z3680,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1582,Z2264⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2403,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z616,(R u64 Z3267 64),Z616,Z616⟩,⟨Z1235,Z3893,Z1235,Z1235⟩,(R (R Z1839 u40 40) u52 52)⟩,⟨⟨(R u1 Z213 1),(R u113 Z2617 113),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z743,Z3427,Z743,Z743⟩,Z1399,(R Z1998 u40 40)⟩,⟨⟨Z318,Z2813,Z318,Z318⟩,⟨Z822,Z3572,Z822,Z822⟩,Z1512,(R u105 Z2149 105)⟩,⟨⟨Z502,(R u116 Z3080 116),Z502,Z502⟩,⟨Z1052,Z3735,Z1052,Z1052⟩,Z1605,(R u41 Z2293 41)⟩⟩,⟨⟨⟨Z139,Z2427,Z139,Z139⟩,⟨Z652,(R u64 Z3283 64),Z652,Z652⟩,(R u25 Z1257 25),Z1873⟩,⟨⟨Z251,Z2681,Z251,Z251⟩,⟨Z765,Z3458,Z765,Z765⟩,Z1416,Z2025⟩,⟨⟨Z344,Z2833,Z344,Z344⟩,⟨Z920,Z3615,Z920,Z920⟩,Z1537,(R u105 Z2200 105)⟩,⟨⟨Z531,(R Z3131 u57 57),Z531,Z531⟩,⟨Z1101,Z3765,Z1101,Z1101⟩,(R Z1654 u128 128),Z2333⟩⟩,⟨⟨⟨Z160,Z2470,Z160,Z160⟩,⟨Z683,Z3327,Z683,Z683⟩,(R u89 Z1315 89),(R Z1918 u97 97)⟩,⟨⟨Z277,(R u118 Z2762 118),Z277,Z277⟩,⟨Z782,Z3508,Z782,Z782⟩,Z1439,Z2070⟩,⟨⟨Z380,(R Z2971 u57 57),Z380,Z380⟩,⟨(R Z958 u17 17),Z3653,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1555,Z2239⟩,⟨⟨Z567,(R Z3183 u54 54),Z567,Z567⟩,⟨Z1161,Z3828,Z1161,Z1161⟩,(R Z1737 u33 33),Z2358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z2386,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z599,Z3251,Z599,Z599⟩,⟨Z1195,Z3869,Z1195,Z1195⟩,(R Z1791 u33 33)⟩,⟨⟨Z190,(R u49 Z2587 49),Z190,Z190⟩,⟨Z718,Z3393,Z718,Z718⟩,(R u89 Z1368 89),(R u118 Z1967 118)⟩,⟨⟨Z300,Z2793,Z300,Z300⟩,⟨Z810,Z3540,Z810,Z810⟩,(R u89 Z1486 89),(R u41 Z2121 41)⟩,⟨⟨Z472,Z3032,Z472,Z472⟩,⟨Z1027,Z3688,Z1027,Z1027⟩,Z1586,Z2268⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2412,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z621,(R u64 Z3271 64),Z621,Z621⟩,⟨Z1239,Z3901,Z1239,Z1239⟩,(R (R Z1844 u40 40) u52 52)⟩,⟨⟨(R u65 Z226 65),(R u116 Z2662 116),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z748,Z3436,Z748,Z748⟩,Z1403,(R Z2002 u40 40)⟩,⟨⟨Z329,Z2818,Z329,Z329⟩,⟨Z883,Z3578,Z883,Z883⟩,Z1517,Z2169⟩,⟨⟨(R Z507 u73 73),(R u116 Z3087 116),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R Z1068 u17 17),Z3749,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1627 u24 24),(R u105 Z2307 105)⟩⟩,⟨⟨⟨Z148,Z2432,Z148,Z148⟩,⟨Z659,(R u64 Z3288 64),Z659,Z659⟩,(R u89 Z1277 89),Z1880⟩,⟨⟨Z258,(R u49 Z2700 49),Z258,Z258⟩,⟨Z769,Z3464,Z769,Z769⟩,Z1427,Z2029⟩,⟨⟨Z348,(R (R (R (R Z2863 u24 24) u40 40) u52 52) u54 54),Z348,Z348⟩,⟨(R (R Z932 u81 81) u114 114),Z3619,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1541,(R u105 Z2210 105)⟩,⟨⟨Z544,Z3140,Z544,Z544⟩,⟨(R (R Z1119 u24 24) u54 54),Z3773,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,(R Z1658 u128 128),Z2340⟩⟩,⟨⟨⟨Z174,Z2483,Z174,Z174⟩,⟨Z692,Z3333,Z692,Z692⟩,(R u89 Z1319 89),Z1924⟩,⟨⟨Z284,(R u118 Z2769 118),Z284,Z284⟩,⟨Z786,Z3514,Z786,Z786⟩,Z1444,Z2074⟩,⟨⟨Z391,Z2991,Z391,Z391⟩,⟨Z968,Z3660,Z968,Z968⟩,Z1561,Z2243⟩,⟨⟨Z574,(R u118 Z3192 118),Z574,Z574⟩,⟨Z1167,Z3832,Z1167,Z1167⟩,Z1756,Z2365⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2370,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z584,(R u118 Z3204 118),Z584,Z584⟩,⟨(R Z1173 u24 24),Z3848,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1770⟩,⟨⟨Z179,(R u49 Z2490 49),Z179,Z179⟩,⟨Z697,Z3340,Z697,Z697⟩,(R u89 Z1324 89),(R Z1946 u40 40)⟩,⟨⟨Z289,(R u118 Z2780 118),Z289,Z289⟩,⟨Z791,Z3524,Z791,Z791⟩,(R u25 Z1453 25),Z2082⟩,⟨⟨Z397,Z2999,Z397,Z397⟩,⟨Z989,Z3670,Z989,Z989⟩,Z1570,Z2257⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2396,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z607,(R Z3258 u128 128),Z607,Z607⟩,⟨Z1200,Z3877,Z1200,Z1200⟩,Z1809⟩,⟨⟨(R u1 Z195 1),(R u116 (R u113 Z2603 113) 116),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z723,Z3412,Z723,Z723⟩,(R u89 Z1379 89),Z1977⟩,⟨⟨Z306,Z2801,Z306,Z306⟩,⟨Z815,Z3557,Z815,Z815⟩,Z1500,(R u41 Z2127 41)⟩,⟨⟨(R Z484 u9 9),Z3044,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1036,Z3704,Z1036,Z1036⟩,Z1594,Z2273⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2417,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z632,(R u64 Z3276 64),Z632,Z632⟩,⟨Z1244,Z3908,Z1244,Z1244⟩,(R u116 Z1856 116)⟩,⟨⟨(R u65 Z237 65),(R u116 Z2673 116),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z756,Z3446,Z756,Z756⟩,Z1408,Z2016⟩,⟨⟨Z334,Z2823,Z334,Z334⟩,⟨Z898,Z3598,Z898,Z898⟩,Z1523,(R u41 Z2182 41)⟩,⟨⟨Z518,(R u116 Z3098 116),Z518,Z518⟩,⟨Z1082,Z3758,Z1082,Z1082⟩,Z1638,(R u105 Z2315 105)⟩⟩,⟨⟨⟨Z153,(R u64 Z2447 64),Z153,Z153⟩,⟨(R Z670 u73 73),Z3320,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u25 Z1291 25),(R Z1897 u33 33)⟩,⟨⟨Z263,(R u118 (R u113 Z2714 113) 118),Z263,Z263⟩,⟨Z774,Z3493,Z774,Z774⟩,Z1432,Z2062⟩,⟨⟨Z353,(R u118 (R u116 Z2878 116) 118),Z353,Z353⟩,⟨Z942,Z3641,Z942,Z942⟩,Z1546,Z2230⟩,⟨⟨Z556,(R Z3156 u121 121),Z556,Z556⟩,⟨(R u118 Z1134 118),Z3801,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z1726,Z2345⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2374,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z589,(R u64 Z3216 64),Z589,Z589⟩,⟨Z1182,Z3855,Z1182,Z1182⟩,Z1774⟩,⟨⟨Z183,(R u113 Z2511 113),Z183,Z183⟩,⟨Z704,Z3349,Z704,Z704⟩,(R u25 Z1343 25),(R u118 Z1953 118)⟩,⟨⟨Z293,(R u118 (R Z2785 u114 114) 118),Z293,Z293⟩,⟨Z797,Z3530,Z797,Z797⟩,Z1471,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z402,Z3018,Z402,Z402⟩,⟨(R (R Z1011 u24 24) u52 52),Z3675,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1575,Z2261⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2400,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z613,(R Z3262 u128 128),Z613,Z613⟩,⟨Z1231,Z3888,Z1231,Z1231⟩,(R Z1817 u97 97)⟩,⟨⟨(R u1 Z207 1),(R u113 Z2614 113),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z738,Z3420,Z738,Z738⟩,(R u89 Z1383 89),Z1994⟩,⟨⟨Z314,Z2805,Z314,Z314⟩,⟨Z819,Z3564,Z819,Z819⟩,Z1509,(R u105 Z2146 105)⟩,⟨⟨Z499,(R u64 Z3064 64),Z499,Z499⟩,⟨Z1046,Z3718,Z1046,Z1046⟩,Z1598,(R u41 Z2283 41)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2424,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z646,(R u64 Z3280 64),Z646,Z646⟩,⟨Z1250,Z3914,Z1250,Z1250⟩,(R u116 Z1864 116)⟩,⟨⟨Z247,(R u116 (R Z2677 u114 114) 116),Z247,Z247⟩,⟨Z761,Z3454,Z761,Z761⟩,Z1412,Z2021⟩,⟨⟨Z341,Z2830,Z341,Z341⟩,⟨Z902,Z3610,Z902,Z902⟩,Z1534,(R u105 Z2197 105)⟩,⟨⟨Z522,Z3121,Z522,Z522⟩,⟨(R Z1094 u81 81),Z3762,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1646,Z2326⟩⟩,⟨⟨⟨Z157,Z2465,Z157,Z157⟩,⟨Z679,Z3324,Z679,Z679⟩,(R u25 Z1296 25),Z1911⟩,⟨⟨Z267,(R u113 Z2724 113),Z267,Z267⟩,⟨Z779,Z3503,Z779,Z779⟩,Z1436,Z2066⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z2946,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z946,Z3649,Z946,Z946⟩,Z1551,Z2236⟩,⟨⟨(R Z562 u73 73),(R u64 Z3170 64),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u118 Z1141 118),Z3823,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z1730,Z2349⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2380,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z594,(R u64 Z3221 64),Z594,Z594⟩,⟨Z1188,Z3861,Z1188,Z1188⟩,Z1784⟩,⟨⟨Z187,(R (R Z2548 u52 52) u54 54),Z187,Z187⟩,⟨Z714,Z3368,Z714,Z714⟩,(R u25 Z1355 25),(R u118 Z1962 118)⟩,⟨⟨Z297,Z2790,Z297,Z297⟩,⟨Z807,Z3536,Z807,Z807⟩,(R u89 Z1480 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z459,(R Z3025 u57 57),Z459,Z459⟩,⟨Z1020,Z3682,Z1020,Z1020⟩,Z1583,Z2265⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2405,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z617,(R u64 Z3268 64),Z617,Z617⟩,⟨Z1236,Z3896,Z1236,Z1236⟩,(R Z1840 u40 40)⟩,⟨⟨Z218,(R u116 Z2659 116),Z218,Z218⟩,⟨Z745,Z3428,Z745,Z745⟩,Z1400,(R Z1999 u40 40)⟩,⟨⟨Z319,Z2815,Z319,Z319⟩,⟨Z823,Z3574,Z823,Z823⟩,Z1514,(R u105 Z2150 105)⟩,⟨⟨Z503,Z3081,Z503,Z503⟩,⟨Z1056,Z3738,Z1056,Z1056⟩,Z1606,(R u41 Z2294 41)⟩⟩,⟨⟨⟨Z141,Z2428,Z141,Z141⟩,⟨Z653,(R u64 Z3284 64),Z653,Z653⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1874⟩,⟨⟨Z255,(R u49 Z2693 49),Z255,Z255⟩,⟨Z766,Z3460,Z766,Z766⟩,Z1418,Z2026⟩,⟨⟨Z345,Z2834,Z345,Z345⟩,⟨Z921,Z3616,Z921,Z921⟩,Z1538,(R u105 Z2207 105)⟩,⟨⟨(R Z536 u9 9),Z3133,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1116 u24 24),Z3767,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z1655 u128 128),Z2337⟩⟩,⟨⟨⟨Z161,Z2472,Z161,Z161⟩,⟨Z688,Z3328,Z688,Z688⟩,(R u89 Z1316 89),(R Z1920 u97 97)⟩,⟨⟨Z281,(R u118 Z2763 118),Z281,Z281⟩,⟨Z783,Z3509,Z783,Z783⟩,Z1440,Z2071⟩,⟨⟨Z386,Z2984,Z386,Z386⟩,⟨(R Z960 u17 17),Z3654,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1556,Z2240⟩,⟨⟨Z568,(R u118 Z3189 118),Z568,Z568⟩,⟨Z1163,Z3829,Z1163,Z1163⟩,Z1749,Z2359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z2387,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z600,Z3253,Z600,Z600⟩,⟨Z1196,Z3870,Z1196,Z1196⟩,Z1796⟩,⟨⟨Z191,(R u49 Z2588 49),Z191,Z191⟩,⟨Z719,Z3394,Z719,Z719⟩,(R u89 Z1369 89),Z1968⟩,⟨⟨Z302,Z2794,Z302,Z302⟩,⟨Z811,Z3542,Z811,Z811⟩,(R u89 Z1490 89),(R u41 Z2122 41)⟩,⟨⟨Z473,Z3034,Z473,Z473⟩,⟨(R u116 Z1028 116),Z3697,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1587,Z2269⟩⟩,⟨⟨⟨Z113,Z2413,Z113,Z113⟩,⟨Z622,(R u64 Z3272 64),Z622,Z622⟩,⟨Z1240,Z3902,Z1240,Z1240⟩,(R u116 Z1847 116)⟩,⟨⟨(R u65 Z227 65),(R u116 Z2663 116),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z749,Z3437,Z749,Z749⟩,Z1404,Z2006⟩,⟨⟨Z330,Z2819,Z330,Z330⟩,⟨Z894,Z3579,Z894,Z894⟩,Z1518,Z2170⟩,⟨⟨(R Z509 u73 73),Z3088,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1070,Z3752,Z1070,Z1070⟩,Z1633,(R u105 Z2308 105)⟩⟩,⟨⟨⟨Z149,Z2433,Z149,Z149⟩,⟨Z660,(R u64 Z3289 64),Z660,Z660⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1881⟩,⟨⟨Z259,(R Z2705 u54 54),Z259,Z259⟩,⟨Z770,Z3465,Z770,Z770⟩,Z1428,Z2057⟩,⟨⟨Z349,(R u118 (R u116 Z2867 116) 118),Z349,Z349⟩,⟨(R (R Z933 u81 81) u114 114),Z3620,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1542,(R u105 Z2212 105)⟩,⟨⟨Z545,Z3145,Z545,Z545⟩,⟨(R Z1120 u54 54),Z3774,(R Z1120 u54 54),(R Z1120 u54 54)⟩,Z1712,Z2341⟩⟩,⟨⟨⟨Z175,(R Z2484 u128 128),Z175,Z175⟩,⟨Z693,Z3335,Z693,Z693⟩,(R u89 Z1320 89),Z1929⟩,⟨⟨Z285,(R u118 Z2770 118),Z285,Z285⟩,⟨Z787,Z3515,Z787,Z787⟩,Z1445,Z2076⟩,⟨⟨Z392,(R (R Z2993 u114 114) u121 121),Z392,Z392⟩,⟨Z969,Z3661,Z969,Z969⟩,Z1562,Z2246⟩,⟨⟨Z575,(R u118 Z3193 118),Z575,Z575⟩,⟨(R Z1169 u24 24),Z3842,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R (R Z1761 u97 97) u114 114),Z2366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2371,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z586,(R Z3207 u128 128),Z586,Z586⟩,⟨Z1175,Z3849,Z1175,Z1175⟩,Z1771⟩,⟨⟨Z180,(R u49 Z2491 49),Z180,Z180⟩,⟨Z698,Z3341,Z698,Z698⟩,Z1340,(R (R Z1947 u40 40) u54 54)⟩,⟨⟨Z290,(R u118 (R Z2781 u114 114) 118),Z290,Z290⟩,⟨Z792,Z3525,Z792,Z792⟩,(R u25 Z1458 25),(R u41 Z2085 41)⟩,⟨⟨Z398,Z3005,Z398,Z398⟩,⟨Z991,Z3671,Z991,Z991⟩,Z1571,Z2258⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2397,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z608,(R Z3259 u128 128),Z608,Z608⟩,⟨Z1228,Z3878,Z1228,Z1228⟩,Z1810⟩,⟨⟨(R u1 Z199 1),(R u116 (R u113 Z2604 113) 116),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z724,Z3413,Z724,Z724⟩,(R u89 Z1380 89),Z1988⟩,⟨⟨Z308,Z2802,Z308,Z308⟩,⟨Z816,Z3559,Z816,Z816⟩,Z1502,Z2143⟩,⟨⟨Z496,(R Z3049 u121 121),Z496,Z496⟩,⟨Z1042,Z3706,Z1042,Z1042⟩,Z1595,Z2276⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2418,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z633,(R u64 Z3277 64),Z633,Z633⟩,⟨Z1245,Z3909,Z1245,Z1245⟩,(R u116 Z1860 116)⟩,⟨⟨(R u65 Z238 65),(R u116 Z2674 116),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z757,Z3447,Z757,Z757⟩,Z1409,Z2018⟩,⟨⟨Z335,Z2827,Z335,Z335⟩,⟨Z899,Z3601,Z899,Z899⟩,Z1528,(R u41 Z2183 41)⟩,⟨⟨Z519,(R Z3101 u128 128),Z519,Z519⟩,⟨Z1083,Z3759,Z1083,Z1083⟩,Z1640,(R u105 Z2319 105)⟩⟩,⟨⟨⟨Z154,(R Z2457 u40 40),Z154,Z154⟩,⟨Z671,Z3321,Z671,Z671⟩,(R u25 Z1292 25),Z1899⟩,⟨⟨Z264,(R u113 Z2718 113),Z264,Z264⟩,⟨Z775,Z3495,Z775,Z775⟩,Z1433,Z2063⟩,⟨⟨(R Z374 u24 24),(R u118 (R u116 Z2879 116) 118),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z943,Z3642,Z943,Z943⟩,Z1547,Z2231⟩,⟨⟨Z557,(R Z3157 u121 121),Z557,Z557⟩,⟨(R u118 Z1136 118),Z3803,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1727,Z2346⟩⟩⟩,⟨⟨⟨⟨Z35,Z2375,Z35,Z35⟩,⟨Z590,(R u64 Z3217 64),Z590,Z590⟩,⟨Z1184,Z3856,Z1184,Z1184⟩,Z1775⟩,⟨⟨Z184,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z184,Z184⟩,⟨Z705,Z3361,Z705,Z705⟩,(R u25 Z1344 25),(R u118 Z1956 118)⟩,⟨⟨Z294,(R u118 (R Z2786 u114 114) 118),Z294,Z294⟩,⟨Z804,Z3531,Z804,Z804⟩,(R u89 Z1474 89),(R u105 Z2101 105)⟩,⟨⟨Z403,Z3019,Z403,Z403⟩,⟨(R (R Z1012 u24 24) u52 52),Z3677,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1579,Z2262⟩⟩,⟨⟨⟨Z87,Z2401,Z87,Z87⟩,⟨Z614,(R u64 Z3265 64),Z614,Z614⟩,⟨Z1232,Z3889,Z1232,Z1232⟩,Z1818⟩,⟨⟨(R u1 Z211 1),(R u113 Z2615 113),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z740,Z3422,Z740,Z740⟩,Z1392,Z1996⟩,⟨⟨Z315,Z2806,Z315,Z315⟩,⟨Z820,Z3566,Z820,Z820⟩,Z1510,(R u105 Z2147 105)⟩,⟨⟨Z500,(R u64 Z3071 64),Z500,Z500⟩,⟨Z1050,Z3725,Z1050,Z1050⟩,Z1599,(R u41 Z2287 41)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2425,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z647,(R u64 Z3281 64),Z647,Z647⟩,⟨Z1253,Z3915,Z1253,Z1253⟩,Z1866⟩,⟨⟨Z249,(R u116 (R Z2678 u114 114) 116),Z249,Z249⟩,⟨Z762,Z3455,Z762,Z762⟩,Z1413,Z2022⟩,⟨⟨Z342,Z2831,Z342,Z342⟩,⟨(R Z907 u17 17),Z3613,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1535,(R u105 Z2198 105)⟩,⟨⟨Z529,Z3125,Z529,Z529⟩,⟨Z1095,Z3763,Z1095,Z1095⟩,Z1649,Z2329⟩⟩,⟨⟨⟨Z158,Z2466,Z158,Z158⟩,⟨Z680,Z3325,Z680,Z680⟩,(R u25 Z1298 25),Z1912⟩,⟨⟨Z275,(R u113 Z2725 113),Z275,Z275⟩,⟨Z780,Z3505,Z780,Z780⟩,Z1437,Z2067⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z2967 u57 57),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z955,Z3651,Z955,Z955⟩,Z1552,Z2237⟩,⟨⟨(R Z564 u73 73),(R u64 Z3174 64),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1142,Z3826,Z1142,Z1142⟩,Z1731,Z2352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2382,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z595,Z3249,Z595,Z595⟩,⟨Z1190,Z3866,Z1190,Z1190⟩,(R Z1786 u33 33)⟩,⟨⟨Z188,Z2575,Z188,Z188⟩,⟨Z716,Z3370,Z716,Z716⟩,(R u25 Z1357 25),(R u118 Z1964 118)⟩,⟨⟨Z298,Z2791,Z298,Z298⟩,⟨Z808,Z3538,Z808,Z808⟩,(R u89 Z1484 89),Z2117⟩,⟨⟨Z470,Z3030,Z470,Z470⟩,⟨(R u116 Z1022 116),Z3684,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1584,Z2266⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2410,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z618,(R u64 Z3269 64),Z618,Z618⟩,⟨Z1237,Z3897,Z1237,Z1237⟩,(R (R Z1841 u40 40) u52 52)⟩,⟨⟨(R u65 Z221 65),(R u116 Z2660 116),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z746,Z3433,Z746,Z746⟩,Z1401,(R Z2000 u40 40)⟩,⟨⟨Z320,Z2816,Z320,Z320⟩,⟨Z824,Z3575,Z824,Z824⟩,Z1515,(R u105 Z2152 105)⟩,⟨⟨Z504,Z3082,Z504,Z504⟩,⟨Z1058,Z3745,Z1058,Z1058⟩,(R u64 Z1610 64),Z2300⟩⟩,⟨⟨⟨Z146,Z2430,Z146,Z146⟩,⟨Z654,(R u64 Z3285 64),Z654,Z654⟩,(R u89 Z1272 89),Z1875⟩,⟨⟨Z256,(R u49 Z2694 49),Z256,Z256⟩,⟨Z767,Z3462,Z767,Z767⟩,Z1425,Z2027⟩,⟨⟨Z346,Z2836,Z346,Z346⟩,⟨Z926,Z3617,Z926,Z926⟩,Z1539,(R u105 Z2208 105)⟩,⟨⟨(R Z538 u9 9),Z3134,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R Z1117 u24 24) u54 54),Z3769,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,(R Z1656 u128 128),Z2338⟩⟩,⟨⟨⟨Z172,Z2479,Z172,Z172⟩,⟨Z689,Z3331,Z689,Z689⟩,(R u89 Z1317 89),(R Z1922 u97 97)⟩,⟨⟨Z282,(R u118 Z2764 118),Z282,Z282⟩,⟨Z784,Z3510,Z784,Z784⟩,Z1441,Z2072⟩,⟨⟨Z387,Z2985,Z387,Z387⟩,⟨(R Z962 u17 17),Z3656,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1558,Z2241⟩,⟨⟨Z569,Z3190,Z569,Z569⟩,⟨Z1164,Z3830,Z1164,Z1164⟩,Z1751,Z2363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z2389,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z601,Z3254,Z601,Z601⟩,⟨Z1197,Z3872,Z1197,Z1197⟩,Z1797⟩,⟨⟨Z192,(R u49 Z2591 49),Z192,Z192⟩,⟨Z720,Z3395,Z720,Z720⟩,(R u89 Z1370 89),(R u118 Z1969 118)⟩,⟨⟨Z303,Z2795,Z303,Z303⟩,⟨Z812,Z3543,Z812,Z812⟩,(R u89 Z1491 89),(R u41 Z2124 41)⟩,⟨⟨Z477,Z3035,Z477,Z477⟩,⟨(R u116 Z1033 116),Z3699,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1588,Z2270⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2414,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z626,(R u64 Z3273 64),Z626,Z626⟩,⟨Z1241,Z3903,Z1241,Z1241⟩,(R u116 Z1852 116)⟩,⟨⟨(R u65 Z231 65),(R u116 Z2664 116),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z750,Z3439,Z750,Z750⟩,Z1405,Z2009⟩,⟨⟨Z331,Z2820,Z331,Z331⟩,⟨Z895,Z3581,Z895,Z895⟩,Z1519,(R u41 Z2172 41)⟩,⟨⟨(R Z510 u73 73),(R u116 Z3092 116),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1071,Z3753,Z1071,Z1071⟩,Z1634,(R u105 Z2309 105)⟩⟩,⟨⟨⟨Z150,Z2434,Z150,Z150⟩,⟨(R Z666 u73 73),Z3317,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1288,Z1885⟩,⟨⟨Z260,(R u118 (R u113 Z2708 113) 118),Z260,Z260⟩,⟨Z771,Z3467,Z771,Z771⟩,Z1429,Z2058⟩,⟨⟨Z350,(R u118 Z2869 118),Z350,Z350⟩,⟨(R (R Z934 u81 81) u114 114),Z3632,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1543,Z2221⟩,⟨⟨Z546,Z3146,Z546,Z546⟩,⟨(R (R Z1121 u24 24) u54 54),Z3776,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,Z1723,Z2342⟩⟩,⟨⟨⟨Z176,(R Z2485 u128 128),Z176,Z176⟩,⟨Z694,Z3337,Z694,Z694⟩,(R u89 Z1321 89),Z1931⟩,⟨⟨Z286,(R u118 Z2774 118),Z286,Z286⟩,⟨Z788,Z3517,Z788,Z788⟩,Z1446,Z2079⟩,⟨⟨Z393,(R (R Z2994 u114 114) u121 121),Z393,Z393⟩,⟨Z980,Z3665,Z980,Z980⟩,Z1563,Z2254⟩,⟨⟨Z579,Z3194,Z579,Z579⟩,⟨(R Z1170 u24 24),Z3843,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R (R Z1762 u97 97) u114 114),Z2367⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p693418 ok693418)
