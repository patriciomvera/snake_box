import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2048910 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1089973376486105234) (lf 1612345848116297766) (lf 138548129792016)) (node (lf 1812127763) (lf 35738222026797) (lf 1990771) (lf 1812127763)) (node (lf 105563922071696) (lf 15436677319) (lf 1056881) (lf 105563922071696)) (node (lf 12684992653) (lf 16443416787) (lf 3318163) (lf 12684992653))) (node (node (lf 13356032135) (lf 31339772796967) (lf 13282196226605859799080) (lf 128653330300956)) (node (lf 116558702747794) (lf 139100906021045) (lf 13724936103172250435636) (lf 116558702747794)) (node (lf 100617059360903) (lf 1663051) (lf 3383707) (lf 100617059360903)) (node (lf 96768768655502) (lf 729161) (lf 3506535) (lf 96768768655502))) (node (node (lf 13624500363) (lf 35737953558581) (lf 129758144512202) (lf 128655075131446)) (node (lf 12550643867) (lf 9298023808193998979228) (lf 13872528070710125199416) (lf 12550643867)) (node (lf 12416589993) (lf 5436432455) (lf 3277107) (lf 12416589993)) (node (lf 97318524493969) (lf 1024093) (lf 3424627) (lf 97318524493969))) (node (node (lf 96216999387271) (lf 33539064487963) (lf 1080994218401956012) (lf 138551351017536)) (node (lf 1319067) (lf 106115557171361) (lf 139104664527037) (lf 1319067)) (node (lf 102816082649227) (lf 132505178546321) (lf 3342661) (lf 102816082649227)) (node (lf 63225610018867) (lf 1585317652275527712) (lf 3408255) (lf 63225610018867)))) (node (node (node (lf 9799024774) (lf 7852236853) (lf 127558852821190) (lf 1523770)) (node (lf 10134659219) (lf 35738221977629) (lf 1666395641519685682) (lf 10134659219)) (node (lf 1482925) (lf 5973352521) (lf 3187075) (lf 1482925)) (node (lf 1433647) (lf 16443482325) (lf 3473761) (lf 1433647))) (node (node (lf 109960827576454) (lf 11437260579666835947542) (lf 136904835915977) (lf 100067235512366)) (node (lf 3691175943) (lf 106115557138589) (lf 139104664576213) (lf 3691175943)) (node (lf 819750800968704134) (lf 15705145547) (lf 3326235) (lf 819750800968704134)) (node (lf 35737416622121) (lf 16644776148) (lf 3391851) (lf 35737416622121))) (node (node (lf 95118293082253) (lf 136901614297269) (lf 1941613) (lf 138550679928886)) (node (lf 1286173) (lf 4228341815) (lf 136905641238713) (lf 1286173)) (node (lf 15637749897) (lf 183623811153934) (lf 3506491) (lf 15637749897)) (node (lf 132503030849681) (lf 8389369885) (lf 3252619) (lf 132503030849681))) (node (node (lf 44532435656719) (lf 11584834534455803985946) (lf 13577380161132188991568) (lf 136354877866086)) (node (lf 1269911) (lf 106115490054304) (lf 139104597278908) (lf 1269911)) (node (lf 837765199746654346) (lf 696403) (lf 3457359) (lf 837765199746654346)) (node (lf 11289668611578937106450) (lf 12987084339227268874272) (lf 3539327) (lf 11289668611578937106450)))) (node (node (node (lf 2617434119) (lf 12685090997) (lf 127008761233574) (lf 1966192)) (node (lf 12013723795) (lf 68723570810909) (lf 134156727763122) (lf 12013723795)) (node (lf 56628003266567) (lf 15638012103) (lf 3285391) (lf 56628003266567)) (node (lf 11142112670088899641358) (lf 5973368855) (lf 3162467) (lf 11142112670088899641358))) (node (node (lf 5033287691) (lf 101717107957911) (lf 136904835670185) (lf 128654538260526)) (node (lf 100065692762246) (lf 139101174472861) (lf 139104664330421) (lf 100065692762246)) (node (lf 3825541159) (lf 14027432139) (lf 3326245) (lf 3825541159)) (node (lf 62126769446957) (lf 5570650139) (lf 3285391) (lf 62126769446957))) (node (node (lf 1171471) (lf 136902151184565) (lf 139104396091627) (lf 131953878499386)) (node (lf 121508719730829) (lf 35738222010401) (lf 136904768684216) (lf 121508719730829)) (node (lf 32438747488267) (lf 663629) (lf 3375425) (lf 32438747488267)) (node (lf 106114751733905) (lf 121510263619740) (lf 3506553) (lf 106114751733905))) (node (node (lf 114910844690577) (lf 102816351084699) (lf 132507057856721) (lf 138554169589866)) (node (lf 1318945) (lf 1679561) (lf 25636634686) (lf 1318945)) (node (lf 4094009387) (lf 133604958691475) (lf 3424599) (lf 4094009387)) (node (lf 102816485367955) (lf 194621209362531) (lf 100065222246416) (lf 102816485367955)))) (node (node (node (lf 11208351879) (lf 16443154581) (lf 62129454243881) (lf 100066027552796)) (node (lf 14161436819) (lf 106115557187757) (lf 68727597867123) (lf 14161436819)) (node (lf 96218610196615) (lf 14027399305) (lf 3449251) (lf 96218610196615)) (node (lf 96218744414351) (lf 188022394503190) (lf 3359079) (lf 96218744414351))) (node (node (lf 11476787339) (lf 101167352135830) (lf 1925227) (lf 138550143057966)) (node (lf 3959644171) (lf 9298023808194401697964) (lf 2039929) (lf 3959644171)) (node (lf 11879653543) (lf 15906513101) (lf 3457327) (lf 11879653543)) (node (lf 106114751783085) (lf 190221015138330) (lf 3482023) (lf 106114751783085))) (node (node (lf 3154239495) (lf 1116994424628740264) (lf 139104396091597) (lf 128655746220096)) (node (lf 8117414157133615939724) (lf 96718788228421268288176160) (lf 14020102025498824900668) (lf 8117414157133615939724)) (node (lf 96218878664843) (lf 7583965201) (lf 3522881) (lf 96218878664843)) (node (lf 8855234388183685070992) (lf 6241853473) (lf 3391869) (lf 8855234388183685070992))) (node (node (lf 7674638256168252850316) (lf 103366643761306) (lf 132506990739632) (lf 136355683172466)) (node (lf 10805813393) (lf 1630279) (lf 8658067521) (lf 10805813393)) (node (lf 15906218155) (lf 7852433491) (lf 3391835) (lf 15906218155)) (node (lf 133602945163411) (lf 16242229475) (lf 128652524994576) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 7852171315) (lf 1612345848116068390) (lf 1277980)) (node (lf 3422740499) (lf 35738222026781) (lf 64329148555347) (lf 3422740499)) (node (lf 160532187676712) (lf 13423403142) (lf 8657969217) (lf 160532187676712)) (node (lf 15906349229) (lf 14832836821) (lf 3375457) (lf 15906349229))) (node (node (lf 7305658333200028598407) (lf 31339772796951) (lf 136905372803303) (lf 131951865233436)) (node (lf 116560313360530) (lf 103916399599773) (lf 139104933028083) (lf 116560313360530)) (node (lf 127005875364007) (lf 630859) (lf 3211543) (lf 127005875364007)) (node (lf 96218677297294) (lf 991321) (lf 3309929) (lf 96218677297294))) (node (node (lf 7453250302387237781643) (lf 35737953558569) (lf 129758144512170) (lf 131953610063926)) (node (lf 102814874558603) (lf 4362592315) (lf 13872528070710125068344) (lf 102814874558603)) (node (lf 11879653513) (lf 5436432399) (lf 3424567) (lf 11879653513)) (node (lf 132503030849705) (lf 761885) (lf 3506547) (lf 132503030849705))) (node (node (lf 11745239183) (lf 33539064422427) (lf 1135037413930401964) (lf 128658296356966)) (node (lf 10805764239) (lf 106115557105825) (lf 139104664395965) (lf 10805764239)) (node (lf 129205167055019) (lf 131955422757064) (lf 3359055) (lf 129205167055019)) (node (lf 32439284424723) (lf 1585337443753328672) (lf 3441023) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 12416622771) (lf 127558852821158) (lf 1572928)) (node (lf 10403094675) (lf 68723839311925) (lf 1666395090623021106) (lf 10403094675)) (node (lf 12081004712) (lf 7047159881) (lf 3195139) (lf 12081004712)) (node (lf 26941189316623) (lf 14832803989) (lf 3490145) (lf 26941189316623))) (node (node (lf 109962438189190) (lf 11437260579666835849238) (lf 136904835915945) (lf 102266258800686)) (node (lf 1252030384766599174) (lf 139101174472885) (lf 139104664576181) (lf 1252030384766599174)) (node (lf 1035923583082487942) (lf 13691871370) (lf 3178789) (lf 1035923583082487942)) (node (lf 35737416622097) (lf 16644776136) (lf 3441003) (lf 35737416622097))) (node (node (lf 112710479126669) (lf 106115288719529) (lf 68727060930667) (lf 105565599039546)) (node (lf 121506840682651) (lf 4228341807) (lf 136905574121688) (lf 121506840682651)) (node (lf 8560118009301034123400) (lf 183623811121166) (lf 3522875) (lf 8560118009301034123400)) (node (lf 106114751766673) (lf 139103053717661) (lf 3375481) (lf 106114751766673))) (node (node (lf 97316510998665) (lf 11584834533905444192282) (lf 13577380161132188991536) (lf 138553901154406)) (node (lf 1269903) (lf 106115489988768) (lf 139104060407996) (lf 1269903)) (node (lf 1053937981860438154) (lf 63227623530515) (lf 3490127) (lf 1053937981860438154)) (node (lf 102816619602099) (lf 1859683) (lf 1179664) (lf 102816619602099)))) (node (node (node (lf 11208302727) (lf 16443187381) (lf 1908841) (lf 1982578)) (node (lf 14161207443) (lf 68723570745373) (lf 1099011914909499570) (lf 14161207443)) (node (lf 56628540137479) (lf 13490512009) (lf 3293443) (lf 56628540137479)) (node (lf 11142112669538808283150) (lf 188022394601542) (lf 3260771) (lf 11142112669538808283150))) (node (node (lf 2885902347) (lf 101717107859607) (lf 1080992019110232232) (lf 131953073193006)) (node (lf 1269787) (lf 139100905971869) (lf 1135043461982863540) (lf 1269787)) (node (lf 7046766631) (lf 14832738507) (lf 3326247) (lf 7046766631)) (node (lf 35737416572945) (lf 190221686292554) (lf 3375473) (lf 35737416572945))) (node (node (lf 1140973575) (lf 136902151184553) (lf 132507057873101) (lf 136351925076026)) (node (lf 6936696433977169445004) (lf 35738221944865) (lf 1121530463204868280) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 663625) (lf 3440961) (lf 58827831894059)) (node (lf 132504104607913) (lf 138553297895580) (lf 3187075) (lf 132504104607913))) (node (node (lf 6493974569610265067656) (lf 846779546229620890) (lf 132507057856689) (lf 133057014022256)) (node (lf 2214830097) (lf 1745097) (lf 8658067577) (lf 2214830097)) (node (lf 11879686315) (lf 16242082003) (lf 3473751) (lf 11879686315)) (node (lf 133603213615283) (lf 194621209395299) (lf 102264245534736) (lf 133603213615283)))) (node (node (node (lf 13355835527) (lf 9002857885867424759956) (lf 66528037642313) (lf 102265050841116)) (node (lf 7748434236364146507923) (lf 106115557187741) (lf 66528306159701) (lf 7748434236364146507923)) (node (lf 127005338443943) (lf 15638143177) (lf 3482023) (lf 127005338443943)) (node (lf 792729753094504590) (lf 188021991850006) (lf 3408231) (lf 792729753094504590))) (node (node (lf 13624270987) (lf 101167352037526) (lf 1630362445917274154) (lf 102266795671606)) (node (lf 10404224881745549475850) (lf 9298023808194401697948) (lf 66528306077753) (lf 10404224881745549475850)) (node (lf 12416524455) (lf 14027432077) (lf 3506479) (lf 12416524455)) (node (lf 97318524526737) (lf 1810525) (lf 3506545) (lf 97318524526737))) (node (node (lf 9731956875) (lf 1116998273120780456) (lf 139104396091565) (lf 131954281152576)) (node (lf 8117414155484147122316) (lf 96718788228421268019740704) (lf 14020102025498824769596) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 7583965261) (lf 3547567) (lf 129204361732267)) (node (lf 8855301943827497320592) (lf 6241787937) (lf 3416479) (lf 8855301943827497320592))) (node (node (lf 7674638256168252850312) (lf 102816283967642) (lf 132506990543024) (lf 138554706460786)) (node (lf 12953329821) (lf 598087) (lf 8658034801) (lf 12953329821)) (node (lf 12685025453) (lf 7852466261) (lf 3440987) (lf 12685025453)) (node (lf 133603213598867) (lf 16242262243) (lf 131951059927056) (lf 133603213598867))))) (node (node (node (node (lf 1204359) (lf 4094107701) (lf 1612345298024710182) (lf 1425454)) (node (lf 3422773267) (lf 68723839311931) (lf 1666395641519816786) (lf 3422773267)) (node (lf 1417385) (lf 1646665) (lf 1056833) (lf 1417385)) (node (lf 15906218125) (lf 16443449557) (lf 3408225) (lf 15906218125))) (node (node (lf 92918464454791) (lf 34638441930775) (lf 132506789404873) (lf 136349911810076)) (node (lf 1237015) (lf 139100906021037) (lf 136905641320661) (lf 1237015)) (node (lf 127005338427527) (lf 876619) (lf 3277079) (lf 127005338427527)) (node (lf 1450033) (lf 136354006204616) (lf 3342697) (lf 1450033))) (node (node (lf 86321394720907) (lf 66524816023607) (lf 129758144315562) (lf 133053121708086)) (node (lf 12550627475) (lf 4362592311) (lf 13872528070709319761976) (lf 12550627475)) (node (lf 15637815465) (lf 5033746447) (lf 3522871) (lf 15637815465)) (node (lf 106114751783057) (lf 8389369933) (lf 3277173) (lf 106114751783057))) (node (node (lf 11745222795) (lf 11584834534455804051498) (lf 1135039063399170220) (lf 131956831289446)) (node (lf 1319063) (lf 106115288670369) (lf 139104597410012) (lf 1319063)) (node (lf 129204361715851) (lf 114912656949392) (lf 3408207) (lf 129204361715851)) (node (lf 63225878470707) (lf 1585337443753263136) (lf 3473791) (lf 63225878470707)))) (node (node (node (lf 1543626759) (lf 12685058227) (lf 1044962122311188646) (lf 1884262)) (node (lf 12013707411) (lf 68723839311917) (lf 134156727894226) (lf 12013707411)) (node (lf 1368103) (lf 14027399367) (lf 3227907) (lf 1368103)) (node (lf 11142112670088899674150) (lf 16443416725) (lf 3514795) (lf 11142112670088899674150))) (node (node (lf 1812062219) (lf 11437260579116744491030) (lf 136905372803273) (lf 105564793733166)) (node (lf 12282159251) (lf 106115557073053) (lf 139104933028053) (lf 12282159251)) (node (lf 1035927981128999046) (lf 1679437) (lf 3260709) (lf 1035927981128999046)) (node (lf 62126769446959) (lf 6241804363) (lf 3457387) (lf 62126769446959))) (node (node (lf 774704907479523466) (lf 136902151184567) (lf 68727060930637) (lf 126456320278586)) (node (lf 121506572230797) (lf 4228309039) (lf 136905574121656) (lf 121506572230797)) (node (lf 1400875) (lf 183623408467982) (lf 3277117) (lf 1400875)) (node (lf 132504104607917) (lf 139103053652125) (lf 3424633) (lf 132504104607917))) (node (node (lf 114910844559501) (lf 103916399648939) (lf 13577380161132188794928) (lf 131957099724906)) (node (lf 1237135) (lf 106115221553312) (lf 1139544861982818492) (lf 1237135)) (node (lf 1053944578930204810) (lf 942163) (lf 3359063) (lf 1053944578930204810)) (node (lf 100617462112403) (lf 63229100089443) (lf 85771570872336) (lf 100617462112403)))) (node (node (node (lf 13355786375) (lf 12685058197) (lf 66528037642343) (lf 2031736)) (node (lf 12013756563) (lf 95509714816837451367415836) (lf 133605831098546) (lf 12013756563)) (node (lf 10846928735012546469894) (lf 14564335817) (lf 3326211) (lf 10846928735012546469894)) (node (lf 97318524510375) (lf 1540279456575832086) (lf 3309923) (lf 97318524510375))) (node (node (lf 11476770955) (lf 100617327796375) (lf 1117020816129196200) (lf 133052584837166)) (node (lf 3959660571) (lf 139100905906333) (lf 1117027414004367540) (lf 3959660571)) (node (lf 7046832169) (lf 15906480331) (lf 3162411) (lf 7046832169)) (node (lf 62126769446953) (lf 190221686292506) (lf 3441009) (lf 62126769446953))) (node (node (lf 3154255887) (lf 864792845495992488) (lf 132507057873069) (lf 138550948364346)) (node (lf 8117288054694580748428) (lf 96718788228421268288241712) (lf 2072701) (lf 8117288054694580748428)) (node (lf 10994520702001000833034) (lf 925777) (lf 3473729) (lf 10994520702001000833034)) (node (lf 132503030800529) (lf 138553297830044) (lf 3219847) (lf 132503030800529))) (node (node (lf 7674566190327676371080) (lf 103366643826858) (lf 132506789224625) (lf 136355548954736)) (node (lf 4362346525) (lf 1745101) (lf 8658067569) (lf 4362346525)) (node (lf 12684992683) (lf 14228807826) (lf 3490135) (lf 12684992683)) (node (lf 102816619585683) (lf 133606435250403) (lf 105562780467216) (lf 102816619585683)))) (node (node (node (lf 11208417415) (lf 1499191) (lf 66528037642281) (lf 105563585773596)) (node (lf 99516339626131) (lf 139101174472891) (lf 13724918087124272185396) (lf 99516339626131)) (node (lf 100616656707719) (lf 14564270217) (lf 3514795) (lf 100616656707719)) (node (lf 96768768688294) (lf 1777753) (lf 3424615) (lf 96768768688294))) (node (node (lf 11476885643) (lf 100617260679318) (lf 1630361895557480490) (lf 105565330604086)) (node (lf 10537361555) (lf 9298023808194401632412) (lf 66527500640313) (lf 10537361555)) (node (lf 11342766217) (lf 15906611405) (lf 3522863) (lf 11342766217)) (node (lf 132503030849709) (lf 761941) (lf 3359091) (lf 132503030849709))) (node (node (lf 96216999387275) (lf 1116998273120764072) (lf 132507057627309) (lf 133053792796736)) (node (lf 10805797015) (lf 96718788228420168508112928) (lf 14020102025498287898684) (lf 10805797015)) (node (lf 102815948431499) (lf 7583965201) (lf 3178821) (lf 102815948431499)) (node (lf 8855301943827497287824) (lf 5973352481) (lf 3359103) (lf 8855301943827497287824))) (node (node (lf 7674638256168252833928) (lf 1548349) (lf 132506722107568) (lf 138555109113976)) (node (lf 12953329809) (lf 843847) (lf 1056889) (lf 12953329809)) (node (lf 11879686285) (lf 14564368595) (lf 3473755) (lf 11879686285)) (node (lf 837769598330101906) (lf 1892455) (lf 133050571571216) (lf 837769598330101906))))) (node (node (node (node (lf 1204363) (lf 7852204085) (lf 128108608643239) (lf 1490998)) (node (lf 5570256915) (lf 68723570860061) (lf 1666395641519816754) (lf 5570256915)) (node (lf 1482921) (lf 7047028807) (lf 3162371) (lf 1482921)) (node (lf 8707709976289488486540) (lf 14564368533) (lf 3440993) (lf 8707709976289488486540))) (node (node (lf 110510650499207) (lf 11437260579666835947558) (lf 132506789404841) (lf 138548935098396)) (node (lf 3691175955) (lf 139100906021021) (lf 136905641320629) (lf 3691175955)) (node (lf 127005875298439) (lf 614411) (lf 3244315) (lf 127005875298439)) (node (lf 35737416622125) (lf 14564360392) (lf 3359083) (lf 35737416622125))) (node (node (lf 95117487743115) (lf 106115288719541) (lf 129207784521898) (lf 136351656640566)) (node (lf 12550627467) (lf 4362592303) (lf 136905641238745) (lf 12550627467)) (node (lf 15637881001) (lf 183623811153990) (lf 3391803) (lf 15637881001)) (node (lf 132504104607919) (lf 8389369885) (lf 3309941) (lf 132504104607919))) (node (node (lf 11745222791) (lf 11584834534455804051482) (lf 1974385) (lf 133056342933606)) (node (lf 1319055) (lf 106115490054320) (lf 139104597409980) (lf 1319055)) (node (lf 129205167022219) (lf 1728595) (lf 3440975) (lf 129205167022219)) (node (lf 63225878437907) (lf 1585337443484827680) (lf 3506559) (lf 63225878437907)))) (node (node (node (lf 4764852231) (lf 16443154611) (lf 127558852591782) (lf 1917034)) (node (lf 10403111059) (lf 68723839311901) (lf 134156727894194) (lf 10403111059)) (node (lf 56628540203047) (lf 14564270279) (lf 3260675) (lf 56628540203047)) (node (lf 11142112670088899674126) (lf 5973368903) (lf 3539297) (lf 11142112670088899674126))) (node (node (lf 2885804043) (lf 101717107957927) (lf 136905372803241) (lf 126455514972206)) (node (lf 12282159239) (lf 139101174472877) (lf 139104933028021) (lf 12282159239)) (node (lf 1384489) (lf 7315497035) (lf 3309861) (lf 1384489)) (node (lf 62125695688721) (lf 6241804315) (lf 3506539) (lf 62125695688721))) (node (node (lf 918828892453707914) (lf 136901614297257) (lf 68727060930605) (lf 128655343566906)) (node (lf 121508719763613) (lf 1581121) (lf 136905573990584) (lf 121508719763613)) (node (lf 32438747504683) (lf 1712209) (lf 3350935) (lf 32438747504683)) (node (lf 132503030833297) (lf 138553297895628) (lf 3449251) (lf 132503030833297))) (node (node (lf 114910844559497) (lf 103916399583387) (lf 13577380161131920359472) (lf 136355146301546)) (node (lf 87971266216078) (lf 178126521466952) (lf 1056831) (lf 87971266216078)) (node (lf 1417261) (lf 679955) (lf 3408215) (lf 1417261)) (node (lf 133602945179827) (lf 194620672491619) (lf 95667175669776) (lf 133602945179827)))) (node (node (node (lf 10134610055) (lf 16443220149) (lf 62129454243913) (lf 2064508)) (node (lf 14161240211) (lf 106115557187765) (lf 2007157) (lf 14161240211)) (node (lf 100617059377319) (lf 15638077641) (lf 3350935) (lf 100617059377319)) (node (lf 97318524510351) (lf 188022394601494) (lf 3342691) (lf 97318524510351))) (node (node (lf 10403045515) (lf 101167352135846) (lf 1117024664621220008) (lf 136351119769646)) (node (lf 3959644179) (lf 7084401006900703232156) (lf 1135041812513849524) (lf 3959644179)) (node (lf 7046897705) (lf 14832771277) (lf 3408175) (lf 7046897705)) (node (lf 62126769446929) (lf 190221686226970) (lf 3457393) (lf 62126769446929))) (node (node (lf 3154239499) (lf 1116998273120780468) (lf 139104127639725) (lf 126456722931776)) (node (lf 8117414157133615939732) (lf 96718788228421268288241696) (lf 14020102025498824900700) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 663569) (lf 3506497) (lf 102816082665643)) (node (lf 132504104607889) (lf 6241853521) (lf 3375485) (lf 132504104607889))) (node (node (lf 7674638247921714299016) (lf 103366643826842) (lf 132506990739664) (lf 138554572243056)) (node (lf 4362346513) (lf 14228750536) (lf 1056893) (lf 4362346513)) (node (lf 11611234445) (lf 6241820755) (lf 3359067) (lf 11611234445)) (node (lf 133603213631667) (lf 15705358563) (lf 126453501706256) (lf 133603213631667)))) (node (node (node (lf 13355901063) (lf 34638441930803) (lf 13282196222757367775272) (lf 126454307012636)) (node (lf 117110136348821) (lf 103916399665309) (lf 13724936101522781667380) (lf 117110136348821)) (node (lf 127005875314855) (lf 15638012041) (lf 3547567) (lf 127005875314855)) (node (lf 96768768688270) (lf 729173) (lf 3457383) (lf 96768768688270))) (node (node (lf 13624369291) (lf 1515577) (lf 130307900334251) (lf 126456051843126)) (node (lf 10537361547) (lf 9298010295745849426076) (lf 13872528070710125199448) (lf 10537361547)) (node (lf 15637749927) (lf 14832738445) (lf 3162419) (lf 15637749927)) (node (lf 106114751783081) (lf 761933) (lf 3391859) (lf 106114751783081))) (node (node (lf 9731956871) (lf 1531963) (lf 139104127393965) (lf 136352327729216)) (node (lf 10805797007) (lf 106115557171377) (lf 139104664527069) (lf 10805797007)) (node (lf 129205167038635) (lf 132505178579089) (lf 3293509) (lf 129205167038635)) (node (lf 1466419) (lf 1585337443753328720) (lf 3383707) (lf 1466419))) (node (node (lf 1204243) (lf 35738222026805) (lf 1085497268139327664) (lf 1204243)) (node (lf 106113677893777) (lf 581639) (lf 8658034753) (lf 106113677893777)) (node (lf 15906250925) (lf 14832804051) (lf 3490139) (lf 15906250925)) (node (lf 1089971177462849682) (lf 1612345848116297798) (lf 136349106503696) (lf 1089971177462849682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19fe0d781b70c59 0x19fc2f781ad0be9 0x1a061aa83468cff 0xc5417b46838cea) (w 0x1a1e2ef85988d0b 0x1542344c4150c19 0x147c2ac468b8bbe 0x1a362e785cc8ab3)) (q (w 0x173c2da468f8aa6 0xfd420446918b9a 0xb1c16286288d27 0x1a562e785868c53) (w 0x130c1f385cd8b9a 0x1a6620a84be8d2f 0x1a6e29085dd09e1 0x177234ec5df0b05))) (q (q (w 0x13c42c1869f8bbe 0x167a351c3e70d43 0x4ec11c459f8a36 0x1a7c2e546a5847a) (w 0x1a9e18b84368d3f 0x16ca354c3310d09 0x1ab62ee86ab8bbe 0x68a2e8c51d0ba1)) (q (w 0x43c0c646af82c6 0x1ace0d682da8d63 0x13c235ac3c30c45 0x4e409646b78bce) (w 0x18b235cc19f0346 0xb1431d46bb8596 0x54c0c746bd8586 0xb1c161862a8d7f)))) (q (q (q (w 0x3c41d183e68d83 0x7ee0fd80088d87 0xaa29fc5d30a7d 0x1aac2cc46c58026) (w 0x67c01d84448b33 0x1b1e0ad81bd08aa 0x139a364c20b03f9 0x40a365c17502f2)) (q (w 0x11da288c5110a5a 0x584004452d88a2 0x1b3613b827903ea 0x1b3e2ec85db0b09) (w 0x162a368c2c305b1 0x16e42b446d38b1a 0x1b560e982ec8ad3 0x15aa36bc5050c15))) (q (q (w 0xaac085456b8b1a 0x150e28c85428db3 0x160c2bbc5df0aed 0x152628e85488db7) (w 0x15fa2a3c5db0a8d 0x2fc00445498a92 0x145c2b046dd817a 0x13c236fc53105de)) (q (w 0x5fc17545e38bc6 0x672370c2af09d6 0x146c29c46e38246 0x17462e884c28dcb) (w 0x15b2373c5cf0ae1 0x16e42f246e98bbe 0x64429cc4f10a72 0x14f628f853c8dd7))))) (q (q (q (q (w 0x159a2e8c5d10ae9 0x6e417546ed8dce 0x8f2378c2af0ddf 0xe8c32346f38246) (w 0x1bde37485828deb 0x42a37cc5db0bb1 0x51426646fb827e 0x14742c583e48dfb)) (q (w 0x1bfe0df810a8a3b 0x42a380c299052e 0x157417747038372 0x1c1e15782ea8e0b) (w 0x145e08185170a61 0x1c0a298c4a3099d 0x5cc13a4703837e 0x1bea384c29905ce))) (q (q (w 0x1bee26784d1094e 0x9d2385c29d04ed 0x22386c277007a 0x1c46063870f818a) (w 0xb9a389c2cd0c59 0x71c3084715838e 0x1c660fb86128e2f 0x2238dc6cf07d1)) (q (w 0xfd4221471d83ea 0x1c862ef85628e3f 0x1c961a587238b06 0x100a2bcc5db0af1) (w 0x128c26547278b3a 0x146628c87268e53 0x1c1e08587030e0d 0xbaa393c59f0ae5)))) (q (q (q (w 0x1cb6157872b839a 0x1cbe30b84f50c21 0x48c381820d046d 0x1cce091840e8e63) (w 0x199a39ac1230345 0xa0c313473786da 0x1a2c2ee4739850a 0x100a345c4f105b2)) (q (w 0x13f4334473b882a 0x1cfe0b0819e8e7b 0x11ec23c83170869 0x45c0df81a08e83) (w 0x179e2c685e68e87 0x19d628084fd0ce9 0x1d1618a831b08f9 0x11123a3c51b0b6d))) (q (q (w 0x11923a4c1750306 0x177c2d3474b8672 0x1a4634884c48b4f 0x95e12d810704ad) (w 0x96e082810904b1 0x7fa3a6c1ab05b5 0x1d3e13a8279012a 0x1ca2e0c5cf0b81)) (q (w 0x16f23a8c0350072 0xce423147538bbe 0xafa3aac47d08f2 0x84413b47578422) (w 0x5cc08547598416 0x55c0a0810a8eb7 0x5aa3aec1a10346 0x1d7e13b827b02ea)))))) (q (q (q (q (q (w 0x14ac3b0c5d30a0d 0x130a3b1c1030002 0x176c2df47658936 0x16fc2ed859a8ecf) (w 0x22dfc48b080a 0x22283c5090a0e 0x1da60578509815a 0x6843b5c17302d9)) (q (w 0x91430a476d8346 0x1dc615f82e68edf 0x18de32981530c6d 0x152a3b9c20d03fd) (w 0x126426d451f8a3e 0x1dd608784048a97 0x11e423d831706c9 0xe401d84468eef))) (q (q (w 0x1dee2e684c48ef3 0x158a3bec4510885 0x146c2aa46ab8d56 0x9f4274451b8b6e) (w 0x1a4423745b7892e 0x1dfe22884e48d23 0x223c0c19702d1 0xa94085478380ce)) (q (w 0x16e42d647858542 0x13ac10b84e48f0f 0x5d40bd819e8f13 0x1e3609c819e8f17) (w 0x16a23c7c1e504cd 0x83c0ff45a98bb6 0x1e46212847683ff 0x13a23c9c38909d5)))) (q (q (q (w 0x6ac2fd4795853a 0x1e5e0c481ad0c66 0x11b23ccc44b09b9 0x173c2ce479b8896) (w 0xe1418e82f68b3b 0x1e760bd82b68b9f 0x148629085bd0909 0x132c2688213096d)) (q (w 0x77408281da8b7b 0x77620984d083b7 0x68a3cfc14509a1 0x60c23047a182ca) (w 0xbaa3d1c4e509d2 0x15723d2c2ed0422 0x1d8617780010ec2 0xbac174814104b1))) (q (q (w 0x1ea60fb823c8f4f 0x9e23d5c1f704f5 0x1b7c08147ad8532 0xbb40bd82e88dbf) (w 0x1ec61c284e48f5f 0xc0a3d9c4a309c9 0xbd41ea47b5861e 0xd741f343d387a6)) (q (w 0x1ede2c685ba87ab 0x12323dcc13b0215 0x6400447bb8712 0x51c26747bd806e) (w 0x7dc24a47bf8996 0x1f0e12387028f83 0x130a3e2c1ed0471 0x126434fc4f10d3e))))) (q (q (q (q (w 0x1f2635083e28f8f 0xecc3e5c5790bc1 0x13dc1e087cd89e2 0xc8c19387608f9f) (w 0xc5c186840e8fa3 0x1f560c1810a8fa7 0xf7a3ebc1d308f1 0x1f661aa83490e46)) (q (w 0x5600a83130055 0xf9a189c42308f9 0x1d823edc3990dee 0x15f23eec36f06d2) (w 0x10f41d985ad0b72 0x56408545ad864a 0x85c13a45b98012 0xf041db47df841e))) (q (q (w 0x1e363c681a28fc3 0x1f8e1da86db07c5 0xd1a3dbc7b70b15 0x1f9e1f387e58e46) (w 0xf8a3f4c2530215 0x11a22b8c5710d2a 0x109c205469586aa 0x74417647eb823e)) (q (w 0x16541f983fe8fdb 0x1fc615882e88fdf 0x179e27885e70ae9 0x5a23f9c5e109e1) (w 0xf043e447f582f2 0x17642ed85e08fef 0x176e26b85d989e2 0x132a2b0c56105dd)))) (q (q (q (w 0x1a741ef45e188e2 0x16342ba45dd8bba 0x1a7628f85e88aeb 0x1512135c4f104d6) (w 0x8a42f485458ab6 0x74095455b89e2 0xf923fcc2370472 0x81c24f47fb8db6)) (q (w 0x127e35684f0840f 0xbbc2c885d30ab9 0x93c085455d87e6 0x1ff620a83fe8d5b) (w 0xe5a3ffc1410475 0x1342400c5870dce 0x200e215840b0276 0x102a402c20b0215))) (q (q (w 0x7bc2474807823e 0x841814809894e 0x2036204880b8816 0x1fba407c4230995) (w 0x1f7428984170b02 0xc9c1b7800d0002 0x1a041a583930732 0x177c2d085630ada)) (q (w 0xf7c2c585830b1a 0x10ca2b1c35505fa 0x125c26d456d827e 0xe6437b83de8b17) (w 0xbbe2af82ee8bbf 0x11ea2afc5cd097d 0x171c24e47ef86be 0x10140998420893b))))))) (q (q (q (q (q (q (w 0x1774278413387fe 0xd2439183e48bbb 0xdbc1b487d09023 0x1c9639283e69027) (w 0x13c22bfc58d0afd 0x5cc402458d8d3a 0x18ae164862a8d3b 0x110c22080410655)) (q (w 0x99e2c68266900b 0x42a2c6c1cd0215 0xed240ac1d5039e 0x9da3e5c4f10f96) (w 0x11e240bc0c10536 0xeec1ef48198826 0x207617e83469037 0x2240fc2fd0d01))) (q (q (w 0x108c23b48218122 0x8e400e82369047 0x209e12684ce904b 0x1a62362c13d0d89) (w 0x1943d0469989f6 0xf5628083d48f43 0x1f62398c2df0e61 0x144c00047d98a02)) (q (w 0x145628a80008a27 0x2285c50b0001 0x143c000450d8a1a 0x143e29581028003) (w 0x13c2081c52f0205 0x1794278452b8bd2 0x14be2e9859089e3 0x142a29ac5d30a69)))) (q (q (q (w 0x1724286450b8baa 0x16462d885928a1b 0x144a000c5b10001 0x160417745138b02) (w 0x14a62a7852885df 0x1452299c54f0a65 0x13f436145158a9e 0x160627b87f68a9f)) (q (w 0x20722c9c1750215 0x15e42b245b1864a 0x174e0bd810a8b93 0x5aa2eac33d08f5) (w 0x1a6c2a845e5807a 0x1b0e1bf87ba8bd3 0xe0624783810929 0x145a3ddc0c104ed))) (q (q (w 0xbec3b0428d851a 0x49c004476185fe 0x207615682ea8fef 0xb6a414c09906e9) (w 0x1a3c262482b8bd2 0x11dc0d2841305b6 0xd9c248482d88f6 0x20c6215810a905f)) (q (w 0x7e4419c0ad0471 0x13aa41bc24d106b 0x17241d94839853a 0x20ee2eb84da8b93) (w 0x11ea3f4c2510fd1 0x72c085483d88aa 0xbac1238141107f 0xbec3e8484185d2))))) (q (q (q (q (w 0x168a422c2ff1087 0x1144402484785de 0x113c22686de9093 0xbb40d2846e889f) (w 0x172c262823f0976 0x12ee2e584bf0b66 0x1b7e0e6829905d5 0x11a2425c49f08d1)) (q (w 0x844085484d8896 0x214625687a2909f 0x11ba429c4231019 0x13aa28dc2db0a36) (w 0xccc2204855842e 0x216619287cc90af 0xbda42dc3550bb9 0x1f9a42ec3cb079a))) (q (q (w 0xe0c3d847e7864a 0x217e22584d68f63 0x11e2430c3eb090d 0xd32431c47b062e) (w 0x219617f8399001a 0x1312433c3f50881 0x123a103c4bf040e 0x3428a48698956)) (q (w 0x361a583470062 0xf8a435c1390215 0x217a436c4db0d9e 0x83c085485f8932) (w 0x1044188840a90df 0x200640083e28623 0x1dce13d877304f1 0x21c618a831b0a59)))) (q (q (q (w 0x1b4614285e90da1 0xe4a439c44908fd 0x57c13c487585fa 0x1ee243cc29910ef) (w 0x7dc11b487b8422 0x1a7c2db82d690fb 0x107e09a841e8b6f 0x11b228ec51d0d6d)) (q (w 0x934173469f8d56 0x21fe01081288d57 0x1022440c45909c9 0x80243fc40b10fe) (w 0x220e11e823b0416 0x2032442c42d05ed 0x1a12443c409061e 0x16f2342c383066e))) (q (q (w 0x133a444c2f3085a 0xa1416b488b896e 0x115c15284ea911b 0x12bc15084e8911f) (w 0x143c29a81549123 0x178c2e0848482ab 0x224e0fa823c8a6b 0x9da44ac249099d)) (q (w 0x12da44bc29f03d6 0xad42754899842e 0x134244ec4571137 0x2286215889f849e) (w 0x10bc23c814109a1 0x104c29648a388a2 0x229e257810a914b 0x47c454c1eb0215)))))) (q (q (q (q (q (w 0x22b6124810a9157 0x1ed2457c34f08f9 0x29c3e847b5803e 0x22ce1b688749163) (w 0x129c44a45e78bce 0x22d63df810a912b 0x13a245bc1cf08fd 0xdf41d348b98306)) (q (w 0xbc417a83a69177 0x22fe0fb8276917b 0x1ca426c3551099 0x116c27340498092) (w 0x1234414848e9183 0x230e14c82e69053 0xbda462c1450865 0x115c27348c788a6))) (q (q (w 0x214642882f69193 0x1482465c7b708d9 0x17341f1452187d6 0x1b6615786d88b9b) (w 0x145a466c2f307a1 0xba20d8c1b1036a 0xbbc24e41b5849a 0x1adc2bf83b6893b)) (q (w 0x8241bd849c919f 0xdee252848c8413 0x82626e820909ad 0x114443887b105ed) (w 0x21c60a0847c893b 0x73423d818305d5 0x234e07d82ea91a3 0x7a246ac2f90731)))) (q (q (q (w 0xbbc2e345418a82 0x11a43db83e68b8f 0x157e2af83e691af 0x118246cc5750b85) (w 0x1edc23748db85ea 0x237e1b6839691bb 0x9a2470c36d0725 0x1b6417445498a92)) (q (w 0x23963f482e891c7 0x13a2473c4af099d 0x17242d848e9895e 0x12ac27445c9864a) (w 0x9a628f826891d7 0x23b617b833d08ed 0x1342477c45b0fd1 0x5fc27348f184a6))) (q (q (w 0x23d614b810a91e7 0x133447bc385096d 0xd7446583d491f3 0x20fe0e8883e9197) (w 0x121c1b5821f03d1 0x165c29f83ef090a 0x106c22785170a1e 0xa4c1488287083a)) (q (w 0x135c26184bf0d32 0x13bc24c84db10be 0x161437c85830ea6 0xed20f4c5870d1a) (w 0x834435421f816a 0x192415386188527 0x9ea1b5c3c10786 0xfd4223441b82c6))))) (q (q (q (q (w 0x113e0f9810a883b 0x143a29fc16704f5 0x40a34cc1a70352 0x9ea081c1a70352) (w 0x6a613c81a7841a 0x123242fc3c30fc5 0x682435c38506fa 0xab408548fb80c2)) (q (w 0x9e247fc2a911fb 0xfd4435490182c6 0x101c23a81a09207 0x241e0de819e920b) (w 0x13a2484c37d06e9 0x46c085490b841a 0x243e0b6819c921b 0xeca25fc68d097d))) (q (q (w 0x9d236dc3e30db6 0xcd4195491183e6 0xd22489c4470886 0xbcc1d547238e46) (w 0x171c10343a98752 0xeae0e5881c840f 0x52154c2a905d1 0x5603a80790286)) (q (w 0xbb20a1c13f0259 0x46c0ce45c781fa 0x23d614c88f4903b 0x245613c809504e9) (w 0x64248bc17b08f5 0x1c6c3cc4919821a 0x794243471b86ba 0x16cc224846c9237)))) (q (q (q (w 0x6f43a0491d888a 0x834160491f820a 0x71c080492182f6 0x123410781fc8203) (w 0x5e40854923892a 0x1dce0b08772924b 0x4a2493c1230475 0x24a62048411027e)) (q (w 0x1fd622387f50881 0x182a495c31b081d 0x1edc1f4492d85d6 0xcf41e843e98f36) (w 0x1222497c4e909ce 0x1d9c244493183ca 0x24d629e818c9267 0x139a49bc1e5044d))) (q (q (w 0x16a42cd4939841e 0x22622cdc405087a 0x6c20844e389c6 0x1c05845a98032) (w 0x2bc41048998006 0x1dc249dc23b046e 0x4ac08381050272 0x24f611c8237015e)) (q (w 0x11ea22fc45f09d5 0x1d1446347d58faa 0x24fe1f68486918f 0x21ac4a0c4a31051) (w 0x115c15284e69287 0x1efc364820b0216 0x123404c8943099e 0x111a4a1c4a3091e)))))))) (q (q (q (q (q (q (q (w 0x20a219ac443066a 0xbf41a5494590d6 0x25261ac846e928f 0x18f229cc5390325) (w 0x235a314c6290e26 0xb02389c50106aa 0x1baa160c0d505da 0xb3430346eb821e)) (q (w 0x252e1e0861691af 0x13324a6c3c907c5 0x1154221494f8282 0x9e401f832a92a3) (w 0xcd42218183088e 0x1efc105810b02be 0x123c04c84cf0d92 0x1a524a2c48d128a))) (q (q (w 0x14642b346958a02 0x254e17e881f0a33 0xc84224869f0d01 0xd5428084470886) (w 0xf0c3fd83b68d3f 0xeec41c495589de 0xb3431549578892 0x256636985c28c57)) (q (w 0x1ef60cf87bd0339 0x42a4adc36d0fc5 0x31c13c495d8532 0x9e448a87bc92bf) (w 0x12d24b0c1570f7b 0x42a4b1c4e70712 0xd5c4aa496582ae 0x1943c14955864a)))) (q (q (q (w 0x25a605a895492cf 0x2552261c5cd0985 0x5d413b45cd81e6 0xc94408495584f6) (w 0x192a408c4ef06ae 0x7e41fd46bb8d76 0x18b44b38411047a 0x18b616482cb0c7a)) (q (w 0x10424b5c3110605 0x84413a496d87ea 0x50409d819c92df 0x115c4b1888e92e3) (w 0xa943a74963854a 0x1e4e3c984b492e7 0x204245cc8b909c9 0x116c48f48118786))) (q (q (w 0x55c3c58278923f 0x25be105896e92eb 0x189a259c7930965 0x42a3c9c3c10786) (w 0xb2c3024977848e 0x25ee277885e92f3 0x1c9235dc6c10d75 0x18f2360c4ef06ae)) (q (w 0x1af635e864b0592 0x181a392c3c30c35 0x1c841a442c98592 0x25fe228847892fb) (w 0x674033813b0259 0xc941a34981833e 0x261607e85ea9307 0x261e32c82c50c81))))) (q (q (q (q (w 0x182a4c4c3ed0b35 0x2636302898b858e 0x183a4acc9590911 0x57413c498f864a) (w 0x25de12589769323 0x17f24c9c8d70c09 0x130a2fec6010932 0xb34319499589de)) (q (w 0x128c27346338c86 0x26660a0875a932f 0x13a2b8c57111bd 0xcee039807b0676) (w 0x266e175817304f1 0x17c2400c4ef1001 0x183a4cec5ef059a 0x3cc1ae816307d2))) (q (q (w 0x7cc14b85eb04ea 0xfa60d28703038a 0x267e4c987170c15 0xd5430981e907bd) (w 0x13bc4cf860b07d2 0x24b20f4c6031326 0x68400e80ef04de 0x18521f4c067033e)) (q (w 0x7a64c983e903d2 0x6e43f4870105d1 0xfa40f4860b0e03 0x7a616289930f26) (w 0x1fa21f4c3a30c29 0x24b60cf82ed02ae 0x182c03383e90e02 0x264c162861703d2)))) (q (q (q (w 0x118619e846083d3 0x267e27484e702c6 0x183a4d0c21312de 0x7142f586030b9a) (w 0x58c137860b05d6 0x82c12c426f8166 0xa74174870104ea 0x68c08c860b1326)) (q (w 0x7a4033826f033e 0x9da137c993058a 0xa7417487030416 0x3bc00e81a10c16) (w 0x19c16281e904de 0x68a0f4c6071326 0x9ec4ba819f0526 0x264c063816104f2))) (q (q (w 0xa5c0f8827284df 0x65c0dc81bf0216 0x9ce0798810832f 0x14413d81630c1e) (w 0x173603185eb018a 0x9b4085881d1301 0x173410582eb0532 0x24062819705da)) (q (w 0x180c305899300ca 0x17360f48607058a 0x6fc160813b0341 0xa5c026810b07a6) (w 0x24413b8975053a 0x1c06280ef0112 0x7a41378008809b 0x1d643dc41e98b9a)))))) (q (q (q (q (q (w 0x684160c97504df 0x31402681c505da 0xb1430585cd03d2 0x1bfa026c9930c0e) (w 0xba417589750eb2 0x65c17541e99326 0x7a403380650012 0xb1430580c10536)) (q (w 0x13602689930c0e 0x18fa0cbc1631225 0x111a0f4c657058a 0x125c41743d382c6) (w 0x198416286488b9b 0x1c060b189708dff 0x13a23dcc25305d9 0xba2230c4e708c2))) (q (q (w 0xd8a408c2971342 0x11c619c831708e2 0x20be00b801d0341 0x6f408549819042) (w 0xf424d0c1c31327 0xe2442e89a3866e 0x60c0bf8960934b 0x269e0ad895092c3)) (q (w 0x7e40f6810b07f2 0x133c18d856c83db 0x15b426849a9899a 0x26a425b838505e6) (w 0x26ae17a83648adb 0x26b60bc817f0339 0xd1a4d7c35507c9 0xb9a4d8c3930dda)))) (q (q (q (w 0x21543bf49b3853a 0x2694275485588a2 0x108c23c49a589ce 0x26de1908748936b) (w 0x139a4dcc2531365 0xc941db49bb88a2 0x26fe1b082f6937b 0x212e27a844b1095)) (q (w 0x1a4a4e0c2b309d1 0x13aa4e1c31b061e 0x42415e49c58776 0x93446142bb8576) (w 0x13dc27e867c857b 0x217415a84ec8cfb 0xb2c05a88ce89db 0x271e12684d0919f))) (q (q (w 0xba417682170ba5 0xfa42e9c24d099e 0xbb24e4c2c9073a 0x27244e5c1bf0496) (w 0x2726161860b0592 0xc5c2198475033d 0x2736161860a88eb 0x87a4e7c24d07d1)) (q (w 0x18941e1835d0ff6 0x83c11b47fb89de 0x1c543c5810a93a3 0xabc08549d38ada) (w 0x6e415782e693ab 0x276610789d78216 0x1bec0dc878b05cd 0x48c10789d913a6))))) (q (q (q (q (w 0x3943a1823b0472 0x273c1f4882701ce 0x27344e482c9073a 0xe601c819c9393) (w 0x8ec11b80910401 0xb2c4e48604939f 0xe601c81a09393 0x1d542668385118d)) (q (w 0x236424548c789a2 0x68246cc36d11be 0x8e24e9c145027e 0x1cfa4ecc0ad03ea) (w 0x7c413b49db80ca 0x58413c49dd818a 0x65413c49df818e 0x277c00449e185ce))) (q (q (w 0x1f6a4f1c29713ba 0x13441f449e585fa 0x1c6c30b49e7873a 0x279c30785eb0c22) (w 0x50c3aa84ef0286 0x24341fb471b921a 0x1e4c0b1871a93d3 0xb8c14c829d033e)) (q (w 0x3c407d80fd04fa 0x3144ec80ef13c2 0x276a38dc00913c6 0x31c4ef80ef05c6) (w 0x8bc486812c93c3 0x3844ba82770eb2 0x278438d82e10276 0x278638880ee8e37)))) (q (q (q (w 0xc944c4471b8e36 0x191632282fd1313 0xb1417e89890cb9 0x5340b189870c8a) (w 0x4e408d819f03d2 0x4340fd81f10216 0xf5c1d941f18012 0x15d42bf85b10726)) (q (w 0x1eca4c4c3250ad6 0x1724330865f0776 0x196c1aa844b082a 0x10ec201844908f2) (w 0xd9c4c485af0b42 0x166c1f6865d092a 0x4340f4814305fa 0x152c32f459b864a))) (q (q (w 0xdf42bb84cf0bae 0x19741b383730766 0x1984247809b0f26 0xa8410b8215053e) (w 0x13bc192859b121a 0x6540a6827704fa 0x276413d8163130e 0x160c37a83e28a97)) (q (w 0xecc1be8577099e 0x123c04d836706e6 0x26e2778217042a 0xd3c1aa847d0c85) (w 0x191424a83670b92 0x42c486813f03d2 0xb141b583250136 0x53413b810d0a96))))))) (q (q (q (q (q (q (w 0x9ec0b18987032a 0xd9c2d6409b93b2 0x85c14f84910f26 0xfac1fd89e90542) (w 0x5340b189870136 0x27640f8827704f6 0x25d4078871b0012 0x9ea04dc9e101c2)) (q (w 0x5844ef89db0526 0x278407089750136 0x208204dc7110582 0x7a613b827902c2) (w 0x138a0f8c4b105ed 0xb1430342158712 0xb0627a879a8527 0x26ba1b5c4f50f31))) (q (q (w 0x4244b143738a02 0x12c6280884c86fb 0x25a2271c1091021 0x13cc3e3454b81e6) (w 0x16be280885a8b37 0x1b422e4c5011195 0x13f42af46438586 0x12ee27d84ba8abf)) (q (w 0x1dca27dc4ff1059 0x13e43214645800e 0x158e28085628c87 0xbf41ab80550695) (w 0x238424c85d08da3 0x1bd617f834a8ba3 0x1c6e34983f51015 0x42a3b9c33906c9)))) (q (q (q (w 0x2d44ad479993a6 0xb9a3cdc9c909de 0x92c3ea47c784b6 0xb2417682eb0f4a) (w 0xd5c2f747d5869e 0x202e16587d501fa 0x1d0c08b8065121d 0x91c15582e69023)) (q (w 0x1144408810b105b 0xd5c2f6481188b6 0x216e0bc816c909b 0xbd421a83a7104d) (w 0x232e0bc846305e2 0x232c0b288330011 0x91c1738217041a 0x48c09081790216))) (q (q (w 0xb240d0819f13a6 0x11ec405881101ce 0xd3c164825f08fa 0xe442d47d58faa) (w 0x91c173480b833a 0x20ce18f86c49023 0x67c0b6803500ee 0x116c1ab85f500c6)) (q (w 0xb0c23d847d1016 0x97c3ea86bb069e 0x232e17886c490b7 0x5b401a846300ee) (w 0x202c031819f02f2 0x24341ab85f4921b 0x97c35d834f08f6 0x216e3ea82c310b6))))) (q (q (q (q (w 0x13a486c2fd0805 0xc7c03d807701f2 0x274c0918165086a 0x17d403181a1033e) (w 0x11ec22a845306ae 0x1aec1a782c90586 0x1de42d825f0faa 0x223e2c0ad0f89)) (q (w 0x6840cf812102ca 0x20f4085490f92ce 0x1c3e2893b022e 0x1f1422a88ac8f8b) (w 0x22bc03b842f08f6 0x1f5435d885b121e 0x1de164825f069e 0x102c32b82fd0ba1))) (q (q (w 0x11e432f8661087e 0x19740a3824f12fe 0x8fc10581f90216 0x67449d823d02b6) (w 0x1aec16189c909de 0xb24056800704be 0x10142cb83f28ba3 0x1ba4343800d1166)) (q (w 0xf7c2ef85830e42 0x13243a0400d89de 0x1984228877f12fe 0xbf400683bb0782) (w 0x43421c80771392 0xb240918657022e 0x10e6161825f0d76 0x8e22cbc3310655)))) (q (q (q (w 0x48c08b843903da 0x1fc12f86bb0ba2 0x1d020f6c2c9015a 0x15ac2d8443982f2) (w 0x196420984010b42 0x19641f684790cae 0x168632b81a1021a 0x97423c84c9091d)) (q (w 0x19722e8c83503f2 0x4240bc85d10b42 0x48c08b816d07ee 0x1dc16181a1033e) (w 0xb24003825f0d76 0x202c23c45a183da 0x10141ff810d0826 0x16740f6865907da))) (q (q (w 0x1dc028834b0ace 0x97c35d85a105fa 0x7e424a45d18586 0xe4c1b385d10cba) (w 0xbf41a585670dce 0xb244e4865707ee 0x168402881ed00ee 0xfec18845d18586)) (q (w 0x18b411e830303f2 0xb0c2d085d10246 0x2b4002825f0d76 0x1f9a0f6c1ed0592) (w 0x272427780ef01e2 0x15cc2b485b08b43 0xbf42d080a50732 0x243c32c80771392)))))) (q (q (q (q (q (w 0x2401e81230cae 0xb240cf81a10242 0x97c35d81ed12ce 0x39417640778586) (w 0x187a2b9c23303db 0x168633185f70a96 0xb9c2e8c20d0471 0x1d022efc9770216)) (q (w 0x67c0bc878b0d56 0x18b60d081230e86 0x1d0c31685730bbd 0x25e403b82c90342) (w 0x804002812a8ae7 0xb9c07185d08bbf 0x15cc16482470f4a 0x39c17645d180ee))) (q (q (w 0x48c21a824d0c5b 0x60c0ce847910c6 0x42c2b982c902ea 0x19aa21ac0770ba2) (w 0x39c17545d185fa 0x15cc03b84350e87 0x38e071823a886b 0x10d4125811705da)) (q (w 0x25e403b85730592 0x5e00b823a80ef 0x10d611d82371042 0x1e2a2b9c1a10072) (w 0x3ec30282bf12ce 0x1dfe126883705da 0x112c22683770ab9 0x198427784d909b6)))) (q (q (q (w 0xe4c2018405082e 0x159c37c86e70b3a 0x195c17e834b0aca 0x17d4086812306b2) (w 0x5d40288063033a 0x196c35d82b90f16 0x125c25182170efe 0xb0c4e482cb04be)) (q (w 0x9f424080770592 0xd6612486ac8573 0x26a2197c32f0ac5 0x38c0d043778246) (w 0x934176860506ee 0x1dc16582b9139a 0x1aac30540e38592 0x38e16182c901c6))) (q (q (w 0x7e60f781f90b71 0x45c10b89d50ad9 0x25e42b983770246 0x38c4e6824d0d56) (w 0x1e6a071c2c900ee 0xddc11d42b98786 0x102c188843689b3 0x15763b4823c886f)) (q (w 0x6840ba87431399 0x27341648977033a 0xe40d082c9086a 0x158e27789e4886b) (w 0x1e2a2b2c2ed1399 0xbac004810b00ca 0x12ec343890c8b73 0x26dc3ec44bb882a))))) (q (q (q (q (w 0x14403187930b42 0x42c3c582af055a 0x48c08b89cd1392 0x18522d0c2c9086a) (w 0x38c4e485a10976 0x10d42b28247021a 0x12ee4e682eb0592 0x188c2fd854b0019)) (q (w 0xabc15680630f26 0x199408582fd0f16 0x4344e482eb0976 0x159412385b900fe) (w 0xb2408b81210246 0x12ee03b89cd086a 0x18c03c818105d5 0xd3c08583570bf6))) (q (q (w 0xbb408b824706aa 0x273425d82c9086a 0xd5c2fd44bb80ee 0x3f403b856586aa) (w 0x322d0c4bb139a 0x27242a583c305fa 0xb240918665021a 0x272405a897b06de)) (q (w 0x1dc31185fb01e2 0x273407e80fb086a 0x1cea006c5a10976 0x160c343860d05fa) (w 0x4344e484ef07ce 0x12ec00685a101e2 0x185416484350246 0x36165860501c6)))) (q (q (q (w 0x110c220804102d1 0x1de07d87f08083 0x42c071c0fb0551 0x24ec090800882d3) (w 0x10d610b84cc8597 0x8da25dc1ef046d 0x152e0f784a706ee 0x119225fc4bf0b69)) (q (w 0x19e22d0c443066a 0x11ba2dac667082a 0x6944e484ef097e 0x1a4225fc355001a) (w 0x340d289c909de 0x1f0c32b45b986aa 0x199e4b584108ccb 0xb2416187c30c15))) (q (q (w 0x1362348c979001a 0xb0405286610946 0x1b9c2d9865d0732 0x26c42b3872106da) (w 0xb0c4e482fd0b62 0x25e400681a50592 0xb06192835508ce 0x207c470832f08d9)) (q (w 0x162439086e90e8e 0x272427783df0b06 0xbf41aa800d034a 0x128c37e810a865f) (w 0x59449d454b8a96 0x152c1fc4567832a 0x1874330889d0d3e 0xcbc1dd83c30782))))))))) (q (q (q (q (q (q (q (q (w 0x159c17e8467034a 0x25e41fe82c10cb2 0xb0616182c9001a 0x51437388d50e65) (w 0xfec21e81f90b56 0x2724192866707d6 0x25e41648123001a 0x1cd40a682c30cb2)) (q (w 0x29405780650f42 0x48c49382371276 0xb2416182c10cae 0x1a44161865f12f2) (w 0x13341c283a683f3 0x3c41f342c1938e 0x1cc42dd82e90da6 0xb04209843308de))) (q (q (w 0xd540d289c909de 0x7e4348800d037e 0xb06164897908ce 0x174c174831b0869) (w 0xb2408582c101ca 0x7e40df81b90d22 0xb0630a800d12f2 0x3c407d836d0ff5)) (q (w 0x7bc33c81c50bfe 0x7e40df81b90216 0xb0411c800d12f2 0x83417486910592) (w 0x7e40df81b90216 0xb0411c8979001a 0xdda197c6910592 0x8ec11c832f10de)))) (q (q (q (w 0x7e40dc81bf0582 0x25e400682c90d22 0xae430f41f988ce 0x1d1c23784150b6a) (w 0x694277854f0b12 0x7e425c8355001a 0x7bc10682e901e2 0x91c07189270472)) (q (w 0x6e408589790592 0x27340068979037e 0x120c24986128573 0x8d4086840107d6) (w 0xe5c1b386870592 0xae405285b30dd2 0x7e425f84971392 0xb244bc81230c1a))) (q (q (w 0x25e409181f90d12 0x1a2423742c18592 0xd540d284ef0582 0x25e4006812303f2) (w 0x39417442c18592 0xae41bbc20d065f 0x16e411f8237139a 0x42c16082c903f2)) (q (w 0x25e44e681bf0372 0xddc0854483801a 0x8dc4e681bf0372 0xb04161800d0cca) (w 0x105416489790572 0xfea161c1f90906 0x42c3d082470976 0xb0416184370012))))) (q (q (q (q (w 0x2bc4e681b9037e 0x7e425c82b9015a 0x25e400682c908ce 0xae6192843c83f3) (w 0x344bc87171399 0x56c0ce400d83f2 0xb0618f802a83f3 0xaf2161c00d0c11)) (q (w 0x23c13b42bd839a 0xb262f28276811f 0x11e218fc4511071 0x12a44d14377887e) (w 0x116c275443d88f6 0x116c25988c08907 0x12ee0dc88c28927 0x15320aac17102a9))) (q (q (w 0x6fc17341718a22 0x1ef22a5c253097f 0x162c267454d82c6 0x159e0e4819e8a9f) (w 0x9ec13c82a31151 0x18603081a28b17 0x8ea2d5c1f704e9 0x7411c45b5803e)) (q (w 0x8e22dcc1f710fa 0x47600e811d1152 0xdf22ddc4b309cd 0x174e14c815f0b56) (w 0x11842dd88db0969 0x5e00c80168cbb 0x198618b831509a1 0x12de0fb81eb096d)))) (q (q (q (w 0x9d413d80370f15 0x19740bf85ba806f 0x16840bf84428cbb 0x1a2609182368ccb) (w 0x1a4611c88ab0475 0x136a34fc11f0ccd 0x15fc2eb83b50b9a 0x271a2e6c6b70d36)) (q (w 0x6fc40e46ad91f2 0x1c5e34d883a8dfb 0x1cce26688f709a1 0x1bf239dc2530856) (w 0xa8413b46fd82c6 0x3402686088e87 0x1e6e0ab89148eff 0x1f0e11e887b0471))) (q (q (w 0xf823e2c1d305cd 0x1c8e02a83250e46 0xb9c27384730999 0x1f66211887e8fab) (w 0x7343e288a70fa9 0x1f5636c87c585ce 0x10bc26684e10fad 0x13323e2c7d50f8a)) (q (w 0x211c21047d58946 0x17cc1e187228fcf 0x18ea391c64f0c36 0x1f123f8c00d059a) (w 0x1fa43e247fb91de 0x208614e84e69017 0x1f1423c84c91181 0x1fec40582af039a)))))) (q (q (q (q (q (w 0x202e26484788ff7 0x147241bc2130215 0x3cc2f5483b89fa 0x211e27e86a2907b) (w 0xba242dc00d126d 0x24d429548a78556 0x3cc1ab87229157 0x13c2079c61b0be6)) (q (w 0xbaa2f9c00d09ea 0x34133472381fa 0x22be0af85aa84cf 0x8b246ac1ad05b1) (w 0x10ac47841e383c6 0x23be1b6893091b7 0xd2417e83250cc5 0x19fc32d48f18696))) (q (q (w 0x914415467f8f2e 0x23e60e282ea8f2f 0x243e13a822f0339 0x24c64ed89d90595) (w 0xbaa2b3c0630acd 0x15241db49358396 0x24de09189ac8a93 0x258e0c2817f00f1)) (q (w 0x6824b3c10d086d 0xa2c14641198232 0x6ec0e0810a8517 0x102c4e98436851b) (w 0xde0b0803692d3 0x199a02ec05d0e7d 0xfa43e4473f8b52 0x25e6449800892d7)))) (q (q (q (w 0x13320ccc1990135 0x9a4295497b8846 0x25260db894884d3 0x261e24a838106e9) (w 0x22ea3abc78b0ead 0x94426748bb8636 0x82c38a4989894e 0x109c4bf49a3841a)) (q (w 0x50e00c8142935f 0x87a4dbc00d0d35 0xde4250421f8786 0x128605280ee86f3) (w 0x13a23c7c00d0f1d 0xf0c28e49c98946 0x10141838420939b 0xcf417b43078802))) (q (q (w 0xba219ec47b0e8a 0x144250440184a2 0x121c1bc848a8843 0x12861fa894286f3) (w 0x13a20a7c14f0319 0x114423d44a98952 0xcf61c1833c93b3 0x11124edc3f50ccd)) (q (w 0x22124efc17302fe 0x117623d847d08ba 0x1174442c35f137d 0x246648c823a937f) (w 0x249c11b80391301 0x83c2b649818246 0x84427349e19352 0xfb424549e38426))))) (q (q (q (q (w 0x11ec43189a493cb 0x27ae1dd87c893d3 0x14c43ea831b1189 0x201e0a38806918b) (w 0x27b6212836108f9 0x16cc1ce81dd08dd 0x834108823683bb 0x27c6032876893df)) (q (w 0x1fe2463c8c708f1 0x27ce1268423038e 0x261a4fac2450c31 0x5e413c49f787ea) (w 0x18124fdc18313f3 0x144086818b0342 0x6cc16d49fd834a 0x5c414a41b38486))) (q (q (w 0xa5617e877482e3 0x1823bac42f118d 0x5ec4da406182c6 0xcc0c949ff8306) (w 0x1dd60e987748067 0x230e46181730f59 0xe9a500c389096d 0x133c26683830636)) (q (w 0x1c5e1e087169407 0x28160ab81bb033d 0x182a503c76f0c0d 0x45c0d0476f8ede) (w 0x128c45a4a098382 0x282e09c887e916b 0x21da164c2c904e9 0xa944fc4877854a)))) (q (q (q (w 0x28361b6885893f3 0x17c2241c2a50905 0x6ac2f8c5ff048a 0x16ea507c2d905ae) (w 0x9dc08581f713f2 0x284608282a513f3 0x1a561b987b70d29 0x1ede1aa88dd06e5)) (q (w 0x19da300c3c10c01 0x145a147c623051e 0xeec1f242898512 0xecc043850691bb) (w 0x16402b8343076e 0x28560ef82669427 0xf8250bc11f139d 0x1b4c10f834b071e))) (q (q (w 0x14dc29d85790ad6 0x108c268421f8786 0x14de0a6819287c3 0x2229dc11f10f9) (w 0x1acc14745b98b72 0x57c221428f85ae 0x22a43a14a1993f6 0xa8c4c847438216)) (q (w 0x286e13e81869323 0xf3615a83cd08bd 0x1344298813f139d 0x18de31b866e88bf) (w 0x287622b82b5132d 0xbda50fc4b7099d 0x4ec2054a21879a 0x7941334a23828e))))))) (q (q (q (q (q (q (w 0x143429380ba944b 0x19a2293c0870a1b 0x24e42dd4a278da2 0x261c3fb83f69273) (w 0x1ea413b870d018a 0x114c3f740c583ee 0x2436087890c8fdf 0x141412283a30989)) (q (w 0xe0422a844e9453 0x1c6c1fa8427100a 0x113e3f789ed05ee 0x16ba38dc9f50c49) (w 0x7761aa869b03ba 0x1fbe0f2836d0915 0x19c24fac4971191 0x5d40204a2b8782))) (q (q (w 0x26436440418886 0x144a04cc48d091e 0xfb42df45138172 0x2dc28945bf85fa) (w 0xd441a987dc8a27 0xd1c1d9805700b2 0x129c26646c9869a 0x229645283fe945b)) (q (w 0x11e2517c3c30c39 0x5143ad4a318306 0x28d615784929467 0x17da4aec95d04ed) (w 0x1b442fc4a3780aa 0x11bc2fd46638cc6 0x83410b848e9473 0x19440a9866c891f)))) (q (q (q (w 0x41c08481d89477 0x237646e84ea947b 0xdca51fc1390475 0x21bc27343738792) (w 0xa6449a4a4188a2 0x29160e682e69487 0x12bc523ca0309d1 0x210607f88409493)) (q (w 0x1dda49ac0ff1269 0xf3449a845b039a 0x292e08587778562 0x23760bf856511b9) (w 0x17aa526c2b10eee 0xbaa527c3e506ae 0x3a407080c50cba 0x13aa062c9f90ba6))) (q (q (w 0x23040e68493087a 0x1c8a21ec2af08b6 0x69448c45d38396 0x246617482e701ca) (w 0x174c07d8a4d05d5 0x15941f34a4d855e 0x1aaa528c3e9087a 0x294412687c511ba)) (q (w 0x42c15785d3149a 0xfa44f547c58d42 0x28f410787fb09d2 0xba407280fd0472) (w 0x1f1412382ab1022 0x16ac32947c58312 0x139c24b84b30d2e 0xbac2b2817f02e6))))) (q (q (q (q (w 0x174c00680fb0eee 0x27d44ca44b3855e 0x34329872501e6 0xfa4259843d018a) (w 0xabc2e9823f049a 0x3844618608818b 0x3415780c505d2 0xfa407940c58216)) (q (w 0x28f40f58a410ff6 0xba407280fd0472 0x91c155881100ee 0x62400680c50212) (w 0xb9c0728a3e818b 0x1fb2079c24b05d2 0xf0c426443d81fa 0x12ce3508a4f07ce))) (q (q (w 0x1f14125843d00ee 0xe7422f83e88eef 0x92c079829d0eee 0x18223bbc7c5020e) (w 0x3406280f3053a 0x206c37040c58eee 0x1a8452581d90aca 0x62412683e9048e)) (q (w 0x210407882b105d6 0x27e23bbc0c50562 0x20f430147c58182 0x204615785d28fdb) (w 0x1ddc40dc7ed0216 0x3c447180c5048e 0x10f43f64777818a 0x21061258077107b)))) (q (q (q (w 0x210415887c50c11 0x91c40d824d048e 0x1ddc00688e31082 0x182c06280f11082) (w 0x180449a810a818b 0x1a841f383e306ae 0x73443789f28d43 0x293a3bbc827138e)) (q (w 0xdcc30847c59296 0x1f221b9c6170c06 0x3fc3dc481b8f26 0x3fc176484183a2) (w 0x21f435648dd83a2 0x92c0838139028a 0x92c082877491c7 0x271e1aa8610926b))) (q (q (w 0x23f617480e311f9 0x23f24f9c0fb049a 0xab435048fd81f6 0xbaa350c3e90216) (w 0x91c07d88ff0b1a 0x92c36a48ff91fa 0x23fe07d88ff0dab 0x27cc47e82470d41)) (q (w 0x5144f386a28d43 0x92c21e82ed0aca 0x1a8607d88ff0d42 0xbb423d80fd06c9) (w 0x83417a82bf02f6 0x25ec18d893d074e 0x125c2248827099a 0x9f412684db09ba)))))) (q (q (q (q (q (w 0x206e350881a91fb 0x1ddc35585d911f9 0x62440d839d0c2e 0xcba2ecc6a10f26) (w 0x22a40858239052e 0x25ac12685d9057a 0x28e2197c6a10f26 0x3f40d280550aca)) (q (w 0x9f417486ab1232 0x14f43a386f909b6 0x125c2c785890b0a 0x185c413841306e6) (w 0x1e4c40d839d13ce 0xcbe126832f0d42 0x39407088c30d21 0x1e4c197896a86e7))) (q (q (w 0x7dc2b6432f8d42 0x3941b9823b0472 0x41c49a88e30f72 0xafc4b5856d8496) (w 0xcbc083810501e6 0x28ea197c6a10f26 0x119402088ab03ba 0xc6c1d3840705ea)) (q (w 0x24f40868827099a 0xafc10689ef042e 0x1e4c0d2817b03ae 0x27cc17482ed0fda) (w 0xcbc0788189049a 0x194446786228083 0x6441ef85af0686 0x13c434d86e50b06)))) (q (q (q (w 0xafc0eb89ef021a 0x5ec0b487ed0f26 0x3c417482ed034a 0x5a602083e9065e) (w 0x7762b2894b0bb9 0x163408585d307d2 0x17721a1c0f105d6 0x60c3c9847b069e)) (q (w 0xd0c1f4810b055a 0x17662d786108b1b 0x163408582ad0f26 0x5a4123834305be) (w 0x106197804107d2 0x5a612688f505d1 0x1fb416fc0c104f1 0x91c08585d302e6))) (q (q (w 0x23d407882e905d6 0x10619780410687 0x5142b289e70bb9 0x10f4176894b03a6) (w 0xcbc07880410496 0x230c08e812a8083 0x39407083730476 0x624304824d02d2)) (q (w 0x10208ec041001a 0x230c45441698586 0x3940708239065f 0x3044cd458d85d2) (w 0x238433c46a181f6 0x104420982f9098a 0x7dc23c874107f6 0x9dc4fd8879045e))))) (q (q (q (q (w 0x8fc36f81cd01c2 0x10dc1928662898b 0xedc19089df07f6 0x9d413c822f0166) (w 0x91c08581730b56 0x160c2bb87210f26 0x1b9651385fe8dbf 0x26542fe805511e1)) (q (w 0x7dc1fd84370dca 0x38413b8879045e 0x13142b286df05d6 0x161c39086e90d1a) (w 0x1a843c983e30b06 0x8fc123810b0ba6 0x10408e83e90b1a 0x4760b488f502d2))) (q (q (w 0x3408e83430c11 0x1744364411d8082 0x111c224832109ba 0x28da0b4c75508f2) (w 0x168433188f10b62 0x7dc1fc81690aca 0x8ec11c813f04da 0x41417180e506e6)) (q (w 0x160c2bb872104fa 0x1e4c1f185850df2 0xa6c3f6856d07d2 0x92c21e80f30586) (w 0x1cda0b4c041023a 0x1f6c17c840f0ac6 0x8ec43e80a51002 0x74c09c81450aca)))) (q (q (q (w 0x1e4c3f6816905da 0xb0c2b6829b07d2 0x47412580f3087a 0x30444b40418082) (w 0x3641c580a2823b 0x104305416981a6 0x7342b24041818a 0x10c41d340c58396)) (q (w 0xd0e3ea853110d6 0x1a8a1b9c1091469 0x3fc1d544c586aa 0xeae0838a1681ff) (w 0x10cc179831b1115 0x9343fc81eb0d5a 0x160c1ab897c8ac7 0x16861578a448b1b))) (q (q (w 0x23222fec8f308c1 0x128c4d44663855e 0x7660bf81d88d43 0x177e3fc85df139d) (w 0x24ea356c44b0bb5 0xbaa364c009024e 0x1b7e08581cd1462 0x1cc03c83190055)) (q (w 0x1b96156872a8633 0x17fa395c2cf0081 0x524160477780aa 0xb060c4867e8293) (w 0x992061c0c31321 0x3435f4265801a 0x1afe28189488cff 0x23a1b9c7fb06e5)))))))) (q (q (q (q (q (q (q (w 0x41c39d408f8122 0x1ace28186b28e77 0x1d323edc1091421 0xb140d9474d858e) (w 0x124e08484928367 0x15223e1c1750f85 0x93c22f4549801a 0x1bae16686ea88bf)) (q (w 0x1a5a135c00d04d5 0xb143cb469789fa 0x1c5e27b87168f2f 0x1dd2134c00d04d1) (w 0xb1c35947758ff6 0x1ede28087b68d67 0x1e5a22fc10708bd 0x73c4df479789fe))) (q (q (w 0x206e17989aa9003 0x209e14b88e30215 0x217a2f6c3c30bd9 0x5cc0b5485f816a) (w 0x222e12388a682d7 0x2362453c6d50215 0xa642e948c987da 0x189e05a8626919f)) (q (w 0xbaa413c17b104d 0x222c14e85ab0eb6 0x238e05a861e8b57 0x672000c0010a81) (w 0x1e94085454192ca 0x23c636a8605038e 0x42c377c2ad0ddd 0x18061ae860091e7)))) (q (q (q (w 0x42a154c2470551 0xe8c32948fd8cc6 0x197412585aa91ff 0x222c14e82eb05d2) (w 0x150611785408b57 0x19760cf81770631 0x1d0a48cc3890921 0x15c249ac279054a)) (q (w 0x5743a1493d8786 0xe3406d4743926a 0xb1c2f4874c871b 0x25262c08616926b) (w 0x6724b2c36d13c9 0x25f60e1896b822e 0x16de34d85510b6d 0x242a436c49910d9))) (q (q (w 0x3dc2f5490b841e 0x1d8e089876281ef 0x42a39cc7390c11 0x1dbc31e49918f72) (w 0x26564de86708c7b 0xdaa446c00d1119 0x175c21d89bd04c6 0x1adc34d87870afe)) (q (w 0x112c27a800d0be6 0x13d64de860e84c7 0x1732071c25101c5 0xf3a2f9c00d142a) (w 0xf924cdc2f105e6 0x16361ab80550b1a 0x1ee24d5c4a7101d 0x43c29c49bf83a6))))) (q (q (q (q (w 0x153e11f854e8a73 0x277c2eac3370ba9 0x10bc44f49cf8666 0x98e192826293cb) (w 0xa1e14380b50be5 0x17ce129879f0f71 0x6823cfc1bf0f71 0x7244f649f38392)) (q (w 0x27e6228886293eb 0x182a178c2f11199 0x54c2d648cd81ee 0x3f441f87b88b5b) (w 0x1404308483f8216 0x235616388d49423 0x149a48cc37f1231 0xecc4de802d00a6))) (q (q (w 0x160c39085770692 0xb6192835707ca 0x1d7a029c12511f5 0x13dc30b452783f6) (w 0x23ee1aa866c8ebf 0x23ea50ac2b90c1d 0x23ee1a6834b064a 0x1ef250ac14d1429)) (q (w 0x285e16b81a504fa 0xb6a162c2c50c15 0x3d43114a17942e 0x28c60a088c4944f) (w 0x3ac498854104f5 0x15060ce8117033e 0x13dc33987fb0cf5 0x15d41cc46738a02)))) (q (q (q (w 0x28d617e860c8cf7 0x42a010c0210b69 0x84445a45b59356 0x26543138654916b) (w 0x6600c812c8c4f 0x67a32ac36d0735 0x1d3a0a1c19d0286 0x26564d9829d04a2)) (q (w 0x26540ab87e91365 0x26ae1098254932b 0x133a039c05b00e5 0xf924e8c24913a2) (w 0x280a51bc351077e 0x36406982490432 0x116c48b4a3982d2 0x208c0bf8312922f))) (q (q (w 0xb61e0802c9047 0x177627e83a30bb9 0x241a066c0cd00e9 0x31c29f4a3b80ca) (w 0xae18e802a8a7f 0x19e251ec15304d5 0x1c72339c4fd0ce6 0x19e611d82390242)) (q (w 0x42a51fc9210335 0x1e360b089750f1a 0x1bb64a386ed1165 0x26a459c1230821) (w 0x5d443d4a41824a 0x1ea43d588bf0472 0xdb43e547a983ee 0x134433083a690f7)))))) (q (q (q (q (q (w 0x198621784790282 0x22fe217894f08f9 0x13a24a7c36d0771 0xccc1954a458422) (w 0x8443df85928667 0x25bc3a74593899e 0x133c45c884e9497 0x18f2427c4e90f7e)) (q (w 0x794116463d940e 0x2936003832a940f 0xfea44dc45b1135 0x10bc39488031146) (w 0x1d0e06387429007 0xb5a451c36d0769 0x11444d24a4f8bd2 0x11041988804934b))) (q (q (w 0x273c0ba84ea8663 0x15ca528c45b0efa 0x146a529c24f022e 0xc34204451b835a) (w 0xfc1994a55901a 0x21de4ef888f10ee 0x102a143c3c7050d 0xf1e21b873f13a6)) (q (w 0x20aa21bc5750735 0x24cc3f94a57835a 0x85c10684909267 0x12fe12584be841b) (w 0x11f252cc0c70ed1 0x84421a4a5b884e 0xa640dc87bc886b 0x9445164a5d82ae)))) (q (q (q (w 0xc0e00d830294bf 0x26ae26589ab09a1 0xe041bac09706e9 0x7cc2478277092a) (w 0x67c00c819c8703 0x123e1ae83e48033 0x5cc0bf89971495 0x285e0b18a169497)) (q (w 0x11b2530c35507cd 0x255e1ae848f12ae 0x298e08484af08c1 0x684206830d0605) (w 0xc0e213811b14b6 0xc1a206ca410341 0x15ac35b42218442 0x16ec3428802860f))) (q (q (w 0x14b4083845109d6 0x29961fd83f9084e 0x23de4bd88f707c1 0x25bc3ac84510bc9) (w 0x96c2d045e593c6 0xdd61bf837494cf 0x18ea1bfc77b1299 0x15823bdc00d009a)) (q (w 0x16c24a6c39f0742 0x266417445b1860e 0xf2428e499985d6 0x19ec35b43c989ee) (w 0x160c1ef467b85fa 0x29ae00686a294d3 0x1012536c7dd0725 0x1b5a088c3f30222))))) (q (q (q (q (w 0xfd448947af8f5e 0x29c62d4873494df 0x29ce32982450c95 0x1d06082845b0e81) (w 0x63253ac1e504d5 0x209c176418d835a 0x2072413c24d036a 0xa644874a778386)) (q (w 0x243e25d81b902ae 0x42a53cc28509b9 0x6b42374a7b90aa 0x1dc3ac899894fb) (w 0x304153827901f6 0x67c09c86ae94ff 0xa9c16f4a8182c6 0x1eee15387ba85bf))) (q (q (w 0x332541c16712bd 0x1a1419e40cb8196 0xbcc18d8a1e819b 0x7ac0fb87330866) (w 0x25f44c9819c867b 0x1d2c198443383d6 0x1814508872a8e97 0x195617e865492fb)) (q (w 0x1c724c9c49f08dd 0xd7c23f4a11815e 0xc742e7802908b2 0x58421940298296) (w 0x24fe49f86208b9f 0xe36500838d096d 0x394039881b08f5 0x5244af818302f6)))) (q (q (q (w 0x42c508815d0006 0x8c40f58733085e 0x2324317407383ee 0x17da31ac6350c62) (w 0x1cdc1cb45f78cf6 0x262c2f186e70cf6 0x60413c48c98c6a 0x10b406383a700e6)) (q (w 0x10bc0858a1102ba 0x7dc11881eb0e66 0x5f40c2847a80e7 0x3b41948042830b) (w 0x1cc26784b705ea 0x6140ae83f912a2 0x23dc063842f0216 0x7ac11881f70e66))) (q (q (w 0x133c25b881b1422 0xc62039c23100e6 0x205402d804701ca 0x1cc0f5810b0006) (w 0x7ac0fb8733085e 0x2322023ca110462 0xfe43be80738dae 0x1fec05287b5081e)) (q (w 0x1542fb4185873a 0x262c295853d031e 0x59c53287eb0c6a 0x7540c2814d04da) (w 0x13341ce8029034a 0x1fec21789e50dae 0x77c2e780470e86 0x8d411880a503ee))))))) (q (q (q (q (q (q (w 0x1ada014ca110006 0x1ab2023c6d71316 0x1b5c4c5884b07ae 0x12241f6873682cf) (w 0x178c2e08613090e 0x31c118832e830b 0xa74079418f9422 0x63e0c783298ada)) (q (w 0xcbe0a289e700e5 0x52c1c2831d074d 0x21420a5c4d1099a 0x131c1d38a0305ea) (w 0x183c4c6818485eb 0x10c417a84cf092e 0x199c36b832f0296 0x185c3a183fb0006))) (q (q (w 0x1814209849702ce 0x183c30889e7099e 0x1e343338073073a 0x31c00180a501da) (w 0x12c430b407387f6 0x1ca076c6110c1e 0x7ac0fb81df031e 0x284401482350462)) (q (w 0x52e1b6848880e7 0x237c237841313cd 0x16cc2ba861306aa 0x262c0d6869b008e) (w 0x184430586d70c0a 0x21e4194810a82cf 0x7dc03987a102ce 0x8d411880a503d6)))) (q (q (q (w 0x1ce50880c70052 0x28a0b3c5010e55 0xe3406d84cf070e 0x20aa0c2c1eb03ea) (w 0xb04415418f834a 0x8ec47b812a8463 0x93c21787328583 0xca634889e085eb)) (q (w 0x3bc07885e9051d 0x11141fc803b13fe 0x27ec06186d71432 0x262c063815d04f2) (w 0xb0420980ec851f 0x16cc16b823f0e66 0x262c36b869b0aa2 0xc62076c27d020a))) (q (q (w 0xc07880f700b6 0x8ec20387328583 0x286414783f9047e 0x181402082c101da) (w 0x9e40c089210a82 0x7ac082815d0186 0x7dc063800300e6 0xca411d40c38dae)) (q (w 0x7dc085824f05ea 0x30a076c07303d6 0x31c076815d0f5a 0x3bc078851c8187) (w 0x1814095898b002e 0xcf423d834f0cf2 0x24843c989fb0dae 0x30c082858b04f2))))) (q (q (q (q (w 0x30c36480730476 0x6b4513401783ea 0x27fc2f482d705aa 0x2834309412b84fa) (w 0xfe4221815d8c1e 0x1814020898b0256 0x5c11f822f033a 0x9e42c589210f26)) (q (w 0x1b5c0fb810513f6 0x11c2bf84f4802f 0x241c11789e0808f 0x11c30281f70346) (w 0x30c0fb83f91226 0x3043c980eb0166 0x21ec3094047802e 0x1b5c302898b0257))) (q (q (w 0x3ac3c980470e6a 0x7dc00b80b30182 0x1b5c4c5815c802f 0x8c2023c6050f26) (w 0x8fc051881b08f6 0x5741dd818501b6 0x1b5c0fb80411316 0x7ac0b480f901e2)) (q (w 0xb42f740a383ea 0x3e405186390c62 0x11c064816901e2 0x5e40bb817302be) (w 0x5c136827102ae 0x7ac0fa825f0dae 0x384461401783ee 0x5c1268827005b)))) (q (q (q (w 0x30c3fb823a802f 0x93403982bd0ac6 0x243c08281f503ee 0x28e3958604808f) (w 0x11e023867d121e 0xdf43ed80e10b55 0xb40da40db86e6 0xa6402380db049a)) (q (w 0x3cc085402d83ee 0xb40f5829d008f 0xb40f5804681b7 0x42c0df896a81d7) (w 0x3ac13680a303d6 0x3ae06d867d005a 0x3aa0aec1630885 0xb601680db01da))) (q (q (w 0x8e4386808f0011 0x7b206dc02d104a 0x36c14b810b0272 0xb411c82370e12) (w 0x9d4070899881b7 0x91c4ae89770532 0xb606d824b005a 0x20ea06dc00d0c12)) (q (w 0x3c438a81c50aca 0xeec44589e3105a 0x13f426140eb89d6 0x275c11f849701db) (w 0x5a4078870682d3 0xeec06d80eb07d2 0x3ae25f84e709d6 0x15ca0b4c6c31051)))))) (q (q (q (q (q (w 0x42c0df81170496 0x61615782ab02ef 0x36c24f40eb81d6 0x69427e856508da) (w 0x91c38a882d038a 0x61422484bf0216 0x39411c40db81d6 0xeec2b2851c836b)) (q (w 0x3407881b51216 0x6d610781b483db 0x71406d81ed0ca1 0x222c123882d0e2a) (w 0x61425f84fd0216 0x39c0cf40db805a 0x36c37881b902f2 0x171a06dc61501d6))) (q (q (w 0x71403188f90eae 0x23ca075c0f10fda 0x3c44e580eb0552 0xe8c3e440eb8c0a) (w 0x36c33e861501d6 0x252c006802d0c0a 0xb4304860501b6 0xb9c073878a81b7)) (q (w 0x3ae12681b905da 0x3ae075818901b5 0x268c10784d901b5 0x39412381890472) (w 0x1cc44d480da830b 0xbb417489ef042e 0x624123818511e2 0x3ac0bb40db81d6)))) (q (q (q (w 0x3ec15f40db81b6 0x93401682e701d7 0x5dc17180f282ef 0x1cbc39540f38216) (w 0x36c30280f30daa 0x36c4be40f38216 0x171a079c0f30ff6 0x168430b41778396)) (q (w 0x36c302872b09ee 0x6420c2c0f3049a 0x69402a810d043e 0x17ec31180c50476) (w 0x204403b80e50d56 0x59c3978651055e 0x1cac3d780f109de 0x93401680db0c0a))) (q (q (w 0x1caa079c0f3030a 0x59e06d86050cfa 0x11ec27585d506c9 0x1c8c0b3845b10c6) (w 0xabc0b34185839a 0x3ec4534167830a 0x1ddc3764185857e 0x13bc39e88470ce6)) (q (w 0xd3c40d88290e56 0x1f5c23e83f709c2 0x8ec09f811f12fe 0x1b5421e80f101ca) (w 0x18140c2810b03a6 0x59c4bb83e9005a 0x59c02380f301b6 0x19d4395402d81e6))))) (q (q (q (q (w 0x3cc06d8605005a 0x18143af872a805b 0x16fa079c0db008f 0x19cc39e866f06da) (w 0x11cc406872b09fa 0x242c27383fb05e2 0x4340ef820f03de 0x39407d823b0472)) (q (w 0x222c155882d0ff6 0x91c06d860501e6 0x6d44dd40f3805a 0xb4123888b0556) (w 0x11e06d80f3008e 0x2922051c0db0145 0x19d439780db8556 0xb6023802d048e))) (q (q (w 0x231a023c24f0a75 0x1d141d340f38faa 0x59e4bd83e1070a 0x23d40ab87e905cd) (w 0x29043574185833e 0x37606f80dd0323 0x42a0dac4a30bf9 0x1cc11d41cb93fe)) (q (w 0x7b6084897280e7 0x8da10fc3a307c5 0x1acc302407380e6 0xb601686d68463) (w 0x2232123c4a30919 0x140c46a424b89f2 0x9b60ac8a3a849b 0x123a13ac2cd0d61)))) (q (q (q (w 0xb4020428f8a02 0xaa62808a608083 0x5720c6c2c70319 0x94c3ba415d92c2) (w 0xaf608485e4855f 0x21b2160c17b1495 0x116427542e389e6 0xca6063878c85eb)) (q (w 0xdfa197c2c7141d 0x70c181433d89fa 0xdf6082865c8607 0x16da1bfc5030a35) (w 0x1b5c16c438589fe 0x58c0cf42d9859e 0xabe08282ae871b 0x1312218c2cd0a71))) (q (q (w 0x19419444438a02 0xdf60dd837c8653 0x231a163c2c706fd 0x10ac1fb437f8846) (w 0x1e541ba849088e7 0x3b2243c29d04ee 0x28d41c940ed8746 0x12260ef89868727)) (q (w 0xee2247c7d10691 0xaac47543b9931e 0x6e43c582ea893f 0x193c14386208963) (w 0xb601680a2896f 0xdfa051c3c90c05 0x14644a3437f93fe 0x6ac2f543c985fa)))))))))) (q (q (q (q (q (w 0x10444280f70d16 0x11ec13e86d7094a 0x181435d818302f6 0x27fc08281090bbe) (w 0x21ac1d344bf805a 0x35401f85968987 0x1aa41c386a301e2 0x1b5c26183f7088a)) (q (w 0xe7401686bb069e 0x11ec0c081750d0a 0x177c15d818302f6 0xb44ff81050212) (w 0x5c21684bf099e 0x5e4ff81050ff2 0x5c0c1817b08f1 0x14c406687b2802f))) (q (q (w 0x42400b82a50bbe 0x60c4ff817b020a 0x48441a8008802f 0x5c0ba819d04da) (w 0x484284403f82f6 0x5d40148037033a 0x19e2014c01702f6 0xa9401482390186)) (q (w 0x238c1334029802e 0x175406a83c90c9a 0x1b5c2b380e706ca 0x6044ff827d005a) (w 0x1440ce810d10c6 0x11e42098175120e 0x5ec00b847b069e 0x23404a81df0306)))) (q (q (q (w 0x8e401481090402 0x5c48389f1007e 0x1d9c0a5401782ea 0xde016860a8053) (w 0x2a0201fc94b07c9 0x242c08540c38ef2 0x30e0618196819b 0x52e4d383030215)) (q (w 0x6f423d85970889 0x60622a815b0d8e 0x67a100c4651009 0xaee3bc826d8cca) (w 0xcc423d8a3308ed 0x62198c33508a6 0x244a19ac10b02b6 0x4e43ff42bb8576))) (q (q (w 0x1eb414c8998870f 0xf26539863a8533 0x1eca198c3311091 0xae20c1c9c90306) (w 0xd5435a445382a6 0x12fe25589c088cb 0x130e2208925088d 0xfe424581df0de5)) (q (w 0x23b2262c48107d6 0x265a26cc3830d0a 0x2512279c4570e92 0x130c27ac4a71012) (w 0x217417a82f689f3 0x13fe016860685eb 0xd22281c9970c25 0xfb43fe4509864a))))) (q (q (q (w 0xec199451985fa 0x146e25187be8667 0x182c3088a170461 0x74c52d42318dae) (w 0xb415887a683a7 0x14ee46f86128a73 0x150630985e70c19 0x21322b1c2131489)) (q (w 0x22222b6c0fb01fa 0x7cc4cc45738902 0x143a2c5c27704f2 0x9041218699029e) (w 0x54402b8430829f 0x78e05381e28863 0x143e4da83390625 0x14c64e488b50a61))) (q (q (w 0x133a254c3cb0951 0x3d430545a18132 0xfb432645ab8c06 0x54c13a45b78c9e) (w 0x16fe0fd841a84eb 0x2122298c1830a61 0x24422e7c45110ae 0x28c44dc45df852e)) (q (w 0xbda2f2c5df0216 0x14b22f4c9031386 0xc942a445ef934a 0x17de1dd85dc8a93) (w 0x610180830001 0x34a014c0290fe5 0x286a036c07100da 0x1c616d82d7034a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,35363220289262872636243974),(6,516155),(10,7674741838959682371724),(11,9187564020133751349421),(12,8486322025807343861928),(16,109413756493959),(20,576524531695861810),(21,119308287025286),(22,1581239),(25,91276186988859717694111755),(27,1499200),(28,96768768655499),(31,1585405615890104352),(32,12281446447),(35,9187573050422951600297),(36,53199119357155448965939336),(38,102816552321087),(41,1040428282691068039),(46,842269899086766219),(48,8670811983992216232071),(54,63173310847859545213141137),(56,53173906908441734816112367946806263840),(57,1121499123901980838),(59,139101174431901),(71,103366643605651),(76,9003105606937009922230),(77,56523739179593322934091839),(81,702630266715750432),(97,1058470169796796585),(98,106114751766609),(101,66800826086393288456257672),(102,1139531664017686696),(109,1139547607875911861),(110,71032915140390866218344511),(113,136902151151773),(117,76169447930216686128824481),(118,544999332760715296),(121,75264598474125554862129324),(123,9664208929),(127,106114483200145),(128,8892127876880121692304),(129,1819489987075645487),(136,886472062269703258505560317959),(140,792729753027199111),(142,102816619602077),(149,1089941484742361114),(153,891425031574052344718489616454),(161,8597218666330316988586),(164,15637487750),(165,8892389116449197031599),(167,7870322661647908724924154431004710),(170,18438258805648117498970122),(174,1058470169796796589),(179,1121528813870055600),(180,134156727894237),(181,1053939631262097546),(184,37478951172067865624117276),(187,106115221528721),(192,132506923163821),(193,1139547611231649965),(194,75262753556493017099337870),(198,11142342363015744405542),(199,6530723898583773806624),(200,71032915140390865480040511),(203,1058470169796796554),(204,56523739197617067829280831),(211,851283146058317978),(212,102816485294234),(216,1842034374364004401),(217,96718788228417418722279441),(218,76473745663680669208248497),(229,9187564043223831052456),(233,1085494517749522601),(236,8855504605810728960144),(237,1080969475564880016),(238,9298239956233610788926),(241,11437260581316103290899),(244,6936818041062713122950),(246,9335142475223409205418),(248,1139545409590984885),(252,1058442681200779430),(253,1094477525801844870),(255,1103514961828012178),(256,9298240006267967471788),(259,62476312257366017395436919340032163912),(260,63140926257734053179022696360545189960),(262,133604757184693),(266,134706416558269),(271,1585337445699518496),(272,59822521210098784730594229708680224808),(280,792354169362654762266364674080),(291,1139547611231699154),(293,11806479192865622130720),(294,11806425149670160719904),(299,136352328261814),(301,136351858475181),(305,563012083009683515),(306,1414163272303001642),(307,576493741612089370),(308,576493741612023834),(309,576493191252230170),(310,76171182131347187582713998),(311,842274846687944858),(313,481919796691214350),(314,91277847448039477437923375),(323,1094445086584299549),(324,15089729419808250069021),(325,1842040971433844776),(326,98967926202513),(327,1585329197415661585),(329,12214345791),(330,1612345298024587311),(332,7121285484549862850714),(340,193521630511136),(343,136905372475561),(348,199018786078762),(349,9298240006267967234218),(350,9335137971623983227054),(352,76473745411448850015985837),(353,1523775),(354,12885418039),(355,34155991687204313848209440),(356,8633923006042299809964),(357,828762948495360138),(364,11806208975238779502624),(367,139100771664029),(369,37783396492987540009615392),(375,222656742391880),(376,14832705692),(378,9335137985368885264541),(385,1085494518957334697),(387,22482518078),(392,127008761258150),(393,1121528813870252208),(396,53198934889708114599313542),(399,9335137998014611202235),(404,102816418226315),(407,6490985146439458115534816635379744),(408,1139543212648317108),(409,14832722063),(410,71032878224387470448255144),(413,435806883542358030672054009992),(414,37783396443445742937571357),(417,9335174031210079256745),(428,136901614297260),(437,14020088508102268911676),(441,1139543762806513837),(442,14832787611),(443,8892389116999019921579),(444,921139219441970303187357696050),(445,1121529913046376658),(446,6457139636504540332166),(447,76171514199764861837574320),(448,133605830910133),(450,626464155262989642046774902816),(451,100617193595030),(454,1058448728581857422),(457,188031924109394),(468,2031833),(469,8929264565456276480169),(476,190231215751194),(483,9150666051479267565734),(484,9150449853955188408377),(486,139101979648157),(489,1058470170803527855),(490,1585329197147226129),(496,1121528813870317752),(500,2031705),(512,1121502422705283232),(518,69822365957758153963716671),(525,1058448728716075162),(526,1094503917571096746),(527,13282196222757367775281),(528,87971265175567),(536,4722830386070548766731),(537,72844680538322124993282214),(538,136904768463029),(539,235850747658262),(540,74962293182675219765354664),(542,106115221495953),(545,62128313057312),(551,73451135930705168943153297),(553,1630361895557357615),(558,9187564032779745624237),(559,9335174016363987919017),(560,9335151511563211866284),(562,131951865077841),(568,15906709713),(569,1121524965713928361),(570,70428415436174596618125454),(577,1139543211641364653),(579,9335151513209727836338),(580,133605830574131),(583,100948405351153473108951046),(585,9335169527061702738093),(590,1139543212648243404),(591,1139544311153041589),(592,9335174031210683621558),(596,1139544310683238557),(600,869290946961080462),(601,5756032739718371721248),(603,73450877455570519622393962),(605,869297544769167533),(607,1139544311152943261),(609,1058470170803470504),(610,111834013960417611940257874),(620,1085495068377948360),(625,76473413397078220452782240),(630,9335151509361906786461),(632,28455206974),(633,9335174031210683383981),(634,1121529913650462901),(636,9187573052624592257192),(637,4888645085047202400040100240490528),(639,1581110),(641,1139547610761625714),(643,213856219643910),(644,183625623142414),(645,216055242899462),(646,2139948428184489377798),(647,1121528813870227632),(648,220455571390504),(649,222655064268806),(650,224851335921670),(651,224853617901608),(652,13208413755560453562471),(653,1139547611231617193),(654,576511335207518240),(655,3547451),(656,1860111448459337810),(659,73450877460084016599351430),(660,3350811),(661,28992077886),(662,1139543212648366288),(663,3187043),(664,1139547611231650008),(665,3350823),(666,4722888963654916128830),(667,11142603570144864419854),(668,9335169500119573987485),(669,188032729415702),(670,3547439),(671,129205167079563),(672,1089997562251509822),(673,3449143),(674,3547447),(675,3416379),(676,3948017595928870731802),(677,1121502422705234089),(678,1058449279075877039),(679,940909693458729988909940834361),(684,3547457),(685,4722645736836559159318),(686,100617260679306),(687,4464634540574997348384),(688,224306009833544),(689,139102986379445),(690,16107307089),(691,132502896590993),(692,3481935),(693,3514703),(694,106113677271068),(696,4722884447410233540630),(697,9298280541962477576307),(698,3514711),(699,3383643),(700,3416411),(703,3514715),(704,68725382823968),(709,8965986917917568270490),(710,4722780854720447905809),(712,3285347),(713,1121530462130905259),(715,14027415690),(716,3023207),(717,4612231017210124419128),(718,3449191),(719,3481959),(720,75264635376617605148655798),(723,3383659),(724,127008760782983),(725,12886179873),(726,3948044635120364642351),(727,62128581705790),(728,576519583088377918),(730,75264598474125007253766312),(731,8634112156672665083962),(732,8965959894120512241802),(733,9335169527061367193780),(734,9298280542513307254996),(735,73450914353572713774268550),(736,3449203),(739,106115221553297),(740,4169450597799847788561),(742,601692661014597148004011442202),(743,1139543212648317149),(744,138553901154375),(745,106115489964177),(746,132505983885488),(748,131947570069566),(749,4722929496601989447742),(750,66526628151358),(751,1094480824873951402),(752,9187577559523492823249),(753,28186771518),(754,5132066197314535751313687005462698),(755,576523981134954558),(756,1094503917571219660),(758,85771571404816),(759,9335137998015416565948),(760,9150404794861318774800),(761,1121515067424448672),(763,121504155697214),(766,9335151511563211866289),(768,1134986278518628433),(787,104581381609623151082176604),(788,105565331505215),(789,102266258841655),(790,106115221553295),(793,1080963977804906559),(795,9150639005139001606187),(798,136352328237113),(801,562985691509030944),(802,8929066404873044705419),(810,188024206712854),(816,9187564045974153863337),(817,1139544861915488429),(818,9298240006267967250602),(819,127008760971398),(826,16644964481),(828,6899911046515867697290),(829,576517383058341910),(831,11142315338119512449038),(832,183626025746502),(833,12323542065895017365574),(834,14832836817),(835,3383655),(836,1040432681274720431),(837,4722659250934311682080),(838,3449209),(839,3088705),(840,8523238036351483216022),(841,1094503917638443206),(842,508966138500841504),(843,4464634531778367258656),(845,27717009470),(846,833264349233897640),(847,1040455771018829958),(848,76473745663680668939780263),(849,576509136184262688),(850,100617260703894),(851,1117024664621293736),(857,11806425149669892284448),(858,131951865233501),(859,28723642430),(860,8486322025257252274310),(862,105565600006207),(863,1657386792259166225),(864,3246942243583560917006),(866,13423141001),(868,1040432681274458250),(869,139104596893867),(870,6936818045462168944774),(871,3121505),(872,183625354436625),(873,3514721),(875,1572993),(876,139101174472872),(877,4722780862419378454560),(878,10537361542),(879,8892375584756506886304),(880,1139531664957218976),(881,1040432131049119914),(882,1085473624679514269),(883,3449175),(884,3383639),(885,4722830383871055749134),(887,869290946961080477),(889,1040432131183337622),(890,183623810662407),(891,2892119),(892,3416445),(893,9187573042176412975271),(894,8671010152272834715817),(895,1135012671428460607),(896,1058448729185837225),(897,106114953126063),(898,213310893555784),(901,1139516821147631770),(903,102814740201606),(904,12550627462),(905,508966138500808736),(906,1085473625686343855),(907,68727261872188),(908,102816619585650),(909,9150404801458388541468),(910,842273747645841542),(911,1094504467595583658),(912,3383631),(914,102265051127866),(915,2941271),(916,1139547611231748312),(918,1139543209829310624),(922,1040432130981970062),(924,1135009371148263485),(925,9298280542513239957673),(927,127008760971407),(928,9335169526511208628397),(929,1139513522344231051),(930,132505715417264),(931,3481969),(933,9298240006267967512748),(934,96718788228417968880746513),(935,8929070911221921120426),(936,6494024117452704669832),(937,3383667),(938,9298244509318241452204),(940,102816753819802),(941,98967926169768),(942,6899915548466227757198),(944,378344154905853962),(945,255032272741467601822619418634),(946,113643749955256794804297784),(947,3416435),(948,12282159242),(949,1053944579265749130),(950,8633913992245169733770),(951,136352327213111),(952,623980117333645621126086623388),(953,130306155282576),(956,129207784038539),(957,100066296062006),(958,1139543212648317098),(959,12215124031),(960,6862986027123474555018),(961,96217066496138),(962,139100906021032),(963,3481963),(964,139104060407989),(967,11585073225236054728730),(968,1085497268072218825),(969,16912711773),(970,1139544860908855483),(971,544971292731113504),(972,1049437680969285774),(973,846779546028318867),(974,7084401006900703273116),(975,1121502421832769696),(976,129204361674891),(977,9335151511563212128460),(978,106115020226720),(979,9150454358654328406176),(980,1094477526070411414),(981,1094477526070542490),(982,869297544030929050),(984,139104060383445),(986,14564253847),(987,508963938671919136),(988,1121502421899878560),(989,139100771729565),(990,846779546095444138),(991,136905573990569),(992,1094498968359362743),(993,851280946833744022),(994,1585405616964239392),(995,9150454358654328373421),(996,576511335744389152),(997,576511335341735962),(998,576511335341834302),(999,68724980269118),(1000,378343605217148934),(1001,127007620407462),(1002,1139547611231748280),(1004,75264524642109965081100456),(1006,373840555345526790),(1007,134702725243050),(1008,190223900819482),(1009,4722780862419378110490),(1010,194069171617862),(1011,36271907132035531643879464),(1014,10470162465),(1015,1666395090622832695),(1016,102266795712559),(1017,27918336062),(1018,8670987639222433071242),(1020,8486331036855090659496),(1021,139104932995265),(1024,1121528812594897041),(1025,9335174030110903435433),(1026,129758144512204),(1027,1040455771153162409),(1029,9187582063123052830896),(1030,127558852821192),(1031,1121530463808970968),(1033,45634766307334),(1034,132503232192657),(1035,106115422896285),(1036,132506990280809),(1037,14295900304),(1038,1040428282691272873),(1039,183626025984074),(1040,1139544861982597307),(1041,1121528813870252205),(1045,4722659250934043246624),(1047,96768768532615),(1048,1121524415823511724),(1049,15637733513),(1050,133603012305043),(1051,134702590951592),(1052,1139540462862344379),(1054,869295894494937121),(1055,1121502422168338577),(1056,1121502421430018193),(1057,378343605150040070),(1058,46184522113042),(1059,544983938792669216),(1060,1139543212648317132),(1063,1139547611298758872),(1064,76473745650166570851860680),(1065,1121528813870399688),(1066,1139543212648267957),(1068,576519582350196798),(1069,11437499272096421175334),(1070,139103053611165),(1071,4722762844720790241309),(1072,1666456664482406450),(1074,1540414696908734471),(1075,1094504467595583690),(1076,1139544311555596466),(1077,133605831155925),(1079,134702188298408),(1080,1085495067505270953),(1081,1085495067505197165),(1082,188023401283666),(1083,1139539910891806893),(1085,576523980396544026),(1086,1094477526137757862),(1087,8560329705972183711912),(1088,1139544862318362829),(1089,8929061901822569136274),(1090,132505379938449),(1091,127558852821209),(1095,1139539913106481325),(1096,1139547609687875765),(1097,842273746773524627),(1098,1121529912375042229),(1099,842273747780214938),(1100,12215050379),(1101,1139543211641249949),(1102,1139539913106366621),(1103,1121523865061089449),(1104,1121523315305275561),(1105,190223229878298),(1106,886441541578812005919631360070),(1108,842273747646120104),(1109,4722645732437975711782),(1110,1121498024323154088),(1111,8966176069101918019757),(1112,3099390813941367234566),(1113,1040455772025577647),(1115,8892393620597372199057),(1116,139104597278893),(1117,15638143187),(1118,1777869),(1119,1121530463808782505),(1120,1139544862318100653),(1122,76473745663680668939780273),(1125,13758685321),(1126,12886081569),(1127,106115422855313),(1128,1085481872359006368),(1129,106115489988765),(1131,12214329391),(1132,517967839123357718),(1133,1121523315305357481),(1134,869295894494945425),(1135,188024206589974),(1136,188024206590022),(1137,1035913683047768091),(1138,1121502422705209504),(1139,1139547609419415733),(1140,1139547609687883957),(1143,1666395641519497271),(1146,106115557187752),(1148,869298093920878737),(1149,1504334232641126414),(1150,9335151508811681267880),(1151,136351924822074),(1152,1058449279075868826),(1154,72846377854976078946623630),(1156,14564352146),(1158,1612345848115945519),(1161,129207784259722),(1162,103366643761299),(1163,1139543210836074669),(1164,133605495578802),(1165,13651113095330338922551),(1166,1020133624216305994072532320304),(1167,9335169526511208620205),(1169,8966135548799832473746),(1170,130304208887976),(1171,1040432681274695830),(1172,8523413684433464967302),(1173,1040450824424702118),(1174,75262753556493017099272334),(1175,1139544860371943580),(1176,842274297670402223),(1177,4722888963653842223154),(1178,4722659247634904252433),(1179,1067480117562171565),(1180,9335169527061367193779),(1181,101167352037514),(1182,4722884445207452164118),(1183,916146356987535491015058538524),(1184,1139547611231699156),(1185,9335174031210683580598),(1186,9187577560622870315190),(1187,183625354706958),(1188,138544371187744),(1189,2064477),(1190,27381145676),(1191,190223229730842),(1193,508963939410329638),(1194,102816283992218),(1195,61151627840742612990421985607289143313),(1196,1589834447854387250),(1197,4722884447410233540634),(1201,8744693534779314937998),(1202,1666395091227172914),(1203,9150666051479267508263),(1204,74962256293718159898493070),(1206,1094503917571063974),(1207,102816753819818),(1208,101716571013289),(1210,842269349196808334),(1212,6899906533568713670790),(1213,1121530463808970936),(1215,1139543212648366256),(1216,1040432681274704047),(1217,183625623142470),(1218,12953329680),(1219,133605830836370),(1220,1121529912375124149),(1221,12885418031),(1222,12886327359),(1224,9187347842403298279584),(1225,4722875446807511941168),(1226,626472924439766858985140256943),(1227,1139547611231781052),(1228,869298094256513184),(1229,16913244361),(1230,819750799357239312),(1231,626471413208682846405227020459),(1232,132503232192687),(1234,9335137998013873062076),(1237,9187523502581048852648),(1238,130303873360038),(1239,9335137998015349260457),(1240,396361852554657862),(1241,1139516821147680944),(1242,1121528814205984944),(1243,27717009467),(1244,9335174003719671251113),(1245,1139544862318485692),(1246,190222693007386),(1247,1121528811319795872),(1250,139104060145757),(1251,1966161),(1252,1139547611231649980),(1254,576504736929546269),(1255,1085496717645291693),(1256,1121515066753458342),(1257,128104850071694),(1258,1139516821281865896),(1260,1139543212648169648),(1261,1094503917570801798),(1262,103366643851411),(1263,129206173704365),(1265,139104060121269),(1266,1121528812863414441),(1267,15570763865),(1268,1139543212715114672),(1269,995365892299145248),(1270,1085494517279621265),(1271,103916131229862),(1273,1085463728604979342),(1274,1085494517279613073),(1275,1094503917570900114),(1276,1139543212648112304),(1278,3288653839),(1279,1121528813870096557),(1281,136905574031544),(1282,842269349196734606),(1283,93695994050526330417889302),(1284,824254950418817166),(1285,70126220951324129169359015),(1289,14353125185400072429583),(1290,199027309502562),(1292,1058470169796780186),(1294,9335174031210683146397),(1296,1139527267380469917),(1297,127008761127081),(1298,4722884429816101527578),(1300,1693419987324641335),(1301,138554169442397),(1302,1121529913448792245),(1303,105563586011200),(1304,76473745663680668939722921),(1307,193522637053984),(1308,616550965829870257711048966284),(1310,4722848400468722704410),(1311,5111642646223656232253289531670670),(1312,69822365953250156289835071),(1313,869297544030847121),(1315,1139547611298496696),(1318,13691871379),(1319,4722659250934311747616),(1320,9335137998015013953709),(1321,1121496924341788841),(1322,127558852821201),(1323,38689795484596856347287584),(1324,102816619389079),(1325,1085494517749383337),(1326,106115422871725),(1327,1121529913448865973),(1329,9335174029561348718773),(1330,9335142504913243177129),(1331,9335169526508725649581),(1332,1855553421395558480),(1333,576509136184238112),(1334,103366404546320926114922502),(1335,1094503917570834570),(1336,8523413676186657964167),(1338,4722884429266077171738),(1339,1085494515534741673),(1340,114852675792881974466060347),(1341,9335137998014611030184),(1342,111225898279992691584933935),(1343,139101174456477),(1344,1058448728514699406),(1345,129205234262155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2048910,get4 s2048910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2048910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e2fa83d50cb5 0x261c04b80930f51 0x139a049c1f70f82 0x11542224097887e) (w 0x16a409289688407 0x19bc31b85488b53 0x5840d345498ca6 0x13420d3c1e90652)) (q (w 0x234a217c42f10e2 0xa4c30545fb855a 0x68434e86f28527 0x29c400d801f100e) (w 0x48c45986670042 0x104400f86668037 0x10243da89aa8043 0x6e1fd801a8813))) (q (q (w 0xb2c11e83870d39 0x68c11a809a870f 0x584032800304f6 0xb2a318c0c10c47) (w 0x1409080670eba 0x6660cc827a8c6b 0x18d400481f51126 0x30431888970ed2)) (q (w 0x1c420fac2930586 0x28fa318c23d0242 0x31c366827b046a 0x1da4057806502c2) (w 0x9da0fac1f509aa 0x1c3c38e827b0f86 0x7ac11e463783ea 0x7d431b81210c6a)))) (q (q (q (w 0x188e063862283eb 0x7d6161829303ea 0x26321c3c195070d 0x18ac3bd41f583ea) (w 0x1fc4302462b809a 0x18e601688d68c6f 0x9e231dc60503ea 0x58c37e88f501ba)) (q (w 0x7d401682c3009a 0xfe206ec60d0c76 0x71c381826d0bbe 0x16fa136c163071a) (w 0x19c0cb83f901be 0xb0c026826d00ca 0xb426a80dd07fa 0x55206ec63b03ea))) (q (q (w 0x21c28681350522 0x11b426e800f005e 0x14244de83b30876 0x169c3a386f91306) (w 0x16242c287210aee 0x624277800d0b06 0x159407d87930c76 0xb0c02680fd08ce)) (q (w 0xc940fa84d5005a 0x112c34a400f8896 0x13407d879301e2 0x7d426a802d0586) (w 0x13bc30783e5001e 0x3ec3c980f101ba 0x13407e84670aca 0x7d426a802d0586))))) (q (q (q (q (w 0xb0c4c2804c801f 0xcf2043c1f5005a 0x1c5430a823f0746 0x1d544e988f5030a) (w 0x71c028819f02ae 0x17ac308860304e6 0x3c406e863b0c1e 0xb0c02680fd01f6)) (q (w 0x3c0fa84d5005a 0x125c18a85e0826b 0x12ec26b836504b2 0x112419c8109020a) (w 0x135423c847d0eaa 0x3c3084155805a 0x3c0e38154801f 0xd5c1f285850df2))) (q (q (w 0x37431d84ef010e 0x3ec3c980fd01e2 0x135401682c3009a 0x3e09a841303ea) (w 0xf0428e40878146 0x10e40a140a389ee 0x4d6200899881bb 0x1f9a0a1c89b0215)) (q (w 0x4de09b830b097a 0x4060d089f30201 0x26920aac1630fbd 0xeb41a341f593f2) (w 0x9ce066823884db 0xdda148c3bb0709 0xc2e1818a77084e 0xcf6411842314a9)))) (q (q (q (w 0x2732185c1c30615 0x7d44ec438d81ea 0xa7c060890083eb 0x18609280608873) (w 0x185a21dc0b50c39 0x18e44c644bb801e 0xc1c4c144bd8c0a 0x142638f861289df)) (q (w 0x92e142854f0495 0x29ea13cc92504f1 0x22140e781d50796 0x20120eac52d12fe) (w 0x20321e5c471120a 0x1ec1bbc3cb06ee 0xa7c0f443cb8d8a 0x2f4077837702da))) (q (q (w 0x14c08d80090216 0x1b143a8804906be 0x72403189f306c2 0x24c43bf41e98ace) (w 0x5b42d880c104de 0xf0453c435f8c1e 0x75423c86170892 0x175c2cf84030826)) (q (w 0x1824006869b09e2 0x183417e835f02c6 0x1b14024875103d2 0x16ac282834f06c2) (w 0x7242b382cf01e2 0x3dc03189f3021a 0x11f4419807a8093 0x3c40e489f30092)))))) (q (q (q (q (q (w 0x14aa024c0f700c6 0x26ac3b7822b0a8a 0x29405686070efe 0xac0a480bd01de) (w 0x4f400980450012 0x68403d8079021a 0xb3c07885ab0a0a 0x266a03cc0f700c6)) (q (w 0x27406980d50566 0x10544a9407b817a 0x8cc268860d0c2a 0x3bc19088990e6a) (w 0x1ec00480bf0086 0x4c362802b0292 0x704085806300d6 0x4e0ca810d0376))) (q (q (w 0x18f42098a2d0c25 0x8ac23781e5047e 0x1a6c2a285b3045a 0x1824303877f0a56) (w 0x3bc0d480a5015a 0x16ac2828009017a 0xd5403180f1059e 0x42c0d280490c22)) (q (w 0x43407b81bb0382 0x1a6c48e402b832a 0x1dfc30685b10c1e 0xcac0158121024a) (w 0x4c03a804b008a 0x3c42d58505032a 0xd5407b8063059e 0x1e40d280490c22)))) (q (q (q (w 0x21a425580968027 0x9f414281df0c2e 0x29d4309826904d6 0xe1c304876b0c0e) (w 0x141405980e90182 0x70408582cf0b56 0x68c0a680790376 0xc07b80630026)) (q (w 0x204c1cd406b800a 0x183417e881f082e 0x15d42378413081e 0x1a6c35b85b30ad6) (w 0x1da400f877f00eb 0x2c03580ef014a 0x18c07885050006 0x124308835501ee))) (q (q (w 0x1ae0098079034a 0xfa203dc29f011d 0x184a047c39d1356 0x237c30682f912da) (w 0x104c047867b0732 0x1adc2d9857508de 0x2c403d876b0d36 0x16ac28280a51132)) (q (w 0x1dfc0d28355059e 0x17dc30a409781e2 0x182451c80d9001a 0x47405689ef006a) (w 0x1b7407780970ed2 0x42c00981a300d6 0x16ac03c81bb0382 0x3dc03180f1059e))))) (q (q (q (q (w 0x4e024861106aa 0x86419b8461079d 0x27bc03680d9013e 0x19ea01ac0450f42) (w 0x11d4035c60d13ce 0xd40ca81230466 0xc64304810b001a 0x2c402281a71412)) (q (w 0xb3c2d585050012 0x3c41be80130092 0x3a405280f700c6 0x1a4c047853a806b) (w 0x1adc18683170aea 0x1ec025816d06c6 0x1414085812d0632 0x4c02482cf0b56))) (q (q (w 0x3c43bf80a506fa 0x1c015819f015a 0xae07b8063006a 0x274c08d813b00d5) (w 0x3dc03185050056 0xd4056877f014a 0x25c085402b81e2 0xac0d181a10382)) (q (w 0x1243088035015a 0x3dc03180f106fa 0xd636e80ee8057 0xb3c2d580f10056) (w 0x219a015c0f700c6 0xd8c18086130672 0x8c303830d14ea 0x1db40a6806f070e)))) (q (q (q (w 0x1403181a30342 0x29b2035c0030b2e 0xc8c20b8515129a 0x251c40f84030062) (w 0x15ac2ba859f03c6 0x14ac35b84f10a8a 0x494303860d05fa 0x34035810d0242)) (q (w 0x3bc05980c10c12 0xb3c07885ab0a0a 0x18441aa80f700c6 0xac00580130092) (w 0x1dfc0d280748027 0x2bc417801d003e 0xac0058013014a 0x1414024861106aa))) (q (q (w 0x204c1a3401381e2 0x19ec1cd83a107ba 0x1adc2ba856b05fa 0x18441aa8a7c8057) (w 0x104c51486150846 0x172c3068031881e 0x181c34d802b0b66 0x294057801d003e)) (q (w 0x4c4c686050a0a 0xc200ec00b059e 0x12242a0401f8a0a 0x104c0a7808f044e) (w 0x100c0f1850707d6 0xbf40878431052a 0x172c2cf801f0c1a 0x13c429e85450b66))))))) (q (q (q (q (q (q (w 0x141410e852b0d36 0x14009898d0c0a 0x3bc06086090016 0x9416785ab01e2) (w 0x3dc00e805f0046 0xa1450e86168063 0x97451e82670c1e 0x220c0ef820b0216)) (q (w 0xc4303823b047a 0x18142828023004a 0x182405980050026 0x3c400e80ef0182) (w 0xb3c2d580f700be 0x183c0a68a6e8047 0x183a012ca3d04d6 0xfac1fa803188a6))) (q (q (w 0x9601281df130e 0x2384024c3d910f5 0x15d43c380250c26 0x141430686b709e2) (w 0x1ae07880ef0166 0x12630980490a81 0x1b61ec83910769 0x204c1a383db076d)) (q (w 0x15d42bf806d10ea 0xc0435b83050ad6 0xbe403583fd0056 0x263430285050046) (w 0x2c00280030026 0x3bc06086090166 0x3dc02f80f1003a 0xfca011c2cf0b56)))) (q (q (q (w 0x2ac51e85250b22 0x248c4c3821d03be 0x21d41f5836706de 0x15fc2cf806d080a) (w 0x1adc27884810aea 0xff417e802b0092 0x216c168878e8093 0x147c3c380250c26)) (q (w 0x181c29584f10a8a 0x434024860d024e 0x2cc06086090046 0x2c02f801d01de) (w 0x16ac2828003000a 0x263430280f101ee 0x184a00ec2cf0026 0x183c190894f13ee))) (q (q (w 0x22ac0a681530086 0x47c11a8319034a 0x16c02280ef0162 0x1adc2bf8009017e) (w 0x29bc3074023821a 0x22aa012c14d02a6 0x237a021c26905a6 0xfac1ec87ef0156)) (q (w 0x184c489852310f6 0x544012860f0a16 0x1fc021814d02a6 0x15d40788023000e) (w 0x14142f185c10d6e 0x14dc16f4023821a 0xf044708617068a 0x964a7887b07b2))))) (q (q (q (q (w 0x7ec44c805b01dd 0x149a021c27b0f56 0x27b422786c50ea2 0x6344558611034a) (w 0x943098043029a 0x43401186090182 0x14ac29e860501e2 0x263435b857f0aea)) (q (w 0x10a011c505059e 0x185a012c9db142a 0x122c1e081df0f76 0x94309836d10f6) (w 0x170427887870182 0x210c47040458bc6 0x122c1ec83bd03ce 0x15d41b6894f10f6))) (q (q (w 0x178c2e086b70afe 0x184c4ed80308093 0xfac02286090092 0x7430280230cce) (w 0x4c4c684f10f0e 0x3c407b82cf0b56 0x14dc20e40238a0a 0x21ec1cc86130022)) (q (w 0xc941ed83dd0c1e 0xbfc1a6834b0642 0x15ac2ba802300b2 0x141429586b70a7a) (w 0xb3c009898d0c0a 0x11c4aa810a8047 0x92018c11d03ee 0x1842012c66707d6)))) (q (q (q (w 0x4fc09c813b01e6 0x434094818d020a 0x13c429e8787004a 0x263430280310a56) (w 0xc6021814d059e 0x1434052836f072d 0x14402c805701de 0x1e1c012810d0326)) (q (w 0x1adc278853d0aea 0x53401883e90a56 0x263430285050086 0x9612f80b3059e) (w 0x3bc28680510065 0x237c17f80a50102 0x122a018c0b311c2 0x14bc05d83ef010a))) (q (q (w 0xc9c4a687050a52 0xf6442c83b30646 0x3d428283a1073e 0x25e4303403386da) (w 0x434077801f00b6 0x237c01882f9014a 0x15fc2e0803311c2 0x14f42d985cb0aea)) (q (w 0x14ac34d86b70bc6 0x141412f80250c26 0x3c407b85ab01ea 0x74009898d0c0a) (w 0x183401180b3059e 0xbfc0c5848e803f 0xb541d083dd073e 0x29411f88df0736)))))) (q (q (q (q (q (w 0x984303823d046e 0xfac24587ef03be 0xdb405b810d0cce 0x15ac30989b70aa2) (w 0x178c2e086b70aea 0x16437a40258a0a 0xe7c1ec83b30fa2 0x216a018c3a107ba)) (q (w 0x142c29180ab029e 0x238446f82ff0a0e 0x15d42bf80250062 0x1adc29e85450ad6) (w 0x1414309836d0a56 0x1c12012c0b9016e 0x1852021c3bd077e 0xc841a084f90bba))) (q (q (w 0xfd4494869f0f9a 0x263430285ad0c1e 0xd44534404585f2 0x10c02287dd0d36) (w 0x144c283859507e2 0x18344c682fb05fe 0x10e24080b9016e 0xd32022c7e507bd)) (q (w 0xd443ee8059060e 0xec41d7804506a6 0x10841ca40458a0a 0x15ec2b486e7069a) (w 0x2262023c3b30afa 0x16c4c380ef046a 0x276c1fa87f5000e 0x1e19083250c1e)))) (q (q (q (w 0x11402383db1361 0x1c05c85050086 0x2cc302898d004a 0x10e07882cf0c1a) (w 0xc1c1a3838f0f99 0x1c02183dd07b2 0x2cc00f8609004a 0x3dc282860d0046)) (q (w 0x4c4c6860501e2 0x1b2003c2cf003a 0x21d4018839b0102 0x164015401d85fa) (w 0x741ee8391128e 0x1adc2b585750afe 0x8e13683de803f 0xd3419281111025))) (q (q (w 0xf6c382852f1426 0x7c011835306a2 0x167c00e836d06d2 0x160c2b585750afe) (w 0xbf434d86b709e2 0x4c302898d000e 0x1842003c2cf0a0a 0x13f428086150ff6)) (q (w 0x7627b86170027 0x7e2d9858312ad 0xa3c2c185771145 0x2cc07885eb0c26) (w 0x5543ca83bb0047 0x18440e2829d1202 0x6e40df810b09c6 0x89446f4025838e))))) (q (q (q (q (w 0x7c42386970dd2 0x125c30a83e906ba 0x3c401285fd14c6 0x184408585eb09c6) (w 0x71c0df81b9038a 0x184c009829d034a 0x1d6200fc02d0c0e 0x7c17382eb01c2)) (q (w 0x39c0d04025853a 0x265401282590276 0xb400f82e705d6 0x7ec385401f853a) (w 0x121a012c0df00ce 0x4ec138810b0956 0x940d0403184de 0x29743de81610062))) (q (q (w 0x9614e82eb05ce 0x42c2ef84ab133d 0x940e381bf0372 0x147200fc01f053a) (w 0x964e386110a02 0x741f2836d12b1 0x1c2c0ef88cf0aca 0x3c424b83730c26)) (q (w 0xa7408483bb1332 0x7b436581791072 0x8c3194031805a 0x4c2b280f10a3a) (w 0xeec1b9801f119e 0x42414e89990062 0xb40f681791072 0x5cc25187c68047)))) (q (q (q (w 0xc614e802d0d96 0xba417582c10f4d 0x10e084829d005a 0xc402180e10f59) (w 0x10fc2f240238046 0x265c23084a11286 0x8c14e802d0946 0x22c05040318ff6)) (q (w 0x94410d40438716 0x5141c184d2808b 0x42c49789b90282 0x9dc0218045008f) (w 0x11a021c29d14fe 0x762022c29d14fe 0x82c4d982e901fa 0x20840218045020e))) (q (q (w 0x1342021c7fb053a 0x5141c482f1074e 0x12bc08589b90282 0x8c00f8a7f0086) (w 0x17ac2e486108087 0x6940e880f113ce 0x26644dc8141028a 0x2244224810b0e9e)) (q (w 0x1fec01880431072 0xc6011829d005a 0x121c05983bb0255 0x82c3ac86750f2a) (w 0xba43d382bd0426 0x7c14e802d009a 0x7cc24340438062 0xb3431f40458956)))))))) (q (q (q (q (q (q (q (w 0x15430240478c5e 0x3f417e899d0d82 0x11e078802d008e 0x11c00980f10d45) (w 0x7c01883e90086 0x10c07e85eb06ae 0x11e27e83e68087 0x1a8a024c9eb0199)) (q (w 0x15e00981d3069e 0x256a024c0490591 0xeec10782770166 0x184c024831f1376) (w 0xb3402b810b008a 0xa741f486050026 0x10c0188023003e 0xf8a009c0f109fe))) (q (q (w 0xf8c35a83d50bda 0xb3435b40238da6 0x7c53f80230c0a 0xfa407e80f109fe) (w 0x4e00980310cea 0xbac0d288ab0c09 0x134021867512ce 0x10fc15e814d0282)) (q (w 0xf4175801f02d6 0x1e9c4f1896f0eb2 0x4c1748031005a 0x7436b4013853a) (w 0x7e42d8608803b 0x299a018c4950c25 0x184a01ec7fb005a 0x282c2054043836a)))) (q (q (q (w 0x12625088c4808b 0x295202bc8230b69 0x8044b181050d4e 0x56c15d4059900a) (w 0xa6c129883c80b7 0x2cc14c858b0216 0x1adc192857f0fc2 0x1340f9860f0c2e)) (q (w 0x17e00e80f103ee 0x17c035c0070c15 0x1c0c258899080bf 0x18c0e2892c80db) (w 0x1ac07888170fda 0xa5c41f406f80be 0x205c3f688cf0592 0x17e02f806f00d6))) (q (q (w 0x17cc420839d03b9 0x1be00e80f1137e 0x183c30b82630c21 0x42c37286091296) (w 0xb431580e300de 0xfda03ac05f01e2 0x125c308809913fe 0x9f425b84db06d6)) (q (w 0x175c2bf8627003a 0x1e4c02f869b0d6e 0xb42e98177003a 0x22ec4c440798fda) (w 0x1fe15f820d086a 0x18ac03a807911ca 0x1ac02f80f1005a 0x1bbc037810a80eb))))) (q (q (q (q (w 0x23e2037c0f101c6 0x1bc3f6807900fe 0x17c035807501e2 0xfea02fc05f0586) (w 0x1be42989b508aa 0x1ada03ac1750269 0x744c94079803a 0xf1422685da80ff)) (q (w 0x21141a44085803a 0x25e0de81f88117 0x184a04cc3f509e9 0x129c309409d83de) (w 0x2862558612813f 0x184a055c48d0c25 0xfd430940bb8922 0x36624084b481ab))) (q (q (w 0xb6a06fc48107f5 0x7416e40f3803a 0x43e00e83e681ef 0x184a088c01d07c5) (w 0x74260411d8946 0x4861b88612823f 0x11a2093c01d08d9 0x7426b4129803a)) (q (w 0x4e600e84dc8257 0xf9209ec01d08d5 0x741ef4149803a 0x5462528612829f) (w 0x184a0a9c01d05ad 0x12041fc41558df6 0x5ce00e876482d7 0x1f220bbc4810b79)))) (q (q (q (w 0x742ad4179803a 0x63600e87e28317 0x14aa0c9c01d0d35 0x742f141a7803a) (w 0x6e600e87f2836b 0x21620e2c01d09e1 0x20d430941d5803a 0x78e00e826a83bb)) (q (w 0x184a0f3c01d0411 0x742f341e9912a 0x7be00e89b683db 0x184a0f9c86b0c25) (w 0x7435141f7928a 0x7ee240864483f3 0x852103c01d040d 0x7429a42098902))) (q (q (w 0x86600e851c842b 0x184a112c4810925 0x12042dd422790fa 0x8ee240873a8457) (w 0x184a11ec7d50c25 0x173430942619246 0x22bc3094263803a 0x9a600e868a84cf)) (q (w 0x184a135c9c90c25 0x16e4309426d8942 0xa3e00e874c84df 0x6ca14cc01d0dd5) (w 0x742b841b3803a 0xa7e2408938853b 0x217a15dc01d1449 0x12041b942bd803a)))))) (q (q (q (q (q (w 0xb0600e87c4857f 0x184a164c3430c25 0x12041d542cf8d42 0xb4e00e893485a3) (w 0x1b6a16ac01d1279 0x742c642d7803a 0xb7600e87ca85b7 0xa1e309801d050d)) (q (w 0x28da16fca310c25 0x7443d42f9803a 0xc063d5861285f7 0x20aa182c4810e9d) (w 0x25043094307803a 0x91e1238612861b 0x184a18bc7290c25 0x12040ff431f9312))) (q (q (w 0xc9e1c0861283ff 0xcba19cc01d14e9 0x297c309432f803a 0x83610686128687) (w 0x29921a2c01d14d5 0x742d843498902 0x87e00e821e86bb 0x184a01fc01d007d)) (q (w 0x1ea4309416982d2 0xd8e00e893286bf 0x184a1b5c37b0c25 0x7425941838306) (w 0xdce279861286e3 0x184a1bdc49f0c25 0x745274381897e 0xe2e28d8612870f)))) (q (q (q (w 0x184a0c7c01d031d 0x17a430943958952 0x6e240801a872f 0xa21cdc01d14ad) (w 0x14c43094029803a 0x1c600e80708757 0x184a1d7c5a10c25 0x741c640938126)) (q (w 0xec648c8612871b 0x92a1dac01d09dd 0x74015424b803a 0x7600e80228057) (w 0x184a011c0490c25 0x17c309404980ae 0x17e240806e80af 0x17d2037c0990c25))) (q (q (w 0xec3c140998be2 0x56c0d189ad088a 0x1b4c0a4403b8246 0x1fb43c980f70aae) (w 0x39c2b280d30e72 0xec3cd8095011a 0x6940dd817b02fa 0x25c0ad81a3033a)) (q (w 0x249c11f80370246 0x2360ad886e8077 0x1fec0e3837f0e29 0x25e2a181b4812b) (w 0x92069c00f0dfd 0x3c32440f78f26 0xf16007867086ff 0x1ae21e7c3570431))))) (q (q (q (q (w 0xf56001806502ca 0x1fa04bc09710b5 0x37c333407f86aa 0xc39a812302ca) (w 0x11640f8416580ca 0x23820f8c4eb09d2 0xf0c1d1821f0dee 0xf761dd8178843f)) (q (w 0x6d21efc0b505f5 0x6821f1c8df0dce 0x70608d81c100c6 0x4f21f2c583029d) (w 0x190422581930b66 0x6cc14443e78c92 0x197c2ff894d05b2 0x5e42a883a30c4a))) (q (q (w 0x262144c7ed0326 0xe8c076855f06ae 0x1c204cc4770826 0x5f426885f5047e) (w 0xd5c23f81cf0eb6 0x4140848219069e 0x1c60d38559085a 0x6f430280550531)) (q (w 0xd8445b4055834a 0x5f6396806a81db 0xa6608482a50455 0x186a0bec0f102f9) (w 0x1f6207ac64b01ea 0xb6608289b5037a 0x21743fd845b00e1 0xeec3fd82c502fa)))) (q (q (q (w 0xeec10c40719136 0x1c41ce817886c3 0x1fec162889b0776 0xad4112407182fa) (w 0xd3c0a443ef80e2 0x47c0c7841308fe 0x1a342c1860b048a 0xeec0be81b50326)) (q (w 0xad4273849709d6 0x24321f8c2c508b6 0x5c2076c0ed0826 0x6ac0d9824104ea) (w 0x3b419785ff051e 0x6d42ac853d0b3a 0x19bc33482f5034e 0x247c30283f10cbe))) (q (q (w 0x5f40b7821d09aa 0xfbc1ca80710192 0x32616282b508b6 0x1e44076c34f0431) (w 0x13ac1dd839505ea 0x5f406482b508b6 0x17d2064c2c507de 0x5c61628797079e)) (q (w 0x17fa0d5c59f0389 0xc84302817105b6 0x277c0d281cf037a 0x1c40be80c903ea) (w 0x116c15a84eb0776 0x1fec533403d807a 0x8841bc4071843a 0x144428b85c50b4a))))))) (q (q (q (q (q (q (w 0x27a2064c2410486 0x3240c7838704fa 0x116c0b784d508ce 0x6d42e0859d02fa) (w 0x21220b8c071058a 0x1542fc41b394a2 0x12b422d89e91002 0xfb42db82a509ce)) (q (w 0x6cc25c845b02e2 0x534182405582d6 0xa941f686590572 0x6cc02a864b0cb2) (w 0x1e1c0b58109043a 0x15603882c5038a 0xf2413e83870c95 0x5c622d82250532))) (q (q (w 0x8740b880550c19 0x15603882c502fa 0x187c32b82830575 0x2d43c7417191c6) (w 0xb140d3851f0506 0x1c4305807100aa 0x9061f686208443 0x139c24b81b3127d)) (q (w 0x90406441b388b6 0x5d41c3877d048a 0x88430e81b304fa 0x6d42ce85c102e2) (w 0x119c0b5805503ca 0xf40be816f09aa 0x26d202ac071058a 0xe1c134871b034a)))) (q (q (q (w 0x125c43082d88193 0x5c622d84e7044a 0x10ea0bac2c506c1 0x22e424b811f048a) (w 0xd3c209861502ea 0x5ec48b878f08f2 0x7940b8827d13fe 0xf40be845b043a)) (q (w 0x1a340d3851f00aa 0x1c416281b50b82 0x17bc17884ea82e3 0xb6421189ff01be) (w 0xeec0a441b388b6 0x1b4c08f849709ca 0x54c2a985570d1a 0x104c32983c90c96))) (q (q (w 0x1a3c0a9422188f2 0x5c4110411f823e 0x9f40bd8917069e 0x1540d982250532) (w 0xf40be845b043a 0x47a02ac071058a 0x2d4312411f848a 0x3b423d40b5823e)) (q (w 0x3b622d81830776 0x86451783c30191 0xf40be82c5043a 0x1d0423d834f00e2) (w 0x245c28140c988b6 0x29340fe417188b6 0xf441fb83b106e6 0x5c43428337075e))))) (q (q (q (q (w 0x3244da8183023a 0xf422d8109043a 0x1522064c25f00aa 0x73c0be825f0132) (w 0x273c1dd8071037a 0xf4402a8503066e 0x5ec27584e70712 0x87401e845b0192)) (q (w 0x26405a843a8133 0xb140be84770826 0xcdc02a850300e2 0xf4273838907a2) (w 0x116c064817b09d6 0x2d60d282688133 0x194c0bd8819023d 0x5f422d848309d6))) (q (q (w 0x2062064c071058a 0x194c1e4811f031e 0x175208fc2c5043a 0x139c1c483d1016a) (w 0x5f422d811f054a 0x32403882c5007a 0xcb414440b58132 0xe240d281cf07a2)) (q (w 0xa9427584e713d2 0x5bc05a864b145e 0x1c4162803d08b6 0x5ec07640998132) (w 0x5f422d80990a06 0x26602a8071058a 0x5ec23d834f02e9 0x125c460845b09ca)))) (q (q (q (w 0x2660be80710132 0xeec162816f0511 0x1c40e781a5065a 0xe241e8833708f6) (w 0x140c01e84eb09ce 0x15422d809904fa 0x1560e381f4807b 0x1822038c30f1255)) (q (w 0x1de43c040998fde 0xfac2fe84470cc6 0xecc04c80ef0642 0x170405980a5092e) (w 0xbec0c583630afe 0xbac1b68079036a 0x18240f2802d0efe 0x1a433f40b5847e))) (q (q (w 0x183c0d385dd0a7a 0x17ac30282131376 0x75c0e3810b0c2a 0x50405a872d0ff6) (w 0x1824303877f034a 0xb4158807705d6 0xeec078806b14fe 0xb43bf83de80d3)) (q (w 0x3c430180130c12 0x1a603580690776 0x6b42aa87470279 0x72428740b5849a) (w 0xe7410b85928193 0x3c40a7806d026a 0x1b60c982190b06 0x3c40d287b70c21)))))) (q (q (q (q (q (w 0x1b4161804d030a 0x1d4085406d8f26 0x1e4c078821880eb 0x3b607e856501f6) (w 0x1814266841300d9 0x9dc4ee82cd03fe 0xb0c1bf81a9052e 0x3ec016856501da)) (q (w 0x41c07080e701fa 0xb340bc406d84a2 0x108c30289e70c0e 0xb43c9806d012a) (w 0x36c12880fb01e2 0x22e4418406d84a2 0x86204aca03099a 0x24940cf80db8c6e))) (q (q (w 0x94c27484e70776 0xb404a82e505c2 0x36a04ac01301e2 0x42c06f818702b6) (w 0x137c1e8880d067e 0x37a076c3bb05e2 0x67c43f810b08ae 0x94c07684eb124a)) (q (w 0xb417282e10992 0x254256801301e2 0xb9c38181d881db 0x2754275411f89c2) (w 0x170c48d411f823e 0x221c00e860907d6 0x236c215839d0c0e 0x1c0c06d401d805a)))) (q (q (q (w 0x47c1dd820905ce 0x25424b80ed003a 0xb403687fb0aca 0x3ec07380fd01e2) (w 0x3c41b8401d8026 0xb0c1f480fb01fa 0x186200ec013003a 0xdc204ac36d057a)) (q (w 0x3ec07880db8586 0x4041e340ed81fa 0x39c0c88a4101be 0x3b41b8810181ca) (w 0x3b607e80fb01e2 0x8ec381818501b5 0x3ec07880ed00da 0x36e00e80e701fa))) (q (q (w 0x26d4076c5650431 0x25d40cf82c3124a 0x236c036810b0e06 0x3c406d839d07d2) (w 0x1e4c07080e701fa 0x3b206dc0fb003a 0x73402f40ed8f26 0x47e11d810b0ae6)) (q (w 0x1dca09ac2cd06fd 0x47c0e68479062a 0x3b408584231046 0x3ec078806d0476) (w 0x36c302813501fa 0xdc2036c02d003a 0x181409a806d07d2 0x3ec07e801d01b6))))) (q (q (q (q (w 0x21a00ec02d01e2 0x1fb430b85eb06ae 0x64c1a783e480db 0x1e9412d810b03a6) (w 0x16bc30881d70b8e 0x21e3c9802d07d2 0x10d4308841300fd 0x1e9417481a503ae)) (q (w 0xf7c30440db84a2 0x36c0858a430c06 0x1e4c00e80870476 0xb400e877f00da) (w 0x166c111836280db 0x18541b683e30932 0x21e1f486070c2e 0xc8446989df0c1d))) (q (q (w 0xf043e782ad03aa 0x38c30b810b06da 0x1dfc03680870476 0x92036c01d005a) (w 0x36e37083bb00d2 0x6fc02283eb0131 0xb43dc842b0c0e 0x42c1558400808b)) (q (w 0x743fd80db008a 0x6d42e0806d0026 0x18241e183de808b 0x1a408840998c06) (w 0x14e42b183e90776 0x160c022809900ee 0x1b4009801d0326 0x7603680130586)))) (q (q (q (w 0xbec2e085790065 0x16bc05181b50372 0x1f42019c3c106aa 0xeca022c0a70152) (w 0x2a424d88e11086 0xd8c3738579016e 0x6d40dc82fb0316 0x1b60f2836d001a)) (q (w 0x182c30b8285070d 0x3411f801d00d6 0x37c52a40db8c12 0x38e21181f50626) (w 0x184422181b11299 0x9fc0d282f901c6 0xe1c183858304fa 0x8fc035860b0326))) (q (q (w 0x56c06f40fd801a 0x47e0d0819d0e7e 0x3f2071c1cb01c5 0x3f606d8609003a) (w 0x48c08fc11f0215 0x18541ee8384827b 0x3f4035860b07d2 0x1824006823f003a)) (q (w 0x58c06f40db81b6 0x3f60a08a23103a 0x1e4a0adc3c30319 0x1cd20b7c3bb0ac6) (w 0x920b8c6f304e2 0xfa4124880f009a 0x3040b7818d073a 0x84c3ac80b301c2))))))))) (q (q (q (q (q (q (q (q (w 0x160c1a7803e81c3 0x18440c989af14b6 0x37c302898d0736 0x8fc0a08a2301fa) (w 0x165c10140fd8c16 0x27fc06f8a8302be 0x27120afc823067a 0x185c10c893704fa)) (q (w 0xe6c0198605070e 0x5be1aa825f07fa 0x6c15288770a99 0x18440b784bb131a) (w 0x954085825d02be 0x182c1b680e101fa 0x7411f80db00d6 0xca43cd82ca81b7))) (q (q (w 0x424162898d0c0e 0x223c1e6885081c3 0x279c1dd86030852 0x8641c6861707d2) (w 0x97c1fe80330886 0x38207ec61106aa 0xb8a070c4bb054a 0xa9415186170f26)) (q (w 0x8944a4410984fa 0x57c1f486150212 0x1ac06d80e101fa 0xfa2070c01d0c16) (w 0x18442c0839d07c2 0xff425d86170066 0x3f647388308067 0x1342084c39d13ce)))) (q (q (q (w 0x263422140fd81fa 0xd2403886110236 0x131c08583a7110e 0x3f452384af095a) (w 0x1b2208dc06b0212 0x10fc5418305122a 0x364179880d01be 0x56c30140d98456)) (q (w 0x56e13b87bb0166 0x8c206cc20f01b1 0x181c31e8451058a 0xc9434885590c1e) (w 0x44416b80a50b1e 0x18420afc36d053a 0x36420984270e26 0x57c1dd84e9019a))) (q (q (w 0xfa40ad829f0892 0xcc070836d0236 0x97c00e806b0c16 0x18f40b940cd81b6) (w 0xbfc348868d1086 0x87c05280810b0e 0xb540c6811105ae 0xdb403583e90c2a)) (q (w 0x125c29040818786 0x44426688870b06 0x20408480fd0856 0xa84301810b0786) (w 0x38401980cd054e 0x74035860b06da 0x64a019c25f01b6 0x20608885830526))))) (q (q (q (q (w 0x33618580df0605 0x20206cc0c703f5 0x68a040c0f50e4a 0xbda070c067024a) (w 0x9207ac3a50a1e 0x9635e86030786 0x23341b682bd0c05 0x206c401817681fb)) (q (w 0xfa42118313011e 0x23c07e8608811f 0x7401988cd004a 0x206c071817681fb) (w 0xf8421183130492 0x8fc4f340e39142 0x6dc35f83070826 0x47a08dc1930b66))) (q (q (w 0x46c4c6812313a2 0x228407186110bd6 0x38e01b88cd07d2 0x260401c820b0ab9) (w 0x58c161411f8246 0x262c30286e30036 0x38c1b880fd003a 0x3f600e80fd119a)) (q (w 0xeec1608a5b0285 0x5e42c1834f0aca 0x262c466819303f2 0x56e2b281f88287) (w 0x11f4159842503e1 0x160c1a783bb0582 0x50c0c981f902f2 0x38c466898b02b6)))) (q (q (q (w 0x47e08f813c8287 0x1312066c605019a 0xe41e3876906da 0x160c3a986050246) (w 0x23340668565021e 0x47c3024039803a 0x38c0a180391142 0x103201cc0fd003a)) (q (w 0x1af402680e701ca 0x33608d860a809b 0x233404785eb0c22 0x17ac1ab81f8811f) (w 0x23e466808f01c7 0x3f600e8039009a 0x23a071c8cd01c5 0x7401c80fd0c52))) (q (q (w 0x181c16280e28073 0x23e00e8039073a 0x1d14189881b01e9 0x2604127811e81eb) (w 0x3f44c6815a81fb 0x74466808f01ea 0xe601c83a9073a 0x50416980411355)) (q (w 0x17ac1f08423047e 0x76c071839d07d2 0xe400e88cd0312 0xf8441b880e811f) (w 0x17aa071c1c3037a 0x38c30888cd019a 0xe400e839d07d2 0x110a066c08f0c0a)))))) (q (q (q (q (q (w 0x33400e8611119a 0x42c257894881c7 0xc1c11f863d12f6 0x24ea07ac8cd0c16) (w 0x3f606d812302ca 0x3340d2801d01ea 0x181407181bd0386 0x13aa047c039011e)) (q (w 0x5ec4ef803b0666 0x1d6c0858735126e 0x5043b486f30416 0x6c09187a11276) (w 0x74047898d0072 0x7404782c50c0e 0x1e1453181008037 0x64407c828d0392))) (q (q (w 0x1af4069877b009a 0x704031801d058a 0x18400440398036 0x298c2d480088077) (w 0xa844ee803b01be 0x6c0e4828d01b2 0x4342a1801e8077 0x181c06f83c7036a)) (q (w 0x3c407c8024803f 0x960358024809b 0x21743e980270195 0x3842d4843f0f12) (w 0x18f400f8009024a 0x2f405f8063051a 0x7400d81c9004a 0x2421f80e0804f)))) (q (q (q (w 0x654188885c80c3 0x23a427380611226 0x2f40138a63095e 0x3bc01282b3017e) (w 0xe400e803b009a 0x6c0e48063051a 0x12c00a8410804f 0x19943a58201032a)) (q (w 0x181a00ac1bb0392 0x24070814d0672 0x30405f80bd0c12 0x18c07c80ef0166) (w 0x1ac07b403b8036 0x740e480270076 0x22013c0390036 0x42c07b82a113ba))) (q (q (w 0x1ac012805d140a 0x3e401a403b80c6 0x25c040403580c6 0x26aa026c3e90c7a) (w 0x118c492856309b2 0x59c211805f06ee 0x67c0648313136a 0x254040405d93ea)) (q (w 0x68408683e9009a 0x14c01a806b00c6 0x7400d8039004e 0xd401d805d0066) (w 0x7401c802700a6 0x9e00d81c100c6 0xc6419d88cb009d 0xd602981a106fa))))) (q (q (q (q (w 0x58c010c0df0041 0x72401281a9032a 0x18c00e8035051a 0x3a4072801b0382) (w 0x82012c0271132 0x79446c40218872 0xe61ce80358c0e 0xd630483e90069)) (q (w 0x181c3f787670371 0xee35e860907d6 0xacc026c85d11d1 0xec1e380150622) (w 0x740d1802102da 0x94013889901ca 0x6ec0e48063051a 0xe44d540218036))) (q (q (w 0x244c21483eb0073 0x12bc2748a6310ba 0x101c01c404f8566 0x281c1f3403987d6) (w 0x104c0da86110a86 0x13c01c80150812 0xa340d28899014a 0x560ca810d0392)) (q (w 0xd400f83eb1225 0x1af430480150c7a 0x72401081950352 0x704031801d051a) (w 0x3a407280a50036 0x5601280271132 0xacc06b84df0435 0x3a401d80590882)))) (q (q (q (w 0x12c19580910112 0x42c03d816d0632 0xdf405880250382 0x540cf80e500a6) (w 0x9c44c801b00c6 0xf2a00fc01d04ae 0x860d0819f13ea 0x102415984290099)) (q (w 0x8401d801f0402 0x42c025807b02da 0x67c058837d0632 0x2264012801500a6) (w 0x18c0e0802701ca 0x110a00ac01b003a 0x133c0358611073a 0x170411f88ef092e))) (q (q (w 0x18a43048607036a 0x184200dc01d002a 0x7e035860b0736 0x5431486050036) (w 0xd8a00dc033003a 0x25ec1b681e5092e 0x18a406d80330c12 0x181c00d801d002a)) (q (w 0x1854148806c8037 0x1ac30586070c12 0x21c31e83e90066 0x7400a86290036) (w 0x208c45683e0802b 0x6e1ce834f138e 0x9ca010c0fd0029 0x185c30880a51136))))))) (q (q (q (q (q (q (w 0x160415483e30776 0x288408440258222 0x133c01f8429095a 0xe741f4801b13ce) (w 0x7bc04c8583004a 0xcc035860905a2 0x263400a801d01b6 0x54a00ac01d0042)) (q (w 0x10dc03c401d848a 0x960c985828043 0x204c1a080a90731 0xf6c1a982dd076e) (w 0x9e03c857f0aea 0x7d201ac08b0695 0x3cc00e81a504fa 0x48417b401d848a))) (q (q (w 0x834267842d1212 0xe604f8211086a 0x252c38b85af0ced 0xb4315827d073a) (w 0x8f4266849701e2 0xbb4174879f028a 0x3c412989bf0be6 0x180433b403b80d6)) (q (w 0x160c087858102f2 0x3ec1b8404b8326 0xbb409a803b087a 0x136016839d04a6) (w 0x3ec0d787930f6d 0xec21e86110bd6 0x134420982af04a6 0x13612982ed009a)))) (q (q (q (w 0x7444f381350095 0x94c01d804d028a 0xdc2025c2af005a 0xac41ce87f1087a) (w 0x47452380231366 0xb401d804b0716 0x672025c2af04a6 0x280c30284e5087e)) (q (w 0xb2413682cf0046 0xabc129802d023a 0x41408380ea8047 0x8c302854b0f3e) (w 0x39c54040238096 0x12c302879f0046 0x12e129843c8047 0xabc025803b01d9))) (q (q (w 0x12e0168605026a 0x12c14d80fb05d1 0x26c2ec404b84a6 0x274c0d0811913ce) (w 0xa6c3c980e501ce 0x12c0df879f0a96 0xfa025c2af04a6 0xabc0c985830aca)) (q (w 0x23743b8404d8586 0x41c025804d03a2 0x12e129803b020a 0x47445e8a030f45) (w 0xabc011804b0716 0x11cc11e402384a6 0x18a40fc404b8592 0x22fc1a783650382))))) (q (q (q (q (w 0x1c41d3838310a2 0x22f41ce80230076 0x4ec127811d0716 0x7cc186404b8096) (w 0x13402583f6809b 0x18a400f404b8716 0x8fc12789710c0a 0x10fc45e849d0046)) (q (w 0xe2c026804b0f62 0x104c05a8610803f 0x1124011803b0c16 0x8f41c1826b04fa) (w 0x7c167819d0c0a 0x22f424e839705be 0x12c02687b1087e 0xa54306401f8716))) (q (q (w 0x1acc2a886070d0e 0x13e1f586110c16 0x15442c181530105 0x344067807d0326) (w 0x139c272827d056e 0x25c4380843f0d7a 0x8fc127804f0c0a 0xc5418d831d047a)) (q (w 0xe5c16f801f074e 0x22f4026804b093a 0x41c1c5811d073a 0x7e011803b020a) (w 0x14fc1fb404b8c2e 0x774049871904de 0x13e0078580809b 0x14e01d804b073a)))) (q (q (q (w 0x18440d686430c11 0x294c30b86050082 0x13440aa8145044e 0xec082824f13ca) (w 0x4aa020c053003e 0x2144a640598d9e 0x18440bc87170516 0x1efc24b812f0c16)) (q (w 0x112402c405d8782 0x10bc1a78661007e 0x54424b83c100ba 0x14c02080d30f7e) (w 0x12c01d8023003e 0x574061810a803f 0x4c25d4023864e 0xdd42b1403b8586))) (q (q (w 0x28404e82390176 0x12e2e788548083 0xb0c38c86891319 0x19e2029c0150076) (w 0x16616184bd0c46 0x17620287270ca9 0x17202fc76900b1 0x3c2e8866b07da)) (q (w 0x5843a18301078a 0x14c161841b00be 0x12f408b810d014a 0xb0c3888059046a) (w 0x1462007c059015e 0x17ac30786bf0b32 0x183401d860b082a 0x10cc30a828d0c22)))))) (q (q (q (q (q (w 0x58403287a10336 0x89c11b81eb00be 0x14c161800f00e6 0x2964161400f897a) (w 0x16638882c280a7 0xd34242802f0001 0xc941f682b912ca 0xbf401d82c5001a)) (q (w 0x15a43c385c106da 0xc944a7857d0af6 0x16400580b30c1e 0x31c1fe816b032e) (w 0x15e41dc40018586 0xdb400086550ade 0xff40b581970166 0x18c2000c2c3018e))) (q (q (w 0xb0c02980010e32 0x601d898b0c0a 0x2bc03381710c19 0x425e80590586) (w 0xc3ac86348003 0xe000800f0586 0x2416180ad1125 0x12f416181610006)) (q (w 0x9ec311871c8013 0xc00082c30012 0xc0cc4009897a 0x3c0048233045e) (w 0x625e80010586 0x6000803b0525 0xd1a001c0150c19 0x1f44004c3b307ae)))) (q (q (q (w 0x29c05485790ad2 0xbf401081b9038a 0xdb41cf83a10006 0x452005c6070002) (w 0x4cc20c80111162 0x168c1f983ff080a 0x158417785330b2a 0x24191832505fa)) (q (w 0x842bc859d0ad2 0xe8c0dc81b5038a 0x417e839f0742 0xd2004c00b0312) (w 0x6ec0d1856500a2 0x42c19a875b037a 0x43426584d10426 0xfac1ff84050826))) (q (q (w 0x244a006c2fd07fa 0x340fb8031011a 0x3600f83fd07aa 0x251c47d834f08b9) (w 0x14096876d00a2 0x55c0ac875b04c2 0x21bc107836b05fa 0xff41fb80ab0062)) (q (w 0xed40518670800b 0x644d081bb0aca 0x15c107886f000a 0xfdc12380310156) (w 0xbf41fe801f001a 0x7142b481b50b3a 0x37408540058002 0x1444d0847d13a6))))) (q (q (q (q (w 0xd34341834f041e 0xc941ae80310156 0xbf41fe866f07ee 0x4c43b1400d8002) (w 0x8b410282810172 0x53413281e30452 0xc448988ff03be 0x150c0dc85470046)) (q (w 0xc1a007c001036a 0xd3417c813713fa 0x44c3e8802b0d02 0x3c1f583ff080a) (w 0x191c32f800d07aa 0x16742b48583000a 0xe440da81c50326 0xbf4004836706de))) (q (q (w 0xe841d1839d07fa 0x16000800b073e 0xd1c1a780490c21 0xe3c00f839d0d02) (w 0xd54024866c8013 0x10a442e400d869e 0x1884007c3170756 0x3410c838d00ae)) (q (w 0x240008325075a 0x7142b4801f073a 0x15a40e240198002 0xeac01f40218002) (w 0x7541dd83d907ae 0x40c98583073a 0xeec1d58a2a8047 0x52400780568057)))) (q (q (q (w 0x341c686210056 0x640c985830046 0x36000801f073a 0x8419280090045) (w 0x2c1f4800d0cb2 0x42a004c0050c1a 0x354037814b00b6 0x24306801f04da)) (q (w 0x16005800507d2 0x2600081ad00fd 0x108c30681ab1219 0xfa420980090c22) (w 0xbba004c0010c0e 0xc1c2c1810305f2 0x7c01481e10326 0x13444d58497047e))) (q (q (w 0x182c30380090996 0xfa41d0839f00d6 0x41ce80050c0a 0x260008024800b) (w 0xd6c0dc86f903cd 0x7c02486110896 0xe8c1f4834f0612 0x4440a4839d0c1e)) (q (w 0xf0401b80070012 0x156412540098002 0x182c0dc81a70df2 0xb41fb80930c12) (w 0x2e00083e9073a 0x255413e80b304c5 0x92c304871904ce 0x6e40d386f90ab2)))))))) (q (q (q (q (q (w 0x7a400f810b0782 0x3600083e9073a 0xf04016800b0c16 0x3e00080788017) (w 0x93c44f813f00e5 0x8602583308033 0x1f3a011c00102f1 0x40c940258002)) (q (w 0xbe00085ae8057 0x712018c0010369 0x40ea40358002 0xee00084fa806f) (w 0x7e201fc00103d9 0x410a40498002 0x14600082188097 0x110a029c0010bb1))) (q (q (w 0x417d40598002 0x17600085dc80b7 0x28a014c0010051 0x4013405f8002) (w 0x6000801c804f 0xd200ec3bb00a1 0x51c43940358b3e 0x1e9413e82590272)) (q (w 0x17ac0eb82ed05d6 0x175c0a7834f06ae 0x1844007802b0da6 0xf0403580f1005e) (w 0xa943ce40618c2e 0x1b2c27684e70dc6 0x18e09189ad005a 0x14e200cc01908bd)))) (q (q (q (w 0x42a032c0770ac6 0x119c4e3406786f6 0xeec034805080db 0x1a61f4811d00da) (w 0x1be07886e100d5 0xfb4093841f0251 0x1124015804b0b66 0xad42d1860f09d6)) (q (w 0xefc30182ef113a 0xe8c1b680510786 0x47403683a1073e 0x1a4037849707d2) (w 0x1ac00e404b8c2e 0x17ac1ab811d057e 0x761f484ad1002 0x120c3ce880b002d))) (q (q (w 0x181c00e84eb1136 0x184415f803d08b6 0xfa4257811d0096 0x79401440178c2e) (w 0x18240098004803b 0xfa400c8607003a 0x12bc00b810b073a 0x185c1f48497023a)) (q (w 0x100c0088654802f 0x5430687d105fa 0x16c1d0839f016e 0x1d6413c84e68023) (w 0xecc00886090f0a 0x2cc2ba857f0b3a 0x185c02d800f0062 0x132c20987bf099e))))) (q (q (q (q (w 0xdb41ce83e9002e 0x185c00b884f0776 0x1812008c39d07d2 0x6c0318611058e) (w 0x104c3df880f0852 0xd64124823f0996 0xfa400b84cf0c2e 0xb4305806b073a)) (q (w 0xbf401a83fe8033 0x132c20980190c1a 0x213c008816907d6 0xfa41ce8617002e) (w 0x143fd89c68033 0x5c42783bb00a2 0x641f4839d0c2e 0xbac47e80428033))) (q (q (w 0x1ac18f87fb0db2 0x4400c87bf01e2 0xfa430b8017073a 0x22a412487f88023) (w 0x183c50c84c307a6 0x271c0b58037085e 0x92c1a786090066 0xb4035860b00be)) (q (w 0x9419083e9073a 0xf0402d80b306da 0x4401585d70aa2 0x18340228654802f) (w 0x181c1d0839f002a 0x940078575002e 0x2a00ac36d0022 0xb4305800d0012)))) (q (q (w 0x17ea004c0150022 0x17c0858603018a 0x24002831f050e 0x5400f8011073a) (w 0x233c2f5400b87d2 0xc7c02f810b06ae 0x2c3048009000a 0x5400f8011073a)) (w 0x587d2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,792358098593123057195991621664),(1,942182),(2,729120),(3,532513),(7,428),(8,1015897),(9,16980123835),(10,942169),(15,16711491698),(16,139104396075234),(17,6174736416),(19,396361301120786458),(21,413),(22,1581239),(23,7584055384),(24,420),(26,359),(27,7181402194),(28,9187564028380424085618),(29,596758433233301074223644999712),(31,7718363224),(32,9334876759545047335026),(35,1585333595194130464),(36,5906235424),(38,1035930730981941362),(39,8389328928),(41,16106881112),(42,9335137998012799221935),(43,1135044010999431201),(44,7584022560),(46,8120926288),(48,1135043457753743393),(50,9335169514963853377693),(51,9335043399329470808178),(53,1572897),(58,9187347842402962702496),(73,124257364795506),(79,136905640812658),(106,129208120270962),(127,106114483200145),(167,193520221225040),(192,132506923163821),(193,1139547609687761010),(259,7626493056676983223126425174900808),(262,115461405974642),(323,68727127629853),(330,1612345298024587311),(399,1121515067424546930),(417,1121523863517569138),(418,48383880814624),(431,842273745968218226),(448,1139531664151781490),(457,188031924109394),(500,2031705),(562,131951865077841),(644,1062978720179241074),(671,129205167079563),(693,3514703),(694,106113677271068),(698,3514711),(718,3449191),(790,106115221553295),(798,136352328237113),(850,100617260703894),(872,183625354436625),(873,3514721),(876,139101174472872),(879,8892375584756506886304),(887,869290946961080477),(908,102816619585650),(944,378344154905853962),(948,12282159242),(972,1049437680969285774),(1014,10470162465),(1034,132503232192657),(1074,1540414696908734471),(1088,1139544862318362829),(1106,886441541578812005919631360070),(1127,106115422855313),(1128,1085481872359006368),(1140,1139547609687883957),(1215,1139543212648366256),(1334,103366404546320926114922502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2048910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1b440bf85090c19 0x1bbc2f582eb0c0a 0x135402b80ff055a 0xc7c03a810b0022) (w 0x3c400a801f073a 0x2600283e900d6 0x1fb414388cf0c11 0x3c2b580090c06)) (q (w 0xe7418f810b0022 0x1ac00a83e9003e 0x10412e4005800a 0x1da4026835f0d4a) (w 0x1c64016853f01aa 0x205423e40098126 0x1e640a3862c8017 0x1544bf82ab0db2))) (q (q (w 0x185a006c1c70302 0xfc0014011809e 0x16744524003800a 0xbf41a28031069e) (w 0x841f580d50c1a 0x2430480590c22 0xc3058007000a 0x182c00380050022)) (q (w 0xd3c36980468013 0x1144000803b0aae 0x185400280590c22 0x18f4303860b000e) (w 0x182c00380110012 0xd414a4001800a 0xfac06a86050c1a 0x263088021001a)))) (q (q (q (w 0x181c00280590006 0x180a006c001005a 0x461dd83c300ca 0xc008802f0011) (w 0x40168607000a 0x13a004c00d01e2 0x4016800500c2 0x2a000c0090c2e)) (q (w 0x180c10383810826 0xeec1e183bd0bd6 0xd441ab83530b96 0xac0118611069e) (w 0x185400280590092 0x182c00384d50006 0x185c002804e800f 0x42003c06b000e))) (q (q (w 0x8c30b83c30ada 0x1c002804f0092 0x21943b08a6c8013 0x9c1a883530172) (w 0x15ac2ba836906de 0x3c01b805d0c12 0x18419280110026 0xb4303800901e2)) (q (w 0x1854000860f000e 0xeec0114001800a 0x1e00080050306 0x23a404f88810071) (w 0x1241dd838108ca 0x2600080050046 0x2e00f818300cd 0x7c21183430dbd))))) (q (q (w 0x94410682e8801b 0x1c004810a8023 0x1400f804f0c2e 0xc0358001000f) (w 0x400180068013 0xf040058616800f 0x400180090776 0x1400680528017)) (q (w 0x1c07880030012 0x42a006c00b0002 0xd3c1b388d10022 0x160c2ba814f0726) (w 0xbc015800f0c22 0x1c078800b001a 0x240008005003e 0x6))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h79 h95 h111 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u39 := (R (R (R Z3928 u12 12) u76 76) u103 103)
  have u43 := (R (R (R Z3929 u12 12) u76 76) u107 107)
  have u45 := (R (R (R Z3930 u12 12) u76 76) u109 109)
  have u48 := (R (R (R Z3931 u12 12) u76 76) u112 112)
  have good : Claims4 f s2048910 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1286 u81 81),(R (R Z2616 u55 55) u59 59),Z3917⟩,⟨(R u1 Z417 1),Z1502,Z2912,(R u1 Z417 1)⟩,⟨(R (R Z829 u76 76) u112 112),(R (R (R Z1793 u97 97) u103 103) u107 107),(R u63 (R u48 Z3272 48) 63),(R (R Z829 u76 76) u112 112)⟩,⟨(R u82 Z1119 82),(R u98 Z2151 98),Z3756,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1343,(R Z2673 u50 50),Z3956⟩,⟨(R (R Z507 u66 66) u76 76),Z1533,(R Z2991 u50 50),(R (R Z507 u66 66) u76 76)⟩,⟨Z960,Z1852,Z3341,Z960⟩,⟨(R (R Z1180 u95 95) u119 119),(R u48 (R u43 Z2228 43) 48),Z3791,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1395,(R (R Z2747 u119 119) u125 125),Z4045⟩,⟨(R u79 Z647 79),Z1552,(R Z3093 u59 59),(R u79 Z647 79)⟩,⟨(R u82 Z1007 82),(R u39 Z1959 39),Z3559,(R u82 Z1007 82)⟩,⟨Z1214,(R u48 (R u45 Z2332 45) 48),Z3837,Z1214⟩⟩,⟨⟨Z332,Z1453,(R Z2802 u114 114),Z4078⟩,⟨(R u111 (R u79 Z754 79) 111),Z1644,Z3221,(R u111 (R u79 Z754 79) 111)⟩,⟨Z1063,Z2056,Z3641,Z1063⟩,⟨Z1239,(R u48 (R Z2457 u47 47) 48),Z3882,Z1239⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1306 18),(R (R Z2641 u119 119) u123 123),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u65 Z434 65),Z1512,(R (R Z2935 u59 59) u61 61),(R u65 Z434 65)⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),Z3318,(R u82 Z910 82)⟩,⟨Z1129,(R u98 Z2160 98),Z3761,Z1129⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R Z1364 u59 59),Z2681,Z4017⟩,⟨(R u43 Z532 43),Z1538,Z2997,(R u43 Z532 43)⟩,⟨(R Z964 u81 81),(R (R (R Z1899 u97 97) u103 103) u109 109),Z3449,(R Z964 u81 81)⟩,⟨Z1187,(R (R (R Z2272 u76 76) u107 107) u112 112),Z3803,Z1187⟩⟩,⟨⟨Z287,Z1424,Z2753,Z4049⟩,⟨Z671,(R u63 Z1566 63),Z3112,Z671⟩,⟨(R u82 Z1012 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3595,(R u82 Z1012 82)⟩,⟨Z1218,(R u48 Z2345 48),Z3854,Z1218⟩⟩,⟨⟨Z362,(R Z1471 u61 61),(R Z2880 u55 55),Z4156⟩,⟨(R u111 (R u79 Z763 79) 111),(R (R Z1655 u95 95) u128 128),(R (R Z3226 u125 125) u128 128),(R u111 (R u79 Z763 79) 111)⟩,⟨(R Z1070 u81 81),(R u45 (R u43 Z2065 43) 45),Z3684,(R Z1070 u81 81)⟩,⟨(R Z1256 u17 17),(R u48 Z2461 48),Z3886,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1325 82),(R (R Z2646 u119 119) u123 123),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u65 Z446 65),Z1519,(R (R Z2961 u123 123) u125 125),(R u65 Z446 65)⟩,⟨Z936,(R u98 Z1828 98),Z3324,Z936⟩,⟨(R Z1154 u55 55),(R u43 Z2174 43),Z3765,(R Z1154 u55 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1370,Z2693,Z4029⟩,⟨(R (R Z562 u76 76) u107 107),Z1542,Z3010,(R (R Z562 u76 76) u107 107)⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),Z3496,(R u18 Z972 18)⟩,⟨Z1197,(R u45 Z2294 45),Z3823,Z1197⟩⟩,⟨⟨Z300,Z1433,Z2781,Z4061⟩,⟨Z717,Z1618,(R (R Z3122 u123 123) u128 128),Z717⟩,⟨Z1037,(R u48 (R u39 Z2013 39) 48),Z3614,Z1037⟩,⟨Z1225,(R (R Z2377 u109 109) u112 112),Z3863,Z1225⟩⟩,⟨⟨Z399,Z1490,Z2897,Z4161⟩,⟨Z777,(R u98 Z1735 98),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z777⟩,⟨(R u18 Z1081 18),Z2100,Z3719,(R u18 Z1081 18)⟩,⟨Z1267,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3901,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1334 82),Z2654,Z3944⟩,⟨(R u65 Z452 65),Z1528,Z2966,(R u65 Z452 65)⟩,⟨Z949,(R u98 Z1838 98),Z3333,Z949⟩,⟨Z1167,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3784,Z1167⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1390 u95 95) u123 123),Z2700,Z4033⟩,⟨(R u45 Z638 45),Z1548,Z3071,(R u45 Z638 45)⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z3540,(R u82 Z997 82)⟩,⟨Z1210,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3830,Z1210⟩⟩,⟨⟨(R u39 Z319 39),(R Z1444 u76 76),Z2793,Z4074⟩,⟨Z721,Z1630,(R Z3199 u61 61),Z721⟩,⟨Z1052,(R u39 Z2021 39),Z3619,Z1052⟩,⟨Z1231,(R u48 Z2448 48),Z3874,Z1231⟩⟩,⟨⟨Z403,(R (R Z1497 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),Z4165⟩,⟨(R u79 Z805 79),Z1746,(R u63 Z3268 63),(R u79 Z805 79)⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3735,(R u82 Z1109 82)⟩,⟨Z1277,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3913,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1297 18),(R (R Z2619 u55 55) u59 59),(R (R Z3918 u12 12) u76 76)⟩,⟨(R u1 Z420 1),Z1503,Z2920,(R u1 Z420 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z1794 u97 97) u103 103) u107 107),(R u63 Z3273 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3758,(R u82 Z1120 82)⟩⟩,⟨⟨Z139,Z1344,Z2678,Z3957⟩,⟨(R (R Z509 u66 66) u76 76),Z1534,Z2992,(R (R Z509 u66 66) u76 76)⟩,⟨Z961,(R u45 (R u39 Z1854 39) 45),Z3424,Z961⟩,⟨(R (R Z1181 u95 95) u119 119),(R u48 (R u43 Z2229 43) 48),Z3799,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z244,Z1399,(R (R Z2748 u119 119) u125 125),Z4046⟩,⟨Z652,(R u63 Z1557 63),(R Z3094 u59 59),Z652⟩,⟨(R u82 Z1008 82),(R u39 Z1962 39),Z3575,(R u82 Z1008 82)⟩,⟨Z1215,(R u48 (R u45 Z2333 45) 48),Z3840,Z1215⟩⟩,⟨⟨(R u79 Z334 79),Z1455,(R Z2804 u114 114),Z4153⟩,⟨(R u79 Z755 79),Z1646,Z3222,(R u79 Z755 79)⟩,⟨Z1064,(R (R Z2058 u103 103) u112 112),Z3680,Z1064⟩,⟨Z1247,(R u48 (R Z2458 u47 47) 48),Z3883,Z1247⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1316 82),(R (R Z2642 u119 119) u123 123),(R (R Z3925 u12 12) u76 76)⟩,⟨(R u65 Z437 65),Z1513,(R (R Z2938 u59 59) u61 61),(R u65 Z437 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1813 34),Z3319,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1135,(R u98 Z2161 98),Z3762,Z1135⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z1366 u59 59),Z2682,Z4018⟩,⟨(R (R Z533 u12 12) u15 15),Z1539,Z2998,(R (R Z533 u12 12) u15 15)⟩,⟨(R Z966 u81 81),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3488,(R Z966 u81 81)⟩,⟨Z1190,(R (R (R Z2274 u76 76) u107 107) u112 112),Z3805,Z1190⟩⟩,⟨⟨Z288,Z1425,Z2755,Z4050⟩,⟨Z701,(R u63 Z1568 63),(R (R Z3118 u123 123) u128 128),Z701⟩,⟨Z1021,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3596,Z1021⟩,⟨Z1222,Z2374,Z3858,Z1222⟩⟩,⟨⟨Z391,(R Z1473 u61 61),(R Z2881 u55 55),Z4157⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R Z1656 u95 95) u128 128),(R (R Z3227 u125 125) u128 128),(R u111 (R u79 Z765 79) 111)⟩,⟨(R Z1072 u81 81),Z2074,Z3686,(R Z1072 u81 81)⟩,⟨Z1262,Z2488,(R (R Z3895 u12 12) u76 76),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1329 82),Z2647,(R (R Z3937 u12 12) u76 76)⟩,⟨(R u65 Z447 65),Z1520,(R Z2962 u123 123),(R u65 Z447 65)⟩,⟨Z937,(R u98 Z1829 98),Z3325,Z937⟩,⟨(R Z1155 u55 55),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3771,(R Z1155 u55 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1375,(R Z2696 u114 114),Z4030⟩,⟨Z618,Z1545,(R Z3013 u114 114),Z618⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),Z3506,(R u18 Z974 18)⟩,⟨Z1199,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3826,Z1199⟩⟩,⟨⟨(R u39 Z307 39),Z1438,Z2782,Z4063⟩,⟨Z718,Z1620,(R Z3123 u128 128),Z718⟩,⟨Z1038,(R u48 (R u39 Z2016 39) 48),Z3616,Z1038⟩,⟨Z1226,(R (R Z2378 u109 109) u112 112),Z3866,Z1226⟩⟩,⟨⟨Z400,(R Z1494 u95 95),Z2898,Z4162⟩,⟨(R u48 Z792 48),(R u98 Z1736 98),(R u63 Z3265 63),(R u48 Z792 48)⟩,⟨(R u82 Z1103 82),(R (R (R Z2111 u97 97) u107 107) u109 109),Z3721,(R u82 Z1103 82)⟩,⟨Z1268,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3902,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1337,Z2664,Z3945⟩,⟨Z455,Z1529,Z2968,Z455⟩,⟨Z950,(R u98 Z1839 98),Z3335,Z950⟩,⟨(R Z1176 u95 95),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3786,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1392 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z4034⟩,⟨(R Z639 u15 15),Z1549,Z3086,(R Z639 u15 15)⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),Z3542,(R u82 Z998 82)⟩,⟨Z1211,Z2329,Z3831,Z1211⟩⟩,⟨⟨(R u79 Z328 79),(R Z1445 u76 76),Z2794,Z4075⟩,⟨Z722,Z1631,(R Z3200 u61 61),Z722⟩,⟨Z1053,(R u48 Z2025 48),Z3620,Z1053⟩,⟨Z1232,(R u48 Z2450 48),Z3875,Z1232⟩⟩,⟨⟨Z404,(R (R Z1499 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),Z4166⟩,⟨(R u79 Z806 79),(R u43 (R u39 Z1751 39) 43),(R u63 Z3269 63),(R u79 Z806 79)⟩,⟨(R u82 Z1113 82),(R u34 Z2131 34),Z3737,(R u82 Z1113 82)⟩,⟨Z1280,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3914,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1299 18),(R (R Z2620 u55 55) u59 59),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u1 Z423 1),Z1504,(R (R Z2933 u59 59) u61 61),(R u1 Z423 1)⟩,⟨(R u82 Z906 82),Z1799,(R u63 (R u48 Z3274 48) 63),(R u82 Z906 82)⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),Z3759,(R u82 Z1121 82)⟩⟩,⟨⟨Z173,Z1347,Z2679,Z3959⟩,⟨Z512,Z1535,Z2994,Z512⟩,⟨Z962,(R u45 (R u39 Z1866 39) 45),Z3427,Z962⟩,⟨Z1182,(R (R Z2270 u107 107) u112 112),Z3800,Z1182⟩⟩,⟨⟨Z275,Z1401,(R (R Z2750 u119 119) u125 125),Z4047⟩,⟨(R u79 Z656 79),(R u63 Z1560 63),(R Z3096 u59 59),(R u79 Z656 79)⟩,⟨(R u82 Z1009 82),(R u39 Z1971 39),Z3579,(R u82 Z1009 82)⟩,⟨Z1216,(R u45 Z2337 45),Z3847,Z1216⟩⟩,⟨⟨(R u79 Z340 79),(R Z1469 u61 61),(R Z2805 u114 114),Z4154⟩,⟨(R u111 (R u79 Z757 79) 111),Z1649,(R (R Z3224 u125 125) u128 128),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1065,(R (R Z2059 u103 103) u112 112),Z3682,Z1065⟩,⟨Z1248,(R u48 (R Z2459 u47 47) 48),Z3884,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1319 82),(R Z2643 u119 119),(R (R Z3934 u12 12) u76 76)⟩,⟨(R u65 Z440 65),Z1515,(R (R Z2959 u123 123) u125 125),(R u65 Z440 65)⟩,⟨Z917,(R u98 Z1826 98),Z3321,Z917⟩,⟨(R Z1151 u55 55),(R u98 Z2163 98),Z3763,(R Z1151 u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1367 u59 59),Z2690,Z4019⟩,⟨(R u79 Z550 79),Z1540,Z3003,(R u79 Z550 79)⟩,⟨(R Z967 u81 81),Z1905,Z3493,(R Z967 u81 81)⟩,⟨Z1191,(R u45 Z2281 45),Z3806,Z1191⟩⟩,⟨⟨(R Z294 u66 66),Z1427,Z2767,Z4059⟩,⟨Z706,(R u63 Z1571 63),(R (R Z3119 u123 123) u128 128),Z706⟩,⟨Z1023,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3602,Z1023⟩,⟨Z1223,Z2375,Z3860,Z1223⟩⟩,⟨⟨Z395,Z1478,(R Z2883 u55 55),Z4158⟩,⟨(R u111 (R u79 Z768 79) 111),(R (R Z1657 u95 95) u128 128),(R Z3229 u128 128),(R u111 (R u79 Z768 79) 111)⟩,⟨(R Z1074 u81 81),(R u45 (R u43 Z2076 43) 45),Z3716,(R Z1074 u81 81)⟩,⟨Z1264,Z2499,Z3896,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1331 82),Z2652,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u65 Z449 65),Z1525,(R (R Z2964 u123 123) u125 125),(R u65 Z449 65)⟩,⟨(R Z938 u17 17),(R u98 Z1836 98),Z3327,(R Z938 u17 17)⟩,⟨Z1156,(R (R u43 Z2192 43) u47 47),Z3773,Z1156⟩⟩,⟨⟨(R u65 Z226 65),Z1381,(R Z2697 u114 114),Z4031⟩,⟨(R u45 Z628 45),Z1546,(R Z3015 u114 114),(R u45 Z628 45)⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z3517,(R u18 Z983 18)⟩,⟨Z1200,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3828,Z1200⟩⟩,⟨⟨(R u39 Z310 39),(R Z1441 u76 76),Z2783,Z4064⟩,⟨Z719,Z1628,Z3177,Z719⟩,⟨(R Z1044 u17 17),(R u48 (R u39 Z2019 39) 48),Z3617,(R Z1044 u17 17)⟩,⟨Z1227,(R (R Z2379 u109 109) u112 112),Z3868,Z1227⟩⟩,⟨⟨Z401,(R (R Z1495 u95 95) u125 125),Z2904,Z4163⟩,⟨(R u48 Z793 48),(R u98 Z1739 98),(R u63 Z3266 63),(R u48 Z793 48)⟩,⟨(R u82 Z1107 82),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3722,(R u82 Z1107 82)⟩,⟨Z1273,Z2525,Z3903,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1341,Z2665,Z3946⟩,⟨Z491,Z1530,(R Z2989 u50 50),Z491⟩,⟨Z951,(R u98 Z1840 98),Z3337,Z951⟩,⟨(R (R Z1177 u95 95) u119 119),Z2223,Z3787,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1393 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),Z4035⟩,⟨(R u79 Z645 79),Z1550,Z3091,(R u79 Z645 79)⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z3543,(R u82 Z999 82)⟩,⟨Z1212,(R u48 (R u45 Z2330 45) 48),Z3833,Z1212⟩⟩,⟨⟨Z329,(R Z1446 u76 76),Z2795,Z4076⟩,⟨(R u79 Z751 79),Z1632,(R Z3201 u61 61),(R u79 Z751 79)⟩,⟨Z1057,(R u48 Z2031 48),Z3632,Z1057⟩,⟨Z1233,(R u48 Z2453 48),Z3880,Z1233⟩⟩,⟨⟨Z405,Z1500,(R (R Z2910 u119 119) u128 128),Z4167⟩,⟨(R u79 Z811 79),(R u43 (R u39 Z1763 39) 43),(R u63 (R u48 Z3270 48) 63),(R u79 Z811 79)⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),Z3738,(R u82 Z1114 82)⟩,⟨(R Z1282 u81 81),Z2594,Z3915,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),Z2624,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u1 Z424 1),Z1510,(R (R Z2934 u59 59) u61 61),(R u1 Z424 1)⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),Z3317,(R u82 Z907 82)⟩,⟨Z1126,(R u98 Z2158 98),Z3760,Z1126⟩⟩,⟨⟨Z174,(R Z1363 u59 59),Z2680,Z3960⟩,⟨(R u43 Z528 43),Z1536,Z2995,(R u43 Z528 43)⟩,⟨Z963,(R u45 (R u39 Z1867 39) 45),Z3445,Z963⟩,⟨Z1184,(R (R (R Z2271 u76 76) u107 107) u112 112),Z3801,Z1184⟩⟩,⟨⟨Z276,Z1421,(R (R Z2752 u119 119) u125 125),Z4048⟩,⟨(R u79 Z658 79),(R u63 Z1562 63),Z3111,(R u79 Z658 79)⟩,⟨(R u82 Z1011 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3591,(R u82 Z1011 82)⟩,⟨Z1217,(R u45 Z2339 45),Z3848,Z1217⟩⟩,⟨⟨(R u79 Z343 79),(R Z1470 u61 61),Z2859,Z4155⟩,⟨(R u111 (R u79 Z759 79) 111),(R (R Z1654 u95 95) u128 128),(R (R Z3225 u125 125) u128 128),(R u111 (R u79 Z759 79) 111)⟩,⟨Z1069,Z2064,Z3683,Z1069⟩,⟨Z1254,(R u48 (R Z2460 u47 47) 48),Z3885,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1323 82),(R (R Z2645 u119 119) u123 123),(R (R Z3935 u12 12) u76 76)⟩,⟨(R u65 Z443 65),Z1516,(R (R Z2960 u123 123) u125 125),(R u65 Z443 65)⟩,⟨Z935,(R u98 Z1827 98),Z3323,Z935⟩,⟨(R Z1153 u55 55),(R u43 Z2172 43),Z3764,(R Z1153 u55 55)⟩⟩,⟨⟨(R u1 Z206 1),Z1369,Z2691,Z4028⟩,⟨(R u79 Z555 79),Z1541,Z3004,(R u79 Z555 79)⟩,⟨Z970,(R u34 Z1911 34),Z3495,Z970⟩,⟨Z1192,(R u45 Z2283 45),Z3808,Z1192⟩⟩,⟨⟨(R Z298 u66 66),Z1429,Z2768,Z4060⟩,⟨Z713,Z1606,(R (R Z3120 u123 123) u128 128),Z713⟩,⟨Z1025,Z2011,Z3613,Z1025⟩,⟨Z1224,(R (R Z2376 u109 109) u112 112),Z3861,Z1224⟩⟩,⟨⟨Z398,Z1481,(R Z2884 u55 55),Z4160⟩,⟨(R (R u79 Z771 79) u95 95),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3236 63),(R (R u79 Z771 79) u95 95)⟩,⟨Z1076,(R u45 (R u43 Z2077 43) 45),Z3718,Z1076⟩,⟨Z1265,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3900,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1332 82),Z2653,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u65 Z450 65),Z1527,Z2965,(R u65 Z450 65)⟩,⟨Z948,(R u98 Z1837 98),Z3328,Z948⟩,⟨Z1158,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3774,Z1158⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1389 u95 95) u123 123),(R Z2699 u114 114),Z4032⟩,⟨(R u45 Z637 45),Z1547,(R Z3016 u114 114),(R u45 Z637 45)⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z3538,(R u18 Z985 18)⟩,⟨Z1202,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3829,Z1202⟩⟩,⟨⟨(R u39 Z316 39),(R Z1443 u76 76),Z2788,Z4073⟩,⟨Z720,Z1629,(R Z3198 u61 61),Z720⟩,⟨Z1051,(R u48 (R u39 Z2020 39) 48),Z3618,Z1051⟩,⟨Z1228,(R u48 Z2446 48),Z3873,Z1228⟩⟩,⟨⟨Z402,(R (R Z1496 u95 95) u125 125),(R (R Z2906 u119 119) u128 128),Z4164⟩,⟨(R u48 Z797 48),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u48 Z3267 48) 63),(R u48 Z797 48)⟩,⟨(R u82 Z1108 82),(R u34 Z2122 34),Z3733,(R u82 Z1108 82)⟩,⟨Z1274,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3912,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1342,(R Z2671 u50 50),Z3955⟩,⟨Z504,Z1532,(R Z2990 u50 50),Z504⟩,⟨Z952,(R u98 Z1841 98),Z3339,Z952⟩,⟨(R (R Z1179 u95 95) u119 119),(R u48 (R u43 Z2224 43) 48),Z3789,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1394,Z2733,Z4044⟩,⟨(R u79 Z646 79),Z1551,(R Z3092 u59 59),(R u79 Z646 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z3553,(R u82 Z1000 82)⟩,⟨Z1213,(R u48 (R u45 Z2331 45) 48),Z3835,Z1213⟩⟩,⟨⟨(R u79 Z331 79),Z1447,Z2799,Z4077⟩,⟨(R u79 Z752 79),Z1643,Z3220,(R u79 Z752 79)⟩,⟨Z1058,Z2053,Z3639,Z1058⟩,⟨Z1235,(R u48 (R Z2456 u47 47) 48),Z3881,Z1235⟩⟩,⟨⟨Z406,Z1501,(R Z2911 u128 128),Z406⟩,⟨Z817,(R u43 (R u39 Z1764 39) 43),(R u63 Z3271 63),Z817⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3739,(R u82 Z1115 82)⟩,⟨(R Z1285 u81 81),(R (R Z2615 u55 55) u59 59),Z3916,(R Z1285 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
