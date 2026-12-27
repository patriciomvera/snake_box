import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2545478 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12617998514) (lf 105180088500219139439820828) (lf 3391803)) (node (lf 1581213) (lf 56630687948871) (lf 13282196222757367775272) (lf 3457387)) (node (lf 1053944578930204810) (lf 1504253957957607498) (lf 1990771) (lf 1753174)) (node (lf 100617462112403) (lf 9003002018649834406036) (lf 14020102025498287898684) (lf 128655746220096))) (node (node (lf 11476770955) (lf 68723570745373) (lf 139103053652125) (lf 3293509)) (node (lf 56628540203047) (lf 5436416071) (lf 1630361895557480490) (lf 3424627)) (node (lf 1433647) (lf 62127843434513) (lf 66528306159669) (lf 123155772080156)) (node (lf 12685090997) (lf 118761685926086) (lf 8658067569) (lf 126458199326806))) (node (node (lf 927837190414745734) (lf 139100905906333) (lf 12987084341976450662480) (lf 3424599)) (node (lf 3825541159) (lf 58829174317131) (lf 13429734148749316948012) (lf 3391869)) (node (lf 62126769446959) (lf 132505178546321) (lf 2040023) (lf 131953073193006)) (node (lf 12416639155) (lf 1117012018962530504) (lf 3449251) (lf 133055940280416))) (node (node (lf 116558702747794) (lf 11806492703664705601584) (lf 1612345848116068390) (lf 3514795)) (node (lf 58827831877675) (lf 1053962173263995018) (lf 62129722695729) (lf 113259361976336)) (node (lf 106114751733905) (lf 133605361377491) (lf 13872528070710125068344) (lf 105565599039546)) (node (lf 136902151184553) (lf 14698561738) (lf 3391789) (lf 138554706460786)))) (node (node (node (lf 9799024774) (lf 35738222026805) (lf 123709890977949) (lf 3277117)) (node (lf 1843393) (lf 12027736546106405347334) (lf 132506789404841) (lf 3244397)) (node (lf 4094009387) (lf 14027448519) (lf 1666395641519816786) (lf 1917034)) (node (lf 133603213598867) (lf 52232775720983) (lf 139104127525053) (lf 138551351017536))) (node (node (lf 24740957921293) (lf 106115557187741) (lf 6510338135) (lf 3260743)) (node (lf 10847144907794660253702) (lf 7047094345) (lf 129758144512202) (lf 3277173)) (node (lf 1360121175547961386) (lf 53331750363153) (lf 13724936101522781667380) (lf 133051376877596)) (node (lf 9002857885867424759956) (lf 66526963769431) (lf 8658034785) (lf 136353804124246))) (node (node (lf 1812127763) (lf 4362592315) (lf 123709823844560) (lf 3359067)) (node (lf 7046897705) (lf 58829979607051) (lf 132507057873101) (lf 3383707)) (node (lf 35737416572945) (lf 8855446076609906933904) (lf 1990839) (lf 102266795671606)) (node (lf 1515577) (lf 51133398278219) (lf 3383707) (lf 131956831289446))) (node (node (lf 1252047976952643590) (lf 12953559225) (lf 15504007367) (lf 3359079)) (node (lf 58827831861259) (lf 7315497035) (lf 13577380161132188991536) (lf 126453501706256)) (node (lf 8855234388183685070992) (lf 6241820755) (lf 16712114361) (lf 123157785346106)) (node (lf 1116994424628740264) (lf 68725987057755) (lf 3457327) (lf 1116994424628740264)))) (node (node (node (lf 1122439) (lf 68723570860085) (lf 121510733389981) (lf 3440961)) (node (lf 1417385) (lf 127007083520135) (lf 1117024664621465768) (lf 3375473)) (node (lf 7315365933) (lf 53331750412365) (lf 16443662563) (lf 2064508)) (node (lf 1482805) (lf 47834326425623) (lf 139104060407996) (lf 126457662455886))) (node (node (lf 1695889) (lf 139100906021037) (lf 6376054863) (lf 3359055)) (node (lf 100617059360903) (lf 15638012103) (lf 129207784521898) (lf 3375481)) (node (lf 11879702695) (lf 123709085573321) (lf 139104933028053) (lf 102266258800686)) (node (lf 31339772796951) (lf 123709622509781) (lf 8657838145) (lf 128657491050586))) (node (node (lf 5570453523) (lf 4228341807) (lf 133606435250403) (lf 3490139)) (node (lf 12416589993) (lf 129206509478091) (lf 139104396091597) (lf 3506559)) (node (lf 132503030849709) (lf 63227623530515) (lf 1117025763931635894) (lf 119858981978166)) (node (lf 66524816023607) (lf 12765570287955625000986) (lf 3195173) (lf 131957099724906))) (node (node (lf 50031738707987) (lf 178126521466952) (lf 66528037642343) (lf 3506535)) (node (lf 102815948431499) (lf 14027432139) (lf 132507057856689) (lf 136349106503696)) (node (lf 63225610018867) (lf 7852499029) (lf 136905641238713) (lf 133053390143546)) (node (lf 32439015923739) (lf 68725718605853) (lf 3326259) (lf 32439015923739)))) (node (node (node (lf 109960827576454) (lf 35738221912093) (lf 139103322218701) (lf 3547567)) (node (lf 1368103) (lf 1035941177416278150) (lf 59930564976683) (lf 3506545)) (node (lf 15906218155) (lf 62127843434569) (lf 1099011914909499570) (lf 105563585773596)) (node (lf 7852204085) (lf 12617996332616565440534) (lf 1056831) (lf 136353267253326))) (node (node (lf 13892968587) (lf 106115557073053) (lf 106390194929471084095537232) (lf 3490127)) (node (lf 1035927981128999046) (lf 15638143177) (lf 62129722712109) (lf 3506553)) (node (lf 35737416622125) (lf 132505178595473) (lf 1117027414004367540) (lf 119858445107246)) (node (lf 11437260579666835947542) (lf 136903762043081) (lf 3293443) (lf 138553095848026))) (node (node (lf 115460667506835) (lf 35738222010417) (lf 1892455) (lf 3408225)) (node (lf 8560118009301034123400) (lf 129206509461643) (lf 1135037413930401964) (lf 95667175669776)) (node (lf 132504104607919) (lf 120410953392339) (lf 66528305946681) (lf 131953610063926)) (node (lf 106115288719541) (lf 120960977617098) (lf 3326245) (lf 133057014022256))) (node (node (lf 14832345237) (lf 14228750536) (lf 66527500754985) (lf 3342697)) (node (lf 129205167022219) (lf 15906513101) (lf 132506990739632) (lf 1490998)) (node (lf 63225610002451) (lf 14832836821) (lf 68727329366077) (lf 117660629778496)) (node (lf 11584834533905444192282) (lf 53332555702301) (lf 3473719) (lf 11584834533905444192282))))) (node (node (node (node (lf 1138823) (lf 12617998506) (lf 123709890978005) (lf 3440955)) (node (lf 1843357) (lf 47834057990151) (lf 13282196226605859799080) (lf 3506539)) (node (lf 1053944579064422538) (lf 1504253957957607494) (lf 64329148555347) (lf 1785946)) (node (lf 102816485367955) (lf 1761367) (lf 139104664527069) (lf 131954281152576))) (node (node (lf 1400971) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 3342661)) (node (lf 56628003266567) (lf 5973286983) (lf 130307900334283) (lf 3473779)) (node (lf 26941189349415) (lf 62128917192781) (lf 68727329415253) (lf 126454307012636)) (node (lf 16443187381) (lf 1777753) (lf 8658067553) (lf 128657222615126))) (node (node (lf 1450129) (lf 7084401006900703232156) (lf 12987084341976316444752) (lf 3473751)) (node (lf 7046766631) (lf 58829979639883) (lf 13429788191944845393964) (lf 3416479)) (node (lf 62125695688721) (lf 8265082710607389065360) (lf 2039991) (lf 133052584837166)) (node (lf 12416639143) (lf 1117015867454570696) (lf 3482023) (lf 136354475212896))) (node (node (lf 47832446984211) (lf 11806492703664705568816) (lf 1612345298024710182) (lf 3539297)) (node (lf 32438747488267) (lf 1679437) (lf 62129722499121) (lf 117657408552976)) (node (lf 132504104607913) (lf 120410953375891) (lf 13872528070709319761976) (lf 113262180548666)) (node (lf 864792845495992488) (lf 1810525) (lf 3359023) (lf 138555109113976)))) (node (node (node (lf 2617434119) (lf 35738222026797) (lf 139103053766869) (lf 3350935)) (node (lf 12953297041) (lf 118211393167559) (lf 136905372803273) (lf 3309933)) (node (lf 7315234859) (lf 13893198023) (lf 1666395641519816754) (lf 1966192)) (node (lf 1089971177462849682) (lf 48934106488855) (lf 139104597410012) (lf 117661569302606))) (node (node (lf 1187979) (lf 139101174472891) (lf 6510338127) (lf 3342663)) (node (lf 100617059377319) (lf 7047159881) (lf 129758144512170) (lf 3309941)) (node (lf 1360121175547961382) (lf 62128917192721) (lf 13724936103172250435636) (lf 136349911810076)) (node (lf 1499191) (lf 66526963769429) (lf 8658034753) (lf 138552827412566))) (node (node (lf 3422740499) (lf 4362592311) (lf 1859683) (lf 3391835)) (node (lf 11879653543) (lf 12175256455500821782538) (lf 132507057873069) (lf 3408255)) (node (lf 62126769446953) (lf 1728595) (lf 1892567) (lf 105565330604086)) (node (lf 35737953558581) (lf 51133398278171) (lf 3162391) (lf 133056342933606))) (node (node (lf 50029725442067) (lf 12953559217) (lf 15504007335) (lf 3408231)) (node (lf 10994736874783114616842) (lf 6241787981) (lf 13577380161132188794928) (lf 128652524994576)) (node (lf 8855301943827363070096) (lf 7852433491) (lf 16712016089) (lf 126456320278586)) (node (lf 1116998273120780456) (lf 53332555816989) (lf 3506479) (lf 1116998273120780456)))) (node (node (node (lf 1368199) (lf 68723570860061) (lf 139103053766813) (lf 3473729)) (node (lf 1482921) (lf 127008023109831) (lf 1117020816129196200) (lf 3441009)) (node (lf 90673421238059478307651596) (lf 62127843434573) (lf 16443662547) (lf 95667980976156)) (node (lf 3825639475) (lf 12617996333166656897094) (lf 1139544861982818492) (lf 128656685744206))) (node (node (lf 13892968593) (lf 139100906021021) (lf 1843297) (lf 3408207)) (node (lf 127005875364007) (lf 13490512009) (lf 1941613) (lf 3408249)) (node (lf 11745452199) (lf 132505178595529) (lf 139104933028021) (lf 105564793733166)) (node (lf 31339772698647) (lf 136903762043093) (lf 3162371) (lf 131956025983066))) (node (node (lf 12013707411) (lf 4228309039) (lf 15705358563) (lf 3244381)) (node (lf 11879653513) (lf 129207314784459) (lf 139104396091565) (lf 3539327)) (node (lf 106114751783081) (lf 63228026216531) (lf 2039929) (lf 123157516910646)) (node (lf 66524816023605) (lf 12765570287955624935450) (lf 3227941) (lf 133056611369066))) (node (node (lf 50031738707979) (lf 1679561) (lf 62129454243913) (lf 3211625)) (node (lf 129205167038635) (lf 14832738507) (lf 132507057660081) (lf 138548129792016)) (node (lf 63225878454323) (lf 14564368595) (lf 1121530463204868280) (lf 136351925076026)) (node (lf 11584834534455804051498) (lf 68725987057749) (lf 3359031) (lf 11584834534455804051498)))) (node (node (node (lf 1138699) (lf 68723839311917) (lf 123709890863261) (lf 3178821)) (node (lf 56628003282983) (lf 1035945575462789254) (lf 1630362445917470794) (lf 3539313)) (node (lf 12685025453) (lf 44535523123217) (lf 2007157) (lf 113260167282716)) (node (lf 12416622771) (lf 14564384979) (lf 778303) (lf 138552290541646))) (node (node (lf 1433735) (lf 139101174472877) (lf 12986944728738600517712) (lf 3162451)) (node (lf 1035927981531652230) (lf 8560262142083443769480) (lf 68726792478765) (lf 3187075)) (node (lf 26941189365777) (lf 132506252353741) (lf 1135041812513849524) (lf 123156980039726)) (node (lf 11437260579666835849238) (lf 136904298930389) (lf 3326211) (lf 126458870415456))) (node (node (lf 99516339626131) (lf 11806208975238779568176) (lf 57731273482279) (lf 3440993)) (node (lf 1400875) (lf 129207314768011) (lf 1135039063399170220) (lf 100065222246416)) (node (lf 132503030849681) (lf 118211795902611) (lf 66527500640313) (lf 133053121708086)) (node (lf 106115288719529) (lf 14765744338) (lf 3162407) (lf 136355548954736))) (node (node (lf 14832607389) (lf 1630279) (lf 66528037642313) (lf 3359083)) (node (lf 837765199746654346) (lf 15906611405) (lf 132506990543024) (lf 1523770)) (node (lf 63225878437907) (lf 16443449557) (lf 14020102025498824900700) (lf 119859653066816)) (node (lf 103916399648939) (lf 68725987057693) (lf 3522871) (lf 103916399648939))))) (node (node (node (node (lf 1204359) (lf 12550815914) (lf 123709890977997) (lf 3506491)) (node (lf 1581201) (lf 56630151012359) (lf 136905372803303) (lf 3539307)) (node (lf 1417261) (lf 1504253957890457670) (lf 64329148555315) (lf 1835104)) (node (lf 133603213615283) (lf 52232775721043) (lf 139104664527037) (lf 133053792796736))) (node (node (lf 1663115) (lf 106115557187765) (lf 9298167940976408625308) (lf 3162439)) (node (lf 56628540137479) (lf 7047028807) (lf 130307900137643) (lf 3506547)) (node (lf 11142112670088899674150) (lf 53331750395921) (lf 68727329415221) (lf 128653330300956)) (node (lf 12685058197) (lf 53332287348821) (lf 8658067521) (lf 131955757547606))) (node (node (lf 1712273) (lf 9298010295745849426076) (lf 15101305041) (lf 3490135)) (node (lf 3825606697) (lf 50033081278475) (lf 13429788193594314162220) (lf 3539325)) (node (lf 35737416605713) (lf 8855378520966094717072) (lf 1990887) (lf 136351119769646)) (node (lf 12282388647) (lf 1117015867454554312) (lf 3514795) (lf 138553498501216))) (node (node (lf 47832446984199) (lf 11806492703664571351088) (lf 15638257891) (lf 3162467)) (node (lf 58827831894059) (lf 5436448843) (lf 62129454063665) (lf 119856431841296)) (node (lf 132503030800529) (lf 133605361344659) (lf 16712114409) (lf 117660227125306)) (node (lf 9150449853405433594024) (lf 53332555817045) (lf 3408175) (lf 9150449853405433594024)))) (node (node (node (lf 4764917767) (lf 35738222026781) (lf 121510733455517) (lf 3375425)) (node (lf 123158188490896) (lf 127007486189767) (lf 136905372803241) (lf 3342701)) (node (lf 4094042157) (lf 114363102478534) (lf 1666395641519685682) (lf 1982578)) (node (lf 1089973376486105234) (lf 52232641470535) (lf 139104597409980) (lf 119860592590926))) (node (node (lf 1187975) (lf 139100906021045) (lf 6376087639) (lf 3162443)) (node (lf 127005338443943) (lf 14027399367) (lf 1062978719843958954) (lf 3342709)) (node (lf 1360121175480811558) (lf 123709085573325) (lf 139104933028083) (lf 138548935098396)) (node (lf 34638441930803) (lf 66526963769417) (lf 8657969249) (lf 123159932829786))) (node (node (lf 5570224147) (lf 4362592303) (lf 63229100089443) (lf 3440987)) (node (lf 12416524455) (lf 12175328513094859710474) (lf 139104127639757) (lf 3441023)) (node (lf 62126769446929) (lf 63227757764691) (lf 1892535) (lf 113261912113206)) (node (lf 66524279136309) (lf 50033349713947) (lf 3277079) (lf 136354877866086))) (node (node (lf 50029725442059) (lf 106115490054320) (lf 1044962122311188646) (lf 3424615)) (node (lf 102816082665643) (lf 7315529805) (lf 13577380161131920359472) (lf 131951059927056)) (node (lf 1466419) (lf 6241853525) (lf 16712016057) (lf 128655343566906)) (node (lf 1531963) (lf 51133398294557) (lf 3522863) (lf 1531963)))) (node (node (node (lf 1630343) (lf 35738221977629) (lf 139103322218709) (lf 3506497)) (node (lf 1482925) (lf 118211393151111) (lf 1925227) (lf 3457393)) (node (lf 11879686315) (lf 44535523155985) (lf 16443662515) (lf 100066027552796)) (node (lf 7852171315) (lf 12617996333166656897046) (lf 1139544861982818492) (lf 131955220676686))) (node (node (lf 1433739) (lf 106115557138589) (lf 70925010313297) (lf 3440975)) (node (lf 819750800968704134) (lf 14564335817) (lf 68727060930667) (lf 3424633)) (node (lf 96768768688294) (lf 132506252353743) (lf 139104664330421) (lf 113261375242286)) (node (lf 30239992635415) (lf 123709622509769) (lf 3187075) (lf 133055537627226))) (node (node (lf 14161191059) (lf 1581121) (lf 16242229475) (lf 3318163)) (node (lf 15637815465) (lf 129207314800843) (lf 139104127393965) (lf 1179664)) (node (lf 132503030849705) (lf 63228026183699) (lf 66528306077785) (lf 126456051843126)) (node (lf 66524816023593) (lf 12765570287405265141786) (lf 3260709) (lf 136355146301546))) (node (node (lf 1286173) (lf 1745097) (lf 62129454243881) (lf 3260777)) (node (lf 102816082649227) (lf 15906480331) (lf 132506789224625) (lf 1277980)) (node (lf 32439284424723) (lf 14832804051) (lf 2072701) (lf 138550948364346)) (node (lf 11584834534455804051482) (lf 53332555767837) (lf 3408183) (lf 11584834534455804051482)))) (node (node (node (lf 2885902347) (lf 68723839311901) (lf 139103322218653) (lf 3195205)) (node (lf 56628540153895) (lf 1035945575865442438) (lf 1630362445917470762) (lf 3359091)) (node (lf 15906250925) (lf 62128917192783) (lf 68727597867123) (lf 117658213859356)) (node (lf 12685058227) (lf 14564384967) (lf 210015311609918) (lf 119861129461846))) (node (node (lf 1695879) (lf 139101174472861) (lf 12987084341976450695256) (lf 3359063)) (node (lf 1384489) (lf 1663051) (lf 68727060930637) (lf 3219847)) (node (lf 35737416622121) (lf 132505178579089) (lf 2040051) (lf 126455514972206)) (node (lf 11437260579116744491030) (lf 136904298930377) (lf 3350935) (lf 128657893703776))) (node (node (lf 117110136283283) (lf 96718788228421268288241712) (lf 1612345848116297798) (lf 3473761)) (node (lf 32438747504683) (lf 981897982156300426) (lf 1974385) (lf 102264245534736)) (node (lf 132504104607917) (lf 133605361361107) (lf 13872528070710125199448) (lf 136351656640566)) (node (lf 136902151184567) (lf 14765744330) (lf 3211559) (lf 138554572243056))) (node (node (lf 990895282651824268) (lf 47834058006599) (lf 66528037642281) (lf 3391851)) (node (lf 1053944579064430763) (lf 1695823) (lf 132506722107568) (lf 1572928)) (node (lf 11289668611578937106450) (lf 16443482325) (lf 14020102025498824900668) (lf 123158187999296)) (node (lf 103366643826858) (lf 68725718556701) (lf 3211577) (lf 103366643826858))))) (node (node (node (node (lf 1204363) (lf 1548349) (lf 139103322218715) (lf 3522875)) (node (lf 1843345) (lf 12027664488512367419398) (lf 132506789404873) (lf 3178861)) (node (lf 3288703019) (lf 14027448523) (lf 64329148424243) (lf 1884262)) (node (lf 102816619585683) (lf 48934106587159) (lf 139104664395965) (lf 136352327729216))) (node (node (lf 13624500363) (lf 106115557187757) (lf 6510338139) (lf 3211591)) (node (lf 10846928735012546469894) (lf 5973352521) (lf 129207851638955) (lf 3228021)) (node (lf 1360113478899417126) (lf 62128917192777) (lf 13724918087124272185396) (lf 131951865233436)) (node (lf 16443220149) (lf 53332287348809) (lf 8658034801) (lf 133055269191766))) (node (node (lf 1204243) (lf 9298023808193998979228) (lf 15101272273) (lf 3211609)) (node (lf 7046832169) (lf 58829174300683) (lf 139104396091627) (lf 3359103)) (node (lf 62126769446957) (lf 8855446076609906966672) (lf 1990871) (lf 138550143057966)) (node (lf 101167352135846) (lf 1794139) (lf 3547567) (lf 128658296356966))) (node (node (lf 1252030384766599174) (lf 106115557171377) (lf 15638257831) (lf 3342691)) (node (lf 58827026554891) (lf 6241755211) (lf 13577380161132188991568) (lf 123154966773776)) (node (lf 7084346957107568115856) (lf 1089988771796639890) (lf 16712114393) (lf 119859250413626)) (node (lf 1116998273120780468) (lf 53332555817037) (lf 3440943) (lf 1116998273120780468)))) (node (node (node (lf 4765048839) (lf 68723839311931) (lf 139103053766861) (lf 3408193)) (node (lf 160532187676712) (lf 118210990497927) (lf 132506789159081) (lf 3285391)) (node (lf 7315267629) (lf 1712209) (lf 1666395090623021106) (lf 2031736)) (node (lf 1089973376620322962) (lf 52232641470487) (lf 139104597278908) (lf 123159127523406))) (node (node (lf 1433745) (lf 103916399599773) (lf 6376087631) (lf 3342667)) (node (lf 127004935774343) (lf 14564270279) (lf 129758144315562) (lf 3252619)) (node (lf 11879702699) (lf 132505178595533) (lf 139104664576213) (lf 100067235512366)) (node (lf 31339772796967) (lf 12691900403601495457864) (lf 8657969217) (lf 126458467762266))) (node (node (lf 5570256915) (lf 4228341815) (lf 194620672491619) (lf 3473755)) (node (lf 15637749927) (lf 120410416455883) (lf 139104127639725) (lf 3473791)) (node (lf 106114751783085) (lf 63228026200147) (lf 1761463) (lf 117659958689846)) (node (lf 35737953558569) (lf 12765570287955625001034) (lf 3178789) (lf 138553901154406))) (node (node (lf 50031738724379) (lf 630857) (lf 1908841) (lf 3457383)) (node (lf 129204361732267) (lf 7315628109) (lf 132507057856721) (lf 133050571571216)) (node (lf 32439284441139) (lf 7852466261) (lf 136905641238745) (lf 131953878499386)) (node (lf 33539064487979) (lf 51133398229021) (lf 3162419) (lf 33539064487979)))) (node (node (node (lf 92368641532038) (lf 68723839311925) (lf 123709890928797) (lf 3522881)) (node (lf 12081004712) (lf 963883583378350214) (lf 59930565173323) (lf 3482023)) (node (lf 12684992683) (lf 53331750412361) (lf 16309313747) (lf 102265050841116)) (node (lf 4094107701) (lf 12617996333166656798742) (lf 1056863) (lf 133054732320846))) (node (node (lf 1695883) (lf 139101174472885) (lf 70925010280529) (lf 3457359)) (node (lf 1035923583082487942) (lf 15638077641) (lf 62129722712141) (lf 3449251)) (node (lf 1450033) (lf 123709085573265) (lf 1135043461982863540) (lf 117659421818926)) (node (lf 11437260579666835947558) (lf 136904298930391) (lf 3285391) (lf 136354072559706))) (node (node (lf 14161436819) (lf 35738356260921) (lf 16242262243) (lf 3375457)) (node (lf 15637881001) (lf 120410416439435) (lf 1080994218401956012) (lf 85771570872336)) (node (lf 106114751783057) (lf 12470404365078758055954) (lf 66528306077753) (lf 128655075131446)) (node (lf 11511056563710617616424) (lf 121510733439179) (lf 3309861) (lf 138554169589866))) (node (node (lf 51131384569883) (lf 1745101) (lf 66527500755017) (lf 3309929)) (node (lf 129205167055019) (lf 14832771277) (lf 132506990739664) (lf 1425454)) (node (lf 63225878470707) (lf 16443416787) (lf 68727329366109) (lf 113262583201856)) (node (lf 11584834534455803985946) (lf 68725987057741) (lf 3424567) (lf 11584834534455803985946)))) (node (node (node (lf 5033385995) (lf 68723570810909) (lf 139103053717661) (lf 3227973)) (node (lf 30239724199943) (lf 1646665) (lf 1630362445917274154) (lf 3391859)) (node (lf 15906349229) (lf 53331750412305) (lf 66528306159701) (lf 119857237147676)) (node (lf 16443154611) (lf 14430134471) (lf 8658067577) (lf 123159664394326))) (node (node (lf 1695919) (lf 139100905971869) (lf 12987084341976450695248) (lf 3408215)) (node (lf 3288670247) (lf 50033081294923) (lf 68727060930605) (lf 3375485)) (node (lf 35737416622097) (lf 132506252353737) (lf 2040039) (lf 128654538260526)) (node (lf 101717107957927) (lf 1117015867454570708) (lf 3416479) (lf 131956428636256))) (node (node (lf 98966516703378) (lf 11806492703664705601592) (lf 1612345848116297766) (lf 3490145)) (node (lf 58827026571307) (lf 1053955576194228362) (lf 70926084186217) (lf 105562780467216)) (node (lf 132503030833297) (lf 120410819158163) (lf 13872528070710125199416) (lf 138550679928886)) (node (lf 136902151184565) (lf 120960977617098) (lf 3244331) (lf 136355683172466))) (node (node (lf 1286289) (lf 56630151028807) (lf 13282160193960348811304) (lf 3441003)) (node (lf 1053937981860438154) (lf 12322848423588720623686) (lf 1085497268139327664) (lf 1687630)) (node (lf 102816619602099) (lf 16443416725) (lf 14020102025498824769596) (lf 126456722931776)) (node (lf 103366643826858) (lf 68725718491165) (lf 3359035) (lf 103366643826858))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9637381430e75 0x1f9e0a1814d0e65 0x1f9c36c81410dbd 0x1fa615a82788fcf) (w 0x179a334c6c90cd1 0x11c43e147eb8d6e 0x11c438347ed8f76 0x1fc6364860c8fdf)) (q (w 0x1ad230bc5c70c2d 0x1fd630887f38d6e 0x1fde35a86b70d25 0x1b242f147f989da) (w 0x934125872e8ff7 0x1ad435b865a8ffb 0x1ffe2b084410d6b 0x1672400c4710ab9))) (q (q (w 0x1ac2401c5c90d8e 0x1b2436348058d92 0x20262ce8657100f 0x1b242ff480b8882) (w 0x1f2419586e8901b 0x20462e1866e901f 0x201c358481388c6 0x2056400859d100f)) (q (w 0x17ca40bc7f10bc5 0xb541ec4805900a 0x206e17887e89033 0x1b1c40ec6c90d21) (w 0x20863578688903f 0x208e04784c30ba6 0x9c426188210c3d 0x208605081248987)))) (q (q (q (w 0x1c9a3fcc7f91001 0x1672412c7b307d6 0x83439348278da2 0x20ae12887329053) (w 0x20b6124824b0e91 0x20be21384290f39 0x20bc3cf842d0f59 0x20c60728128905f)) (q (w 0x1cc612682490e61 0x22419c3a90e01 0x1aec2f748358312 0x20de0e881b68bdf) (w 0x13a241cc20f04b9 0x9e241dc5630fee 0x20f61568299065e 0x20fe08b81190b19))) (q (q (w 0x17562db85d5011d 0x1dec3be84070f11 0x210e26384f69083 0x9c432986af0c3d) (w 0x131c25444018802 0x1e2411487748ca7 0x8f41198760908b 0x3d4004423d908a)) (q (w 0x8041018187108b 0x1b043618658908f 0x1cbc01f874c9093 0x212e2e486be8e5f) (w 0x197a426c24904c1 0x214630a884f8cc2 0x1c1231bc6970c6d 0x18e2429c6fd0b62))))) (q (q (q (q (w 0x17ae2f586398cc2 0x17da42ac237012d 0x1b0c30748578b82 0x1b2432448598d82) (w 0x181242ec65710b7 0x1b0c30046058b8a 0x1816302865090bf 0x21863b085b10ed1)) (q (w 0x1dea431c5a50f89 0x188a432c7ad0b62 0x219e2ec82710b7a 0xc32434c33104f1) (w 0x101443442938526 0x21ae1b1800890d3 0x9e2366c6cd0b39 0xf72436c419082a))) (q (q (w 0x21c6207886f859e 0x21ce39c803f0f19 0x4ac43ac5c30bd1 0xdc3c748778c26) (w 0xdc00448798012 0x21e4214878b10f7 0x10ac218879e90fb 0x1cea43ec87d10ff)) (q (w 0xf82440c78f007e 0x10a43bc486b90d6 0xfc39b48838efa 0x221644084290f16) (w 0x1ee2443c32d04f1 0x17ca444c7c5084e 0x1fd42b0488b8d92 0x190635b8640911b)))) (q (q (q (w 0x162a31ec6c90c79 0x223e13c853905f2 0x16742f486970d9d 0x17b2448c12b0bd3) (w 0x190431a45ed8b8e 0x225620782789127 0x1b0244bc63d0cad 0x7443e148998d86)) (q (w 0x10fa44dc7530efa 0x25a2e2c5c50cbe 0x186c138489d829e 0x23c2de85d8913f) (w 0x176616b83dc8b7b 0x23a44ec1531139 0x8ac10045d18ba2 0x1da421487649143))) (q (q (w 0xdc01a87349147 0x229e07b8134914b 0x1cca454c87b0eed 0x1d2c01f873384a6) (w 0x92c39748ab8eee 0x9b2455c8ab049a 0x152c38348ad82b2 0x22c60ac870a915f)) (q (w 0x1c1a459c8490885 0x60c00448b5889a 0x22e621586fe916f 0x12aa45dc1870011) (w 0x21dc130445188a2 0x22fe2a186f8917b 0x195c460c6c90c61 0x192a462c3031187)))))) (q (q (q (q (q (w 0x18fe31f864b8d86 0x21b413c833b0891 0x1ea2463c5310916 0x16bc3c348c98b56) (w 0x16b43e148cb8b4e 0x16a43c348cd8b4e 0x16ac3e148cf8efa 0x17da467c8cf0b62)) (q (w 0xb5c1ec47eb8fd6 0x83c106872c91a3 0x9843f886c691a7 0x1fc610e86c78b3a) (w 0x23563b5820d0e45 0x235e389821d0e8d 0x1ef246cc47108c1 0x20f427e48db889a))) (q (q (w 0x13e415b8492907b 0x198436848dd89f6 0x1efc2d487da8da3 0x5fc0ff48cd919a) (w 0xae427e48df844a 0x170c34a48e1856a 0x1cdc1d4874491c7 0x1f141f887ac91cb)) (q (w 0x121c15d48e78e42 0x1b2433d48e98666 0x23ae3fb85628cf7 0x79a476c4290e09) (w 0x7a20f3c1eb0126 0x98a0f5c091012a 0x21dc13148ef827e 0x21de2cd8597027e)))) (q (q (q (w 0x1a82478c54f03cd 0x46426c48f38d6e 0x13f427c813505f2 0x26405087bf0e76) (w 0x157c0db846f0fda 0x17242df86b10bea 0x165c285869d0d3e 0x1ef43dd844d0b36)) (q (w 0x23d63e187c50a3a 0x1834364c6c90d39 0x23e625984f891ef 0x13f427c82f909b1) (w 0x13f247ec0d711f7 0x9cc17c88ff8926 0x240647e88dd09b2 0x796048809503c9))) (q (q (w 0xf84481c2f305bd 0x241e01f890587b6 0x802484c12110e6 0x45c0f2890b830e) (w 0xfc00480ff0206 0x23c43c58023007a 0x40e382842b11da 0x22486c0d102cd)) (q (w 0x1ec123490f807a 0x70402b81e507b6 0x1d9410282030336 0x17242f1812901ca) (w 0x1b8c09f82630c1a 0x1e8c44188850012 0x23b40e4859b0b2e 0xdc08187050856))))) (q (q (q (q (w 0x40e4788031007a 0x15fc0f2c85904bd 0x10ac478878a90b3 0x1d4405087ae91e3) (w 0x153c2a588771223 0x1ce4372882f0ef6 0x23c401f80310206 0x1c1421388ed0392)) (q (w 0x23c605088768207 0x81c06d816d03fd 0x17d42bf812d036e 0x17242df86bf0bca) (w 0x166c2cb869d0d3e 0x15fc425869c9227 0x165c0bb82130a16 0x245601e887a9097))) (q (q (w 0xc2c21283790741 0xf841ed8917859e 0x3fc0ff491986c6 0x142c0f5826902da) (w 0xfec42587671226 0x1c7c050851d089a 0x21cc3a887af0f6a 0x109c0e489190f62)) (q (w 0xdc08187050856 0x151c2a5854f007e 0x212e0818081122a 0x1c02489c6b10ac5) (w 0x240a425c8ed1096 0x8141f083db0046 0x5b40bb834b0ec6 0x1bfa481c50b0a12)))) (q (q (q (w 0x212e382842b1096 0x246e37785470dc5 0x24762a585470f95 0x24743d085450f4d) (w 0x247e13984d8923b 0x24860cd81a10401 0x2462491c8990d65 0xdc01e80090102)) (q (w 0x212e4258710924b 0x1e643d489250f6d 0x109c21581031096 0x25a081c8ed0e0a) (w 0x183412f484b822a 0x24a60688096924f 0x1fae09687eb036d 0x80c10080db02da))) (q (q (w 0x1faa495c59b044e 0x228c3f5c17701ca 0x77c0f080971256 0xc437188771106) (w 0x1e8c3c5874f0142 0x7242cd87a10f4e 0x221429e853f0a86 0x1faa495c54110fe)) (q (w 0xe3423147eb8b36 0x170c34f866f0a1e 0x6dc2fa85f90b7e 0x45c07f438d8b36) (w 0x24be1008205125b 0x1fac3b4838d02da 0x1e3c22680a1006e 0x1ef43a987bb0f82))))))) (q (q (q (q (q (q (w 0x2214090892b0852 0x14fc29e854110fe 0x40e0e481030a86 0x1e3c495c037125d) (w 0x8c49649318862 0x1eb2496c201040a 0x16ca499c78f085e 0x42e789358d76)) (q (w 0x37c0738937811e 0x1fac49687689273 0x24ee0b681210f82 0x1a249ec51f0ac1) (w 0xa1c31485b70b9a 0x117c23182a5001a 0x17042fb866d0376 0x10a4215859b0bce))) (q (q (w 0xc436e4069889a 0x10ac10285b78ec6 0x36c0b682048b9b 0x1d8449288a28c53) (w 0x10ac21387630ece 0x173443b8629127f 0x5e4034812d01b6 0x1a60b6859b0fd6)) (q (w 0x249448d88770f09 0x1e5c3da87a70062 0x109c215842900d2 0x24ac3b640699276) (w 0x1f4c21581770f26 0x5b409080690f7a 0x1736214870080d3 0xe240dd46298a8e)))) (q (q (q (w 0x170435885f70ac2 0x178c2f3851b0b92 0x3941b2812d0a32 0xdc01e87690012) (w 0x1f0c3c7892d08a6 0x20bc31487bd0f3e 0x1a42a3853d10fe 0x11642cd859702da)) (q (w 0xe343cf40698242 0x116447a844d0a82 0xf443c438d8f7a 0x21fc3c7892d0312) (w 0x1da41c687c10a8e 0x4b409087bd01ca 0x17042f3812b026e 0x166c03481b70bee))) (q (q (w 0x1e9418384fc871b 0xd2c0a1846f07c2 0x113428786e308be 0x20bc3c587a70062) (w 0x14943f147eb826e 0x16d42e7808f0a42 0xdac06383570c76 0x1134287850b08be)) (q (w 0x1ed4492878490f3 0x11c12f887911eb 0x80c103819d0316 0x15042cd8597040a) (w 0x1474226890290f3 0x1e643cd87970f1a 0x6ac3f5854110f2 0x1a7c2f985c90c1a))))) (q (q (q (q (w 0x170c33785f50b7e 0x4ac08380db0bf2 0x18a4214842b084e 0x17042f3812d071a) (w 0x166c03481b70bee 0x1bac43b87808be7 0x1e4c3d88031124a 0x10a421584270f46)) (q (w 0x16dc43b893e8c53 0x4b431480e50be6 0x6dc2fb85c10bce 0xe34215859b00d2) (w 0xe36361869e80d3 0x1eb400483631209 0x10bc43f80350076 0x17ce440873b05fa))) (q (q (w 0xec00483631211 0x17de45288730e6a 0x17dc314c03f0ded 0x109c21588850bef) (w 0x1a6034866f8be6 0x1fae28586c90d61 0x1a603480a10cdd 0x17d42b083890371)) (q (w 0x1a7c2e485bf0d62 0xe262cd85970d3a 0xe140dc88050ac1 0x165c1c4850d071e) (w 0x24c43b443858b36 0xfc1c2816d02ee 0x1e7c3e1878f0a3a 0x152c29f87c110fe)))) (q (q (q (w 0x1a43e287bb0a8a 0xe1445785cc870b 0x14fc3d4406980d2 0x24743d587a10a3a) (w 0x172434e850a870b 0x164306816d0713 0x4fc1ed807904c6 0x243a583631232)) (q (w 0x249428e844d0db6 0x1d6c01b8031007a 0x1d5c397875d0eaa 0x151c3af87510e9a) (w 0x165c2a785410a96 0x10ac21380690b36 0x24aa034c7050b9a 0x1b0c3354079830e))) (q (q (w 0x2464381438f8d3e 0x19be37e80810dfe 0x19bc00480370dfd 0x19bc01e86fe8cdf) (w 0x744382842b084e 0x154c22c855100d2 0x1dfa337c5010356 0x152c3d78791124a)) (q (w 0x1a40e8866f0e02 0x1c14214842b084e 0x1f342a587a88cdf 0x14fc2a087a08e5f) (w 0x1734382472f8e5e 0x21de2a08700900b 0x1c14214866f0e1e 0x14f42a087a68cdf)))))) (q (q (q (q (q (w 0x1f7c2a387a890f3 0x23d43cb487990f2 0x21e40e887010a8e 0x10ac21380690cde) (w 0x1e9a034c7050852 0x1d6a337c74f0a92 0x19be337854f0a8e 0x9823adc54f0df1)) (q (w 0x83c40bc129102e 0x21fe2cd8597027e 0x7cc04c816d038d 0x17242f185ff025a) (w 0xfec109857f0d7e 0x21fc44180810e3a 0x1e428e88a301ca 0x150c00486e30f52))) (q (q (w 0xfc01e8031006e 0x1eac3c588850e9e 0x1a4337875b0f46 0x165c382842b0852) (w 0x2034c1030b36 0x1432081c5b50b66 0x1b0c2f245b38a3a 0x17fe1ba84248b6b)) (q (w 0x9b2451c1d10e1d 0x2440498163048a 0x1dcc0728744914b 0x1d4c215874c91eb) (w 0x1e6c21587c49207 0x246645c87049213 0x24cc213842b0f19 0x24ae2138702924b)))) (q (q (q (w 0x1c12498c19d0315 0xccc13c492b9256 0xbec18684db1267 0xf841ee839f06b2) (w 0x24ee050812c873f 0x15fa2e3c5c70c0d 0x24ec3d746078a3a 0x21aa439c59b10e6)) (q (w 0x12a2435c2d5007a 0xe1408c850b0896 0x4b405082d501f6 0x20bc442878b0242) (w 0x10a421580690b36 0x17940bb81ed01b6 0x170435086010b7e 0x1bfa301c0230c06))) (q (q (w 0x152c439888590d6 0x16fc2f280230c06 0x10ac21380690c02 0x2043bb460181b6) (w 0x2424109820f0e36 0x10ac034802310d6 0x1c7c040877a8c07 0x180c4448213041e)) (q (w 0x2044414603884e 0x1eac109820f0e3a 0x5dc30081f30c06 0x180606d84290b36) (w 0x12a4186846908a9 0x1ec21282fb05ee 0xdd41b380570402 0x1d9416a83e107ba))))) (q (q (q (q (w 0x10ac034882f0f16 0x8c44246038852 0x1804301842b00d2 0x180621387030a02) (w 0x21ce417854f0ea1 0xe7e2548119073d 0x1d34441c45505aa 0x14042e6854f0a96)) (q (w 0x109c30088730856 0xf443e45cd80d2 0x1a416a83e106ca 0x1734215878b0f4e) (w 0x220c3cb46018852 0x10ac03486010a8e 0x10a42e6891d08b2 0x20bc2a387b48c03))) (q (q (w 0x109c2e68601105f 0xb5422a84b08b9b 0x28423146018f2e 0x12c428b83e090e7) (w 0x18042a3878b05aa 0x1a448e8459105e 0x1734214842b084e 0x1afc1f1857a8a2f)) (q (w 0x142c34e85c907ba 0x15341c2874f02ee 0x112c22a84b308b2 0x180c16a84b1095e) (w 0x1a42cb87ab0f16 0x14042e684290856 0xb5445c43858a2e 0xe142a584550962)))) (q (q (q (w 0x145c03485cd0a02 0xe1640686be80d3 0x1c1421380690e05 0x1f0c28e87c080d3) (w 0x12c228bc5410a8e 0x151c22a82d5073e 0xadc1a1439f8a96 0x12c22e6c4f909f6)) (q (w 0x98a300c023004a 0x50c276460383a2 0x1d3e2cb869d8656 0x12aa406c4710ac5) (w 0x2074318482f898e 0x170e2e186128c63 0x25a40ec51b0b15 0x170c34a487d845a))) (q (q (w 0x146c103858e8b87 0x220e47584ec8d2b 0x21aa442c4c70b15 0x1c1421586ff006e) (w 0x150c3e14805900a 0x153c380486b8ea6 0x22e606580b69113 0x1152475c03b0011)) (q (w 0x1152484c53f0a7a 0x24fe2a4891d8a9a 0x2252402c8051255 0xd8c1f048958816) (w 0x24ee2cd893a9283 0x163a4a1c37b0a71 0x16d434f4945833e 0x251e11880968d3f)))))))) (q (q (q (q (q (q (q (w 0x12cc40e4949845a 0x8b40c5481d8a12 0x1a024a5c92d0406 0x69c2c5494d8d2e) (w 0x67c29c494f8b22 0x162c0d3853892a3 0x5dc0fa49538b22 0x255e361867c92ab)) (q (w 0xddc1b349598bea 0x25760ed826c92b7 0x135a4afc19f0315 0x113443c496189e6) (w 0x1adc33f48798e5e 0x1a86284849b0d42 0x13da4b1c5c703e5 0x16d433e4965890e))) (q (q (w 0x166c25081290b6b 0x11c4348874e92cf 0x259c2f188790b92 0x1d3e2cd81430252) (w 0x8ac4b4c0310119 0x10ac10182330f22 0x152c03487bb0ed6 0x25a4482892492d7)) (q (w 0x80c11980570456 0x4844028069125e 0x23841d04925800e 0x50c18588950ede) (w 0x16dc1b183e107b6 0x1a449287670ec6 0x10ac21381370e02 0x166c050812b0e0a)))) (q (q (q (w 0x2322dbc70112d6 0xc410182330456 0x1a42db89030e92 0x252a2dbc7010a9e) (w 0x1da2481c5470a9e 0xdc48187630856 0x249640280690012 0x2494215803d0ec5)) (q (w 0x201403489030ed2 0xbcc4b482de9207 0x1c40283e107b6 0x15c11582331256) (w 0x2014034892d0406 0x249638081211206 0xaf427b84b30935 0xd8c1f083070ede))) (q (q (w 0x1d9c3b1846f08e2 0x109c215844d08be 0x1da43b887730142 0x15042a789250e92) (w 0x16fc33e896b0a8e 0x179c2e0866d0bca 0x1c0409089030b6e 0x201438480db01ca)) (q (w 0x170640287088b6f 0x246c27b874f0fb1 0x128424f844d0966 0xf142df82b90cfa) (w 0x151c2a0893b0bca 0x1a420582bd0b6e 0xc2c1d083070062 0x20141ed82f305be))))) (q (q (q (q (w 0x1c041b183e1000e 0x203c25984f68bcf 0x195c33e8443093e 0x178c2f285c90b7e) (w 0x13f43e445bf8b2e 0x16fc09481370286 0x166c37488950572 0x16fe1d183e300d2)) (q (w 0x259c3ac813709f9 0xf14226874f0572 0x16fc2f3866f0db6 0x16dc2a585410a9e) (w 0xc4034840b057a 0xb7c18583a1060e 0x1c40283db05e6 0x1c14380836307c2))) (q (q (w 0x1642034c92b0b82 0xf448c43c586fa 0xdc48c45b78012 0x18ea034c0690b6e) (w 0x10ac2fb45b78d76 0x1c0403485f3084e 0x18b2034c8ed100a 0x14743cd45bf8d76)) (q (w 0x178e20188688b83 0x163a2f3c3350891 0xac406c45f38456 0x4fc37645f78566) (w 0x4840a0862d8e82 0x18b63f3862c8c77 0x1602337c5971019 0x36c102467d896a)))) (q (q (q (w 0x201625a84ea8e9f 0x19b2434c091048d 0x101413c466d8d6e 0x23b610987188d6f) (w 0x22a63bb803d1151 0x13dc27d80d50925 0xec41da82789207 0x246e08d82429233)) (q (w 0xe82492c3bd04f1 0x24ae17983d71232 0x1ada496c0e50ec1 0x11343c0493b8806) (w 0x207424d494b8efe 0x259e4a6849e903b 0x162c2c7811f09ad 0x221e198888692d3))) (q (q (w 0x25ae37f842f0e05 0x17262e486bf0b01 0x9c400089350c35 0x1e6421787b68c37) (w 0x25b619f8278926b 0x1c024b7c42d0e05 0x80a4b8c6ff0862 0x219c0474973844e)) (q (w 0xdee1bd858a90cf 0xa6a4bac96f0e01 0x28438345f78bee 0x168c2d8878892ef) (w 0x25ee195844092f3 0xc324bec6610d31 0x101c2c7497f85aa 0x260e0ec889c9303)))))) (q (q (q (q (q (w 0x201e2ce88070ac1 0x202421e49858a3a 0x261e32586ca9013 0xfa44c4c59d079e) (w 0x11524c5c4270b46 0x186a4c6c5470a96 0x162a15fc2bf058a 0x87412f42c5823e)) (q (w 0x223412f498f8b4a 0xbec26c488d8b56 0x94410087489323 0xf3c2e486489327) (w 0x11bc28d855c8b93 0x26560b184f88c93 0x13f24cbc4b50935 0x11bc27e4999890a))) (q (q (w 0x24961dd89249337 0x26424b6c33b12d9 0x267627e84f7023a 0xf3c34086970c9d) (w 0x1a5e16186818942 0x206c13c82f90959 0x217421e44ad856a 0x182c317481b87a2)) (q (w 0x267e00082cd0b76 0xb444d0c4cd0951 0x197e4be865e9347 0x187435e8647075d) (w 0xc9c27343af84e2 0x230c17f464788e6 0x78404b497d8882 0x269e18e84e6934b)))) (q (q (q (w 0x11024d4c3eb1011 0x1b4432249ab862e 0x1b2c2ce46d18b3a 0x26be08c80fa935b) (w 0x20224d8c3fb1011 0x1b0c36549b387d2 0x15ec360c59d0d82 0x188e31182708d97)) (q (w 0x19124dac6bf0af9 0x171c36946458cc2 0x7e62ce81f9136f 0xc322fdc6190bf5) (w 0x84c0fa4619802a 0xc3430c829a9373 0x26f61db84489377 0x11224dfc1990a51))) (q (q (w 0x16724e0c2fb05f2 0x11c422e481f903e 0x187e30f82709387 0x162a4e2c2bd1375) (w 0xb444dd49c78a5a 0x188631082709393 0x149a261c10f0985 0x30c24149cb8d56)) (q (w 0x10fa061c45d08c6 0x11024e6c3011186 0x198432848c5918a 0x19864db859c8ca3) (w 0x162a4dbc46f08b9 0x9c16e49cf8816 0x7d24e8c4ab0952 0x10542c546618cc2))))) (q (q (q (q (w 0x261c1e849d38a5e 0x21b42c549878b3a 0x275e14082fe93ab 0x27660fd811701f5) (w 0x18b24edc48509ed 0x169c400462d84aa 0x23a614688e89003 0x20da41cc2491071)) (q (w 0x16b44bd48378496 0x25f6215897c92f7 0x206a4d9c4271365 0x16943f8481b884e) (w 0x16e62dc80008fe3 0x23a000c5bb0001 0x174c04745bb8b9e 0x23e2eb808e8b9f))) (q (q (w 0x9c2089c5e10225 0x1b4c2ce42718c3a 0x1676367859c8ba7 0x1992089c6c30225) (w 0x1aec31245d78d76 0x172e35d85ca8bc3 0x17422edc6bb0bb5 0x1af413845d18d7a)) (q (w 0x187635786a684e3 0x187a2e7c6af0b9d 0x1a3c33a461f8d5e 0x16e632a85b88c4b) (w 0x17c2310c6550c41 0x182c00045f18c16 0x182e17c89608003 0x264a32ac5a51071)))) (q (q (q (w 0x168c4d9466584a6 0x1e601f80788ceb 0x275a347c27b0619 0x192c31946a78586) (w 0x47404888fe8d5f 0x1bc4dc46bb89b2 0x1b0e106825e8d7b 0x219a367c2fb09f5)) (q (w 0x24ba369c47708f2 0x200c3064839800e 0x258640f84ea91ff 0x26ea4c9c163012d) (w 0x224c18249b3859e 0x275e26889029373 0xc344eec02505c1 0x13f408e84d893bf))) (q (q (w 0x86c2de49e189ee 0xa0c13e861a93c7 0xa0e32589ac84fb 0x3fa30dc8e309d5) (w 0x23fc13149e58046 0x98c3fa856293cf 0x13ec27b813708de 0x27a607088668feb)) (q (w 0x16424f5c9570935 0x12d44b049ed8456 0x27be1a583da92c3 0x18d24f8c3651229) (w 0x27d628489f391e6 0xf3a4fbc2850605 0x226433546af8d5e 0x27ae4f5863293f3))))))) (q (q (q (q (q (q (w 0x15ea0efc1df1349 0x22641e78509092e 0x1b1430b8264892f 0x26964ee89ba84cb) (w 0x15fc35e850707a1 0x27ee1bb858e8a0f 0x136a4fec2330b1d 0x188433b49ff8232)) (q (w 0x280600086788cef 0x2742501c8930725 0x18843454a05898e 0x281e08884c10d17) (w 0x19ce2e8867308fd 0xe4c24d894d0c85 0xd4c1618281089a 0x12fc25e88669413))) (q (q (w 0x207e40f84e6897f 0x25a505c4b509cd 0x14c44b44a0d8342 0x2846298858a941f) (w 0x141e1f8806f0a0d 0x98c509c5c309d9 0x284e5098260942b 0x193250bc1a70b21)) (q (w 0x11bc27b4a1991e6 0x287617984a89437 0x9e24c4c2c31311 0x1644210c41f0842) (w 0x28862de868c943f 0x254c1bdc37906f5 0x289625a857a9447 0x240a260c6890981)))) (q (q (q (w 0xab427b4a278a96 0xadc27c4a298562 0x26fc2b142b789f6 0xbd416f49bf8aba) (w 0x162c1bb89529457 0x28be0d8817c945b 0x142c284805106ad 0x132416984a880a3)) (q (w 0x13b417784c286af 0x126a261c47109ce 0x19e2173c2ef05ce 0x212421e4a318b7a) (w 0x289251ac57f1467 0xb6c1ee4a258a3a 0x81411880fe946f 0x28ee11582029473))) (q (q (w 0x13da51eca1b08b9 0x24c41014a3f861e 0x210a521c2051483 0x98a522c2b50572) (w 0x3e41014a478c1a 0x83c47f884c9493 0x293625984fe9497 0x15fa527c2810725)) (q (w 0x15c41c4a518ab2 0x80a529c3671073 0x278252ac22701e6 0xf7252bc273090e) (w 0xd9c0038a5985be 0x121c22a4a5b87b6 0x2976263884313a2 0x297e403869504bd))))) (q (q (q (q (w 0x1046208840d04f1 0x12a425882fb13fd 0x173c2ef80ea93ff 0x171441340eb820e) (w 0x17164248580820f 0x177e1fd8213087e 0x2072424c4d10b15 0xf6c1ee834b057a)) (q (w 0x298626484a8903b 0x298e1dc83b304f1 0x1fa61bc82f70fd1 0x2132532c20f04bd) (w 0xb4c4d04a67841e 0x14cc116858e9343 0x1b34479850894d3 0x29b6485800894d7))) (q (q (w 0x16420d3c1a70a75 0x14cc04b4a6f8482 0x29ce08a816694e3 0x25a53ac96d1085) (w 0xc3c27e4a7782fe 0x293e1a98a4e94f3 0x57c27f46d18da2 0xbec17a83d894f7)) (q (w 0x29f617b827887b3 0x1632505c31d1415 0x13444e34a7f89a6 0xd7444a8a8184f2) (w 0x2a0e113826c86bb 0x141a542c2bd0d1d 0x2a141e745078426 0x2a1631e885b0726)))) (q (q (q (w 0x26ea4ffc9ff07b9 0xa22543c30d055e 0x44cf862b04de 0xf44006801f0092) (w 0x18ae1ca8393079e 0x267e44f85bf0599 0x142428781950a55 0x2a26267858c832b)) (q (w 0x20661be83771031 0x9e2507ca0f04f1 0x10fa508c8951422 0x7c4cf4a8b8656) (w 0x2a3616a89fe933f 0x142a547c65f09d5 0xa22548c52502e2 0xa261ca8393001a))) (q (q (w 0x133613c84cd12a5 0x2982315c3530c55 0xb541ee4a6185a2 0x1ad635a843c9527) (w 0x9c40078627050d 0x8ec42a462788be 0x2a5613a842290ab 0x2a5e0a3814b0b79)) (q (w 0x27623c809d08bd 0x272a23cc3531509 0xd941f049cb8c42 0x2a1617a84f686cb) (w 0x2782499c32f1265 0x2a6613c83330916 0x9e24e4c2731391 0xdee2638a4506f6)))))) (q (q (q (q (q (w 0x1aea149c9dd0525 0x2a144f046bb85ea 0x1aee35d89029537 0x81254ec4891329) (w 0x216c3154a9f8312 0x18ae21e86570c7a 0x1102550c6210d55 0xd7c1ed4aa38752)) (q (w 0x2a9e07484a0954b 0x2aa613b84d112a5 0x135a05ac0cb0169 0x139413140cb84ee) (w 0x1fcc30684410ac6 0x209c3668803109e 0x25ec32f84ec9557 0xd4c1ca4aad8656))) (q (q (w 0x2ac61a98392955f 0xe62559c51d1119 0x7da31fc3cf0c7e 0x9cc1e04ab58c0a) (w 0x133643684cc956f 0x9cc1578a4513bd 0x5f42f886229573 0xb0c35786a69577)) (q (w 0x2af631c86828d5f 0x13da55fc15d1325 0x77a560c27905f6 0xdcc1ed4ac389a6) (w 0xd9a563c279158b 0x16e43554ac980ae 0x2b3620385e69597 0x13442c5856f09ed)))) (q (q (q (w 0x2b4608e858c959f 0xfec2e2c5c50879 0x2b56112809695a7 0x2a3e1958a8f12f5) (w 0x1fe256bc3fb1469 0x6b40be47f988e2 0x113c284850b06a2 0x16f42dd86670bde)) (q (w 0x84c23e847b097e 0x15744008221043e 0x15fc512857b0ac2 0x195c36485990a3a) (w 0x196c3f986591132 0x6b603783d082fb 0x160210fc0f70409 0x3e410242218426))) (q (q (w 0x170e2e1880486a3 0x17be0e9821704bd 0x199e09c813d0b75 0x23a56cc2ed0989) (w 0x81256dc139027a 0x2d256ec203033a 0x4d205ac0130262 0xfac40d4adf82b2)) (q (w 0x119e233813495c3 0x8d611a8239012d 0x157211cc0f70405 0x6742c74ae38a3a) (w 0x1ade1bc86b695cb 0x2b12573c1010269 0xc7c4be4ac586f2 0x10f442e83ce95d3))))) (q (q (q (q (w 0x26e45274aeb87d6 0x6140ff49b98502 0x12ac17a82dc95db 0x230c1804aef8962) (w 0xefc13a83c295e3 0xf0e55089be877f 0x8024dfc15b11c1 0x4742c841898312)) (q (w 0x33c05c4af38236 0x2bde056813495eb 0x13ea56ac22715a9 0xa3413c4af98236) (w 0xddc29c4afb90e2 0x204451e45138a26 0x2bf644a83da947b 0x22ce19588b30cf9))) (q (q (w 0x237257fc38f0a11 0x4a2580c09102a2 0x265c3e24b038bda 0x2c1e1788342960b) (w 0x46c584c19d048d 0xf741ba8a7c9617 0x46404b4a7d87c2 0x2c3e07a8a42961b)) (q (w 0x170e0a685c314cd 0x1b9a208c4110119 0x50409f87bf0672 0x814112818a9623) (w 0x26bc2544b138406 0x16d424f49af8962 0x28c04d8936962b 0x201432f84428137)))) (q (q (q (w 0x163417d84228147 0x113428444438b1e 0x2c660a186dc962f 0x117a58dc1770a19) (w 0xe342864b1d88de 0x2c862f68124963f 0x2a0a591c177036d 0xaf42504a8382ba)) (q (w 0x2c9e08f84da964b 0x98243fc0e510fd 0x1f72594c13f041e 0x1bb43a087d110fe) (w 0xd9c1f0487f8ede 0x2cb620983dc9657 0xf7251cca390401 0x2cbe1f0836706ea))) (q (q (w 0x248c2be4b3185ae 0x2cce05087ba9247 0x9d420589fb15f9 0x5bc10881f293f7) (w 0x13542c8416f849e 0x1ed428e87b889ab 0x2cde146886c966b 0x37c01484b90225)) (q (w 0x11343d840298432 0x866158829a8227 0x142a14dc4b50af9 0x122c27b4b39889a) (w 0x12ac17a84b09677 0x2cfe1408302967b 0x13b25a0c31d0dc1 0x17a40964b438642))))))))) (q (q (q (q (q (q (q (q (w 0x1ff4399874a8bd3 0x1ff605088908e67 0x1d4a448c6750ef5 0x94c37c4b339666) (w 0x2d1e5788440968b 0x1c9a5a4c5ad063a 0x1c825a5c7dd1362 0x10141ee4b4d843a)) (q (w 0xfa43884b4f85a6 0x12aa5a9c70316a3 0xcac36a4b558996 0x269e2d689a696af) (w 0x2cf42558b270405 0x258e4b185d2964f 0xd4c40d4b59841e 0x2d6e07682029037))) (q (q (w 0x8741f882650cf9 0x1fae3f5855e84cb 0x23aa5aec0ed012d 0x1ad42b04b5f806a) (w 0x4c01f80b68d6b 0x2d8e1d4877896c3 0x27325b2c05707c1 0x166c2cc831f0586)) (q (w 0x20ae4158760939b 0x704255811f03fd 0x1de25b3c0f3127e 0x151c5b4c77f0502) (w 0x24fc5774b6b8a8a 0x2dbe0d081fe96db 0x33606880cd0269 0x14e25b8c2310405)))) (q (q (q (w 0x280c18143c5878a 0x27361f589cc9407 0x12aa5b9c4d31601 0x2dba5bac0ef099e) (w 0xf1429b4b6f8336 0xc7c1958794878b 0xfa41f5872c8a6f 0x2de60ec809696ef)) (q (w 0x16644bd8b410881 0x94437b4b418b36 0x1cc6398882a96f7 0x2312415c96d09f9) (w 0x23162cd8599063e 0x20b43b0824f0e95 0x1da41f58716905b 0x2dfe12786f896fb))) (q (q (w 0xc025c0c6fb0a9e 0x131c27c4b839182 0x2e1e16182fe970b 0x1b525c4c54103cd) (w 0x2e2e2a78b89010a 0xec0048363120d 0x2e22483c0f701ea 0x8041348b898a9e)) (q (w 0x1f044e68796971b 0xc025c7c7b50e52 0x1c0c16184a1157a 0x2e4637f859b063e) (w 0xc3c19084fd0f7d 0x128434186390602 0x2e443c787ad0586 0x2e3e5c7859b089a))))) (q (q (q (q (w 0x1e4439189cd0f75 0x1c242a58b8f0f5e 0x79c0f4808901ae 0x3dc06d8b8b0a82) (w 0x4bc01f8b81120e 0x24845c68835030e 0x2e0407a803b0012 0x2e2c0408b889717)) (q (w 0x2e2413482029717 0x1bf25c0cb811716 0x2e2e37b8b89849a 0x62c1004b8d9702) (w 0x15042a781ea971f 0x2e3e4908b8e9723 0x1bda5c9c1db16f1 0x2e4c5c08b95968a))) (q (q (w 0x1d4a5c0cb8d1722 0x1ee25c6c73b04a6 0x2dde5bb871f07f6 0x1f4a5c8c5c10f2d) (w 0x14743774b938a3a 0x166435a4b978de6 0x62c10246b58b36 0x2e6e296858c9733)) (q (w 0x1b6a5cec44d0ea9 0x1c3a5cfc6d904a6 0xbec26b4ba19066 0x2e9614088c49747) (w 0x1e0a5d3c0f715dd 0x2ddc4734ba98642 0x16345d1858e91cf 0x4d407b88fa9747)))) (q (q (q (w 0x5540a880969757 0x21b444a8422975b 0x2ebe1be842105ee 0xd225d8c0ef16a9) (w 0xd0a1a3c34704e6 0x34427c434984ee 0x2ed618e843e9767 0x24406680230201)) (q (w 0x2ede23884e8819b 0x224c17f4bb98282 0x8cc10142ff8726 0x64c0258a2e9777) (w 0x28be115826c8327 0x2ef613a896d14ad 0x285e2638a171109 0x2ebe2c68baf0b21))) (q (q (w 0xc025dfc48509f1 0x10bc16188270c72 0x14cc116858c9783 0x2f160f08a2e9787) (w 0x16325e3c96d0891 0x13bc2c54bc9898e 0x2f36299858a9797 0x9e25e7c2c307a5)) (q (w 0x2bfc22e4bd18682 0x168425a881e95ff 0x2f4e072849c903f 0x1df22f5c5eb0255) (w 0x1672431c97910c6 0x1cea409c44d1026 0x222437c48e591ca 0x2f56044870492f3)))))) (q (q (q (q (q (w 0x25e437e870f0752 0x6b25ebc24f0492 0x22fc5eb4bd986a6 0xea438248bf849e) (w 0x143a5edc70f17af 0xd121c7c45d071e 0x2ea25eec27504ee 0x92437e4ba989f6)) (q (w 0x2f865ed870097bf 0x117a5f1c2c30fad 0x8c09a49f993f2 0x153c5b1878697cb) (w 0x123447d4b638a86 0x2fa6099820497cf 0xf6c4734beb830e 0x14d413c4bed87c6))) (q (q (w 0x182e08e860a8a6b 0x1c025f7c24b0df1 0x14bc4e74bd797ae 0x299e2d28a66939f) (w 0x2cea402c5a11009 0x167c3034bf18666 0x19f62d0867c8c0f 0x1a9a557c42d155d)) (q (w 0x10bc52746a7885e 0x2ae615a8ab8949f 0x2ed22f7c59f0bdd 0x169c5dc4bb58b5a) (w 0x282e2d68a0a9773 0x2ca2368c42f0da1 0x16bc2e14b29849a 0x2f9e0488be68b87)))) (q (q (q (w 0x261240ac5a71029 0x10bc34b49858b3e 0x26ce13989b28d2f 0x2a3a42cc5a510b1) (w 0x10b431f4a8f8b5a 0x2fce2d18ad68c7f 0x292a40bc24d102d 0x9245ac4a4b8492)) (q (w 0x22ce2d688b296b3 0x992051c5a10145 0x10c417f42658b5e 0x1fd62d587f485ff) (w 0x191a315c4270c55 0x10b455846478b5a 0x2ed62158bb49563 0x2d22512c5a71449))) (q (q (w 0x16945944b498856 0x2c3e0038b0e9653 0x177a4c4c42f1311 0x9cc52e45df8b46) (w 0x26e621889b894bb 0x292a357c4310d5d 0x16945ac4a4b8b4a 0x9960a6826496b3)) (q (w 0x11e2504c4311411 0x169c2614479885a 0x2fd610686c68987 0x10a4140831f0605) (w 0x145628a895097ef 0xf6a42cc21d10b1 0x223c122495187c6 0x13ec049827705ee))))) (q (q (q (q (w 0x237458085cd056e 0x1664037881a911f 0x113422f481b917e 0x12de25b886697f3) (w 0x10f25fdc1eb04d9 0x1d1c35c83fb109e 0x25c3a284d30ac6 0x7240ed81dd03b2)) (q (w 0x22fc128859b0b32 0x166456946b996fe 0x271424d47458b36 0x166421e86570cf6) (w 0x1cf422688bf0b36 0x3c05349c584a2 0x19fc336845f08ba 0x17744dd82bd0936))) (q (q (w 0x11344e283f504e2 0x15242a7873d0e86 0x153439f80bd091e 0x1d143a384c710aa) (w 0x1cd435c826d040e 0x1c4c18f83250652 0x93c45f86d90e76 0x13f4237808116fe)) (q (w 0x21404484fb0966 0x2b9a138c30f04a2 0x1ae605585dd806a 0x27160ec823704d9) (w 0x134c26386b9012e 0x1e6c18f86f295a7 0x1b5c18f871a95cf 0x2ff4109874497fb)))) (q (q (q (w 0x4025ffc8bf15ce 0x150c2494c018232 0x1474491855c9807 0x16642a487c110d6) (w 0x11bc5bf824f117e 0x1c8410987c50966 0x2b4c01f8bff0f8a 0x13f427d84b304e2)) (q (w 0x7b404280890102 0x3002138c30f16fe 0x9b2491c13517ca 0x300604b8bff83b2) (w 0x9b4249811f123d 0x1de248fc1c30a86 0x15242a787851412 0x30165bf8249117e))) (q (q (w 0x1dec603c84107b9 0x15d43c082df180a 0x301621982490eee 0x30140f680350e61) (w 0x1dfc01f84b309a2 0xc3c27d89230166 0x9c40f6873116fe 0xbc36f4c058492)) (q (w 0x1df4605c31f1813 0x92401f8777180a 0x30160f682710e62 0x2ac601c0b31805) (w 0x30365bf81ed0e62 0x84c22689f90c0d 0xf8c2a487190f0a 0x122c5e387870106))))))) (q (q (q (q (q (q (w 0x1df460682750572 0x1dfc01786df063e 0x248c3bb80990166 0x13f427d846f007e) (w 0x7b4398830f16fe 0x92460287890f02 0x302c3bb49f984e2 0x84c2004c05807e)) (q (w 0x293c2be857b069a 0x1acc31e88990726 0x1474140855d0d62 0xc6c3bf87850ef2) (w 0x15342a4854f062a 0x166c2cc802f0dbe 0x1ddc2598b7f117e 0x13ec2638789007e))) (q (q (w 0x27e40f68731061e 0x118218ac2710492 0x301418a434d8502 0x1e1c23781ed0e62) (w 0x29e42a1824904e2 0x2304181427196fe 0xa0428e855d0d62 0x153c3bf87850ef2)) (q (w 0x150c3c3854d0a92 0xfc26387770f12 0x166427e84fb08de 0x2dfc12488bf0b36) (w 0xc560f6873104e2 0x23202dc05b00b1 0x16402e802f1056 0x237404b84ef00b6)))) (q (q (q (w 0x153418a80ab038a 0x7b4398893f1762 0x173202dcb7f0a86 0xf841ed84a5088a) (w 0x1904527877b06ae 0x1ddc14083030c6a 0x16c09a803f005e 0x1cc413888bf0b36)) (q (w 0x1dfc49f831503da 0x1de42a487850a9a 0x16e1248b7f0a9e 0xfc3bb82811405) (w 0x1de402d805d8696 0x166c2a6854f0efe 0x1cc41388249117e 0x17202dcb7f03da))) (q (q (w 0x7b439888bf0b36 0x153c3bc854d0efe 0x26e202ec24916fe 0x24143bd83158586) (w 0x1743c0803f0eee 0x153c3bf87850ef2 0x9c445f854d0a92 0x2dfc00381ed0e62)) (q (w 0x1cc45af824900b6 0x177c3d5405b83da 0x1e6a02ec71d0f3e 0x2304180871b0bbe) (w 0x166c2cc84410cae 0xa0417f4401917e 0xd2c20088810f76 0x12c415e800900b2))))) (q (q (q (q (w 0xec01f88bf04a2 0x2dfc49f854d006a 0x16448f88fa80b3 0x4cc46e84b300ba) (w 0x153c0e3854d0a86 0x20411b819d034a 0x2540ec826d0112 0x16c1388b7f0b36)) (q (w 0x13e415b8c0280b3 0x2dfc08b811f026a 0x2c0202ec059012e 0xa043e742718a9a) (w 0x70c49144018f36 0x9b40ee82710996 0x7b402c809700ba 0x223a02cc05b16fe))) (q (q (w 0x2b4c2a685490a86 0x9b40448081048a 0x164049809103b6 0x2dfc0f6803f005e) (w 0x2da02ccb7b00b6 0x2b5a02dc0930a9a 0x19f202ec59b0b32 0x206a0e1c6591132)) (q (w 0x14dc376427187d6 0x166c2cc84411682 0x1ace2a18b7e8bbf 0x117240dc54d16fd) (w 0x2004447c3930a06 0x18d43f986410cda 0x1e7c19082810606 0x1b9c44087c30f82)))) (q (q (q (w 0x22fc128859b0fda 0x17442fe81d68c6b 0x13b40cc80c5021e 0x11c4400856309ce) (w 0x93c12488bf0b32 0x2e943d441d78656 0x75e45f81d70f32 0x1b8c140831d0605)) (q (w 0x238c3f981d70dc2 0x195c32e865b1182 0x22fc2cd86350bbe 0x1eba0ebc6b300b2) (w 0x2d2413882bd07c2 0x1e443d087bb0e46 0x75e45f81d70f96 0x1e943e48ba50f7d))) (q (q (w 0x75c2e8c6ed0f2a 0x71c0ce818d00ae 0xbc01f80890102 0x152440d8059117e) (w 0x2f7c1368b7f0a9e 0x2e9437841d783da 0x20343cc87a90bfb 0x18d42ef865b0fe6)) (q (w 0x16445f85990112 0x1f3a2efcbdf0d66 0x147431ac3dd112a 0x9c43ff82bd0f5e) (w 0x1eec391832b1692 0x1ba43e587910f42 0x166c2cc85df0f9a 0x20404486b3117e)))))) (q (q (q (q (q (w 0xefc15d85d117be 0x5c14e8089068e 0x1244017803b007e 0x153c0eb81c903b6) (w 0x1645bf88bf0a92 0x75e40d8bdf0d66 0x17463e784710fc5 0x166c3ca8b3f0f49)) (q (w 0x1b9c19088808bbf 0x2f7c042808904a2 0x206e1f586e4901b 0xc74195803f0dc1) (w 0x247e5ef8085101a 0x1efc376803f0a6d 0x2140448059123e 0x153c2ef491f97be))) (q (q (w 0x75c05987c9007e 0x110432b88c116fe 0x1645ef80890f7e 0x247c2cd8599117e) (w 0x27e601a80089247 0x236437488c50f21 0x166422086570cd2 0x14745f948d98b36)) (q (w 0x280e45f859b0426 0x1ebc18082bd0c6a 0x23043c887cb04e2 0x166445f84410cae) (w 0x22542c546358b36 0x9c4501878d0f36 0x146c27387970966 0x18d440084710502)))) (q (q (q (w 0x1fcc32e88e311b2 0x166445f84410cb6 0x17f43cc42718b36 0xa7415d82710f9a) (w 0x5c02c8491068e 0x1c141df80ab010a 0x248c01f80b10a9e 0x2dfc0598bdf0112)) (q (w 0x22fc35981d70132 0x1c045bf8549123e 0x20437a8b7f0a9e 0xd14224405997be) (w 0x2c613a827706ea 0x16612880590ded 0x12ac254802701f5 0x3ee133858c8167))) (q (q (w 0x71a0ebca310901 0x92460441818302 0xfc5bd425196f6 0xc7412881570dc2) (w 0x9465bd80590656 0x99e37383210f1d 0x1c8a128c2511019 0x153423887cb1406)) (q (w 0x1eda138cb7f0a92 0x148c02e429d951a 0x11d42398213097e 0x9c43e687df0e56) (w 0x13ac259858d0ba2 0x110432e88e309da 0x4dc45f859b0b32 0x15242a6825100b2))))) (q (q (q (q (w 0x223a138cb7f0a86 0x157401f878f0502 0x1a4c31e86690fe6 0x1f043cf84ed0d22) (w 0x9c43f6886b0f76 0x22fc2cd859904d6 0x15341288137049e 0x2dfc2a785430a92)) (q (w 0x136a127cb7b00b2 0x93a138c4ab167a 0x1f7a127c0810322 0x93a1a3c7cb08e2) (w 0x11043be424f8112 0x13b434c884f010e 0x1dfc3c3816b08e2 0x16640498095049e))) (q (q (w 0x4dc12488bf0b36 0x153412884dd00b2 0x21020b5cb7f0a86 0x163a127c3e317b2) (w 0x93c57984818486 0x147404187890e32 0x1fcc22088010efa 0x1a64349885b109e)) (q (w 0x1de423884ed0d22 0x16643bf87850f0e 0x92445f81ed0b36 0x15341288059026e) (w 0x2dfc2a785430a92 0x5ac5bd8059113a 0x1dfc3fc878682d7 0x4dc12488bf0b32)))) (q (q (q (w 0x150c2a6825100b2 0x4c40e3424f96fe 0x146c127889d033e 0x2dfc02c8b7b02d6) (w 0x22fc2cc88828263 0x5ae1288059026e 0x5aa127c9830efd 0x4c412781c908e2)) (q (w 0x2dfc02c8b7b0a9a 0x53c5bc416b8492 0x4c4068816b0f0e 0x1645bf82490a86) (w 0x12d4547413196f6 0x1e9c28e87aa82d7 0x93e16184a08493 0x1645bd88b117bd))) (q (q (w 0xe7418640598262 0x3be07781348263 0x12a2128c0590df5 0x71a1cec4fb060e) (w 0x58c4ae4491816e 0x136e2698590897f 0x148e26983c514fd 0x1e5a2fec8df012d)) (q (w 0x1f6231ac6ef0642 0x1eda334c7dd0a3a 0x1822349c72b07e2 0x1840d446098baa) (w 0x7840a9826c80c3 0x1a66238855e83c3 0x2a2a359cb650401 0x29da3fcc59b0b32)))))))) (q (q (q (q (q (q (q (w 0x20361028203045e 0x163242dca970c45 0x16643f54883878a 0x220c06585388fd7) (w 0x47444140cb9746 0xaf41f0488f8196 0x167c3608606913b 0x22c60a98af68d83)) (q (w 0x5dc0dc48bf81ee 0x237e116820091b3 0x289448fc5450e19 0x257604486fc9247) (w 0x1a24c1c069043a 0x98437e4a038112 0x166c2cf89831406 0x50c04386d49307))) (q (q (w 0x248c36286171306 0x1c02362c06907c6 0x1b1431449238a96 0x25d444382928d8b) (w 0x1bd4204841b082e 0xa4e03487090d8a 0x1a42f1854b12e9 0xa4c29f870e882f)) (q (w 0xa344bf8bbd0e16 0x101420382790e22 0x105c2a589750806 0x87445e428d80d2) (w 0x1be40a186fd0142 0x2a642a1870b0112 0x1c44034859b0b2e 0xc436a803f0dee)))) (q (q (q (w 0x1e454f85508527 0x205c06d80e50df6 0x22437e821d027e 0x1bdc00486d50526) (w 0x165c01f803d0062 0x1c24388870700d2 0x1bd414682d505ae 0x101c20284030812)) (q (w 0x12d4384429380d2 0x12cc27b84af0e16 0x36c30788990b02 0x87409f881704c2) (w 0xc436a80890dfa 0xfc18686f70562 0x166c2cb83e30526 0x100c13c84090dea))) (q (q (w 0x1a42038711080a 0xa2c495830c8527 0x101420182790526 0x216437a429380d2) (w 0x1bf4041851d1146 0x25e42a380890e1a 0x102638780690b36 0x25e42a088a311e1)) (q (w 0x1b5437e803f0dee 0x25bc4ba80870112 0xa3438380690526 0x8740a68a12851b) (w 0x1c32149c59b0b2e 0x106e28e84178a8e 0xa3603484450519 0x1c4438085410811))))) (q (q (q (q (w 0x1bfc4b58431080e 0xa361f18069051a 0xd0a162c2c50b1d 0x102627c84fd09a2) (w 0x1b163c880a10e99 0x10ea42cc16304d9 0x25a21dc2c315e2 0x20c2030c18f00c2)) (q (w 0x4aa0c7c0e5162a 0x16d6050849b0b6a 0x1dc43a4876b089a 0xf8438482bd031e) (w 0x15633281a900aa 0x1dac22682530b69 0x63a0d4c7710e92 0xaf40d4818f80b2))) (q (q (w 0x15402b83e10e12 0xde437b8061012e 0x1c0138b2a80ab 0x108c02a820301fe) (w 0x24942c7808106f2 0x14fc29e85410a86 0x131c26884f10ae6 0x2164456858d0966)) (q (w 0x156136815d026e 0x186285869f0249 0x57442c8a7100a9 0x6a642a805584da) (w 0x6406c803f0175 0x111c04280050812 0x13f42c2857311c2 0x12342a1853f09f2)))) (q (q (q (w 0x660d4816300aa 0x1dac3b383150ec9 0x245205dc76d0ee2 0x238420440198032) (w 0xfac21d43158ae6 0x1c5c3b487670ec6 0x1eb2204c0690eda 0x265221dc78f0586)) (q (w 0x15400c83150b0a 0x2140d4848d02c6 0x161422385728033 0x123400c84f909fa) (w 0x6602a81a902c6 0x3ec27c40559586 0x642b6856900aa 0x2f4c4ac81b68033))) (q (q (w 0x5dc129844d0142 0xba41b5867680ab 0x142c15280c70906 0x117c23184a10a1e) (w 0x11340728055024a 0x17e44a6881110ea 0x5dc0db85f5071a 0x163202ac2530142)) (q (w 0x36c09a40fb8456 0x3943ab41a98132 0x16a408343158e92 0x16d62d4880a8adb) (w 0x174a2fac0591645 0x2843e645f99642 0xc7c20446658eba 0x102636e84330ec6)))))) (q (q (q (q (q (w 0x19de02c85a10b39 0x982330c0590cc1 0x5d40de469f8282 0x218c29988ce82eb) (w 0x218e1a98b1a90b3 0xc0414082c30f8d 0x1f9c3c148bd8606 0x2843e3492b8c76)) (q (w 0x256609588310eae 0x260e2d785ab0fb5 0xf4a4cac1d113cd 0x43c2be49e7956a) (w 0x28961f986209427 0x1ab24f1c21713c5 0xfcc3114a71952e 0x29c429343f387ee))) (q (q (w 0xeb44d54a718332 0x28961fb8a249357 0x2a2545c0c903ad 0x28422f4ab58016) (w 0x2b4e06d8b249587 0x10fa56bc94d0939 0x29444044af187d2 0x16f41f988030d7e)) (q (w 0x195c2f7825f1356 0x2946401860d1006 0xf72579cbe11011 0x1302569c20515a6) (w 0x24cc27d44c18b9e 0x2a664d98a988b9f 0x2d0a47cc46f11f1 0xc7c0834af7829a)))) (q (q (q (w 0xf4a580c71d07f6 0x26ca24cc5810932 0x28940474b15865a 0x1016202886e9637) (w 0x21be2d0832b15e1 0x2e12578c2ad09f9 0xc8c42d4b218912 0x2c8e15b889490b7)) (q (w 0x200a592c01315e9 0xdac2954b2b80b2 0x2d262ed85ba9683 0x25525b2c48b1055) (w 0x2e14066495580b2 0xa942414b7981ae 0x9e25bdc45f08c6 0x2dfe27d88e105f6))) (q (q (w 0x258a5d2c3e90afd 0x24ca4b1c05901ca 0x2d042874bbd8a62 0x1ab42278b418a16) (w 0x2f662dd85bd0bae 0x163a06ec0dd0249 0x131c27d452f8a5e 0x2dfe1bc8b7e97bf)) (q (w 0x2b6a601c33509f9 0x4742574c05944a 0xcf45e84c09822a 0x302e07281f297a3) (w 0x2de2606c1a10b19 0x68c6064b7982aa 0x143a606c0970347 0xadc5d74c0f889a))))) (q (q (q (q (w 0x81c2ca4c1189f6 0xf8c4044c1387c6 0x305e1a08964982b 0x157c2b1836f0a51) (w 0x14a651084c486df 0x2d02510c2e90989 0x305c50f4c198d5a 0x26b44ab84a0943f)) (q (w 0xbac3694c1b889a 0x5045254c1d86e2 0x30862478278983f 0x1cb6394851d0e59) (w 0x16ca448c8910f11 0x4fc3014c2386a6 0xea418f8798984b 0x91a613c43d087e))) (q (q (w 0x30a61008205022e 0x30ae14088130fa9 0x30b60e7814904c5 0x1f72111c6090445) (w 0xa0443946098656 0x47c08d8bbe985f 0x10f41d486f09863 0x2ff45514c27984e)) (q (w 0x2b9c5514c338e56 0x309c61983fb0fc6 0x1b8418e86ec9547 0xc7c37445378a6e) (w 0x30ce1958106984f 0x1fe61fd817d0ff1 0x1e3261ac5a10f7d 0x228c37c4c37863e)))) (q (q (q (w 0x30ee45186fc9873 0x1b1a61ec31f0dc9 0xa044094c3f8282 0x8c426d4c418142) (w 0x1bc40e886da89b7 0x310e130825f027e 0x28aa53cc46f14f1 0x1f32515c027094a)) (q (w 0x1cf2615c7df1856 0x1ce439a8743149e 0x2ed432f89a68e73 0x1bcc1f486e48cbf) (w 0x1a1e0818686934f 0x188a622c62115b5 0x16f21fac3f907ea 0x16c43bc4215842a))) (q (q (w 0x74c6224c478f3e 0x2842f58b3e988b 0x31264608bf68bd7 0x312e3938bdf0e49) (w 0x15ec2bf82ed140d 0x23d647a87d48af7 0xb32503c2e5133d 0xaa44e5401f803e)) (q (w 0x16ac0a08994859b 0x30fe2d78c3e9397 0x1f32330c1770cc1 0x2841a64c4d97ee) (w 0x7441d48562869b 0x6141004c4f8b62 0x1e641d48ae2830b 0x7443cc4ae38f2e))))))) (q (q (q (q (q (q (w 0x104c2c84c518e9a 0x2fd62d88bf498a7 0x315627c811f11f5 0x315e3eb83e90f61) (w 0x16e603880730b71 0x1c6262cc34b07bd 0x13444ed4c5b87d6 0x317e06a884a98bb)) (q (w 0x2fe2615cc2b0f31 0x264c0654c618142 0x8ec29149938456 0x1b8c58087aa98c7) (w 0x1dac5fb86dc9603 0x1dbc34c877298cb 0x3943ea46998ed6 0x168c3ee4c678ee6))) (q (q (w 0x3943e84c698b5a 0x2c043c54c6b8ede 0x24c04a81689603 0x2c6658c876e98db) (w 0x2f4a637c7ed1685 0x31ce3918c71889a 0x202a63ac15d04d9 0x131c54e4c778656)) (q (w 0x31e618f86d4953b 0x31f621f8c7b8dfe 0x1bd263fc5371015 0x1caa640c71107f6) (w 0xfec3cd4c8387f6 0xfa45734c858e36 0x31f2643c441087a 0x320c3f14b5196a2)))) (q (q (q (w 0x1bfc18e870a9907 0x322e4738af29913 0x1bc43ed88b30fa9 0x1f6c05187d49167) (w 0x1ecc0be87b48147 0x5f63db871f0f72 0x31363788c4d0f51 0x1eac3d482490afd)) (q (w 0x1ecc0a1816a991b 0x15d41f489a718ae 0xf0e1b883c282d7 0x2ca631c09518c5) (w 0x318c22a8c8f898e 0x27ec5644c918a9a 0x2b2620983db0402 0x1c0a649c31d1015))) (q (q (w 0x5ac3044b5196a2 0x5ae220843d134e 0x18263ee89850fb1 0x10f4220831d1909) (w 0x1cb41fd85d0992b 0x1b343f988070ac6 0x1cb44008722992f 0x1dd407287d69933)) (q (w 0x320c64b86089937 0x22c3784c97887a 0x202c404831f1906 0x2e5c4004c9d8f32) (w 0x327e378880f0dda 0x1ca41fd81c30879 0x2e0a0e1c7e10fa6 0x12c25c1c657063e))))) (q (q (q (q (w 0x8ec63a4ca181f2 0x244e401891298eb 0x2e8a4a2c2371289 0x8ec5444ad195a2) (w 0x328e23889129513 0x163c29c837707b5 0x133c1e28a88994b 0x2df43b344cf8476)) (q (w 0x2df624488fa9513 0xf0a653c09102c6 0x20543588323064e 0x11c440185b51012) (w 0x47608e81688787 0x1f6c6418c330de1 0x1a76238869c82d3 0x2ce2619c2d5135d))) (q (q (w 0x32a63ec87d10cd2 0xa6a5c9c4b51725 0x1f3c3e587c70a3a 0xcac402429b8f92) (w 0x32b62a4870c9957 0x2072657c1431559 0x32545a54cb1889a 0x1c2264ac8030cae)) (q (w 0x2a8c5804cb3889a 0x2fca580c8030cae 0x1c8c3d0851d0752 0xf825f9c7cf0f96) (w 0x195a2ffc3dd0bfe 0x1bcc551879b1892 0x32d616a85fe9893 0x27fa65bcc490f9d)))) (q (q (q (w 0x10cc64549ff85a6 0x30ce01b8c329973 0x11540908cb91602 0x153c2a1808104a2) (w 0x2ff2580c5490a9a 0x31f265dcae707f6 0x32f640186571902 0x1f5c3e78c1b0fc1)) (q (w 0xf741fd82bd1936 0x2784237855d0e5a 0xf8c641830f1366 0x32e4404880b0d62) (w 0x10cc5f08803197a 0x153c2a1808104a2 0x27862a4854d1602 0x2c0636b832b0e4d))) (q (q (w 0x306e3b28c650ec5 0x319640589b11601 0x31de3798c770fb9 0x1a7436a4c6598ca) (w 0x5a4383870b11c6 0x27842a685430b3a 0x32bc3ee41698102 0x9440b449e18de6)) (q (w 0x1f742e889e082d3 0x326e28e881493c3 0x9e20b4c08502d1 0x266c2b14caf8702) (w 0x202c3588c83061e 0x24aa4cdc8031012 0x1640fa492b8242 0x7de02c81f683eb)))))) (q (q (q (q (q (w 0x1af20f9c05903e5 0x16441846bd80b2 0x2cfe2188b3e9063 0x2bda5c3c42f170d) (w 0x646314af78b5e 0x133e04a84ce98c7 0x2eda215c42b1355 0x109c43749ab8b4e)) (q (w 0x21be12688ee884f 0x1a72477c24b1859 0x254291469d8b4e 0x2c61b980b08a47) (w 0x2d924f3c05913cd 0x9346124b6584ea 0x1ff612987fc976f 0x7e24e5c2531395))) (q (q (w 0x16a43ff41f980b2 0x256602c89588fff 0x22f2556c5ad1559 0x92c4ca442d885a) (w 0x10c62188c40932b 0x141a564c2331591 0x10a4551450780b2 0x236602c88d88853)) (q (w 0x2e92215c5a90855 0x10bc5e74aa38b46 0x2f3e02c8c0a974b 0x26525dbc5ab176d) (w 0x16844b049958b56 0x10c6129843092c3 0x27fa2f5c2530bd5 0x58c53b49ff86ae)))) (q (q (q (w 0x32ec5a38c849817 0xf8c1ee82bd05aa 0x9b46058200968f 0x160465b4c0b9506) (w 0x31343cc4c25991a 0x2b8e571879a985b 0x922620c31f0601 0x15745cb8c4115c6)) (q (w 0x11bc25882bd185a 0x25c0e380d903f6 0x32d402080110026 0x1804605826b044a) (w 0x153422a89ff1506 0x196c3f986571182 0x2040428b47087a 0x5a42a4854317c2))) (q (q (w 0x10f2008c4330242 0x2b8a5a3c4411976 0x15741248b9717ee 0x31360128b2e95c7) (w 0xd9c13b84d90b99 0x3134004803d120a 0x80c102826b030e 0x10cc2a4801113ca)) (q (w 0x5a454180850242 0x276400981c68023 0x1c42577caef0082 0x33c27c84b30b02) (w 0x2404b8187038e 0x4843008aef007a 0x10f432c889908aa 0x2bbe103843311ce))))) (q (q (q (q (w 0xc3c3da88bd0f2d 0x11bc27f857f0a3a 0x2fcc57184b31892 0x195c4608c2d184a) (w 0x2264646865b0fe6 0x10cc473843d0cb2 0x27941028187122a 0x81c135822515de)) (q (w 0x2a0c042854d1816 0x150c5f080810022 0x10cc09081690a92 0xd2613a83488023) (w 0x9a40b481c10401 0x462a78011117b 0x1e543c88b911001 0x13ac2ef87c8922b))) (q (q (w 0xaf425484b30bbf 0x4dc09489150602 0x238c3f9826d185a 0x196c4ec85ed1182) (w 0x71c33186570cba 0xf40098537168e 0x150c5f080850102 0x115459380f901b6)) (q (w 0x48421985490a9a 0x1f6248ac1690022 0xc1c23c86ef0286 0x32342c084b30952) (w 0x19642f68899024e 0x10f40be86630cae 0x239c04c820718ca 0x61c54681c70402)))) (q (q (q (w 0x3e448a80090082 0x11540408b2701b6 0x278409081690a92 0x10cc5f080110a9a) (w 0x19a2093c0850a86 0x22cc2bf85811726 0x1f6c65487c882fb 0x1bc419580a29167)) (q (w 0x24561958c9e8147 0x201427684710f8d 0x5b445980a3122a 0x81c1368201026e) (w 0x238c44c87f302fa 0x197432c865b0d92 0x10cc473816b0cae 0x9dc52c40a393c2))) (q (q (w 0x5ae482836706ea 0x5f66268009007a 0x1400380790081 0x20409380a302fa) (w 0x5a40088549010a 0x10cc2a18be10242 0x462a788bd0a9a 0x230447185df0251)) (q (w 0x198c32b865d0bda 0x2401e85370882 0x153407c81630966 0x61c4c98a771106) (w 0x80406d811502fe 0x214008822b1476 0x28e2198be1026e 0x49e37283eb0dad)))))))))) (q (q (q (q (w 0x150c00880a3145d 0x2c04195881a8147 0x5a6404880b104a 0x7744418b0d0405) (w 0x8ac05181db03b2 0x31b444740a38022 0x5fe0378ae082fb 0x108c13982f71205)) (q (w 0x7762c8858d06fa 0x1dc43b384790811 0x202432b80590eca 0x31cc3924375887a) (w 0x31c43d844098e52 0x10241f587af0f6a 0x1644d689570813 0x12cc30583751512))) (q (q (w 0x5f42a6843303ba 0x24cc50d41dd8242 0x1fcc3b98c1b0aba 0x195c32d80591182) (w 0xf8c28d843d1012 0x6021bac5910b1a 0xdc01e8009016e 0x195c02c88c11836)) (q (w 0x606090843d1012 0x251452d803d0921 0xdd4268818107c6 0x58c0ee89fb012e) (w 0x4840be8c750a9a 0x10cc5f080850102 0x5f6051801104da 0x6063b78a8f0db9)))) (q (w 0x27ec1f185390b1d 0x1640eec1691012 0x24fc05984b30302 0x5f42678c9118da) (w 0x44090826d026e 0x2f8404280810146 0xb38866 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(8,76169447903163196956721199),(12,139104932995265),(15,12175328513094859710491),(20,8458044611512789030347667310616593),(40,916177787583101432530488442964),(42,2434173912501107104681488659439663),(44,516155),(45,824258249289425030),(46,37783211944479808920453149),(48,2353044269853599608671035514503206),(52,1835103),(60,1053956124809027731),(71,222104838832168),(77,31131758528153741401669642),(78,13208413748962376736809),(81,4908873020758089088271423751569455),(88,8855450582408893153424),(89,337600321473357006323747326182513772838959),(90,12215263399),(93,4908922549543368172693783256358970),(97,891425031574052344718489616454),(101,626472622208523650349258932396),(102,1053944579802652841),(110,91276187042908412123127846),(117,32038452901873012317683722),(119,1058442681200779430),(125,1139544861982597307),(129,213856219643910),(131,4722803383716721328190),(137,8634058074443668545626),(142,8855504605810728960144),(147,8043483056850581823504),(152,977399330599723210),(180,4868318093886949531325047417536574),(181,73148646149317541103812746),(183,11585118260682304167978),(186,93694038682141518159069203),(191,38689205305894383349358621),(192,4868238862096329502957021142925360),(194,133603280773301),(196,133603280773267),(199,3984978645767281836079),(201,1378133375638200343),(202,921139219441970303187357958226),(209,139104060121269),(211,1135041812513849533),(212,96768767647783),(214,104575551798932480008347677),(225,343044839749648588112817456581251049390140),(235,36271648864101102147436584),(238,23112760262132732024246008009202748229794231156798),(239,136902151184556),(240,1121502422705234089),(242,14056995480657270898744),(243,136352328261814),(245,136351858475181),(249,1414163272303001642),(250,1414163272303001626),(251,1414163272302936090),(252,4722789853673566847002),(266,15089729419808250069021),(268,1049465171377447046),(271,129205167079599),(272,114852675792881974466011165),(273,37478951172067865624117276),(282,106115557032093),(284,129205234262191),(286,851266649557827642),(292,9298249001915302977622),(295,13355924648408021327914),(296,1523775),(306,309519165923762277076787503121),(307,8265069165717538734161),(312,9298240006267967209642),(318,26297235985448724523532298),(321,190773858123838),(324,6937391252185562137352696987500616),(326,1810527),(329,309519165813099835279980863505),(333,63143441566239147381290725659529494588),(334,623996742056143391109713690714),(347,132506990485680),(351,27506161805062804009533446),(354,139104597278893),(358,297140974715045566830726447156),(371,1630361895557636173),(383,26599578134329822517215302),(394,8633913996085943459883),(419,9150675058121249792105),(420,1008923428546789520),(422,108202698242195238399959087),(424,129205167079563),(427,1085496717980950733),(430,76473745663681217957617864),(434,133605361270931),(439,7627107077052457967525339045756980),(445,1139543212648243404),(450,3121467),(452,1860050425496748082),(454,3416435),(455,34760454700612563551961138),(462,8892393622247847878832),(463,1135036313412231375),(471,4427619445341766123592),(479,136354476007638),(481,21270163250965454835942610633312895038),(482,9150688575525389566132),(492,130306826453197),(505,1837537373954220104),(506,1837521980522823709),(512,9298194954321929101383),(514,123709756661965),(516,492769081195044754364896965445263961841711),(520,8265136760949474590864),(523,1761394),(525,118205889585269),(528,139103053611165),(531,12987070839973862924305),(532,7140032177226189398194074076061783),(533,1585333595798102089),(534,100953940049925980071526479),(536,316947410622438421332469669935),(541,8265123242997524987979),(545,76473561110659443088392348),(552,1094504467595583658),(563,1049465718582927530),(576,626471412470831097305934168220),(587,4650209049288385189583074884517069763633700946),(588,517286689427102108695301729244003095109658),(598,8670987647470515396778),(603,279807396055062014500664606760),(607,1085473625686335657),(608,33853944816841031007174696),(609,61147003124512628533347499552801423432),(614,76473708765686172778922184),(615,9335169527061300125869),(618,1139531665762648237),(621,1139543211641364653),(643,63145348290971402350547985950191345693),(649,136355885244596),(650,136355885252787),(651,1008924522420543584),(657,9335169527061702738093),(660,37480832969660159670714408),(663,1139544311153205436),(666,1139545409590984885),(667,1080977169931051089),(694,4464548966684787605566),(701,63140926257732844179407098236942032968),(718,233105055793214),(729,13651153631026661179442),(730,4464548966684519170110),(731,3187027),(732,1824007880823758854),(733,213308745809960),(734,224853617901608),(735,3187019),(736,9298086821201158496334),(737,37783101309046965024546833),(738,316950432973853928304224698428),(739,3547451),(740,2596457946921700691196017059119164),(741,3186967),(742,72846488503903778604712080),(743,1085497266797142192),(744,9298276032309361516649),(745,237503102304318),(746,220455571390504),(747,3187043),(748,120960977592459),(749,3186983),(750,8633913992795529773222),(752,3187015),(753,1013431426891784399),(755,1085491220020134095),(756,4722789855322632962086),(757,255044061059643080644877484079),(758,3547439),(759,11806479223652350410805),(760,3350835),(761,1139544860908855483),(762,11437499272096421175334),(763,569517102945257209550647640198),(764,38689094494803559316799526),(765,3547447),(766,7121285486199063265448),(767,9298167939876360110236),(768,15772434571),(769,96718788480624496822640688),(770,2842939),(771,14020088512500852293692),(772,5111766455639248864286187912151096),(779,3547457),(780,114363102478471),(781,15680308985535077679152),(782,3252597),(783,218258695880776),(784,222656742391880),(785,224306009833544),(786,3285353),(787,59485062437019035034756677438475403335),(788,1695790),(789,21269980672137193424543189720009203790),(790,1080959577744744497),(792,3023183),(794,8929151952371149840465),(795,3481935),(796,3514703),(797,1080943079768596527),(798,3383639),(799,27808651550416138681237526),(800,3449175),(802,3514711),(803,13577312604388663763017),(804,13873055053439984148568),(805,3416411),(808,3514715),(809,1139543212648317130),(810,11806479192865622130736),(815,4169450606599229636687),(816,38689869402176441069002778),(818,9150620988537844391975),(819,1747432393037717551),(820,9298249016208954138736),(822,3449191),(823,113643491664804369251631160),(825,33853797224871843798024232),(826,563003285842886718),(827,1909594969065898043),(829,3383659),(830,14020088508102268911676),(832,264948790558054204299589271594),(835,200662080110598),(837,200666509836360),(839,114363102478407),(841,9150566931049000927325),(842,139102985822269),(843,32342381650910976496230442),(844,7626800101776549144912080545464376),(846,111225640025575111036100625),(847,96718788444595699803717679),(848,35063092006408789468790858),(851,100949254004974105169363023),(855,264950301641537240492568870991),(857,986399381686542483),(858,36574286124867380446748728),(859,1013431426891849928),(860,70729023460506727251017897),(861,623996742093032377856596467912),(862,11585118278274758623261),(864,37783396492988639789695036),(865,96718788228421268221132829),(866,8486430115490425069607),(867,4722789856972907184176),(868,3383667),(869,38690238436163497690366014),(870,230906032537662),(871,1085489020191482032),(872,316947410474810426097557692478),(873,36573880323514957748928556),(918,9298248970029465772060),(919,8053899350),(920,105565599940671),(921,105565331505215),(924,6937183316949163745137512682283054),(930,37782916796574629567627293),(935,12550815787),(941,1761334),(1010,8264925050529462878257),(1011,864786795631353905),(1012,14832836817),(1013,299616552599050415966396022834),(1014,9150621011627119288416),(1015,126451958292585),(1016,4612109392530649776157),(1017,3449209),(1018,596758433233301074223645048888),(1019,3088753),(1020,2535600816706752579998725724938257),(1021,3383599),(1022,4722830405312002261039),(1023,36574286124868479958515768),(1024,13872496542763753201752),(1025,227057741840446),(1026,13577366650333239574576),(1027,38690090862203211029659704),(1028,4722803383716721393726),(1029,4722803383716452892734),(1030,842273747042107549),(1031,8855473062466563088465),(1032,3481959),(1033,316947410622438425180156444710),(1034,36574286196931022201487422),(1035,4722659249833994739754),(1036,1103511116020621519),(1038,916185046192899940984959098978),(1039,37783101309060161110409278),(1040,91277699689437103546294314),(1041,37480722275684918531293224),(1042,8855419025868775497821),(1043,235304079048766),(1044,8855139778499468304443),(1045,1085495068646342832),(1046,105565600006207),(1047,1139543212648317098),(1048,1360145915297792047),(1049,117655865139289),(1050,1094477525801844870),(1051,11437526296992653131814),(1052,1053958323832209555),(1053,316949224232551299505336025136),(1054,72846340956976084891861126),(1055,139104596893867),(1056,8154325639884241059904),(1057,1139543212648366288),(1058,842269349062525062),(1059,846779546565206150),(1060,1139544862318362829),(1061,98967926169768),(1062,11806492703664571375664),(1063,3514721),(1064,2892097),(1065,15033958529),(1066,139101174472872),(1067,3449143),(1068,1103505066894467201),(1069,279803768429039432424491483185),(1070,2892123),(1071,3416379),(1072,1008911882130563130),(1073,111829918476942290041921591),(1074,1008926176184377434),(1075,3099395317540793450536),(1076,9298023808193998954652),(1077,123153356161078),(1078,139103322218696),(1079,11806492703664302841873),(1080,139102919450829),(1081,13208332681418425950255),(1082,3481903),(1083,2039894),(1084,65977879126102),(1085,13892731014),(1086,1139514622124327080),(1087,5111761502068101349323393093853249),(1088,123151745400878),(1089,9335169527061367193780),(1090,1139544862318485724),(1091,123709286916303),(1092,1499222),(1093,3383607),(1094,36574286084320138648584248),(1095,626472622208523650349258932401),(1096,76170370280882236046180414),(1097,2810191),(1098,139103053766856),(1099,2892119),(1100,3416445),(1101,9150593972441799458873),(1102,14698561611),(1103,213310893555784),(1104,139101174456498),(1105,136343804387383),(1106,76171218835662161023672476),(1107,1058448728581857446),(1108,105562914799680),(1109,105565330718783),(1110,1085473625686343855),(1111,1761382),(1112,1040437628540108969),(1113,7505115550093248009750285254524978),(1114,126451555590243),(1115,842272648134213766),(1116,1035925232752582790),(1117,842273747645841542),(1119,8671010152272834715817),(1120,3383631),(1121,2892111),(1122,3579064710502269050897),(1123,76473745672688418151997656),(1124,1117010363989803073),(1125,136352327802993),(1126,136355549806721),(1127,136354475802753),(1128,990912328639307915),(1129,1134992872366907451),(1130,8486340029205837258813),(1131,9297942725251046023214),(1132,11437499272096421175318),(1133,8634085096041432768608),(1134,9150670557827942449320),(1135,139100771754162),(1136,132505715417264),(1137,3481969),(1138,9150593984535890436142),(1139,1135030266030686301),(1140,8892371093803075444872),(1141,11745247370),(1142,7084252354570109820987),(1143,11806492703664235683857),(1144,31133345029215471859523601),(1145,3449203),(1146,9150639005139001606187),(1147,3039553),(1148,132502963200105),(1149,9298244509318241452204),(1150,76171219020309195453202601),(1151,176480206962750),(1152,623996742093032377855052742828),(1153,9150670557827942711496),(1154,1053962723422486666),(1155,986406528444915883),(1156,2040035),(1157,103366643867795),(1158,7084382987553988771984),(1159,13892731018),(1160,8486484158686758821927),(1161,38690090808160015501213752),(1162,511826555561595491127575596423879850655825),(1163,5111721884059052973199791316623516),(1164,123709622509772),(1165,7084401006900703273116),(1166,16242204855),(1167,1892466),(1168,12550873269),(1169,1892438),(1170,136904298930380),(1171,15200693613227263098936),(1172,101716906614956),(1173,1080969473349263407),(1174,7084387452663326171179),(1175,1053945129088696458),(1176,1089975025887764626),(1177,132505379938511),(1178,1117012568180719711),(1179,1918659564040838266886),(1180,32340684347767820887670790),(1181,123709890977992),(1182,113643749955256794804297784),(1183,1859767),(1184,120410953302163),(1185,1117027414004408500),(1187,1139514622124392616),(1188,139100906021032),(1189,8634112159971199967296),(1190,3481963),(1191,139104060407989),(1192,14698561629),(1193,9335169527061367455956),(1194,11585073225236054728730),(1195,3416427),(1196,91282533493058972573630511),(1197,1103514963975757970),(1198,1843264),(1199,1103514961828012178),(1200,37783101309054662612598832),(1201,38689574254271261716135983),(1202,1085497268072218825),(1203,1914089222441615402),(1204,9335151511563212128460),(1205,14631419999),(1206,132506252378321),(1207,14630510679),(1208,14362984543),(1209,106115422855338),(1210,14631485535),(1211,126447528566823),(1212,704566),(1213,12987016787982040104977),(1214,38689205292379186219532358),(1215,1058466322915647686),(1216,1139544861244612796),(1217,136355549028417),(1218,37783396492988639521259576),(1219,38689094629935189986885658),(1220,38689574245281106435366974),(1221,4612122917624525439038),(1222,1859799),(1223,11806479192865823457309),(1224,1135037413930541228),(1225,5132063721132004198084110181605548),(1226,544987236320862256),(1227,13356005721448725102666),(1228,1121528813870252208),(1229,343045836812671820089852416692397365772344),(1230,9298244509318241820880),(1231,32039633624114613744893979),(1232,1139539913509396685),(1233,1139539913509298381),(1234,579425459663930110651060027592),(1235,9298140877039728304144),(1236,38689205319406831901589533),(1237,13577348635934797389872),(1238,228707009282110),(1239,8670987639222433071242),(1240,38690238350587407786033181),(1241,8486488679886492393677),(1242,15200693646216236204092),(1243,1612416766616289350),(1244,34760417753075723381891146),(1245,8486466158589753508040),(1246,1121520017039089872),(1247,1085486820698218641),(1248,130307229155533),(1249,13208413754460270772294),(1250,1139516820879220912),(1251,1139547611231781084),(1252,8671005660219488985293),(1253,4464621024277013389359),(1254,32342344752912631104512017),(1255,1139544312226996437),(1256,8707921672962785788108),(1257,1139544312227045589),(1258,1139544861982859464),(1259,76473708761179823231574216),(1261,1121528814205984976),(1262,128657491853515),(1263,8634058125577939419334),(1265,1842040971433844776),(1266,128654538801323),(1267,232760536037143348928926007322),(1268,264944558653512676857186967592),(1269,1508765255978467402),(1270,1139540462862344379),(1271,14765744211),(1272,133605361344719),(1273,3039567),(1274,1508769654561849426),(1275,12322888963682015502343),(1276,11745247366),(1277,139102919499964),(1278,1139544860908806301),(1279,1135036313882026189),(1280,198463056855046),(1281,1581151),(1282,76473450479738995181469900),(1283,32039633637626512138633243),(1284,284758853980834210783664201807),(1285,111225787599529900205940815),(1286,103916265373864),(1287,76473745650166570851860680),(1288,9335174027361318961352),(1289,114852675792886370364956717),(1290,316946806048744554688426737712),(1291,1139543212648267957),(1292,3039579),(1294,1062978719844114637),(1295,76473450484245341574242449),(1296,13429788193594314154028),(1297,9335169527061367455961),(1298,1824026575072108616),(1299,9150670557826936078536),(1300,132506990485703),(1301,130305953980587),(1302,9335169527061367455955),(1303,1139516821147680944),(1304,198465338834984),(1305,14056995498251604688984),(1306,316950433269001833483577524284),(1307,129207382007947),(1308,9335106446426121814154),(1309,139101174456490),(1310,128457260727661745998151750),(1311,132506990739537),(1312,8929066404873313271954),(1313,1089973926376063122),(1314,1139543212648243401),(1315,15200693613227263066160),(1316,129205234262155),(1317,563001634830377008),(1318,1085495067505197165),(1319,103367400792108542938767439),(1320,174245343505366383425907045336826421542952),(1321,73148646126798443791212718),(1322,129205569806509),(1323,9298244509318174605513),(1325,599233709292125307270466224332),(1326,626470808782878213465190285513),(1327,53174251825758666165099982740552925240),(1328,1085496717980852429),(1329,136903762043084),(1330,96718788498638895332155448),(1331,1441220604597854256),(1332,1139547609687875765),(1333,38689906390261073732845630),(1334,846779546564903046),(1335,1139540462862180509),(1336,297140974715081595626671513649),(1337,7084346957107501006992),(1338,9335137998015416770772),(1339,842273747646120104),(1340,132502963167313),(1341,8892393620597372199057),(1342,120410550649032),(1343,1139544862318100653),(1344,76473745663681218024734920),(1345,1085473625619234989),(1346,1085495067505434827),(1347,8486479672687237652682),(1348,8265123232005697019962),(1349,36271648864101102483046444),(1350,9298240006267967594703),(1351,34156139337734042256015377),(1352,13651153627726985224245),(1353,129207382008015),(1354,8265136760399987286172),(1355,1842034374364004401),(1356,41875732783973988844894913459260096719),(1357,9298244509318241714379),(1358,9335137998015349399721),(1359,133603213525139),(1360,205064556347464),(1361,14020088509750865256508),(1362,120960977641619),(1363,13355924648406880313355),(1364,9335169527061703000269),(1365,2596448044912654372142095438168120),(1366,34155991763781452579602449),(1367,12618090910408166268950),(1368,12618090910408166268998),(1369,309521584070535900716010537016),(1370,10847144907794660253719),(1371,1117012018962530509),(1372,9335137988668561154249),(1373,207996898847108949220239237138),(1374,2974031),(1375,132504104632497),(1376,8892375600151817486536),(1377,13208337187768711438383),(1378,14698619093),(1379,990912329109045448),(1380,9335142492817742848157),(1381,205060126621702),(1382,9335137992516986142927),(1383,76473745654662473696542925),(1384,9335151511563211866289),(1385,109415904228907507191210082),(1386,106115557187752),(1387,1914089222441812010),(1388,13429788193594314203180),(1389,1819489987075645487),(1390,12550840490),(1391,1085473624813813926),(1394,1139544860908757171),(1395,9298086833846011830353),(1396,38689205292378636128141329),(1397,316941969976580766939164000285),(1398,1094478076094881962),(1400,1085495067035623600),(1401,614085967227230013216363610174),(1402,1049465169229701254),(1403,13577312602188029632529),(1404,1085497266528559277),(1405,9335092953221707718855),(1406,139102919475400),(1407,35063091988392191936053318),(1408,8855139796093801996316),(1409,1950092726733496362),(1410,896344759033901351275193958474),(1411,8265082710607321956496),(1412,9298023808193931870364),(1413,9298023808193931911324),(1414,130304208887976),(1415,1089973926376104075),(1416,67707557569739948162424879),(1417,8929093429220057890962),(1418,8486515704233438339277),(1419,13651113095330943262802),(1420,8855274904080005603375),(1421,37782510950181812616658984),(1422,1612416766616289318),(1423,1878064824006098994),(1424,9335137998015349260457),(1425,9335137998564434337968),(1426,128108541165735),(1427,9298240006267967332522),(1428,11806479192865622056977),(1429,227057741840443),(1430,139102919409821),(1431,1089991520709853330),(1432,8929210537655454023819),(1433,8486511180284925698087),(1434,9298249004114326233178),(1435,9335092956520846581959),(1436,13651113095330943262770),(1437,1121528814205796553),(1438,129207784546474),(1439,1504258906229702735),(1440,921139219441970303187357696050),(1441,111225898279992691517685777),(1442,12214329391),(1444,162181455118376),(1445,5111761478491907765276557250854974),(1446,8264843975289668640829),(1447,129207717552333),(1448,871585958027251672001020698718),(1449,138553095626845),(1450,1085496717980573866),(1451,79172421296209),(1452,4612109392530448465962),(1453,103366643802285),(1454,842272098110234792),(1455,1433746),(1456,126457730105511),(1457,864791740279365696),(1458,1121528813467541680),(1459,1058448729185902765),(1460,8486466149785069477952),(1461,1094480267869478976),(1462,8670951612624236003466),(1463,102816753819818),(1464,139100771688618),(1465,9335169526511208620205),(1466,1139539913509036205),(1467,1135026963334570077),(1468,9335137971074227364009),(1469,891425031574052344718489354278),(1470,76171219020334484220641449),(1471,1085489020795486384),(1472,14429921343),(1473,13023838216885147090961),(1474,1139543212648366256),(1475,12322906976431257542726),(1476,12885418031),(1477,12886327359),(1478,1008906383766847551),(1479,8929070911222122463378),(1480,9298248997517256466510),(1481,73148645725928042867335277),(1482,12215238719),(1483,9298248963432396005392),(1484,8929066404873380380818),(1485,1139547611231781052),(1486,8486321992267675230262),(1487,819750799357239312),(1488,136353803935833),(1489,9335151511563211866284),(1490,12765628834750780792858),(1491,71032730812578761746538634),(1492,584370569769661852843879432209),(1493,623994626140594960057253593254),(1494,132503232192687),(1495,1139540462124204220),(1496,1085496717980590253),(1497,1085497268139139241),(1498,1585329197751697487),(1499,11806461178466844139537),(1500,111225640025577860217970735),(1501,139100771664029),(1502,9335174032310597722319),(1503,1121528814205984944),(1504,4722848418062922276926),(1505,1139547610761617589),(1506,9335174003719671251113),(1507,1085491220020134100),(1508,1139544862318485692),(1509,9335151512112900833489),(1510,1139547610761887925),(1511,11585037196439035723823),(1512,132505379938449),(1513,13355929156955920621615),(1514,1581152),(1515,123159664599129),(1516,61479310120983581885907971940762877992),(1517,136354474958935),(1518,1080981022584717456),(1519,1139543212648169648),(1520,136354475982937),(1521,9298212923638247186507),(1522,96768768655499),(1523,9298280541963685331113),(1524,102816284008615),(1525,842273747377643667),(1526,1135030265493815389),(1527,12214345791),(1528,1121528814205788361),(1530,29319919406308679481688093),(1531,12322888965331752706065),(1532,13208386729564038815782),(1533,9150454358654328373421),(1534,7600761199081552486428),(1535,869298094457921712),(1536,7121289989798959087784),(1537,1085495068646301872),(1538,309514329703889416103032922159),(1539,66196141973266030593261632),(1540,129206173704365),(1542,1139540460513362088),(1543,13651108587333000773682),(1544,1139543212715114672),(1545,1139544861981777981),(1546,8154037394664548139070),(1547,1085497268072161425),(1548,1010270902270517682980094640178),(1549,827013467373396172145332854842),(1550,299616854461565931802300153900),(1551,4612194976866689835055),(1552,1085495617529675945),(1553,111830250545370408986271794),(1555,8486150848334338334799),(1556,9298023807094487400604),(1557,337600321879096811397787721985908256784422),(1559,108202661326189092844003375),(1560,1121528813870096557),(1561,8670987648569691291822),(1562,1080987064529297504),(1563,8043708210992957235217),(1564,136351656190009),(1565,136352327213111),(1566,8043428987816060264527),(1567,4169387534761620635695),(1568,12322861942084184129553),(1569,6490985146439458115534816769703983),(1570,299606879753503327853232922671),(1571,1008923977161121878),(1573,76472232728879262314872860),(1574,1089991520709394571),(1575,113643491624268673533354039),(1576,9150512902143969075257),(1577,1139540462795194525),(1578,9298244509318241558704),(1579,9298212975316300472413),(1580,120960977551443),(1581,7084252339178893434944),(1582,9335174030110903369933),(1583,128105185681579),(1584,108203104088588605979025455),(1585,1139543762806513837),(1587,9150639005135377129515),(1588,138554572284001),(1589,8855491099955487432747),(1590,1080963428250927248),(1591,61149518413207958407889051787993677841),(1592,109412029912708484048576559),(1594,1139543209829400749),(1595,5111761474865130360475865255182398),(1596,79171347423311),(1597,113259362132049),(1598,106393072833234457305268316),(1599,594273483849931492667354185790),(1600,138548934877277),(1601,9298275991627162722397),(1603,7140032164530180769848697385869400),(1604,131955220553809),(1605,41875712459469587563663517226791321662),(1606,7707939646129764596837884078243900),(1607,76473450479738993033724076),(1608,5132063721132262641655625402474670),(1609,38689795628729638756933694),(1610,5111761493604513600185143707500606),(1611,32155846252775201059788153728385475889915987738680),(1612,7626810005901326202649757012918300),(1613,309521584070648511599563440190),(1614,41875712414896187190015108590821113918),(1616,1058470170803527819),(1617,316949224232528776009641082936),(1618,76473708765677926038864052),(1619,9298244509318174482601),(1621,111225787599529899735777297),(1622,1499250),(1623,73752592536777793784578196),(1624,916185046192899940984959098983),(1625,128650578813027),(1629,76169927396920719559073873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545478,get4 s2545478 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545478 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50c0bec4711559 0x1dbc3b587730dba 0x5a402c854d06eb 0x1dcc34e86dc88f3) (w 0x164471876f0ed6 0x124621e88090cba 0x14dc43884d71459 0xf6c1ba80591016)) (q (w 0x11e42a6849107c6 0x13ec259840888f3 0x202c5448957061e 0x2f841288809135a) (w 0x173a204c54d0866 0x306c40e840b0b12 0x1134460867b0d92 0x64c28744918ed6))) (q (q (w 0x158c32088f3072a 0x17c424d846f0cfe 0xaf41a584b309fa 0xf741ed84fb07ea) (w 0x11041f1830f0652 0x124432b86b1087a 0x1dcc38b86dd089a 0x1db43b2876b0ee2)) (q (w 0x6340e341938a9a 0x33c247827906be 0xc3c55483db09fa 0x164404880b07c6) (w 0x11e413584090326 0x2f8405982370476 0x28c04080850866 0x8ec11b80970022)))) (q (q (q (w 0x2022059c0110166 0xb5463f40cf80b2 0x5a406783e307ba 0x32442a6837500b2) (w 0x772067c0110242 0x148c04b416984a2 0x76c0ec826902d2 0x28c00880cf0166)) (q (w 0x10cc5f080850102 0x163c55485348023 0x150c00840a3912a 0x1ef2008c54f0a92) (w 0x445ea40b3896a 0x1eb421d89b88023 0x1c62640cf8f1e 0x192c1c6849682d3))) (q (q (w 0x64e0ed8a2e831b 0x1c420eec46f09fd 0x264c0c9423b8a3a 0x220c51d8b0d0232) (w 0x50c37541938456 0xa0a1bac0e518d6 0x1dcc1a981ad00b2 0x71a141c7b70d26)) (q (w 0x1f8a02dc19d00b6 0x1b020cec72b0506 0x1f0c3e087c511ce 0xe561908b3e8507) (w 0x1eba204c11f04e1 0x1bda23cc72300de 0x1fdc400449182a6 0x7ec0e344979356))))) (q (q (q (q (w 0x2f9409a81010a6b 0x9b404886f70156 0x173e0ed80110922 0x912248c0110921) (w 0x2ac09a80f70102 0x9b404880930dee 0x2ac45341db83b6 0x173c00881da848b)) (q (w 0x147424b41db8922 0x1efc3de87bb096a 0x1dba248c7c50f82 0x6043b68775096a) (w 0x174428e83468303 0x196c3ff87f30ac6 0x80a1a3c97b0656 0x29dc1004497825e))) (q (q (w 0x1c2a0c0c0590302 0x200c40586b1122a 0x4dc5f084910302 0x9b40ed8157029e) (w 0x2a3a0c0c0110dee 0x1f5437884b517b6 0x1f0c3d487e30fb6 0x9b409b81570302)) (q (w 0x80a0c0c0110dee 0x16437d849196ba 0x182435889148b9f 0x7242e788031016) (w 0x76424845cf97c2 0x195c64b449184a2 0x173c04584911006 0x12465f081d90392)))) (q (q (q (w 0x1da40b680ed03fd 0x1fb422680590fd6 0x1ef43dd851d130a 0x25c3e287c10f7e) (w 0x2f840ec81c90922 0x320c04589148923 0x2cac404880b0d62 0x25c5ad877300b2)) (q (w 0x2f8424887c30fb6 0x1bdc0ed818103b2 0x17f20c0c54d0022 0x5f43b4449181ee) (w 0x1643b7876b0dba 0xfa448a87b282fb 0x202463b880b0d62 0x17465f085cf9006))) (q (q (w 0x1f043df8c9b0f75 0x2f840be85d10f8a 0x1d941d487688bbf 0x177a0bec05902fa) (w 0x202a2efc26d026e 0x1e3a2f8c53717ae 0x17c43df86e718de 0x177c54688030d22)) (q (w 0x9b409b845502fa 0xcac5ed880a82fb 0x1ea43ed86f100b2 0x12440be87730f86) (w 0x55e136814f02ae 0x76404b8b6704a1 0x174454685f082fb 0x26143e045d188aa)))))) (q (q (q (q (q (w 0x2a3464a45df8f8a 0x177c2e8808b1916 0x2f840e4845502fa 0x1bdc0c081db02ae) (w 0x19d414e408b8022 0x1f0c3f18059193a 0x2f8411c808b0ee6 0x60400886f708aa)) (q (w 0x1474386408b8a9a 0x11c42af81578e22 0x22a0bec70b0e0e 0x1ac40be408b8112) (w 0x55c40a417d9006 0x1d120abc70b0e0e 0x1da438b83a9096a 0x1db43b287750ede))) (q (q (w 0x70c3e0418180b2 0x1efa0e1c8150476 0xa6c5f081c31696 0x8d40c088030d7e) (w 0x1d120c0c20715aa 0x160435f880317b6 0x1f8c3e18c830e56 0x1f6c3ea84b5046a)) (q (w 0x81c0c087a90fc6 0xea428e805c8303 0x1dd43b887690e2e 0x81c02c8ad50eca) (w 0x89c07b82708387 0x1c444d887048477 0x1c2c40186b11932 0x70e11a81c317c2)))) (q (q (q (w 0x6745da8a8d0f31 0x1f6c3d487df1906 0x1dcc02c88030cae 0x8ec0e187c3046a) (w 0x1bdc2a684550302 0x22404581db0022 0x4d40df81fc8117 0x76446e80970232)) (q (w 0x1bdc25f88ad02b2 0x177a0c0c08b0022 0x30ac3d4419d9336 0x2045b08251033a) (w 0x132c09a809917c2 0x76446e80970232 0x1bdc45681590392 0x4404584bf0302))) (q (q (w 0x14d409a41818a9a 0x9ac1348ad50156 0x6760c080110dee 0x1f0c3f18c830b89) (w 0x1afc396857c8387 0x94438288031362 0x12cc0e187110966 0x2f84135820711ba)) (q (w 0x604134819d114a 0x2242a680810116 0x4600886f68117 0x6063e283a90f55) (w 0x1efa045c5490115 0x50c374419d8fca 0x153c04541c38f92 0x8ac5ff81928117))))) (q (q (q (q (w 0x223c53b88de8327 0x8ac0c9814f02a6 0x9120c9c08b0022 0x64c267849102a6) (w 0x30020c9c08b0022 0x76625f815916e6 0x440ec85490325 0x14da0c9c08b0456)) (q (w 0x9445f0880b007e 0x64c0088089010a 0x22041338b3e83b3 0x1eec4138639007e) (w 0x9440ec879f0f7e 0x440908089010a 0x54c35c41d98326 0x1e941d487be83b7))) (q (q (w 0xfac3db42358fb6 0x2ed442e8ba48477 0x762122c06f07d6 0x2241a141d98a9e) (w 0x12a415b804505e2 0x76c2638bdf073a 0x27142a4809708aa 0x764008815916e6)) (q (w 0x462a6808b0326 0x14da045c0ab17c9 0x16d42e780091662 0x2dda0c9c43317c2) (w 0x1fc4048c951662 0x2f845c581930012 0x2e2a0c9c0110866 0x14dc2da41d98022)))) (q (q (q (w 0x80408b80ff151a 0x1c22a85cf040a 0x804049886883b7 0x61c0e3807f016e) (w 0x2f840c381d903b6 0x2de00881930866 0x5f20abc73102ad 0x55c05b81c903b2)) (q (w 0x2de2198be10022 0x181c386415793f2 0x71a0bec2570e22 0x19a20c9c18717d6) (w 0x14dc3ff8b97068e 0x64c0e4803f005e 0x2dc2198be102ae 0x1c3428e8800816f))) (q (q (w 0x1ac438587110e0e 0x1642198be11006 0x153c2a480b70df6 0x278c56d86c6816f) (w 0x55e40483f3144a 0x76e1f48a331545 0x211a138c0110df9 0xbc046429b8466)) (q (w 0x61c1008233053b 0x10cc01a8009068f 0x12462a78ba0873b 0x2dc008839d03b1) (w 0x12cc2c9439d84a2 0x146c1f182071772 0x205440486c70d22 0x1bdc38381411006))))))) (q (q (q (q (q (q (w 0x2de13880b7073a 0x6ac05b83a912f1 0xea444440b78e16 0x1b1c08889aa897f) (w 0xdc43118a970b7a 0x328c40a81d503a6 0xc8c19388030d22 0xc8e25f85b51012)) (q (w 0x25ec3bb80330dbd 0x2d8c40186571926 0xe7400887070646 0x61c1024033816e) (w 0x316c3bd40b781ee 0xe7620983da8647 0x2cfa267c23314d9 0xcc38545359186))) (q (q (w 0x2fdc45440338e1e 0x195c01588c10dbe 0x1dfc00383eb087a 0xb0c17f45938ef6) (w 0xdc3bb8b69063e 0x1fc36f877906a6 0xaf41f485c885ff 0x12c42598207047a)) (q (w 0x7b407c84ab1492 0x8f417f8780847b 0xd4c1d485930e32 0x11543c2877b0ef2) (w 0x10f444b8738847b 0xbfe21988e50e6e 0xdc17f824d15e5 0xdc38d42ff8866)))) (q (q (q (w 0x1ca412683a90da2 0xfac38987230e3a 0xa742a482ff0e06 0x2ba217fc0110866) (w 0x1cd436c82810586 0x1cf4472873f0e6e 0x1f22c9c433049a 0x67c29c802106fe)) (q (w 0x8cc2c782030402 0x195c4048c8707c6 0xdc01a85931006 0x8f417f8be100fe) (w 0x180421980110a92 0x21ba010c54908aa 0x1c0a03ec24d11fe 0x26a2010c54f0042))) (q (q (w 0x8f63bc87190752 0x142c1aa82ed1575 0x92410b818d0d96 0x23cc4d68c8d0302) (w 0x1e9c40186bf0d9a 0x16e490805a831b 0x1de438c835315d5 0x11340c642ff8f0a)) (q (w 0xeac1d687a10f46 0x239c40481070752 0xea43d3437f8866 0x28e4473837f1012) (w 0x6ac11e8009030e 0x2aea1bfc1ed0866 0x29ac28782a10a42 0x11341a98393008e))))) (q (q (q (q (w 0x1eac3f087cf0012 0x19d41f283e718ae 0x209c32288090b6a 0x41a2c9c6cd11e6) (w 0x1e8c1f4844d031a 0xeb40c087a10f4e 0x1bf42c983a90756 0x10cc00881ab031b)) (q (w 0x17161a98c0e8b27 0x7b41bf84cf0b25 0x840ec80110a9e 0x1b1c622825e86ff) (w 0xd4c1c982070542 0xf9c3d587e114da 0x20242da867507ca 0x200c30688270c8a))) (q (q (w 0xfa42bd81068b27 0xeac1d681810492 0x10cc37e85930752 0x164e40186bf0dee) (w 0xc3c36381371895 0x20242da82ff07d6 0x133c536820717c2 0x164c26384a9057a)) (q (w 0xcc26e837f092a 0x842a781d908aa 0xa720ecc0110866 0x10b217fc4330022) (w 0x9245c88b97063e 0x2264017817d0d6a 0x195c32c803f1182 0x1004462417d887a)))) (q (q (q (w 0x1fc01f89a70f36 0xbfc0be83e90f56 0x5f624880110dfa 0x4426784330539) (w 0x153c0ec802102fa 0x92605b800882fb 0x8f20c6c4330319 0x7242fb423d8536)) (q (w 0x97c0aa80ab13be 0x25c30b830f0e36 0x174c2da86d1040e 0x1ca43918a6d11be) (w 0xfac55481870e3a 0x2dcc40483e30012 0x6ac0f6818d047a 0x84019824902fa))) (q (q (w 0x634267801103b2 0x7b4010824902fa 0x20cc0ec81ab0022 0x55a010c5490a9e) (w 0x17bc2ae81d508ee 0x1b343f9851d130a 0x1c0a0bec8030c1a 0xdc20040218042)) (q (w 0x209c32287e11562 0x1c1c52786fe831b 0x2ac413d8aa913be 0xc3c1f186450e1a) (w 0x20240c688270b6a 0x94438083a90cea 0x6362a780330042 0x6360c684550c01)))))) (q (q (q (q (q (w 0x6320ecc13f1061 0x275c13c418d8a92 0x22143248842847b 0x16d43f983e3061e) (w 0x22a14dc6cd1012 0x172c033408b82aa 0x2ac400682a1113e 0x11c0044067955e)) (q (w 0x19e0d5870d00ce 0x10f41f383e5031a 0x1c0440186570882 0x8439888270c8a) (w 0x76436a42ff8022 0x153c17f41d98e12 0x148a17fc549097e 0xdfe647882f022e))) (q (q (w 0x76c12bc2570d69 0x1dc43ba851d07d2 0x1d8a0edc0590ec2 0x2ee02c803f0176) (w 0xc3413982f51205 0xf9c03344cf93be 0x2024405864507ca 0x1c041d480bb104e)) (q (w 0x19e010818d05fe 0xaf401f89b90ec5 0x1dac3b884c70952 0xea422a805903b6) (w 0x2ac401f84008177 0x209c33a86450fc2 0x1c0403380bb0752 0x44019802105fe)))) (q (q (q (w 0xea403380bb0536 0xbfc01080110e02 0xcbc11e40218066 0x153c010406784ee) (w 0x2ac09a40218a92 0x8438140ab82aa 0x1b041d68c048043 0x83c0be8a4b0bde)) (q (w 0x2ee02c88030c1a 0x297a0bec2a108c1 0x323a0c6c8030c1a 0x2cba0edc82f022e) (w 0x80c5368027000e 0x118616a804085ff 0x2dc12482db165d 0x9cc17886ba816f))) (q (q (w 0x5a401f83dd05be 0x164e03d808c8493 0xbfc5c5802f0492 0x8401984330022) (w 0x10ce5288b908493 0x10cc2ae82a902ad 0x4f409c86b11016 0x183412f81d30d8e)) (q (w 0x10041c941579006 0x55c2dac7ab0803 0xb5c0138203040e 0x20e400488270c8a) (w 0xf8c1ed83dd0696 0x29320abc6f71012 0x17262ae857d08de 0x2424f81870e9d))))) (q (q (q (q (w 0x172428e85770fa6 0x1ac435f8957026e 0x200c4d686c7061e 0xf7415e88091016) (w 0x211c103803304e2 0x2b4a2e5cc150042 0x61c22683e312ae 0x1f843eb8809135a)) (q (w 0x5a42e580090f9e 0x9c4010824902ae 0xf7403f846082af 0x1741f18713146e) (w 0xbfc28e8207146a 0x17612687430e8e 0xf742e482d50865 0x1afc09b8139027a))) (q (q (w 0x1b1c1f1830f0d62 0x1bdc404880b1006 0xd2c16a8400830f 0xf8c32283db07ba) (w 0x61c3d58809104e 0x2dc02e82ff040e 0x9c4010803302ae 0x55e28e8a3480bb)) (q (w 0x176248854f00b9 0xf7441c80250011 0x2e2c40483e307b6 0x2e2c14d80110042) (w 0x61e02e80330022 0x11341878bdf0f45 0x16dc1fa8051020e 0x15640e986670b7a)))) (q (q (q (w 0x4f430688f304be 0x200c36681370272 0x1e9c38e82070d8e 0xf1c17f8ac90f42) (w 0x153c1d683ab0752 0x61c5c586f70dfa 0xcc02e80210022 0x9262c48b22830f)) (q (w 0x9e4499848f09f9 0xf74554835f05be 0x22c004824907b6 0x153c05b809702aa) (w 0x61c5b98847045a 0x176019802100ba 0x1c4438380bb0e19 0x17437b86fd0df6))) (q (q (w 0x95c0ab408b8022 0x284c36340b78a3a 0xaa41f989e30b7a 0x1afc0e981d50aba) (w 0x202440589850d62 0x94405dc51d1006 0x2640be8a2482af 0x36c0708135011e)) (q (w 0x15dc2ab82bd093e 0x97c2e483dd03aa 0x255c1f1830f0bde 0x183435886bf0cda) (w 0x26b4404880b026e 0x83c52588030d9a 0x55c3b887cb0fa6 0x754294415784a2)))))))) (q (q (q (q (q (q (q (w 0x14840f780e104be 0x29ac28784a10936 0xf6c1ee834b057a 0x23cc4ab83e305d6) (w 0x2024405844d0c1a 0x1f5c40186cd135a 0x55c3e787e10eea 0x1b720abc4dd04a2)) (q (w 0x1c04140897d063e 0xb542a7876300fe 0xfec1ee8717057a 0x1dc43ba80b707c6) (w 0x1c3205bc0590ed6 0x1bf40ab80b70176 0x241b185b48177 0xf741a582db05aa))) (q (q (w 0x202432283e307b6 0x55c05b80bb104e 0x8402e808b0dfa 0x22e25f80110066) (w 0x1c1c3868cb10e11 0x2ee0cf8ae4816f 0x8440483e3016d 0x26b44ab86cd11e6)) (q (w 0xcc045845506fe 0x12fc008805d0e62 0xd401f82de816f 0x17602e825082af) (w 0xf8c1ee8aa902ad 0xea402e829b1012 0x2dc045854f0e02 0x1dda010c0210066)))) (q (q (q (w 0x1524010403396d2 0x176499830c8043 0x1e12045cc370dc9 0x1e043bf876118e2) (w 0x55e226824e816f 0x84387417d8eee 0x95e0118202830f 0x25fa138c2cf1249)) (q (w 0x25c214dc2d514fa 0x87455942ff807a 0x1d1c46b8ab2861b 0x153c17f44018e86) (w 0x1ebc217879085ff 0x1ecc21787948867 0x123e21786e488c3 0x12465c8842f1669))) (q (q (w 0x112225fc28d0891 0x15de034855790da 0x32922dac4bf00d1 0x254c26b8095023e) (w 0x1a420383db06b2 0x47c4a189808b93 0x172e2038a23012a 0x288c2e58a9309ad)) (q (w 0x10160348405080e 0x221c26bcaa50011 0x152417f84050892 0x150c03484070bb2) (w 0x205a202c54f12e2 0x1c2446986f701ca 0x1bf443f87e70df6 0x224041808700f2))))) (q (q (q (q (w 0x1a42cb8009007e 0x11542028a8d05fe 0x25c414685d90a92 0x10162a789750a9e) (w 0x8f22e7c28d0bcd 0xedc11ec3b1076a 0x24340e345d1866a 0x15c1e088e11172)) (q (w 0xfc1ed8ac506ce 0x179c04385cb0112 0x152417f84070a86 0x2a6a17fc40500d2) (w 0x2a1c16a86bb0572 0xcd417f85430b9e 0x59a17fc40500d2 0xbfc4ba440581ee))) (q (q (w 0xcd42e8857685ff 0x153c17f45cb80d2 0x87444642ff92e2 0x177e4c884fa8b9f) (w 0x1e6a2f8c2b10531 0xbfa2fbc7b9085e 0xd8c1ed42ff8a9e 0x123e24786e08bfb)) (q (w 0x10be38d842f0e3d 0xedc48c82f91445 0xbfe2a682fe8c03 0x166c2cb81e50af9) (w 0x182607b86f683cb 0x1a44a989c10b91 0xb3c48c45c992da 0x192617f86f88c17)))) (q (q (q (w 0x1a41d8888700d1 0x19760a68a148c97 0x1a2331c2d11231 0xc343e745e38bc6) (w 0x1b5a186c7cb0e46 0x23c45cb86f30b9e 0x21c041859b061a 0xc3603480890dfa)) (q (w 0xc343e688f10de1 0x1a404486fd010e 0x17dc24885ce861b 0x13443fa44918b36) (w 0x1a404486fd0b36 0x17de05088368b9f 0x184c190814d0c35 0x223412f8b91172e))) (q (q (w 0xf6a30dc59b0b2e 0x53441d439b8736 0x288c23084b308e2 0x123c48c84910b9e) (w 0xe6c49a8433085e 0x21c04486fd1872 0x165c2a3854b0106 0xa3403483a305fe)) (q (w 0x22345c9861a8737 0x1a4043859b043a 0x113c02887d2885f 0x7942eb85b7096a) (w 0x1462aa8471113e 0x2e4c28e863509cd 0x20da219c5970abe 0x1124034444f82e2)))))) (q (q (q (q (q (w 0x1a449d839b08c3 0x123e49d84488737 0x1186034893b08c1 0x15545c88af7172d) (w 0x1a4043861b03ca 0x25c41cd896a83cb 0x166c61c898e8737 0xc34324449185fe)) (q (w 0xe6c2cd803f0802 0x1bf461c80830a8e 0xe8c17f80690112 0x1a414684490a96) (w 0x16042598a26861b 0x99430787db1132 0x1bf461d821d0922 0x22439586930de2))) (q (q (w 0x1a42cb8083010e 0x1f8c17f875d0f6e 0x1d02132c30d0faa 0x1d6401f830d91e2) (w 0x21c37687c905fe 0x100603480890dfa 0x14843108029011d 0x1cf423d847d127a)) (q (w 0x158c39186e90f96 0x18443f985610cde 0x165c31682630c1e 0xfc38787090b36) (w 0x1bf42e58c390802 0x21c044854b05c6 0x15dc1d189190106 0x151c1cd82ff00d2)))) (q (q (q (w 0xa541d0402984ca 0x4c6331813084cb 0xa42da80690736 0xf7214ac4610053) (w 0xe6c034860b0d6e 0x25d4014c2950052 0x234401e84d6852b 0x16d401483c106e6)) (q (w 0x1a414a839b1276 0xa561b98afc8053 0xc3617f830d0eb1 0xa403483b5097d) (w 0x10064b787010737 0x13f415d80d3002d 0xaee1cd897081a7 0x100414689f107b5))) (q (q (w 0x76437d44618576 0x98c30687fb0dee 0xf6c47088390c5a 0x165c2368009016a) (w 0x1bf461c80870b36 0xae417f80690112 0xabc01b803d08ae 0xabc4bf803f0aa2)) (q (w 0xa4230828d0892 0x1a41cd82bb0802 0x26f44b8402985fe 0xaee0348029051a) (w 0x1a414689bd12e9 0x454202439b8052 0x13ec25584f701aa 0x101646986fa8803))))) (q (q (q (q (w 0xaec1cd827107b9 0xa4034828d0892 0x1c2a15dc64b0053 0xa4034896b066a) (w 0x1b54238865c8737 0x30e41cd870f0e0e 0xc3c17f859b0b2e 0xa4034896b066e)) (q (w 0x280c37e439b8a96 0xe6e4ba839b08c3 0x185c130821d0de9 0x166c2cb88050d36) (w 0x11f60a68029061e 0x25bc38085410735 0x2c5c47b84908737 0x1f643e487270cd2))) (q (q (w 0xd644b687db0fa2 0x111404183db0696 0x151c1cd802900d2 0xd641ed44bf8a96) (w 0x12fc3ee896d0806 0x11841cd802900d2 0x1f4c2e187708807 0xff402844bf8dde)) (q (w 0x794303847b097a 0xe6c1e38433085e 0x21c04186f5043a 0x11f4378405180d2) (w 0xc3c25f80510faa 0x226430686c90052 0x238c30887f30c1e 0x30e437a84910c26)))) (q (q (q (w 0x1a4043808305fe 0xb7c0138a4280a3 0xf741ed82f106c6 0xbfc034844500a2) (w 0x100c1c1839b0052 0x79617882de80a3 0x1c44230854700a1 0xd6430085c880a3)) (q (w 0x14420383db06c2 0x1461cd802900d2 0x221b0c5e30051 0xd642ec82bb04ca) (w 0xcc41968279154a 0x1441b0802900d2 0x1464b885410736 0xe6c132c30707b9))) (q (q (w 0x1460148051051a 0x25c215dc37715f9 0x15044b843618a8e 0xa4c2a587ee86ef) (w 0x1c3c38886f50daa 0x22437e896d0e16 0xa41878083010e 0x25c41ed835900d2)) (q (w 0xa361bb896b051a 0xe82149c009006e 0xf4149835b0612 0x111c4b78701051a) (w 0xcb413c80690052 0xa4034828d0662 0xb5449d83dc8527 0xa3419880510526))))))) (q (q (q (q (q (q (w 0x1c02146c02900d2 0x2dcc12142938a8e 0x285c263837f078a 0xdde028828d110a) (w 0x13ac376830d0f91 0x18b4131861311c6 0x12cc1d0836316be 0x2f741a28953055a)) (q (w 0xc3c2cd859706ee 0x21c04180290c02 0x30e44c689a10a96 0xbfc04486fd0a82) (w 0x1a41468051080e 0x290a014c96b06c2 0xd641b18953094a 0x150401483dd07b6))) (q (q (w 0x25ac203805105fe 0x25c41b0828d00d2 0xb5420383dc8053 0x14414680290736) (w 0x30ec3a5402980d2 0x167c2d087da80a3 0xa3602c8a6480d3 0x1b7a17fc0291495)) (q (w 0x1bda186c6f702b6 0x2e0c21f434582a2 0xc021b0c029063e 0xd8e014879b15ce) (w 0xdde01480a10bd1 0x240a1cdc2f70d9d 0xe6a17dc2f705f6 0x1bda1cdc2f31812)))) (q (q (q (w 0xa459543fd915a 0x2ce05987be8807 0x1eca0f0c1e1012d 0x265a217c78d063a) (w 0x16ac3bd44338586 0x260c3c144618f6e 0x131c15b447b9196 0x12461398a9488fb)) (q (w 0x1e0a25ec1d30b75 0x1c3a25fc5ad0b62 0x1e0a26bc7050b52 0x30e413144e79052) (w 0x165e126869e8aef 0x166e37480a10db5 0x24ba2dac09116f9 0x2cc3e245b7906a))) (q (q (w 0x97c10382028167 0x1f2405087588b87 0x31a461a87c48b93 0x173e237865e8b97) (w 0x1bf22ebc0290d99 0xa440145d98496 0x261a2f4c6570bc7 0x2ebc48146018052)) (q (w 0x123427b460b898e 0x186e5c887988c27 0x11021c9c0290725 0xa421e44418052) (w 0xf4e01483d2887b 0xf3a1e8c02907a1 0xa421f43cf8052 0x10e60148438887f))))) (q (q (q (q (w 0xe621cbc029072d 0xa41ea43998052 0xc06014830087ab 0xc12181c0290605) (w 0xa43f843058052 0x192601488088c6b 0x2612325c02912f5 0xa4403465d8052)) (q (w 0x174e01485d28cbf 0x209a331c0291359 0xa42ce46698052 0x7e601481f88b3b) (w 0x27da283c0290a0d 0xa4340466f8052 0xa2601482888cf7 0x2d62340c0291015))) (q (q (w 0xa40d646938052 0x1a6e014881e835b 0x29aa34ec0291025 0xa4083469f8052) (w 0x1ad60148814820f 0x1b0235bc0290d95 0xa44f346b98052 0x1b0601489948d77)) (q (w 0x19da2b6c0290ad9 0xa424c46778052 0x1b2e01489628933 0x307a366c02912c1) (w 0xa436346cf8052 0x17e601485f88d8f 0x17aa36cc0290ff9 0xa463e45eb8052)))) (q (q (q (w 0x1bbe0148bf48ddb 0x30fa389c0291395 0xa4330471b8052 0xf0e01483c28cc3) (w 0xa0a38ec0291945 0xa462042838052 0x1cb60148b508e53 0x42398c0291225)) (q (w 0xa401040118052 0x1f6014807c8043 0x2aaa39ac0291925 0xa40c647378052) (w 0xa60148186831b 0x2a120c3c5670b15 0x1ce619a89250ad6 0x1cfe37e85a50e21))) (q (q (w 0x1c1a1cbc645072d 0x9c454347418502 0x1c62138c3b7066a 0x56437b47438106) (w 0x1d3e29e870c8e8f 0x1c643b08213179d 0x1aea3b2c7890f02 0x4c05c477180de)) (q (w 0x6b630281ac8f43 0x12944dd460583ee 0xe641a987028f4f 0x1eae59281348f53) (w 0x10b6161842d0f45 0x10b43d78b3f0f39 0x77c517442d8602 0x31723daca3b01da)))))) (q (q (q (q (q (w 0xf9c21f433b8676 0x134c57c47cb8622 0x19a442784388fa7 0x198a21cc5a90752) (w 0x36c0fe47df9132 0x1c6e126871a83fb 0xa623f0c0e503f1 0x230c18147e58a96)) (q (w 0x165a3f3c31d0882 0xd45d347eb843a 0x1dfc1ca87828fdb 0x143c50c83d48fdf) (w 0x1fde01087868fe3 0x1d0a0e0c1c10409 0x1fee1f4877d07e2 0x1ff659f8893149d))) (q (q (w 0x1ffe25584cb164d 0x2842300c3530c01 0x29d2400c341067a 0xd4c1ea48039842) (w 0x253c3e98096900f 0x202e2d7870a9013 0x55437b48138dfa 0x206e2d5870e902b)) (q (w 0x29ca343c6870989 0xbcc16e481d825e 0x1efc2d7877c903f 0x1543a54827897e) (w 0x20a63bf87810f0a 0x1ef43e080550ea5 0x16c441440558f76 0x20a637b805580aa)))) (q (q (q (w 0x1cfc5e189470b19 0x11f440e84aa9067 0xa2c26784c71006 0x101c20a841910da) (w 0x11ec19a85d10bce 0x26342a58541119e 0x16ac3b045d18e7e 0x206c37e48038ee6)) (q (w 0x8c09780fe9037 0x344606481d822a 0x13cc49985310ae6 0x212241dc11509ea) (w 0x20ec39f485d8aca 0x9e420a8a0e9077 0x1cfc4138331065a 0x8340378604865b))) (q (q (w 0x16c43e0872106a6 0x20cc5cd88610dfa 0x36c04884d3022e 0x18161f1873f0a62) (w 0xe607e80390201 0x13e407ec48d1065 0x21fe01f89e490d3 0x311c19984210c0a)) (q (w 0xcd449988650ba2 0x181640d832d0e7e 0x22063dd85b10efd 0x21fc26981170b29) (w 0xcb449985310c0a 0x26ea196c81b0e7e 0x8c268848b05c2 0x16564cc84fb09fa))))) (q (q (q (q (w 0x18163ec85af0f09 0x21fe39f883f10fd 0x21063bc83531081 0x16bc3d283530f65) (w 0x12fc39f85751082 0xe640058a00897f 0x204432284630186 0x19ec35186a50592)) (q (w 0x1f443e4844d0a12 0x2b5a164c7a50f66 0x142457f86a309be 0x16bc3c0877f089a) (w 0x21fc28d84bf0592 0xa7c023853d0c0a 0x9ec30c89bb0012 0x154c01189df05c2))) (q (q (w 0x112420c83e301b6 0x20741968595104e 0xa7e39f85d11036 0x106414f8b3713bd) (w 0xcb42ca88270892 0x206c2e8873f103a 0x9e44ed89c8853f 0x21a2164cbf11266)) (q (w 0x1dc443084011076 0x219448484a9057a 0x108443682070e42 0x14c4442858d07c6) (w 0x16c45f880db0592 0x131c2e8881b0dfa 0xa7e14f873f1026 0xcb63de85b10f01)))) (q (q (q (w 0x214a1ccc1350ded 0x80c43044bf866a 0x154c2a1853d00aa 0x1e8409a40558392) (w 0x123406884fc89bf 0x134424589a48b2b 0x2f7c27d899909fa 0x1cfc3e98a0c8c0b)) (q (w 0x13c42b8858c8c33 0xfc0b345718c0a 0x15c427b84d30cf7 0x1cfc2e886050c32) (w 0x15c640d84bf0b2a 0x2dc22685b10f81 0xcb40728881093a 0x16c43a5461990c2))) (q (q (w 0x49405086a58ea6 0x39430c86850bda 0xcb444081550dee 0x80c2248861012e) (w 0x14fc29985830b0a 0x131c27885730a86 0x4dc2cc84b309a6 0x16423b8c73f0a7a)) (q (w 0xbcc3d0c73f1012 0x1234012882f05c2 0x276c27b89bb08aa 0x15c429e877117e2) (w 0x174439f84bf0c0a 0x1bf4405829f1036 0x12fe0bb876e853f 0x2c541988a93141d))))))))) (q (q (q (q (q (q (q (q (w 0x1cfc41384070892 0x206c2e8829f0a7e 0x218406688288663 0x99414f40cd8392) (w 0x12342ca857284cb 0xcc4566808c8ae3 0x25c11f873f053e 0x163c16282650ae2)) (q (w 0x1cfc198881b0a62 0x1418580d284cb 0x122c49983db06ce 0x14f41ee82cf04f2) (w 0x206c14f82650ba2 0x16c43c240d38662 0x19ec27e42658f82 0x2fc426985830ae2))) (q (q (w 0x2254199881b0916 0xcc439f829f01a6 0x11ec1de882681a7 0x144c41c8480853f) (w 0xf6c0b380930012 0x134c470803d007e 0x25fc14f82b909ee 0x101c15a83bd055e)) (q (w 0x1e02185c0d30e7e 0xc2a198c7d50b56 0x2052185c2d70106 0x8cc4308097031e) (w 0x63e09b873f047e 0x104c0c785670b1d 0x134c15e84b311c2 0x1cfc15a82b909ee)))) (q (q (q (w 0xcb404688cf053e 0xad418582af12fe 0xa7c02e8ab901a6 0x34c39f8275055e) (w 0xa7e29e8264831f 0x63c069829504f1 0xf7214ac2cf0e7e 0x1cfc0c782af912a)) (q (w 0xcec13c4295852a 0x214c19a83bb1376 0x1744069818f1036 0x209a15cc8130e7e) (w 0xdec13c847b0776 0x63c069873f05a2 0x19c4ee42cf8572 0x63c39f847b059e))) (q (q (w 0x34a185c2b9052a 0x1c2c15c830b0e72 0xc2e42986fd0b5e 0x1c6219dc53f119d) (w 0x1bc041872b0b56 0x9dc16789dc8777 0xf0214ac2b9052a 0xa540c780d30ba2)) (q (w 0x34e018830b0a7e 0x1e3a0c7c8c90ef1 0xa5606987770b62 0x293c2598a3d0c85) (w 0xae622682811412 0x10d430f831b0dcd 0x7c45d283d506d2 0x187404b81911682))))) (q (q (q (q (w 0x1bdc344815b02a2 0x93c07080e5098a 0x19444ab838d170e 0x1174338866b0c72) (w 0x233c2a9873f0aea 0xa54161882709ba 0x5ec3f84191889a 0x384343417b86aa)) (q (w 0x304c5d241f181d2 0x171c32882cf83ee 0x7c412786850d06 0xc2e161857502f6) (w 0x1a5c47983710a11 0x227c127834f0cfe 0x1cc038810303e2 0x64413f82850616))) (q (q (w 0x209c26e873f0aea 0x1a820c8c44d052a 0x23cc1e5819506e2 0xb3a0cac49b0cfe) (w 0x5ea0f8c07301d2 0x6541e7407180e2 0x1ab4311834f07aa 0x9fc0f880710002)) (q (w 0x194422f845d001e 0x19fc34185c70cda 0x12340c8849b0d0a 0x13ec27b846f0ade) (w 0x311c53182e309a2 0x1cfc2ba844d0572 0x233c2a988270746 0x219414f82950586)))) (q (q (q (w 0x2b3c5634001919e 0x17b4418400f912a 0xcb40f686190d0a 0x5ee4df808c80e3) (w 0x34c52d8413104e 0x1bdc39f827504e6 0x4dc46783b900e2 0x3c4708b3b0966)) (q (w 0x1cfc19680010a7a 0x64408827119e 0x1cfc000856b1085 0x20ca000c827119e) (w 0x131c42186130ade 0x1c641388cf0e7e 0x233c27b856f01f9 0x282414f40fd904e))) (q (q (w 0xa5446783a310ca 0x27941014191988e 0x1cfc564882702f6 0x296c2c488cf0a7a) (w 0x298c26980d30a7a 0x233c39f882709a2 0x160c52d417b84ea 0x5ec00741f18a5a)) (q (w 0x12cc2688a630322 0x2184038832d01fa 0x233c39f88810002 0x6467853f104e) (w 0x1664050817700c1 0x1fa42798186801f 0x446788270e7e 0x9943fe886480c3)))))) (q (q (q (q (q (w 0x2efc4e388011102 0xa5441388cf0e7e 0x14fc4404071861e 0xcf41bd832d0322) (w 0x311c03884b30e7e 0x1844678bd10766 0x441383a30fd2 0x209c5e8837307b6)) (q (w 0x29f2038c0010fd2 0x128207ec0d3160e 0xb0c0728301157a 0x21840ed832d089a) (w 0x48414a88270e7e 0x5c42a786a482f7 0x126c28580df0a52 0x18cc4ab838d0942))) (q (q (w 0xcb422682c30602 0x146c2b780bd170a 0x8b4118858b012e 0x1ff4623859102f6) (w 0x220422a80fd10ca 0xb8c17c8265177e 0x1c41a483431502 0x34c39f857500c2)) (q (w 0x209c26e88cf0746 0xad43f4830f052a 0x2f3404b40618002 0x233c39f815102aa) (w 0x15bc42440bd904e 0xd0c17c80bd09f2 0xad403086f700e2 0x233c41380010fd2)))) (q (q (q (w 0x111c000c0d30e7e 0x14661c805080c3 0x206a038c4191551 0x1c1a07ec001124a) (w 0x184567417b9966 0x206c07e873f0832 0x34c37f40018002 0x1f342d5877e80c3)) (q (w 0x61e3a7881a81fb 0x27d2000c0011025 0x6461a986a7089a 0x112414ac30f0601) (w 0x19445d2829f87c6 0xe8215ac2c30c72 0xae61a5800104f6 0xcfc04b886d129d))) (q (q (w 0x13e427b8b7302aa 0x1174332846f0dee 0x126c25982b908c6 0x21e415a86830ce2) (w 0x1bf419885ab0586 0x233c03880fd140a 0x15042a7854b131a 0x204c00080d30e7e)) (q (w 0x1c61a98501078e 0x12a450282f10801 0xad6069873f098e 0x1c61a980710e01) (w 0x28a418284b313d5 0xe8413d80150532 0x3f415a8331089a 0xeec401854b131a))))) (q (q (q (q (w 0x34c467818f010e 0x3f61e388130002 0x25b45e3858309ed 0x3f20c7c5310aca) (w 0xd4c03883cd10ee 0xf6a038c1870696 0x233c23080fd880e 0x2af459f41878e7e)) (q (w 0x81406d82b5893a 0x1ebc3ce8053089a 0xf6c121805f0f62 0x221425984d3034a) (w 0x11141c0858b0b1e 0x1d3c041830f12da 0x61c0c785410a7e 0x4409834b00e2))) (q (q (w 0x101c381405f8e7e 0x1cfc000805f0892 0x68c2b9405f80e2 0x696000873f10b2) (w 0x14fc62385eb1101 0x55415cc6f70a82 0x3a167c1371026 0x14fc0728881089a)) (q (w 0x3e37b8265065a 0xbe628589f30601 0x20bc257844b057a 0x4542c6851b001e) (w 0xb3c04b81510236 0x1a94187813702ee 0x21842a18b3b056e 0x122c0d2853d04ca)))) (q (q (q (w 0x1cfc43283db112a 0xd2c038818700be 0x3cc482430b9026 0xf841188203004e) (w 0x1c0138b988637 0x11f418782ce804f 0x1a9401389051086 0xf8418d80970a86)) (q (w 0x14f406981a50616 0x21941ed88950916 0xd2c038818700be 0xb7a0c3c73f1026) (w 0x1cfc20780d3004a 0x61c26383e10617 0x1c402f886507b6 0x17e409873f0696))) (q (q (w 0xbe2038c9090951 0x20bc28d81770896 0xc6c08a858d10c2 0x1a9416780970236) (w 0x11f40d28543061e 0x99406984c71086 0xf6c44a848b0a7a 0xaf439f88cf1026)) (q (w 0x2eb437b418787c2 0xf840c3830a859f 0x15041b3418787b6 0x1c467853d04ea) (w 0x1cfc26384d105be 0x9c06642f981a6 0x15cc0d08543012e 0x9e4298853f13f6))))))) (q (q (q (q (q (q (w 0x137406982df05f2 0x131c26884d30aa6 0x1cfc46780010a7a 0xabe157873e819b) (w 0x40402a829d0ded 0xd9c2c480070d66 0x14fc2b9854114b6 0x14f426384dd01a6)) (q (w 0x9d459688cf0002 0x1cfc26984d1055e 0x1542a081f080ab 0x34c06682af04ea) (w 0x1cfc26384d1119e 0xa040bb838e80ab 0x11343528c4710c2 0x150c1ac826514d2))) (q (q (w 0x22541ae80971102 0x122c246848504f2 0x131c196805508de 0x17c40984d309a2) (w 0x1560c3873f119e 0x122c508889510b9 0x13e2066c73f119e 0x7c62c881018236)) (q (w 0x1cfa14ec73f081e 0x302400741f183e2 0xadc352813702a2 0x4042c6851b0a86) (w 0xa7450881f107ae 0x218439f88cf0a7a 0x554038800e83e3 0x163415b851b026e)))) (q (q (q (w 0x22541eb84130486 0x25c2a186a510c2 0x1cfc0d2853d03e2 0xa5427b400f919e) (w 0x2cb435182bd0c6e 0x164428d82430a1a 0x1a940bb800f0b16 0x69443081f10a86)) (q (w 0x154066853d04ca 0x233c409805f030e 0x2f415c400f8e7e 0x13dc27c830f026e) (w 0x150c35288cf1026 0x233c02a8813019a 0x15c097820480e3 0x1504254836714a6))) (q (q (w 0xf5c20584f91212 0x33429e800f00e2 0x204c39f818700aa 0xa9c061400f919e) (w 0x282414086a70c4a 0x15040ca8c470d52 0x18e432883d5079e 0x126c33f86830cda)) (q (w 0x204c26e8575089a 0x14f413282c30aa6 0x1e8202ac73f119e 0x281417882f30c26) (w 0x233c069873f0952 0x46c0ee8afe80e3 0x311c28d80970502 0x15042c8858b129e))))) (q (q (q (q (w 0xcb4226805f0e7e 0x2204280845500e2 0x3c467874f0676 0x146c0c840bd9026) (w 0x30e2a0858b188e 0x219439f80bd061e 0x1154038832d1102 0x233c3a785010676)) (q (w 0x1cfa05ec813001e 0xcb444088650186 0x140419d845500e2 0x204c00788cf0e9e) (w 0x233c05e848d147e 0x6d443540bd9026 0x2ac4231850f086e 0x18fc408864111e6))) (q (q (w 0x193c32682810d5e 0xf8c2a083cf188e 0xcb4161844d017a 0x21942a9805f00e2) (w 0x140419d84551102 0x204c00788cf0e9e 0x131c02a832c80e3 0xcec44080710966)) (q (w 0x204c39f800f10ca 0x13bc2ab400f80be 0xa7c1e740558916 0x126c34186390ca2) (w 0x1cba038c2c3089a 0x11241878b8704fa 0x1b41f183ed07de 0x19441ea83cf00d6)))) (q (q (q (w 0x20c39182c30c72 0x15c0298cae80d7 0x80c2a189310b0a 0x14e23c876b040a) (w 0xf5432786370601 0x1124187833f00a6 0x14e29f84d10106 0x96c0f18b6f11a9)) (q (w 0x724415813701a2 0x10542c185730a86 0x1a0c24f80db00a6 0x1c43bf806b0c2a) (w 0x154c04185990586 0x140429f80550966 0x204c02f800f0e9e 0x1c24381873f0002))) (q (q (w 0x14e39f8813098e 0x90c1ee802702d5 0xd644c085730342 0x2f1c2a18531154a) (w 0x154029840707b6 0x20c06984d3098e 0x1d3c280873f0002 0x204a013c813001e)) (q (w 0x1cfc0078001031e 0x13e4080892880a7 0x14c2b981a30b1a 0x9c40980010e7e) (w 0x231c24589d480a7 0x204c007802700a6 0x640d873f0002 0x101c436844514b9)))))) (q (q (q (q (q (w 0x9e24584fc801f 0x15ca029c4d314dd 0x403040559796 0x17e2f18a468003) (w 0x25643b586d90e91 0x1ae1a983d080c3 0x25c5e1812f03b5 0xbcc3e982e1105e)) (q (w 0x26ec2c5858d004a 0x122c246856509e2 0x1b62a086051212 0x1614101887500c1) (w 0x1bdc48685730b3a 0x4455803f0062 0x150c40e8071826e 0x13dc2a0860509a6))) (q (q (w 0x1b629f806d1086 0x25c246807109f9 0x14fc2a1803f13ca 0x22545524071898e) (w 0x17c37e40bd84f2 0x4dc0e48921105a 0x2f424584fd0ae6 0x26cc2a180010012)) (q (w 0x14cc29f854100da 0x1c601b803d00e2 0x1c2061cbf11421 0x1b44d980c309a6) (w 0x1da2036c53f0a82 0x1854427843f0806 0x1b0c39040718c1a 0x30e000877d0ed2)))) (q (q (q (w 0x41c2f189270ef9 0x41c58840cd8002 0x9843d586f701a7 0xcd418780710072) (w 0x178c306403989ea 0x2ecc2b9407184be 0x40834101891a 0x1aea0c3c82d061e)) (q (w 0x12a403780db057a 0x225401c87ad105e 0x61c3be87210ed2 0x14f42b9882d08aa) (w 0x25c0d0823f045a 0xcd42a183330002 0x16242c38101040e 0x14f433087c08073))) (q (q (w 0x1da444a87ad00de 0x41c00087530e42 0xe41208231105a 0x150c1998001040e) (w 0x18201cc30f066a 0xc3c10180b701a6 0x198c4ab85d30bda 0x1bdc5d784b30002)) (q (w 0x150c19a83330e66 0xe429e8455105e 0x131c5d74061807e 0x2ef453f89e481a7) (w 0xe403080d3007e 0x2ef42c740398666 0x48439980cc80c3 0x81c18783350392))))) (q (q (q (q (w 0x150c5de806100aa 0xe601f86f70072 0x1df41918233016d 0x198c306895704be) (w 0x14f448780bd0bc6 0x1542c581c90966 0x1ccc37b8bbd110a 0x18401b8207007e)) (q (w 0x42a1803907c6 0x1b41978333066a 0xbc44e840398a7e 0x45c2c840558952) (w 0x186269882f0736 0x1e6a01cc0390dfd 0x12cc28d85790b1a 0x31443bb406d840e))) (q (q (w 0x2f60a0805e816f 0x13ea066cb1f0cc5 0xb541f041018672 0x63e4b3859c830f) (w 0x13f20c8c3e90879 0x3b44b941958912 0x5600a82968343 0x26d20d2c94d0b39)) (q (w 0x6d625a85a10bc6 0x10fa0eec0570315 0x46444141e38656 0xc7422041f18406) (w 0x9961f583d284b7 0x2e8c0cf81e10195 0x53465541e181da 0x13f4184846c84fb)))) (q (q (q (w 0x68e0d18882852b 0x21b420a84871055 0xa760638672852f 0x65423682ad0029) (w 0x2dea00ac489015a 0x18e4334429f835e 0x2d605a846c855b 0x63a157c1eb18e9)) (q (w 0x1f7c2c0418f8586 0x4b41ba8b188573 0x270c3bf42e18256 0x240c25189ba85e7) (w 0xbe64c6890908a6 0xc261d283a70c45 0x188a185c2ad0d4d 0x1732189c3190626))) (q (q (w 0x115c2364319894a 0xfec083431b8a8a 0x1bc13243238b46 0x83400086c684cb) (w 0xe5c334432d84aa 0x53417f43318502 0xcee02c86808673 0x1ada15cc20f0571)) (q (w 0x52425e433d8a3a 0xcfe130825f028a 0xca61928329113d 0x12820e2c1c50409) (w 0x7443b041a5834a 0xbbc260434f8ee6 0xd4407c8a4085df 0xdd60f4826c86bb)))))))) (q (q (q (q (q (q (w 0xe0604884d311b9 0x7e21c7c4df0ded 0x50409241f982ee 0xa46148846c824b) (w 0xb221bdc37b0071 0xdc429342c98992 0x1afc10782b90afa 0x14fc5f043978bc6)) (q (w 0x225440c88848737 0x25a1d9c3331266 0x24121dcc895142e 0x210a1ddc0071072) (w 0x12aa1decbdf01aa 0x4dc59043c19212 0xf361bc84428797 0x1e2a1e8c7e916fd))) (q (q (w 0x1e5c3c987910b8a 0x236c3dd43d38f1a 0x106411884d487ab 0xfb659c872487af) (w 0xfbe0008b890cd1 0x10063ee81410f11 0x1efa205cb4d0ef9 0x17a133c53704ce)) (q (w 0x87436b4419826e 0x10de07b84aa886b 0x2a2a222c3210605 0xfc37f44478552) (w 0x17423482f888c3 0x9dc53082d1065e 0x118437b405d84e6 0x150c00842d184a6)))) (q (q (q (w 0x1bdc37c8b890b32 0xb4637f803f05a2 0x20aa008c4d70021 0xea421e42f99842) (w 0x9d41ac8afc865f 0x118624684fc86b3 0x201cc0190071 0x3cc5aa446d8112)) (q (w 0x103e2078aa888f7 0x165a146c5a50519 0x94c41044818b5e 0x78e2d681e2893f) (w 0x96a0c8c5a30321 0x2734168425b8b5a 0x131646282d0897b 0x1faa010c5a90041))) (q (q (w 0x16436144d58b5e 0x496126812489af 0x27fa277c0590ddd 0x9cc17d44f19342) (w 0x13ce00087f685f7 0xae2196c0590659 0x641bd42b980b2 0x9361268c4286f7)) (q (w 0xd7200ac1550029 0x16c439b435d800e 0x7c611881f08a27 0x6320f0c0f703c1) (w 0x4130418d8b56 0x154c010426184aa 0x149e2d3871c8043 0x1f9a1bbc25306ed))))) (q (q (q (q (w 0x167c19e45318b5a 0xae62d282b8867b 0x1ffa29bc5ad0e69 0x2540f8455781ee) (w 0x136608f84d883e3 0x422b2c7410725 0x1bd2008c5430112 0xe522b7c7110646)) (q (w 0x4fc36a4571855a 0x161609f86e68af3 0x163e3408cbb0c91 0x25a2cacb53087d) (w 0x317c27b40bb8176 0x2cf4264805509f6 0x165e5f187b880ab 0x1e3c3de80b3031d))) (q (q (w 0x1d222d0c5cb0f5a 0x7443ed434f869e 0x28122d2c7590f06 0x74414645ab80aa) (w 0x16c6072824e8b5f 0x438285e90e59 0x93c55e83048b97 0x17a614083928ba3)) (q (w 0x181648183b50891 0x2b02309c5011239 0x1dda30cc3790fd2 0x1dba30ec783063a) (w 0x554230461f863a 0x96c44b85e888c3 0x18ce31686c68c4b 0x10f4220831707e5)))) (q (q (q (w 0x7cc00e80ea87e7 0x13442c840eb83ea 0xa4a268c42104f2 0x9c4247463f8752) (w 0x29fc288882e891f 0x59c539811b0a46 0xef45ef803f0112 0x4437c4643866a)) (q (w 0x50e0a185ea8c9b 0x1e043ab86030fa9 0x11cc25b87d48bd7 0x13b4275847108ea) (w 0x12de5cd870c88eb 0x270a301c2c30601 0x207a327c281089a 0x134c4b2466b804a))) (q (q (w 0x58e0b181948ce3 0x217c4aa869510c5 0x12042d24673871a 0x1f22240c00104be) (w 0x1f643d987d10b8a 0x4645b8467b8f4a 0x19fc2a188828cff 0x1eba33fc231012a)) (q (w 0x1edc3d8879d0c9e 0x19fe2a4867e8c9f 0x22a313c62708b9 0x19243408bfd07d6) (w 0x1a0e15186228117 0x73c33380dd0b75 0x18c0ba40dd8396 0xb94176849a80c7)))))) (q (q (q (q (q (w 0x324060845e82eb 0x32613b82c88183 0x9e13c8933004d 0x152164c41f0a5d) (w 0x11343b5405586ae 0x2e743ab42e58eda 0x14be1d48680883f 0x12c224fc0e5093d)) (q (w 0x4bc37b4685931a 0xc1631c83048d0f 0x1a265ef83bd02cd 0x281234ac835043d) (w 0x24aa34bc4c7143a 0x318219bc337066a 0x8940c246a188e2 0x8961128aec830b))) (q (q (w 0x2012351c0d31085 0x2c12352c7831256 0x1abe3df87bd07aa 0x1b943788c230de5) (w 0x1ba42e286ea8d6f 0x18b402f46bb8dca 0x1b0e36787108c5b 0xbfc08384e30571)) (q (w 0x102620484aa89c7 0x1bbe161806f100d 0x1e0238ec8510519 0x1b52397c6eb029a) (w 0x2fbc37e4733829a 0x10fa39bc54d0e6b 0x16641f4831f0a6a 0x153c38086d505a2)))) (q (q (q (w 0x150c5f0453580fe 0x1ef43cf87c1019e 0x11540418ba70a6a 0x153c16882fd0a92) (w 0x9441e38737006a 0x33e39b87350e0e 0x30a44908133038d 0x15d406788bb040a)) (q (w 0x94439a80350076 0x445a240cf9716 0x152637b80cf0a6b 0x3dc45f8ad50405) (w 0x1c1c2a480cf04a2 0x1ce634a84548e6f 0x94401a803b174e 0xbf41e3873708b2))) (q (q (w 0x2d0a2a4c54905a2 0x230430146318c62 0x21426e82670cae 0xb44067808905fa) (w 0x16643828709087e 0xf1c04088e70a92 0xbf404284dd04ce 0x33c2ba808905a2)) (q (w 0x1b5425e86f48b33 0x2242a487050e12 0x33e06780850102 0x12f62d183e9020d) (w 0x14141cbc6ad072d 0x5bc24e8693152e 0x171c33b894d096a 0x16410781b50ba6))))) (q (q (q (q (w 0x16454b83968a93 0x141416684e8872f 0x5bc24e86930a92 0x171c33b894d11c6) (w 0x83c0da83710ba6 0x12d415c82eb00b2 0x5bc15489e882df 0x1b3427481cf05d6)) (q (w 0x185c33b88e30caa 0x83c0da83710ba6 0x5be25a82b900b2 0x191428183931245) (w 0xf2418182ca859b 0x1f34166850f132e 0x188c15282ab08e6 0x19dc4a686690c72))) (q (q (w 0x13740348663071a 0x16410781b506e2 0x1dcc07484b50572 0x11340eb40e98c5e) (w 0x1394074826f05ce 0x2a5c15c8677129a 0x137403484b5072e 0x3a60a581470ee6)) (q (w 0x1a6c189803f0f31 0xe5c37b817701d2 0x5bc0a08549152e 0x6d41b884dd00d2) (w 0x12d415c8059041e 0xa32074c7730faa 0x174c30b80e90396 0x1dcc02c84dd00d2)))) (q (w 0xeac34884c280d3 0x102411c40e9875a 0x1f4c291416f81ee 0xbb441141d78d12) (w 0xb2e515859084df 0x122405681550529 0x52b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1572993),(7,76473487400253688637006030),(8,1581239),(10,72846304045474638944657577),(12,139104932995265),(15,12175328513094859710491),(16,1035928528602734689),(19,9187564032779678744752),(20,9150620989088540393569),(25,8486466157489234174016),(28,1139547611097399374),(40,136352328237113),(41,1139543211641249949),(42,8892389113699075989684),(44,516155),(45,6973711533609990865030),(46,132506923425997),(47,576496490592534576),(48,9335137998015013953709),(49,93694961032858202682998803),(51,76473708761179823164465352),(52,614088988508747883508341940279),(53,12765664863547799822362),(54,927805851984052285),(56,576496490592567352),(60,1053956124809027731),(62,576496490189807633),(69,539804122564168692977491443774),(71,222104838832168),(77,31131758528153741401669642),(78,13208413748962376736809),(81,626472622208528145703354466485),(85,1085468127255675049),(88,8855450582408893153424),(89,9298240005718076661856),(90,8560329705973257519281),(91,9150512907648506642489),(93,1139531664017686696),(94,4722875425365827190831),(96,1612345298024603689),(97,792349332072929274772731707448),(100,9187564045424532250829),(101,626472622208523650349258932396),(102,4722888963653842223154),(103,8389353535),(105,9335137998013873062076),(110,7870322661647908724924154431004710),(116,68457757101329665834318440583970627664),(117,6368939076971017257972522568499240),(119,1058442681200779430),(125,1139544861982597307),(126,139103322202322),(128,1085497266461343889),(129,213856219643910),(131,576514084792041534),(137,8634058074443668545626),(142,8855504605810728960144),(146,11142342363015744405542),(147,8043483056850581823504),(152,8670983143871089344719),(161,279805581928444819058503049233),(171,109412029908202684592807978),(177,1085494517749522601),(180,133055605555339),(181,73148646149317541103812746),(183,9298240006267967332527),(186,1630361895557537869),(189,128658296430691),(190,7342742365850772844723108072390698),(191,38689205305894383349358621),(192,9298167937122211668057),(194,133603616317621),(195,129207314825423),(196,133603280773267),(198,76472675203001665288912952),(199,38689611206323248063561770),(200,1585335794821455960),(201,842274297670394003),(202,1085494517749383337),(206,8855446057364291846193),(208,106115422871725),(209,9335169527061367193785),(210,4722848421910810181674),(211,1135041812513849533),(212,96768767647783),(214,11621863147636018077725),(218,4612208498113751007292),(224,102816753836202),(225,8855473062466562695215),(226,102816619511975),(235,5132063721132262641663872142262416),(236,11142887342002573631535),(237,76473450479738993235148974),(238,1089987120515678387),(239,136902151184556),(240,5132048865245557208181454417551531),(241,1585329197751697425),(242,1053957225595887754),(243,136352328261814),(245,136351858475181),(248,1139547061408456877),(249,1414163272303001642),(250,1414163272303001626),(251,1414163272302936090),(252,4722884429266077171738),(254,103366643826731),(266,15089729419808250069021),(268,1049465171377447046),(271,129205167079599),(272,114852675792881974466011165),(273,37478951172067865624117276),(274,1094480824873951402),(282,9150666047630171045977),(284,129205234262191),(285,9150566911255912357917),(286,626472622171585121259710243024),(290,34156102444244244965580829),(292,9335137990317962666160),(294,792356585258722914493996171311),(295,13355924648408021327914),(296,1523775),(299,12617998475),(301,1585329197751664719),(304,1441187619047702576),(306,12765583798203610259485),(307,1080987069696835665),(311,37480722275687667310362664),(312,75264524637605818181296335),(318,111225787599529899735916561),(321,5111781311527983705351631355232316),(324,846849518089030855946956030024),(326,1441220604597854264),(328,8560329705973458714759),(329,1990742),(330,8892371099300633370793),(331,9335137995815923720368),(333,1058466322848481478),(334,33853797224871843798065196),(335,59822521210098784730594229708680224808),(342,22482518078),(343,9335169526508725649581),(346,267427391051787510490409328682),(347,132506990485680),(348,563009333223759931),(349,1139545410597724360),(351,27506161805062804009533446),(354,139104597278893),(356,1139544310683238557),(357,9335043406478376927403),(359,132503232192558),(360,639039),(368,747788327911460538985312804902),(370,8634112156672665083962),(371,1630361895557636173),(375,33853944816850376856010792),(377,886434588447054839993682411584),(380,8892344070006086434985),(381,1117025214175879373),(383,68723839295536),(384,183623811194954),(385,183623811194950),(386,235850546364486),(388,1837521980254511180),(389,316944992623171196288982704190),(390,8892195431967533416464),(394,8633913996085943459883),(396,4888642614005963576724028493488272),(397,1053969871657287846),(401,563003285104476189),(404,1747449987371507729),(406,35738087718941),(407,12987084355170791555159),(408,38689426653311919024750614),(411,8301976199303757439023),(412,563012080190840849),(413,576514084523606075),(414,4612231017211466842174),(415,960738189273935717818543079441),(418,132503030833198),(419,76472823096764262253977747),(420,1008923428546789520),(422,108202698242195238399959087),(423,9150449853955188408377),(424,129205167079563),(427,1085496717980950733),(428,139102919516373),(430,1090000314990772363),(432,4722803382616337235985),(433,100954604024655382099796042),(434,133605361270931),(439,7627107077052457967525339045756980),(442,74960522106096258303525032),(443,576517380843626538),(445,9335174030111171772494),(447,626472622208528154501192302766),(448,9335169526511208628397),(450,3121467),(452,1860050425496748082),(454,3416435),(455,8486322025807008301102),(458,12322934004626561294353),(460,96768433111086),(461,127008627146841),(462,139102919475357),(463,1135036313412231375),(471,4427619445341766123592),(473,9335137998014544224463),(476,76473450479735145682534568),(477,8634062628076712738963),(478,1139543212648169641),(479,136354476007638),(480,136905037275306),(481,2596455474971368998528150712025150),(482,9150688575525389566132),(485,9335137998015349202993),(486,626471412618535671879473528988),(487,1558296054712647754),(488,132505983983792),(489,7505090787060779112545627602010162),(490,8634112177563386011744),(491,1139534414541709485),(492,130306826453197),(502,916146356987535491015058538524),(503,28724166703),(505,123323420685049545634807887),(506,1837521980522823709),(510,1085473625686343726),(512,9298239982621621100591),(513,27717009467),(514,1135009371148263485),(517,8265006121920630620221),(519,9335169527061702992077),(520,8265136760949474590864),(523,1761394),(524,797207507151339576),(525,118205889585269),(527,8634112154473641828406),(528,139103053611165),(531,12987070839973862924305),(532,7140032177226189398194074076061783),(533,1585333595798102089),(534,100953940049995807582715983),(535,8855419053355559501905),(536,316947410622438421332469669935),(537,109412398870107956041179215),(538,5756032738067560767504),(539,1062978719843836079),(540,4464548965584940433470),(541,8265123242997524987979),(542,1585337444088905816),(543,1585337444088905808),(544,1585337444088873040),(545,76473561110659443088392348),(546,1504264403250888721),(547,36271648864106050285371436),(551,93696215650149293718151206),(552,1094504467595583658),(560,1121528812326477993),(563,1049465718582927530),(566,1843329),(570,500936854921891544670650188451273482043436),(572,8486484144393913065499),(573,1085496717980688557),(574,1139543212648112304),(576,6490985163970653630572395797905455),(583,616566985831266862540575596744),(584,1008927827197239452),(587,103366643818671),(588,63145347830456800377835441619514777626),(591,91277847448039477437923375),(598,8670987647470515396778),(603,1139547610761625714),(606,563003285842821182),(607,8855274888140710928435),(608,33853944816841031007174696),(609,61147003124512628533347499552801423432),(610,436897547064696849),(614,76473708765686172778922184),(615,614091105900292572028834799814),(616,9335137985368885264541),(618,11806479219254303776797),(619,11806492703664504242205),(620,1135037413930401981),(621,1139543211641364653),(623,8486322025807343861928),(625,316950433158321367939996434491),(627,8855301932278463569979),(631,436884901942657053),(632,129207784661197),(633,74961887183172657987985472),(643,7708172398800220013494626989596701),(649,36574175444400737622671416),(650,136355885252787),(651,1008924522420543584),(657,9335169527061702738093),(659,4464621029226359275576),(660,37480832969660159670714408),(663,4722911471756710117438),(664,508960090113040454),(666,12952526895),(667,508960090113040446),(683,9298217483319410811053),(690,12618608822715979284559),(694,544988887400448062),(695,1134992874514546750),(696,38689795655747387626340369),(699,96723215973956399202287664),(700,79169199677487),(701,63140926257732844179407098236942032968),(706,8264789916149141086255),(711,623984045235574551670631891006),(713,1008927825452310672),(714,12987642854852979859536),(715,9298212975317508284491),(716,68727060783167),(717,8486322008206566809616),(718,28455206974),(720,5111761502069503500065462410526762),(722,9150666030035837517881),(725,76473450479738995181469876),(727,11806479223652350386231),(728,109411734719758510718410799),(729,13651153631026661179442),(730,9298244509318174343337),(731,8966171564951662051462),(732,1824007880823758854),(733,213308745809960),(734,224853617901608),(735,3187019),(736,9298086821201158496334),(737,96720965417136211108544568),(738,111829881547431942942285874),(739,3547451),(740,8855473083357954695207),(741,76170591758964641236123710),(742,72846488503903778604712080),(743,8596691704486682132559),(744,32342381646400779262148650),(745,28992077886),(746,220455571390504),(747,28186771518),(748,12885418039),(749,3186983),(750,8633913992795529773222),(751,76171219020328988810018988),(752,3187015),(753,27717009470),(755,1085491220020134095),(756,12618036865563303231567),(757,6490985162157264901185089604927536),(758,3547439),(759,11806479223652350410805),(760,1049465170840576134),(761,1139544860908855483),(762,11437499272096421175334),(763,93696215596106098189680687),(764,4722645732437975711782),(765,3547447),(766,120960977658003),(767,9298167939876360110236),(768,38689869393186286123597850),(770,614091105974079552172769075408),(771,14020088512500852293692),(772,129205167022126),(773,76473708761182573486997692),(777,15235211379),(779,3547457),(780,1085495068377948360),(781,9298276038911934242894),(782,8855365002463449587776),(783,8855274878243026100282),(784,222656742391880),(785,224306009833544),(786,34155954870290006558785615),(787,7261360160768925175141195976376392),(788,1695790),(789,21269980672137193424543189720009203790),(790,72541969292404120854446136),(792,101252260268172000826359825),(793,72541969292404120854446140),(794,562985691710357533),(795,3481935),(796,3514703),(797,1080943079768596527),(798,3383639),(799,133598783742041),(800,3449175),(801,76473708761182573151510672),(802,3514711),(803,13577312604388663763017),(804,576514084792107070),(805,1585329197751664657),(806,1581110),(807,59487983428382150590640564383324520527),(808,3514715),(809,1139543212648317130),(814,4612231017210124419128),(815,4722911482202137542712),(816,4722884429816101527578),(817,27918336062),(818,9150620988537844391975),(819,1747432393037717551),(820,28723642430),(821,121510666289355),(822,3449191),(823,1504258905759932423),(824,9335137995814782705837),(825,8458391268877788209022059355234330),(826,563003285842886718),(829,7505090788874315469965556129333298),(830,14020088508102268911676),(831,139100771770541),(832,576514084523606078),(833,1837517581872365639),(834,129207046324394),(835,11879669806),(837,200666509836360),(839,114363102478407),(841,562985691509047338),(842,8966176068551356530822),(843,76473450479738995382894798),(844,7626800101776549144912080545464376),(846,38689869460746876463071270),(847,4722888963654916128830),(848,886401642377635721902182293551),(849,9335137998015416565948),(850,7464521003396424265348751452274735),(851,100949254004974105169363023),(855,7342856270845887814182767992504394),(857,986399381686542483),(858,4464634545523806371902),(859,7505115550092362133623752429551632),(860,4612231017210392854588),(861,7505070978810781671668024774901776),(862,11585118278274758623261),(864,66524816007216),(865,1134969232866893871),(866,8486430115490425069607),(867,576496490592567344),(868,3383667),(869,4722848401019082522671),(871,563012080190840879),(872,316947410474810426097557692478),(873,36573880323514957748928556),(876,576517380843634735),(886,12987435648588190589020),(887,856689267750810177992959418397),(905,544997681681326127),(909,62126769537071),(910,1589839392301080632),(916,1504255607157899281),(918,106394770266998495117312097),(919,8633940996796946661425),(920,4722911475605067776056),(921,79172421034033),(922,12886392895),(924,71032878427053301903212678),(928,126449676312647),(929,123707943551004),(930,37782916796574629567627293),(931,132504104607790),(935,2039922),(941,1761334),(946,6369300608055669179713394143805487),(979,586854611499638768355952361643),(980,12618554794363857715222),(981,8597218666330316988586),(986,9335174003719671251119),(997,12987084341976249262157),(1001,1139543210836074669),(1008,4722848400468722704410),(1010,968387183005720710),(1012,14832836817),(1014,8670987648019868377263),(1015,827016490278177914252004163601),(1017,3449209),(1018,596758433233301074223645048888),(1020,2535600816706752579998725724938257),(1021,864759854173741120),(1024,76473745654671269923790993),(1030,842273747042107549),(1031,8855473062466563088465),(1032,3481959),(1034,132503030800430),(1035,4722659249833994739754),(1042,8855419025868775497821),(1045,1085495068646342832),(1047,1139543212648317098),(1048,1360145915297792047),(1050,1094477525801844870),(1051,11437526296992653131814),(1052,1053958323832209555),(1054,72846340956976084891861126),(1055,139104596893867),(1057,1139543212648366288),(1058,842269349062525062),(1059,846779546565206150),(1060,1139544862318362829),(1061,98967926169768),(1062,11806492703664571375664),(1063,3514721),(1066,139101174472872),(1067,3449143),(1069,279803768429039432424491483185),(1071,3416379),(1073,111829918476942290041921591),(1075,3099395317540793450536),(1078,139103322218696),(1079,11806492703664302841873),(1080,139102919450829),(1081,13208332681418425950255),(1082,3481903),(1083,2039894),(1085,13892731014),(1086,1139514622124327080),(1089,9335169527061367193780),(1090,1139544862318485724),(1091,123709286916303),(1093,3383607),(1096,76170370280882236046180414),(1098,139103053766856),(1099,2892119),(1100,3416445),(1101,9150593972441799458873),(1102,14698561611),(1103,213310893555784),(1104,139101174456498),(1105,136343804387383),(1107,1058448728581857446),(1110,1085473625686343855),(1111,1761382),(1112,1040437628540108969),(1113,7505115550093248009750285254524978),(1114,126451555590243),(1115,842272648134213766),(1117,842273747645841542),(1119,8671010152272834715817),(1120,3383631),(1126,136355549806721),(1130,8486340029205837258813),(1132,11437499272096421175318),(1135,139100771754162),(1139,1135030266030686301),(1140,8892371093803075444872),(1141,11745247370),(1142,7084252354570109820987),(1143,11806492703664235683857),(1145,3449203),(1146,9150639005139001606187),(1148,132502963200105),(1149,9298244509318241452204),(1150,76171219020309195453202601),(1152,623996742093032377855052742828),(1153,9150670557827942711496),(1154,1053962723422486666),(1155,986406528444915883),(1156,2040035),(1157,103366643867795),(1159,13892731018),(1160,8486484158686758821927),(1163,5111721884059052973199791316623516),(1164,123709622509772),(1165,7084401006900703273116),(1167,1892466),(1168,12550873269),(1169,1892438),(1170,136904298930380),(1173,1080969473349263407),(1174,7084387452663326171179),(1175,1053945129088696458),(1176,1089975025887764626),(1177,132505379938511),(1179,1918659564040838266886),(1180,32340684347767820887670790),(1183,1859767),(1184,120410953302163),(1188,139100906021032),(1189,8634112159971199967296),(1190,3481963),(1191,139104060407989),(1192,14698561629),(1193,9335169527061367455956),(1194,11585073225236054728730),(1195,3416427),(1197,1103514963975757970),(1198,1843264),(1199,1103514961828012178),(1202,1085497268072218825),(1204,9335151511563212128460),(1206,132506252378321),(1209,106115422855338),(1211,126447528566823),(1212,704566),(1215,1058466322915647686),(1220,38689574245281106435366974),(1221,4612122917624525439038),(1222,1859799),(1223,11806479192865823457309),(1227,13356005721448725102666),(1230,9298244509318241820880),(1231,32039633624114613744893979),(1233,1139539913509298381),(1235,9298140877039728304144),(1237,13577348635934797389872),(1239,8670987639222433071242),(1243,1612416766616289350),(1245,8486466158589753508040),(1249,13208413754460270772294),(1255,1139544312226996437),(1257,1139544312227045589),(1265,1842040971433844776),(1266,128654538801323),(1270,1139540462862344379),(1271,14765744211),(1276,11745247366),(1277,139102919499964),(1278,1139544860908806301),(1282,76473450479738995181469900),(1283,32039633637626512138633243),(1285,111225787599529900205940815),(1288,9335174027361318961352),(1291,1139543212648267957),(1294,1062978719844114637),(1295,76473450484245341574242449),(1296,13429788193594314154028),(1300,132506990485703),(1301,130305953980587),(1303,1139516821147680944),(1304,198465338834984),(1308,9335106446426121814154),(1309,139101174456490),(1311,132506990739537),(1313,1089973926376063122),(1314,1139543212648243401),(1316,129205234262155),(1322,129205569806509),(1323,9298244509318174605513),(1325,599233709292125307270466224332),(1326,626470808782878213465190285513),(1328,1085496717980852429),(1331,1441220604597854256),(1332,1139547609687875765),(1334,846779546564903046),(1336,297140974715081595626671513649),(1338,9335137998015416770772),(1339,842273747646120104),(1340,132502963167313),(1341,8892393620597372199057),(1343,1139544862318100653),(1345,1085473625619234989),(1349,36271648864101102483046444),(1352,13651153627726985224245),(1353,129207382008015),(1355,1842034374364004401),(1356,41875732783973988844894913459260096719),(1358,9335137998015349399721),(1359,133603213525139),(1360,205064556347464),(1361,14020088509750865256508),(1363,13355924648406880313355),(1367,12618090910408166268950),(1368,12618090910408166268998),(1370,10847144907794660253719),(1371,1117012018962530509),(1372,9335137988668561154249),(1375,132504104632497),(1377,13208337187768711438383),(1380,9335142492817742848157),(1381,205060126621702),(1382,9335137992516986142927),(1384,9335151511563211866289),(1386,106115557187752),(1387,1914089222441812010),(1388,13429788193594314203180),(1389,1819489987075645487),(1390,12550840490),(1391,1085473624813813926),(1395,9298086833846011830353),(1400,1085495067035623600),(1402,1049465169229701254),(1403,13577312602188029632529),(1405,9335092953221707718855),(1408,8855139796093801996316),(1409,1950092726733496362),(1412,9298023808193931870364),(1413,9298023808193931911324),(1415,1089973926376104075),(1417,8929093429220057890962),(1418,8486515704233438339277),(1421,37782510950181812616658984),(1422,1612416766616289318),(1423,1878064824006098994),(1424,9335137998015349260457),(1427,9298240006267967332522),(1428,11806479192865622056977),(1430,139102919409821),(1431,1089991520709853330),(1433,8486511180284925698087),(1436,13651113095330943262770),(1437,1121528814205796553),(1438,129207784546474),(1440,921139219441970303187357696050),(1444,162181455118376),(1447,129207717552333),(1451,79172421296209),(1453,103366643802285),(1458,1121528813467541680),(1461,1094480267869478976),(1462,8670951612624236003466),(1464,139100771688618),(1465,9335169526511208620205),(1466,1139539913509036205),(1467,1135026963334570077),(1468,9335137971074227364009),(1472,14429921343),(1474,1139543212648366256),(1475,12322906976431257542726),(1476,12885418031),(1477,12886327359),(1478,1008906383766847551),(1479,8929070911222122463378),(1482,12215238719),(1487,819750799357239312),(1489,9335151511563211866284),(1491,71032730812578761746538634),(1492,584370569769661852843879432209),(1493,623994626140594960057253593254),(1496,1085496717980590253),(1498,1585329197751697487),(1499,11806461178466844139537),(1500,111225640025577860217970735),(1501,139100771664029),(1504,4722848418062922276926),(1505,1139547610761617589),(1506,9335174003719671251113),(1507,1085491220020134100),(1508,1139544862318485692),(1512,132505379938449),(1513,13355929156955920621615),(1515,123159664599129),(1516,61479310120983581885907971940762877992),(1519,1139543212648169648),(1520,136354475982937),(1523,9298280541963685331113),(1524,102816284008615),(1526,1135030265493815389),(1527,12214345791),(1531,12322888965331752706065),(1532,13208386729564038815782),(1533,9150454358654328373421),(1537,1085495068646301872),(1538,309514329703889416103032922159),(1539,66196141973266030593261632),(1540,129206173704365),(1544,1139543212715114672),(1547,1085497268072161425),(1548,1010270902270517682980094640178),(1550,299616854461565931802300153900),(1555,8486150848334338334799),(1556,9298023807094487400604),(1559,108202661326189092844003375),(1560,1121528813870096557),(1561,8670987648569691291822),(1565,136352327213111),(1566,8043428987816060264527),(1575,113643491624268673533354039),(1577,1139540462795194525),(1578,9298244509318241558704),(1580,120960977551443),(1584,108203104088588605979025455),(1585,1139543762806513837),(1587,9150639005135377129515),(1590,1080963428250927248),(1596,79171347423311),(1597,113259362132049),(1600,138548934877277),(1604,131955220553809),(1607,76473450479738993033724076),(1616,1058470170803527819),(1619,9298244509318174482601),(1622,1499250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545478 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2212166c46b1761 0x11f406942eb8492 0xc4e1c5830285db 0x1c21c5c3e30c91) (w 0x2f7a1c9c9e303a2 0x18c422242ed85da 0xf260378718872f 0x270a098c1310dfd)) (q (w 0x169c2ce88110d1e 0xec437f888705a2 0x1b4a204c3b70e1e 0x15f424e81970212) (w 0x1ac435f894d0aba 0x1a7c2f1859d06d2 0x14742cf865d067a 0x19c48187110966))) (q (q (w 0x1c1c226870f05c6 0x4dc091839880cf 0x42c04c82a108ea 0x117c4e1849b01b6) (w 0x20444a68627034a 0x148428f82bd0d22 0x1ad420485e30b3a 0x19c38585a708e2)) (q (w 0x1c1c2a3870d089a 0x1c3c1da83a30706 0xb4448c82e3076e 0x1c241d886ff110e) (w 0x1bfc44381310a96 0x2d3c38140678762 0x1c4428e86b50b32 0x151c387870d099a)))) (q (q (q (w 0xec448c83b50746 0x1812085c3b70e0e 0x1c2c4b682fb0992 0xec448c83b70216) (w 0x33c381410b8a96 0x14d45c541318e22 0x84c35c42fb8dee 0x11ce28e81b48813)) (q (w 0x25e423ac24b12b9 0x1b1a24dc3830913 0x188c10386fd152e 0x21b41eb8ba30be6) (w 0x147c4e1871104fe 0x19b40cc851b0a3a 0x126c2eb87310d6a 0x246417183b50746))) (q (q (w 0x1c2c23885a700ce 0x1c3422683b70e1e 0x1c242a587070a8e 0x38424e43b58216) (w 0x9fc31185bd0972 0x30428f894d1386 0x1ad42ce866d0332 0x1bec02c85d70e62)) (q (w 0x151c386844d076a 0xe8c38585a708e2 0x42c384891905c6 0x1c3c2a5870700ce) (w 0x7343694059876e 0xedc2a5823c80cf 0x1661d8805912da 0x1be4028824b0cbd))))) (q (q (q (q (w 0x1c442cf86fd0a9e 0x1641d180890e1e 0x164388841b076e 0x23ea02cc3b70e1e) (w 0x440ac8c5517f6 0x263c2a780508183 0x174c30b80830dea 0x1c3c2cf80890dfa)) (q (w 0x42e1c184890e22 0x73606d82bd0d09 0x42a11ec1371805 0xab45c3410b8a82) (w 0x4dc360895c8497 0x25e414782b1107a 0x21b42a0870f0706 0xa3e0858059178e))) (q (q (w 0xe841a5846d1311 0x1bfc52e8709051e 0x1c0c43683e312da 0x1645e38547080e) (w 0xe0c4bc84750216 0x11f40218642851f 0x1504147828b099e 0x25b45e3886d080e)) (q (w 0xd64145c0590216 0x11d45e0428f8216 0x1124187838312f2 0x281438480890002) (w 0x1bfc13b854708aa 0x42c14584150bce 0x152c147870300b2 0x17c2a0805080b3)))) (q (q (q (w 0x21c36a814d0002 0x1d6c0d580590e16 0x1c3a02cc49b0dfa 0x1144386410b8a82) (w 0x20c19686f48517 0xab61078710851f 0x1621acc44d0865 0x6a40f943b18112)) (q (w 0x5dc2fd85c70bea 0xf941f3889e8353 0x17d409181f2876b 0x6438543b782ee) (w 0xf5e2d485ad0e1e 0x1c1220ac5a30e22 0x5220dc3d708da 0x7a406582950a96))) (q (q (w 0x8020f8c45703e2 0x10ce5688295833e 0x25c219822b0471 0x8ac0ac8153029e) (w 0x54c490826c82a7 0x2e042a844338456 0x113424e89570cc6 0x36c21981f10e0e)) (q (w 0x68c10187090966 0x54c13682390f6a 0x8ac008870d0836 0xec41a88a082a7) (w 0x54c115820301ea 0x1c2c2d6810682a7 0x105438241a39912 0x220c2b4883e83e3)))))) (q (q (q (q (q (w 0x45413680950232 0x2fea08cc22b16e2 0x4441f81150a5a 0x192438244158456) (w 0x46420a89728837 0x15cc1f083cc8233 0x34406a84a50112 0x25c10181dd178a)) (q (w 0x2e8c07d80810022 0x472068c0190456 0x24c0cd8a2f010a 0x6407d88a101a2) (w 0x3560c3804081a3 0x3fc06a8a1d0845 0x257c0ee8005000e 0x224042820106fa))) (q (q (w 0x34429985830406 0x8ac00889090102 0x34629e811902a6 0x3342fc83531221) (w 0x1ecc2d687ac81ab 0x1efc0a1878e823b 0x1cec3dd87530dce 0xd4c58f414384ce)) (q (w 0x354094811d0bca 0x10417e82d10dee 0x224380870d02da 0x3fc25283df0a7e) (w 0x257c0ee8005000e 0x36c09b81611142 0x146c04b8203178a 0x3442f989ed14d2)))) (q (q (q (w 0x8ac00880190a7a 0x61a068c11902a6 0xf407f800900ae 0x3561008203006e) (w 0x47639e82530ea9 0x21414084c5173d 0x441688b8d023a 0x4741eb8680823b)) (q (w 0x1c0404480d117c2 0xfac324416182a6 0xc7c37f80d50e06 0x1b5437a83d702c2) (w 0x3445f0811d0232 0x2040a987010112 0x22438280850456 0x32c0cf8ba2823b))) (q (q (w 0x1acc59741618402 0x67e2d48440830f 0x1a021c5c38b0175 0xf361eb8163061e) (w 0x94c1e6838b0401 0x2f8438286f707ae 0x34408c81530456 0xe2e044864d023a)) (q (w 0x49e32581270879 0x213c382843d104a 0x1bdc1298668879b 0x19340a98081079a) (w 0x2244668be1010a 0x16321e6c38b01a2 0x61c4fd84a50a2a 0x58451d83cd0402))))) (q (q (q (q (w 0xe2c06881190456 0x24e2068c11d0a8a 0x208cc17902e2 0x1c32000c46d03e2) (w 0x44157411d8526 0xccc26741618032 0x2f620c3c4930562 0xf8c33941f191e6)) (q (w 0xac6288870c8527 0xe2e48280570409 0x1c320b4c16902d5 0x11cc3c143cd953e) (w 0x1bda1ebc7890f02 0x118437b43df843e 0x10ce0008668882b 0x3aa179c2f30f05))) (q (q (w 0x31606281770396 0x1c32075c15101dd 0x140429c40ef8a32 0x11b6280853a88a3) (w 0x115a23ac8350e19 0x413144578a02 0x976000825c84c7 0x11020c5c5010315)) (q (w 0x421e44418002 0x12260008560887b 0x1572249c0010ac5 0x42af449b8002) (w 0xd9e28083668973 0x1602262c00109d5 0x427444c98002 0x13a6000857c899b)))) (q (q (q (w 0x15fa21fc001087d 0x14042a844eb8002 0x97e000825e8a07 0x2132276c00109d9) (w 0x14044ad45058002 0x115628084548a23 0x1c3228ac0010c91 0x14044a9451993a6)) (q (w 0x14b600085e28a3f 0x174a29ac0010cbd 0x42eb45398002 0x14f600086628a77) (w 0x1c322a2c0010b39 0x42834547939e 0x15262808a5a8a0f 0x1b421b2c3650e19))) (q (q (w 0x420145518002 0x1576000862a8807 0x1a022afc001102d 0x140458945618002) (w 0x15a62808b0e8ac7 0xf120d3c501034d 0x45e043c58a02 0x15fe000869c8afb)) (q (w 0x2e3a0c4c1890e19 0x434f45818a02 0x16665b5870c8b07 0x148a083c001020d) (w 0x140444145238a02 0x32e28080ca8b3b 0x1b2a24cc0010931 0x4363459f8002))))))) (q (q (q (q (q (q (w 0xdbe000836e8b47 0x21ba2d3c0010bf1 0x436c45a98002 0x15ee000857a8b5b) (w 0x10a22e9c00111dd 0x421844298002 0x175e00086ec8863 0x19822f1c0010d31)) (q (w 0x41e145e58002 0xa0e28082828787 0x5fa051c5010145 0x1404631417f8002) (w 0x17ce000872c8bcf 0x1cc22fcc5011165 0x411046038002 0x18162808ac88443))) (q (q (w 0xdfa03ec00100f9 0x1404207437f8a02 0xa60008028881f 0xdda1b0c00106c1) (w 0x42bb43778002 0x170e00085c28aef 0x1c32315c5011261 0x140430d45b78b6e)) (q (w 0x18be00087ca8c37 0x5aa300c0010c01 0x402f416b8a02 0x3e280800e80bf) (w 0x7e2318c50112bd 0x426b41f98002 0x936000824c89af 0xcc219fc001067d)))) (q (q (q (w 0x40d243318002 0x63e000818e834b 0xd720f0c50103c1 0x419d435d8a02) (w 0xc2e000830a8677 0x1652197c001065d 0x14041e945958002 0x190e2808a4287a7)) (q (w 0x3322c7c0010b1d 0x42b840cd8002 0x19262808b2e8ae3 0x22a326c5010cf5) (w 0x4319408b8002 0x1c600080708c67 0xfca32ac0010fc1 0x18fc38643f38002))) (q (q (w 0x17ae00085ea8c7f 0x1c3220cc0010831 0x61438642c98592 0x896112870c830b) (w 0x18b205ec0010179 0x4271462d8002 0x75e28081d689c7 0x77232fc6950e19)) (q (w 0x41c941dd8a02 0xe5e00083968727 0x92a297c0010a5d 0x420d424b8002) (w 0x600081268837 0x1dba093c50102d1 0x441a3416989ce 0xd1e01d80350012))))) (q (q (q (q (w 0x139e3d680cf0f89 0x140647381a30b41 0x1dea11dc23b0f85 0x14a20bec77f02fa) (w 0x524250849d0582 0x1b9410e844d029a 0x43438f87af0f1a 0xd445f8738843b)) (q (w 0x3dc56e81a1012e 0x17f41a484248cc3 0x2457a8ba709fa 0xd401f854b0112) (w 0x5bc0ac802f15be 0x20451d8661167a 0x198e008803b01ee 0x13242cb83610de5))) (q (q (w 0x1964296889905a2 0xa0a264c5f30cae 0x165c180428389ce 0x13ec1688607061e) (w 0x12cc460852d1132 0x17cc26486570cb2 0x241c47384170506 0x2f9c3d5870f007e)) (q (w 0x81c56a8c55194e 0x22404081590022 0x23f2141c663010a 0xfc1a144c98122) (w 0x198c2a080c08b2f 0x77c07687aa8cb3 0x12160ac8011090a 0x1964242892103d1)))) (q (q (q (w 0x4414188ad0992 0x110a141c1590cc6 0xfc27e834908a2 0x241c04b808901ae) (w 0x28bc1c08921010a 0x20400c8a3b0456 0x56414184170a96 0x3d40f084748507)) (q (w 0xec51d822b1142 0x211410141e18506 0x33c3af41898312 0x10ec35740cf8ea2) (w 0x25340d187bd0877 0x15a41c544438a8a 0x198c00889070ac6 0x239c098844288a3))) (q (q (w 0xa0c331803f08a2 0x152c20b808103c2 0x14b435f41e18112 0x1c40e8810a8507) (w 0x1bf4085c1e10bb2 0x110e101820703c2 0xf4432e818d0fad 0x17c457843d18746)) (q (w 0x1f441e883a10532 0x1c3c2f581d10e5e 0x14b430685410a96 0xfc2ec81ab0076) (w 0x7843c0812f005e 0x42a1e8c44301ee 0x15c228c201040e 0x110c07b878107a2)))))) (q (q (q (q (q (w 0xf4620b88eb03c2 0x1272221c51d0971 0x2a4226824f00da 0x16ec03a85db043a) (w 0x14d432e85210446 0x2fc0868545129a 0x25c0f380d880db 0xe8c1d082990566)) (q (w 0x6e441b800b00da 0x36c099816d0306 0x170c09b820116b6 0x42c0e886c1040e) (w 0x7b409089050dfa 0x105c01d802f0356 0x14b430685410e1e 0xfc2a5853b10ae))) (q (q (w 0x17641e8849511d6 0x114437e406d83c2 0x78403680a980ae 0x784054406d91d6) (w 0x7441d186028153 0x15042f8870f0742 0x176401d86fd0a96 0x2a4237803f03c2)) (q (w 0xd43ad88eb00da 0x1bf45f7807080db 0x12640fb40a980a2 0x36603783f10426) (w 0x1af2085c31f020d 0x42c3bb41ad835a 0x15142268ad68217 0x1eb41d487b683c3)))) (q (q (q (w 0x7cc1c284e883cf 0x1db42bf876a83ef 0x8762388bf88427 0x133214ccacb0a55) (w 0x3062159c4c5088e 0x31843a44385952e 0x216a1e8c76d0ed6 0x31843a54447864e)) (q (w 0x1952228c77f0f02 0x1bc300448582ee 0x81c25984e88933 0x13360448050898b) (w 0x14ae55786410a75 0x8522b1c6570881 0x1bc418482610ba6 0x18341d4872b0f0e))) (q (q (w 0x92210ac52d0a2a 0x41c3e143098236 0x17c6360877c8b87 0x17642f883a90a29) (w 0xcb410187728be3 0x46c2f8872b0f0e 0x25409b815d1096 0x101c20983e30122)) (q (w 0x22542698701056e 0x247c1c0415d882e 0x5742c8811b0be3 0x29fa0aec74f09a6) (w 0xc3c59d43098612 0x134c59d4641820e 0x5442d686f68cab 0x1eec32ccc11026e))))) (q (q (q (q (w 0xc2444a85870c82 0x176426983e3080e 0x29ea184c15d0bce 0x14fc18443418682) (w 0x1c40d7850a8613 0x1d843b682e517f2 0x14ec479866d0ed6 0x316428641af8bb2)) (q (w 0x1f4c17881af02ee 0x176429d88f30a36 0x122c508846f0bce 0x30c408b8455105e) (w 0x136c2698591040e 0x13e418482c502ba 0x134c18485910236 0x1d841a78070835f))) (q (q (w 0x1e042fb87c685e3 0x5dc0f9859f11ea 0x14e42fd85c705e2 0x11545b9837f0dee) (w 0x81c2f385d90356 0x5740d785230462 0x7441db825c8613 0x185c2ec86f711ea)) (q (w 0x5dc2e381f30bf6 0x81c08d81a8876f 0x176429c81af0a46 0xedc451815d0bce) (w 0x81c2f385d90a72 0x5740d785230462 0x167c23386f68353 0x179c0bb81a90f02)))) (q (q (q (w 0xc2427c8117040e 0x6bc291811b09a6 0x17640d582f102ba 0x148c11882070bce) (w 0x12aa0d4c15d035e 0xc2427c81a908ca 0x6bc291811b022e 0x16720aec4d302ba)) (q (w 0x13ea0d4c0950462 0x10742c841af92da 0x1082178c24109a6 0x21da184c0530caa) (w 0x1eb43de87bb0d4e 0x1a5c2a281070c6e 0x90426984b708aa 0x14fc01c82fd07c6))) (q (q (w 0x17640ae8309061e 0xc2602982f10032 0xf8c18483a30835 0x642ec82f100a6) (w 0x14c120852280a7 0x74420c85f085e3 0x14c2ec82f10dfa 0x11bc1a687008613)) (q (w 0x4041a08799082e 0x127c111410182be 0x16a409f85d30396 0x19b4080824d0de2) (w 0x14e429d86170bda 0x1e1c3ea87cd09a2 0x15d45b986f70612 0x14c03a81050356)))))))) (q (q (q (q (q (q (q (w 0x90426982f10592 0xc3c2e143098bb2 0xf8c16484d112ca 0x9042698591083a) (w 0x1b04083877c8683 0x259415b830f026e 0xc241a084d10bb2 0x10741f182c900a6)) (q (w 0x134c12082f10b22 0x42c36f43098bb2 0x42e2ec86c10efa 0x1b043368ac30efd) (w 0x13dc23785d90a76 0x112c145810b1266 0x117c40885448217 0x1e6449984f708de))) (q (q (w 0x1f0c378866506c2 0xa2c225810b0f9a 0x212c15e86f7105e 0x302409b815f02a2) (w 0x6ac2ec830905da 0xb240298091012a 0xbc42c8841d07c6 0x14e0b084d30482)) (q (w 0x42e0d58019055d 0x176402f82150ef9 0x8ee11d872a82c3 0x1bd2145c1070a5e) (w 0xa7c5a042af89ae 0x17542de86a90cf2 0x304214fc1cb039e 0xa7c20c8071040e)))) (q (q (q (w 0x134c082857509ba 0x176429d88f30cda 0x3b426f42c98216 0xbf41bd42f18122) (w 0x1962030c061140a 0xb24172823109a6 0x57422a80610aa6 0x93c06d82028593)) (q (w 0x1fa427b43098f02 0x114423783090072 0x16442268b5b0dee 0x1dec3b087810462) (w 0x134c0d580610592 0x253429d866d08aa 0x57408585d90a8a 0x81c03887608593))) (q (q (w 0x134c29181a9069e 0xc2416487068613 0xb2608585d90356 0x1c8c3bf820d0bc9) (w 0x44c14f430988f2 0x74403780db105e 0x83426b895503e6 0x1154082857509ba)) (q (w 0x14e42e3861702ee 0x176429d88f30cda 0x14c08582c90612 0x44e08586fd02ba) (w 0xfb21a0c44d0e49 0x1634291851b00c2 0xd0414f406189a6 0x45c038882f03a2))))) (q (q (q (q (w 0x44c38c8061040e 0x14ec33688f30612 0x137422a82c902ee 0x176402981050aea) (w 0x148a030c15d0216 0x226c06141138a7e 0x185c43680c28593 0x21b444d43098a72)) (q (w 0x6ac1f181070612 0xf243bd43098bb2 0xb1428d84b903a2 0xc3c237870f0612) (w 0x1f4c4aa84f9056e 0x44c1038c310236 0x18402984d303da 0x14ec3f985390b8e))) (q (q (w 0x44e08585d902ba 0xf8c14b843f0ed1 0x213c25c851b0b16 0x97c30886150fe6) (w 0x11bc3b9834f0ec2 0x1f4c187811309f2 0x148c0d482070236 0x134c0d580610a7e)) (q (w 0x17c4030c10b0bb2 0x240a089c0610e9e 0x124425b82f7123e 0x16341be842300c2) (w 0x44c08d859102ba 0x1c02089c05309a6 0xe020d4c417042a 0x184089874f052e)))) (q (q (q (w 0x168c2d6877e83db 0x54437b81370bb2 0x21b20f6c10b03da 0x25b408981ed0ce2) (w 0x18408984d30a32 0x164408d81ae83db 0x44c269851903da 0x1f4378411380c2)) (q (w 0x19b43c387cd0202 0x1bf2080c5d90a76 0x12e423784ff0832 0x176429d87f30202) (w 0x25945b986f70a36 0x16341be896d10da 0x44c10384b70b22 0x30ec085806109a6))) (q (q (w 0x81c03084b70216 0x6a2080c4d30226 0xb8c1f185d9020a 0x57c0d5889b026e) (w 0x108c17b84fb0216 0x574080858d06fa 0x81c25b80530b22 0x6a603084d30226)) (q (w 0x6a420b81610e01 0xbdc27d813702be 0xdf4080842305c6 0x16442c684b707c6) (w 0x42c0308113040e 0x414269815d00a6 0x27408c883680a7 0x972030c0a1089a)))))) (q (q (q (q (q (w 0x24e410381cf027a 0x5b40b8817903fe 0xd5449c410181b6 0x6dc28781cb039e) (w 0xa1403087730202 0x284127846301ca 0x14e42fd8617089a 0x253429d88f30cda)) (q (w 0x56417640618a8a 0x6e455a81b68203 0x42e2c483da820b 0xed42f083530511) (w 0x46627385a08227 0x33a0aec35302fd 0x6c406640cf84a6 0xd4c295851d0cba))) (q (q (w 0x1be438187110e1e 0x1bec1f5849882bf 0x58637a87050e06 0x80a0bfc20b17b1) (w 0x25a0d4c87d0266 0x2b40d441af95ba 0x1fb408584368353 0x1ecc22286e48363)) (q (w 0x143c1a983910f1a 0x222c46086c90372 0x1bf40e8825d0c1a 0x147a0dcc5d907c2) (w 0x7b616e866b04ee 0x128c0f680fd0119 0x5540d8844b0372 0x81c0b680571292)))) (q (q (q (w 0x4dc2b48203043e 0xbc01f80f71776 0x229c01d80090e1e 0x153437c853f0ad2) (w 0x1b0437e41b18352 0xc3c5d441b9826e 0x1e040c7857d0966 0x63e3bd87770dbe)) (q (w 0x81c5d182950195 0x22dc10040cb80e2 0x5406541ed845a 0xfc22b80970197) (w 0x36c0c781d103da 0x1c3c01781b9026a 0x3442ec803b007e 0x32a0c7c54d0ad2))) (q (q (w 0x3443bb8097016e 0x2de01f84570a9a 0x301a065c1d104bd 0xc84180852f057a) (w 0x18dc06586df0f06 0x176429c85450c2e 0x5404b41b9878e 0x237c10380b70372)) (q (w 0x241409380570402 0xfc017870f031e 0x153438085690aea 0x6c422b80d10bb2) (w 0x1c040d4853f0df2 0x2de37b80d10a9a 0x8e42da8921012d 0x329a0c7c159115a))))) (q (q (q (q (w 0x63e0c78ad5117e 0x1c4436a87f90de9 0x2f84382856f0e16 0x14fc387808904ce) (w 0x63c01f8229005e 0x115a0d8c0b70353 0x66c13641b98cc2 0xb4413d85308337)) (q (w 0x140408c870b0636 0x15c0f4890501ae 0x2f5c10089210b02 0x4bc13680810112) (w 0x80c38780db0266 0x6c40dc816f0a7e 0x4401a803b031e 0x15da08cc0b7007e))) (q (q (w 0x1adc37e870b029a 0x14ec29c88f30c2e 0x24c00a81dd120a 0x1c0401a85d9005e) (w 0x25c0b684570a9a 0x1be410080090306 0x4d407b854d0a7e 0xec08c80b7007e)) (q (w 0x172a00ac497006a 0x774041807b07b6 0x176456e8205048e 0x2dc01f854d0df2) (w 0x1ee00a802f0232 0x1fcc23780510971 0xf5c29d851d1756 0x1c209ac2070f12)))) (q (q (q (w 0x1c3c2ec813503a2 0x4bc2a6853f0df2 0x54103807b01ee 0x6ba00ac119016e) (w 0x1ae203dc133015a 0x1e243bd871907e2 0x5603d8014815b 0x23b43c4407b8dee)) (q (w 0xa0c33e40b7880a 0x7441d485128233 0x4d622381068267 0x1d820c0c1810fc5) (w 0x10fa05bc0b7080a 0x78a0c7c6e7134e 0x1b6c3a8871507d6 0x2f820d7c7530eb2))) (q (q (w 0x298402a41b18e9e 0x6e62f9870480ab 0x57a0f6cb030a71 0xdc453840cf819e) (w 0x6d408c80710b46 0x57e2a580d08233 0x32c09b820705d9 0x2f1a0dac1d104c6)) (q (w 0x85613a8407148a 0x87e3e280d10ef9 0xa72114cbd109f5 0x91e24984890a42) (w 0x93e18088c10ac5 0x4d2129c5dd0ded 0x51c0a5822307d6 0x50409e8528826b))))))) (q (q (q (q (q (q (w 0x1fc020425d821e 0x120213bc007000a 0xa0e5c4852d0c1a 0xa1612a80510179) (w 0x36c0f781ff0edd 0x16940db816d025a 0x215c14287590b92 0x81c2a288750a76)) (q (w 0x126a142c2550506 0xa2623b845d0546 0x3dc01d84750409 0x11b42b94295806a) (w 0x3dc1a48909095a 0x2f9c2468461052a 0x54c0ac82d105fa 0x24c1288089010a))) (q (q (w 0x4403d8502852f 0xade048806d0242 0x159428d834b01dd 0x1c3c31e87f30936) (w 0x114c32b865b03f6 0x16d4214846f0f56 0xadc14a87050182 0xbf4456829717c2)) (q (w 0x2140a9815905a2 0x1b438080810112 0x1322060c01104a2 0x56406082690472) (w 0x247a060c25102a6 0x4840f58901002a 0x77a077c23900da 0x2b5445680ef0342)))) (q (q (q (w 0x56412881530182 0x3060088b950022 0x94403680111729 0x3bc068825081df) (w 0x1d14312872283d7 0xfec2e741fb85a2 0x7ec1d186f50ae6 0x1c441688709096a)) (q (w 0x9a40d385030e16 0x3b400a8201040e 0xd2c1af838b00ae 0xbf4382890502d6) (w 0x7ac38080c105a2 0xd409080810112 0x69e077801104a2 0x8e452a81a908a9))) (q (q (w 0x7ac06081a702de 0x445ca825101de 0x247c077c1eb0262 0x110444b8564834f) (w 0x24141a581b105a2 0x54c0778131006a 0xb4417e808904ce 0x1b438080850182)) (q (w 0xec33040ef834e 0x1c12098c15302de 0x304044813101de 0x3061288011172a) (w 0x1bda077c697142d 0x64c4fc413180da 0x54e17d803b04a2 0x69e0a98b810e01))))) (q (q (q (q (w 0x113416882c30ba1 0xb440d382810e12 0x53423883968353 0x6c606086fd05a2) (w 0x13f4259830f0569 0x11340d8870b09f2 0x69c14087b10dca 0xd1a0d4c1a905a2)) (q (w 0x7ae1288bab1056 0x7ac38581b10da9 0xa040d4890506be 0xbc0d382d105fa) (w 0x25c06b85430e1e 0x1c1c0a982511242 0x2e2409780150012 0x36c06081531702))) (q (q (w 0x3dc07a80ed0076 0x70417d8cad04a2 0x2fa206bc15304a2 0x9440a980d7037e) (w 0x30439a40d785f6 0x31e42b740c181ae 0xea40cf40d78182 0x4be060843281ef)) (q (w 0xafa0a9c0c10a71 0x3bc2d5419f874a 0x5560aa84fc81df 0x3043c1816900e1) (w 0x69e33c847e82d3 0x4b20d4c3530359 0x1c42f6820703fa 0x4aa0d6c0c10a72)))) (q (q (q (w 0x304094412b8182 0x4b6060812c8253 0x9820d8c0c104c5 0x3040dd41bf8182) (w 0x706060825e8377 0x6f20dbc0c1036d 0x30431a41bd8182 0x7ee060851483d7)) (q (w 0x263a0fec0c11315 0x30432e42518182 0x986060867484bf 0x14d2131c0c10a59) (w 0x30429d42698182 0xa5e060853c852b 0x1fd215ac0c10a89 0x3042a842b78182))) (q (q (w 0xb0e06085ee857f 0x15fa162c0c10ac1 0x3042c142d18182 0x41e060810685bb) (w 0x15b2171c0c10d71 0x3042d142f78182 0xc0606085a685f7 0x149a184c0c10785)) (q (w 0x304301431b8182 0xd1e06085368683 0x6321a4c0c10a25 0x304448418d8182) (w 0xd560608576869b 0x10e21b0c0c10c01 0x30402f437d8182 0x30e06080c280bf)))))) (q (q (q (q (q (w 0xcf2170c0c105c1 0x30419f433d8182 0xcc60608330867f 0xc8a0d2c0c10349) (w 0x30418543238182 0xe2e060856e8617 0x3321c8c0c10b1d 0x3042b840cd8182)) (q (w 0x22e060808a872f 0x18ca0d1c0c10345 0x30403843a38182 0x18e060806280e3) (w 0x3721dac0c10bd5 0x30405e40dd8182 0xede060862c817b 0x106a1e1c0c109c5))) (q (q (w 0x30412543c78182 0xf26060852e8497 0x11ca1ebc0c107ad 0x3041c943eb8182) (w 0x2b606080ac8727 0x7b2145c0c10515 0x30403041ed8182 0x4ce060813280c3)) (q (w 0x1022065c0c10195 0x30425e43ed8182 0x586060816087e3 0x84a0f0c0c103c1) (w 0x30408242138182 0x4660608118820b 0xb220dac0c10369 0x30409a42c98182)))) (q (q (q (w 0x3060608284826b 0x155a142c0130bb9 0xb34075440596ea 0x56036801481d7) (w 0xad2036c13f0251 0x1c2166cbf91022 0x1f436a4409840e 0x2c605883668833)) (q (w 0x1c4220dc407142d 0xb1c553441d85fe 0x7cc00e81f4858f 0x2044479829e803b) (w 0xa5402f844d0416 0x1b0417f82fb056a 0x24b43c041f58fa2 0x108e25981e08843))) (q (q (w 0xc161408305025d 0x2a2a214c4bf0eb1 0x96c0cb84338556 0x183432b81bf0362) (w 0x10e622d850a886f 0x63214ec29d0971 0x5940ca418d87c6 0xcf61f4833c832b)) (q (w 0x24aa220c0a10385 0x1bda222c13709f6 0x1f941d0402f805e 0x1a43f1435b86b6) (w 0xe8630b815280d3 0xcf4274820f0ef9 0x29e41a0433d8a3a 0x281c0fe4447858a))))) (q (q (q (q (w 0x6860d086f688a7 0x26da076c0ed0ded 0x6340fd445b8896 0xade18782b6831b) (w 0x642230c20b0a09 0x104c39041918e3a 0x2ac4150811288c7 0x4bc0fd82c50c8a)) (q (w 0x31612c80c48227 0xc0a150c17f037d 0x982233c281063a 0xafc61e446d8752) (w 0x5460a882f088e7 0xbc63c883470f91 0xa5c1c684290c99 0xc9e19382c4871b))) (q (q (w 0x183417f80c50519 0x10a614b885f04c6 0x83c08c44758d9e 0x1f5418e830a8233) (w 0x1e643db87db0f9a 0x56e0ad822888f3 0x6da082cb490209 0x24c0b3422982da)) (q (w 0xbb45e48a1f078a 0x25a049c4c70a46 0x8fc12081bf0796 0xa7211fc093040e) (w 0x2fc082421b8436 0xd3c12f87748483 0xaa4123429d8ee6 0x1eb40f38c4f01ee)))) (q (q (q (w 0x248a0f3c7b703a2 0xd243b442478752 0x13b2154c773069e 0x10fa1a4c31d086e) (w 0xbaa188c31107ee 0xbb423e82790576 0xbbc27442bb881e 0x85c10d43c585c6)) (q (w 0xa7403886b1075a 0x1dd428e834f04c6 0x1a441a442178ee6 0x8240a581048437) (w 0x118410d41058416 0x2254549421b8c1a 0x1d2410b86c0853b 0x41406542178ed2))) (q (q (w 0x188c1d583f2820b 0x7ca1a4c3110856 0x2d427e43cb81c2 0x24cc13c8afb090e) (w 0x2d6207839d06be 0x9e62d281d100d1 0x1dcc1d0c3a10369 0xeac290813487ef)) (q (w 0xaa436080cb0bc6 0x130a09ac749069e 0xd1c5da842b0756 0x4d43b342a9863a) (w 0x1ac430687730ede 0x1c4c082413584c6 0x1d540bb86c103a2 0x215c131860d0f92))))))))) (q (q (q (q (q (q (q (q (w 0xeb42bd4105852a 0xfa41f882610756 0x127221bc2630d7e 0x69221fc0e10976) (w 0x2d040f7849d1442 0x82c2de868d0d5a 0x7be14a88f30412 0x43e070810f0939)) (q (w 0x7bc06380bf0599 0x2fe226807100be 0x29c2ad800b0661 0x113414082d108ba) (w 0x13b4088826e8017 0x74c0ea82591356 0xe0412140a788e2 0x85420d860b1236))) (q (q (w 0x2b641d5868a8223 0x41c0fd8175054e 0x1c6c05380bc842b 0x90e2038462814f) (w 0x9be2de86ad06dd 0xcc6077845b1085 0x2a4a0adc15b0ded 0xbda1b7c32f07c6)) (q (w 0x3a6131834701d2 0x6c2179c94b05e5 0xfc43ba41b18296 0x187c3b1441b8ece) (w 0x6c60e781b088b7 0x20bc647811505d9 0x20045ef411583b6 0x43c14f41db898e)))) (q (q (q (w 0x1f5a230c44d017e 0x1a4c3e744638852 0x118623081f488ff 0xd2c4b483d90b15) (w 0xf66285850f0a36 0x167a193c3ad064d 0x41a0b9c1730422 0x3941bb421187c6)) (q (w 0x10de28e8436875b 0x166c2e484270f9d 0x28a44bf44278142 0xa761d9829d098e) (w 0x1bfc38584670e0d 0x12065f083468767 0x1922243c31f07e1 0x189a16dc00705b6))) (q (q (w 0x11c41f383e5064e 0x1e343ca8799089a 0xc9e14a866d0f22 0x1e443cc85c11671) (w 0x18e4233870a87cf 0x4dc0f64493825e 0x1266644838a892f 0x12761f8807f04cd)) (q (w 0x10bc3ee80d90e4d 0x2ddc0838bb508b6 0x171c097884f0ca2 0x36613186bf02a6) (w 0x1154217c03f1865 0xdbc32586f08947 0x128c2a5870117c2 0x12de484842e895b))))) (q (q (q (q (w 0x195c25b84ad0e15 0x12b604286fb0806 0x1bc13281cd03f1 0x19445f086f50e06) (w 0x438541cd825e 0x7360e686fa8003 0x7342a081610e01 0x214097884f0002)) (q (w 0x1af438140018102 0x6a438141618e22 0x6a65bb86f50e22 0x20e6c55d0e3d) (w 0x882000c705095a 0x138424f422187f6 0xfc37b8bd318c2 0x19b40a985ed089a))) (q (q (w 0x1c2c14b8957052a 0x1bec38488af04cb 0x27bc06643fb8002 0x7ec1f189690a36) (w 0x5dc1fd887117c2 0x1c1a066c0010df6 0x33437d853f04ca 0x18a2066c0010e12)) (q (w 0x1c0c37a806f090a 0x438480cd0df6 0x12d4110406f8102 0x1c5c1958322819b) (w 0x8863b787750dba 0x1c2c19580cd0de5 0x1afc110838b1602 0x4384826300de)))) (q (q (q (w 0x63828081010a 0x152c38382a90e1d 0x125437f8be10e16 0x1a44097884f0aea) (w 0x1be13382c504c6 0x14fc2a083b30e01 0x214097863900de 0x404084990002)) (q (w 0x1134457406f8e0a 0x5dc122870307b2 0x1bd45f086ff0e16 0x23cc38480810df6) (w 0x41c1f182c5052a 0x4042826700de 0x88600086fe819b 0xa5447988b507b1))) (q (q (w 0x1c0a132c17707c6 0x1bec13286f5048a 0x1c24040853f020e 0x4042826700de) (w 0x992110c221019a 0x8843b788250a7e 0x41c3848081019a 0x4042826700de)) (q (w 0x336191871080df 0x99c040806f0715 0x63828001010a 0x332037c41717c1) (w 0x33638586f516ae 0x192c40783090de1 0x4bc427806f058a 0x1c2c0008575010a)))))) (q (q (q (q (q (w 0x3360428081019a 0x1d3c0668001123d 0x165a000c7050002 0x8dc5ef847d00aa) (w 0x15608a810102b2 0x2f7c175830f0515 0x26345e4870104d6 0x6402a84550562)) (q (w 0x33604080850002 0x5dc37a839f02c1 0x239a080c1530b8e 0x213c21e83e31526) (w 0x4045f04161825e 0x32042eb410182c2 0x4bc42781010443 0x5841c841018df6))) (q (q (w 0x214080841717c2 0x1c0a0b0c0cd0102 0x6a211bc6f50a0e 0x5dc2a08701085e) (w 0x58406680810df6 0x8dc38841a988aa 0x35e06b86fe848b 0x33404080850352)) (q (w 0x1a8a066c1610e9e 0x119414e85910922 0x131c54e805510aa 0xb5402e85fe82c3) (w 0x7340ae87028353 0x1bec2a5870117c2 0xbf448f8459092a 0x3340b081a916ee)))) (q (q (q (w 0x14fc00080850102 0x5dc1c4415d819a 0x146c2eb86fb0cae 0x112c50b8bc907c6) (w 0x2a7402a809710aa 0x33448f808500a6 0x40202ac15d0002 0x247c02a8081010a)) (q (w 0x156066853f019a 0x143c1a5889d0349 0x1c1a066c29511e6 0xfc37b86fb075a) (w 0x23e2080c0550e12 0x127c63081e1026e 0xfe4033415d81ca 0xdb4070870f059a))) (q (q (w 0xb140f987070dea 0x13f4456830f040e 0x2e457a85f516f2 0x5642ee82850132) (w 0x14c04087090022 0x175c0a985c70bf6 0x1bec0bb812f109e 0x15404280010032)) (q (w 0x1dc39140678202 0x1bdc242859f02ba 0x17b4040870900ce 0x175c14a866d02a6) (w 0x1bec0bb812f109e 0x40402a80850002 0x27bc2b286fe80cf 0x1bc04584170e02))))) (q (q (q (q (w 0x213c2eb83e300ce 0x214080812f0c8a 0x19e00080190102 0x35a037c84f0441) (w 0x404042808100ce 0x22e4578be080cf 0x23a404b80a30e3d 0xefc10380770226)) (q (w 0x152c242859f0e02 0x58c01f80170dee 0x7ec162830f007a 0x116438482fd0116) (w 0x5dc02a808500a6 0x247c04080190df6 0x2f8200bc00100ce 0x31ec16240a38a96))) (q (q (w 0x21400c80170146 0x1bd2000c00100ce 0x1bdc242859f00ee 0x7ec48f803f02ee) (w 0x1164384808b0df6 0x14fc040805500ce 0x21400080d700ce 0x10e425c40018102)) (q (w 0x5e0bb851d0bea 0xc2a000c0010e09 0xa4c1b0403f8642 0x1124245899c80ab) (w 0x19e19a8271091e 0x10201dc03b0ded 0x48407f40418242 0x28e090816680ef)))) (q (q (q (w 0x1bda05cc0f50ded 0x53c37b4035806a 0x3d6090883881c3 0x1bda07fc121135d) (w 0x48451c41018ad2 0x5665d386f6829f 0x1bda0aec2850ded 0x484636416196b6)) (q (w 0x59e09089e482c7 0x30ca0d2c12106fd 0x2ac37b41a98242 0x73642386f68157) (w 0x16a08ac1210229 0x64c37b405b8242 0x996090892e8327 0x1bda135c1210b6d))) (q (q (w 0x8e437b42858f56 0xa4e20286f68473 0xe8a14ec1210775 0x3ac37b42eb8242) (w 0xc2609083b681d7 0x1bda0ebc12103ad 0x5bc37b430b8cbe 0x50e090814282df)) (q (w 0x1bda06ac12101a9 0x54437b4321908a 0x6260c486f682a3 0x9da00ac0150ded) (w 0x55437b42778242 0x676090819c82ab 0x8fa1b6c8b10ded 0x484049423f8242))))))) (q (q (q (q (q (q (w 0x4400086f88127 0x12cc0fb40018112 0xb5425884a901b6 0x7de00086fc8243) (w 0x4d600081350ed1 0x17ec41b80a10c51 0x5dc0d58153020a 0x15d40fb81ab026a)) (q (w 0x5042d641358946 0x1e1c3ed87cd0c52 0x1dda09ac001026a 0x1df43c1861d01d2) (w 0x1d8a1bfc0010efe 0x1dac3b7845b01d2 0x3a437043898ed2 0x99c385814d0dce))) (q (q (w 0x3043608105005e 0xe242ba84950356 0x4d42ba849506fe 0x69431440c18e1e) (w 0xaea074c0c108aa 0x3bc0d2882f0d0e 0x304074813588aa 0x1c2c099811c8183)) (q (w 0x9ba074c1f70182 0x1ac40a581470412 0x74413186c100e2 0x1c3c07487048297) (w 0xc7c1868bde81d3 0x1ddc1d4833b061e 0x9be00087610efa 0x1c141d482b701ed)))) (q (q (q (w 0x7440da8615109e 0x1c04263862904de 0x9be06080e9082e 0x56c378831f0605) (w 0x4bc31c82810a8e 0xc3c108888482b7 0x56c07783310562 0xa0426382950cda)) (q (w 0x1f0c3e686290f32 0x30420b870104de 0xe840fb415b81d2 0x81c305421181d2) (w 0x210c09b833305f6 0x19b422f846f170a 0xbea137c7cd052a 0x30bc08e42b1840e))) (q (q (w 0x9bc3cc82950cda 0x7dc10887cd0cca 0x45422580c10356 0xdf2060c0e902b6) (w 0x221442183e3061e 0x9a41a0851b08de 0x83c03840e98752 0x846060871082b7)) (q (w 0x5c0908aa30f5d 0x48622a81770a3a 0xea41b781910e05 0x213c09084170e02) (w 0x222c36488990fe6 0x183430786110c2a 0x84437d85af041e 0x1b72090c1f703a2))))) (q (q (q (q (w 0xe4c0a4819180fe 0x1c432b80b70692 0x1dd43b186c104c6 0x8420a4c1d10002) (w 0x4840a481d102b6 0x1c3c38280c103ee 0x53404386dc8183 0x1b0430681b50ede)) (q (w 0x304000876104c6 0x52604386d68243 0x135c0418727029a 0x437e81d10d82) (w 0x98c30681210182 0x14644b683308243 0x18a43bb81350b32 0x6d43bf80830222))) (q (q (w 0x18343368121098e 0x3040008263052a 0x74438981688243 0x4d600080830dfa) (w 0x14640508b1d14e9 0x6d422584550efe 0x19b409a84c7022a 0x413182950c1a)) (q (w 0x2da090c1210182 0x74409ac0710106 0x484060800103ee 0x486041872a8183) (w 0x56e131860d09ae 0x1bc2060c0c10e1d 0xa32108c14d010e 0x124c37f426f899a)))) (q (q (q (w 0x3042a087010e0e 0x4aa15bc6290e0a 0x19414c43038142 0x1cc1e783710332) (w 0x218c0db81bd00c6 0x5dc050805506a6 0x43b0877f0ef6 0x54c2fd82970aea)) (q (w 0xa54479812f0ca2 0x1ce2d6876a80ab 0x5dc105830317b1 0x6c405e819700e6) (w 0x98c30681410e36 0xa5447981530bda 0xaf402a870b0533 0x1504380803701fe))) (q (q (w 0x154c24a84550352 0xadc3a780c10aea 0xc4c43b40558182 0x5dc0508347037a) (w 0x1df43c187770c3a 0x17ec00087610efe 0x3fe097863902a6 0x15d414cc5530531)) (q (w 0x19408140ff81fe 0x3fc385406380c6 0xadc24a80550e9e 0xbc36a40558182) (w 0xa3a07fc05f029a 0x171c24a80ff018a 0x7dc37d870b02a6 0x156060874f00aa)))))) (q (q (q (q (q (w 0x1d843b7814100e5 0xa6438540738002 0x15d424a80010dfa 0x3043a780c100aa) (w 0x3fe214871080ab 0x1bec02a849503ee 0x1bf4361870a851f 0xa3c03980550002)) (q (w 0xa3e000805880ab 0x1e2430e83f10ef5 0xade3a780c08533 0x268c1bd405580aa) (w 0xe94229430385fa 0x1504380835306c2 0x106c1f48261054e 0x1dd431481a90ece))) (q (q (w 0xc0c17e84950ed2 0x986060805508aa 0x124081806510ed 0x7409185bb037a) (w 0x4e409e81cb0bca 0xbfc146820f0d26 0x9840bb80ff0e22 0x125422a81f70606)) (q (w 0x17ec131860d00aa 0xadc06081530b8e 0x171c328823684c3 0x98c0a9812f0d7e) (w 0x6a404186fb0e22 0x98431484550606 0x3043a780c100aa 0x81c2998bc8846f)))) (q (q (q (w 0x11f40f988151096 0x131c4178a1101b6 0x18c0de41f386ae 0x7cc077406381ba) (w 0x171c37d817701fe 0x8dc060849502a6 0x3760fb805508aa 0xa3400e812300c5)) (q (w 0x1c4410782ff0d26 0x5dc0fb85410e02 0x17b42fd85c70df6 0x45413181530c1a) (w 0x154060845501ba 0x44a00ec0c10e9e 0x1df43bd80558752 0x82412040638f0e))) (q (q (w 0x1c402f85f50416 0x3060bb81530bf6 0x73c0e580c50541 0x23cc21480c103a2) (w 0x54c14a860d0b8e 0x1bec37e81770806 0x400e8459092a 0x1d84389876e818b)) (q (w 0x37600080c50ee6 0x3140fb87130e15 0x72c10581f081ff 0x1b3c38d8295039e) (w 0x7dc07f87db017a 0x31400e8459092a 0x85a06ec0dd02ee 0x6ac1fb87730002))))) (q (q (q (q (w 0x3fe26e801d08b2 0x2edc05b807f0de5 0x3140da80cb0b5e 0x407f84030c1a) (w 0x3fe0fb80dd0e1e 0x1dcc0fb83a101b9 0x40d5834f026a 0x1c42089c0ff03ee)) (q (w 0x93209ac1b50b5e 0x8fc395820d010e 0x183409a826f0fc6 0x6ac07f81130806) (w 0x3740628001003a 0x21c0eb40c583ee 0x247c00e40dd866a 0xa643be40c5818a))) (q (q (w 0x6c40e5817e81ff 0x312089c0bd0e36 0x2c6a00ec01d0a7e 0xf8c1ec40c58c8e) (w 0x1df430e894b020e 0x1f1a09ac29511e6 0x1f443ea87930552 0x98c34886570f7a)) (q (w 0x23cc4f7850e82ff 0x1f320dac177052a 0x68c16441bd820a 0x11340da83e30826) (w 0x18340d5817f037a 0x18a409a857504c6 0x400e86fb02ee 0x1f1c233887683e3)))) (q (q (q (w 0x18e43de87d10f26 0x66446c41f3825e 0x1aac3808b41070e 0x5d415386210a82) (w 0xdac1f1810703f6 0x17ec287850b036a 0x5dc14b895702a6 0x154c2ba829511e6)) (q (w 0x72c1c24199916a 0x104c12180c3065a 0x6643df83d5036a 0x4d40f8855303e6) (w 0x5dc131860d0002 0x15d400e829511e6 0x24da09ac6fb0c52 0x29402681470412))) (q (q (w 0x17d446c805f00e2 0x18340d881530bf6 0x9fc125404d84c6 0x1342ac87b7075e) (w 0xc9c12d831d058e 0x143c1b582630cae 0x5dc14a88f30a16 0x113414b895705ce)) (q (w 0x11e20ccc1ab037a 0x219a0ccc1990266 0x274290842b021e 0x6643ed81f50f2a) (w 0x98c32b81a305ce 0xdac14b89570cda 0x6f4226850b0a1e 0x5dc14a88f30356)))))))) (q (q (q (q (q (q (w 0x68e163804c8333 0x66444d87bf0f1e 0x5fc0de844d0a1e 0x255c14a88f30356) (w 0xf4a0bfc177052e 0x66614a88f30a82 0x1c045a083a71541 0xb9c02685410396)) (q (w 0x66412d8bb5058e 0x1134287850b06d6 0xa5c4ab82630cae 0x154c14a88f302ee) (w 0x92c1f286828333 0xc745da8a970c5e 0x1e4410d87af0396 0x195c0cc80c105e2))) (q (q (w 0x666384855304c6 0x255c33684610f91 0x6d614a88f3052e 0x1c240da81990e09) (w 0x4d437e817f0aa6 0x7400085750c52 0xf8c62c41358df6 0x2ed40bfc50f057a)) (q (w 0x1ddc3c0894b132e 0x195c3be87890f06 0x255c14a88f304c6 0x5c0344199852e) (w 0x17e413c8711037a 0x98c35881ab0002 0xa5447981530bf6 0x2ed200bc177003a)))) (q (q (q (w 0xd2c131865712a2 0xa54479844d0a1e 0x1494062406982ee 0x1e6c21f84b50786) (w 0x1a44226850b00d2 0x23cc0bb829712ae 0x98c30681b1052a 0x282c0a3843280d3)) (q (w 0x1e443e7821b0396 0x1a4403480c105e2 0x1a62a9846304c6 0x40c1f982a70cdd) (w 0x16f41b5804f10ce 0x17940e581cf0b76 0xc44287850b058e 0x1134107828d021e))) (q (q (w 0x1f243ee81f50f2a 0x195c306801700d2 0x255c097863904c6 0x118c14a88f3052e) (w 0x40bb86290332 0x5e37d801d026a 0xf54357817f0571 0x66400b80b30f8a)) (q (w 0xa5447980010c52 0x5dc00e829712ae 0x239a00bc1350df6 0x9f41e189a700fe) (w 0x118c13186910e22 0x400b862901fe 0x13e37d801d026a 0x1e543d9849d01b1))))) (q (q (q (q (w 0x3fc231804f0fba 0x4d400080170c52 0x118c21d86fb003a 0x4d400b862901fe) (w 0xa5c4ab80010df6 0x5ec1ec4017803a 0x7414a88f3080e 0x13e37d8177002e)) (q (w 0x1a63e783390dd1 0x41f382790345 0x143c14b89570356 0x7414a88f3089a) (w 0x1ccc17f40b382ee 0x5c04386fd0e22 0x1c2c37d804f0002 0x31600e8708809f))) (q (q (w 0x29415182c7050d 0x8744e1831b009a 0x17843548b4103a2 0x255c33685bb0baa) (w 0x98c30681b1052e 0xa54479844d0a1e 0x136105820902ee 0x98c30680cb0e1d)) (q (w 0x171432783d2814b 0x6f4052804d0706 0xa54479866d0356 0x1c0a026c177003a) (w 0x23cc2a087010b8a 0x1c1c06cc177052a 0x1bf42ba80c5009a 0x402786fb0c52)))) (q (q (q (w 0xd643c0404d8e16 0x1e243c187770ef6 0x2cc0de40ff8efe 0x21c03440b38356) (w 0x118c00b80b301b2 0x255c027862901fe 0x740268001052e 0xa3c1c6404d8df6)) (q (w 0x740d5804f009a 0x1360398017802e 0x114424f84e117a5 0x1dfc3c187811296) (w 0x9642fa404f8356 0x5dc2cf80a1093e 0x16e4629891080d3 0xacc047809f0966))) (q (q (w 0x50405e81b1024a 0x1a43e4810511aa 0x167c10382090416 0x13c06280e5090a) (w 0x6ac000804d02ee 0x17b413186910c1a 0xa5433681530bf6 0x5c00e829712ae)) (q (w 0x4027876080e7 0xa5433681530bda 0x5c00e829712ae 0x7436187d0809f) (w 0x134039804f002e 0x394034847e8167 0x1cc02680b302ee 0x17b42fd8017009e)))))) (q (q (q (q (q (w 0x228c060401782a6 0x2bdc36a404d88b2 0x1bec29f804c809f 0xd52039c1f7002e) (w 0x6ac131860d0282 0x1b0403f863a8167 0x83405987270fb6 0x1f42059c1ab0506)) (q (w 0x5dc131860d0226 0x20c206cc29511e6 0x3fe0a985ed0282 0x1c2a082c3670739) (w 0x2cc2a980d901fe 0x40fb857508b2 0x1bec00e8073002e 0x1b7c19586a4802f))) (q (q (w 0x1a443be807f0f06 0x54c2e3876504c6 0x1e0400b878902ee 0x1cc00e86fb0002) (w 0x171c00087650106 0x5dc00e807302a6 0x1f5a059c0170df6 0x107206cc7d108ea)) (q (w 0x5dc07286930802 0x5c05980d90002 0x5e039801d0df6 0x11c40a540738e9e) (w 0x1b040a686e90167 0x3fe00b811c81b3 0x4cc06c807f0591 0x1bec131860d0356)))) (q (q (q (w 0x3fc3878001002e 0x105a06cc57503ee 0x307413440ff802e 0x8d419780f7189e) (w 0x43410480ff0e02 0x1f6c2d286c10196 0x3643e487830f7e 0x195c30686fb0356)) (q (w 0x36600082630d62 0x36207fc07f0da9 0x3660398017123e 0x1c40a680ff016d) (w 0x1c2c37e827900be 0x400e80d90356 0x36606c871081ff 0x1c2c2a981190e11))) (q (q (w 0x36407f801d002e 0x235206cc1f70df6 0x56c04181690166 0x448f805100e2) (w 0x5c2ba81f70df6 0x1ce03980d90356 0x6ac13c82ad00e1 0x1bec0fb80730002)) (q (w 0x46438540b3803a 0x2cc2a987110e12 0x5c37d81f700e6 0x4dc1294017803a) (w 0x20dc36080738132 0xa7c05f40b3803a 0x2cc3ea87cd089a 0x15d426e80a50416))))) (q (q (q (q (w 0x54c2fd81f700a6 0x23cc14b89570cda 0x7437d8177052a 0x1bec0fb804d002e) (w 0xc3c07b8704809b 0x94c0ae8af509fa 0x98c3608657026e 0x1c0448f8053003a)) (q (w 0x6ac00b804d082e 0xaba026c70f03ee 0x18340fb81d10106 0x2ce37d804d04c6) (w 0x20c39588a309ad 0x98c30686fb0166 0x113a026c04d03ee 0x2ce3b582230142))) (q (q (w 0x2cc2fa807f0b35 0x1c403e85750356 0x4e40a985fb03a2 0x7dc02686c1027a) (w 0x27ec082407580ea 0x152c38081e7016a 0x2ce22c84dd0356 0x79c20782df1659)) (q (w 0x6c059854b0e02 0x7e402485b90206 0x27c0918667011e 0x64410488d90bea) (w 0x1f426e807508b2 0x1ac400083ef109e 0x4e40a985fb04c6 0x81c02686c1027a)))) (q (q (w 0x7dc0e8801700e2 0x78200dc01d08ae 0x341fa8939042a 0x12c0b885bd08ee) (w 0xb9438b83d10426 0x17d40dd88370eda 0x740d588d50142 0x744038801709ba)) (q (w 0xa5433681530bf6 0x4f409c829712ae 0x91c22340498d82 0x15d400d80c30092) (w 0x98c306800103a2 0x1343608137002e 0x1b83ee 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(5,3992233582707386744269500476126972255016435752),(7,76473450479738445626982515),(8,1581239),(10,1040434329803448366),(11,16107651127),(12,139104932995265),(13,76473708684594434471256119),(14,15772106807),(15,12175328513094859710491),(16,1035928528602734689),(19,9187564032779678744752),(20,1117019163707097185),(23,1187886),(25,8486466157489234174016),(26,1138734),(28,1139547611097399374),(29,1105966),(31,34156102471265843266838545),(32,927820697337643055),(38,1139547057649279022),(39,13577452218725958279233),(40,136352328237113),(41,139104395567159),(42,36574249253899980145090638),(44,15101255872),(45,6973711533609990537263),(46,132506923425997),(47,4362534960),(48,5030322340257216016443660871065647),(49,5030592244736755352193705695625280),(51,623997044324487281515031126223),(52,6288294727676311582168549293482031),(53,12765664863547799822362),(54,1360122824748253201),(55,15828441435609060474977),(56,4362567736),(57,8633913990588049768487),(59,1053936882281431087),(60,1053956124809027731),(61,8523359635189950996526),(62,35737886384145),(69,136354475065433),(73,42041866001037801945564245711974719535),(77,31131758528153741401669642),(78,13208413748962376736809),(81,7084346956007787855919),(82,136343804411959),(83,911161350079068966706804695087),(84,136352328237116),(85,1085468126920122414),(86,623987673341253008213689237564),(88,594279228830492691171216851059),(91,1135012671697158205),(92,102815813951534),(93,1139531664017686696),(94,62126769504303),(95,60150082125198666234387639801687269432),(96,34760380742478040651980846),(97,96722330575308749361905720),(98,12483117111),(100,9187564045424532250829),(101,1441218405574606903),(102,8080191877072380379178),(103,623996741244247900055361216559),(104,139102583791803),(105,9335137998013873062076),(106,8080606252774293078063),(107,1135020366265188449),(110,5132063720829809780794784303964207),(112,106114751766574),(116,76473450479681262699864120),(117,1085496718316118062),(118,102815948431406),(119,9335137998015014060238),(122,1053958323831988271),(125,1139544861982597307),(126,139103322202322),(128,842273195205484590),(131,6510313552),(133,1139541012551188669),(136,42041866001037801908819393397038465180),(138,9335137998015013797935),(144,136354542321692),(147,8634062632476034089075),(148,166029477404714),(149,166029477404710),(150,166029410254886),(151,428),(152,14429937710),(161,4868347825001918953385699486392367),(164,123705527336976),(167,9335106446426121519151),(168,8892366574258851520558),(169,432),(170,1085495067505139758),(171,109412029908202684592807978),(172,71032730812578761746235438),(175,139103724642491),(176,103366643785774),(177,1080963428250681391),(179,128654404575279),(181,70730241085243671257890931),(183,9298240006267967332398),(185,4612203991212367454255),(186,1630361895557537869),(190,7342801794834034060705374474338346),(192,9298276029016866521177),(194,106115422920818),(195,614091105900306089425457766568),(196,846779543276372014),(197,819754100241612915),(198,9334597490184165007416),(199,106394770294026689950908432),(201,842274297670164526),(202,1085494517749325969),(205,869298094323687600),(206,8855446040868395819055),(207,1967619063543171546052846694842374),(208,106115422855214),(210,626472622171607639805521715247),(211,15053047625036465766440),(212,8670987648569691291695),(214,6899883960038930636838),(215,871582331471207821086140006454),(219,1396146674501828646),(220,12987642858157555433616),(221,1396146674501730326),(223,175926223011888),(224,175926223011896),(225,8855473062466562695215),(226,102816619511975),(230,846779546564870190),(235,5132063720829809704225341080231983),(236,11142887342002573631535),(237,76473745654670720167706769),(238,950359589014364275),(239,136902151184556),(241,1585329197751697425),(242,1053957225595887754),(245,68723839205405),(246,3221610538),(247,492749472769627473792103522737424108576808),(251,1523776),(253,6510313560),(254,563003285842837578),(264,9150598436454377463857),(268,1049465171377447046),(271,8265105218154795892800),(272,12987642848257789526113),(274,869297544567799922),(276,1396214294534086694),(284,129205234262062),(285,9150593986733705986141),(286,1085495068646301745),(290,940939013525975979599879626811),(292,9335137990317962666160),(294,96723215973965195295293487),(295,436897547735916618),(296,1441220604597829661),(299,12617998475),(302,37480722140570882396266543),(303,563016481593032760),(305,413),(306,1053945129088401455),(307,1080987069696835665),(309,8633918475501684277295),(312,75264524637605818181296335),(315,113260234956847),(322,8597218666330316947502),(324,113652235457531251960594505),(325,74961665939322517894914128),(326,1441220604597854264),(328,8560329705973458714759),(329,1058470169796780078),(330,420),(331,416),(333,1058466322848481478),(334,8634062628076712517679),(335,4126125166683064173642484422395012804478689324),(342,138542827675707),(344,12684107824),(346,424),(349,76473708761182572748603507),(351,4243215057748501389391),(353,1441220608355999797),(354,6510280784),(357,9335043406478376927403),(358,517972787999858726),(359,132503232192558),(360,517972787932479526),(365,1058466323317743731),(366,63779392733266),(368,91282754872004460325232678),(369,563016481593065532),(373,1080943079768686639),(374,1139543212648005808),(375,33853944816850376856010792),(377,7261696920056801808792437280784448),(379,66526963794000),(380,8892344070006086434985),(381,4362567728),(383,68723839295536),(384,26391433527334),(386,56630687948874),(388,1080943079768653871),(389,8670811963649103380526),(394,8633913996085943459883),(396,4888642614005963576724028493488272),(400,842267148361449518),(401,68725986951197),(404,1747449987371507729),(406,35738087718941),(411,8301976199303757439023),(414,7707870304558286183982522149068859),(415,14316114619604186660881),(418,132503030833198),(422,9298140903428007329856),(424,129205167079563),(427,1085496717980950733),(429,65289927318521654291882118),(430,1058448728984215667),(432,517964540790104090),(433,100954604024655382099796042),(434,120410080436338),(438,1040437628204556334),(442,74960522106096258303525032),(443,56628540203050),(445,9335174030111171772494),(448,9335169526511208628397),(453,138548934877264),(455,8486322025807008301102),(458,12322934004626561294353),(459,508963388580814865),(460,96768433111086),(461,127008627146841),(470,481941788937347119),(472,1843415),(474,96723216208178772049739824),(476,76473450479735145682534568),(478,1139543212648169641),(480,136905037275306),(482,517249969361719402666559716810647616716840),(483,15033139288),(484,66526963753040),(485,11585037196439035723821),(486,102815746908274),(487,1558296054712647754),(489,7505070978810781986970028349177906),(490,8634112177563386011744),(491,623994323982949520452337795132),(495,129205167079470),(501,4612231017211802509372),(502,4612231017210392829981),(503,28724166703),(504,68725987041360),(510,1085473625686343726),(513,3383355),(516,12684107832),(517,8265006121920630620221),(520,8265136760949474590864),(522,1121528812326428718),(523,1761394),(524,79169199734831),(527,8634112154473641828406),(528,8633941019883402027051),(529,1067416340786896938),(531,479159448174896393712337985518173503741991),(533,1585333595798102089),(534,100953940049995807582715983),(536,34760565381070958293868591),(538,5756032738067560767504),(539,37783396492998536334155867),(540,111829918476949987696984103),(544,72544035327700243075948583),(545,13872514559911175979064),(546,8707800057076181770287),(552,7261682063566002567025611843829807),(554,15436898419),(561,623992506203507668607664840750),(566,563016480385097815),(569,4421921855087796122036992874258511),(573,1085496717980688557),(576,9150593984531796861007),(579,563003285842812945),(580,1693419988130136120),(587,11878653994),(589,1693419988130267224),(604,1693419988130267192),(608,33853944816841031007174696),(610,1711498163213279348),(615,614091105900292572028834799814),(618,11806479219254303776797),(619,1441187618846343197),(620,1135037413930401981),(621,1139543211641364653),(628,1711436585663037500),(629,1711436585662906428),(631,436884901942657053),(632,129207784661197),(633,74961887183172657987985472),(641,1117019165787865203),(643,940939013525403965817992208413),(648,1103499570611110003),(651,1008924522420543584),(657,9335169526508390031475),(676,579422437386274564424498511987),(687,292766964349526058),(700,79169199677487),(704,6936818046562150269043),(706,8264789916149141086255),(713,1008927825452310672),(714,1585405621930041424),(717,8486322008206566809616),(726,56628540211247),(728,109411734719758510718410799),(729,13651153631026661179442),(735,3187019),(738,111829881547431942942285874),(739,3547451),(742,72846488503903778604712080),(747,1585380328196546652),(749,3186983),(751,76171219020328988810018988),(755,1139543209829310579),(756,12618036865563303231567),(758,3547439),(761,12987642854858214735969),(762,11437499272096421175334),(765,3547447),(766,120960977658003),(767,9298167939876360110236),(770,9335038907275722072179),(771,14020088512500852293692),(772,129205167022126),(777,15235211379),(779,3547457),(780,1085495068377948360),(781,9298276019114752237646),(784,222656742391880),(788,1695790),(789,851280397144834163),(792,1103481976277581939),(796,3514703),(797,1080943079768596527),(799,66528104685657),(801,842273197286113395),(802,3514711),(804,986405979695497331),(808,3514715),(809,1139543212648317130),(818,9150620988537844391975),(822,3449191),(831,139100771770541),(835,11879669806),(841,562985691509047338),(848,886401642377635721902182293551),(855,7342856270845887814182767992504394),(857,986399381686542483),(859,7505115550092362133623752429551632),(861,7505070978810781671668024774901776),(866,8486430115490425069607),(871,563012080190840879),(873,36573880323514957748928556),(887,856689267750810177992959418397),(909,62126769537071),(916,1504255607157899281),(921,79172421034033),(928,126449676312647),(929,123707943551004),(931,132504104607790),(935,2039922),(979,586854611499638768355952361643),(980,12618554794363857715222),(1015,827016490278177914252004163601),(1021,864759854173741120),(1024,76473745654671269923790993),(1030,842273747042107549),(1032,3481959),(1034,132503030800430),(1047,1139543212648317098),(1048,1360145915297792047),(1060,1139544862318362829),(1061,98967926169768),(1063,3514721),(1067,3449143),(1081,13208332681418425950255),(1085,13892731014),(1090,1139544862318485724),(1101,9150593972441799458873),(1104,139101174456498),(1111,1761382),(1117,842273747645841542),(1135,139100771754162),(1139,1135030266030686301),(1145,3449203),(1149,9298244509318241452204),(1152,623996742093032377855052742828),(1154,1053962723422486666),(1156,2040035),(1157,103366643867795),(1159,13892731018),(1160,8486484158686758821927),(1163,5111721884059052973199791316623516),(1167,1892466),(1170,136904298930380),(1173,1080969473349263407),(1177,132505379938511),(1180,32340684347767820887670790),(1183,1859767),(1184,120410953302163),(1189,8634112159971199967296),(1190,3481963),(1191,139104060407989),(1195,3416427),(1206,132506252378321),(1211,126447528566823),(1222,1859799),(1231,32039633624114613744893979),(1245,8486466158589753508040),(1265,1842040971433844776),(1278,1139544860908806301),(1301,130305953980587),(1304,198465338834984),(1309,139101174456490),(1311,132506990739537),(1316,129205234262155),(1322,129205569806509),(1323,9298244509318174605513),(1331,1441220604597854256),(1334,846779546564903046),(1339,842273747646120104),(1345,1085473625619234989),(1352,13651153627726985224245),(1353,129207382008015),(1356,41875732783973988844894913459260096719),(1371,1117012018962530509),(1372,9335137988668561154249),(1375,132504104632497),(1382,9335137992516986142927),(1386,106115557187752),(1389,1819489987075645487),(1390,12550840490),(1395,9298086833846011830353),(1412,9298023808193931870364),(1413,9298023808193931911324),(1418,8486515704233438339277),(1424,9335137998015349260457),(1427,9298240006267967332522),(1428,11806479192865622056977),(1430,139102919409821),(1433,8486511180284925698087),(1458,1121528813467541680),(1462,8670951612624236003466),(1464,139100771688618),(1467,1135026963334570077),(1500,111225640025577860217970735),(1501,139100771664029),(1505,1139547610761617589),(1507,1085491220020134100),(1513,13355929156955920621615),(1519,1139543212648169648),(1520,136354475982937),(1523,9298280541963685331113),(1526,1135030265493815389),(1531,12322888965331752706065),(1538,309514329703889416103032922159),(1547,1085497268072161425),(1555,8486150848334338334799),(1556,9298023807094487400604),(1578,9298244509318241558704),(1584,108203104088588605979025455),(1587,9150639005135377129515),(1616,1058470170803527819),(1622,1499250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2545478 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x744024c63f0319 0x1fc373404b83ee 0x1340e8807d0096 0x30a025c01b03ee) (w 0x1834000804b0092 0x6c0fb81d104c6 0x20c0a4401b8e1e 0x74403e86fb09ae)) (q (w 0x13400d82630c1a 0x834090404983ee 0x1dcc00d81f7014a 0x28c4241401b8092) (w 0x12e1e5829e8093 0x742fa807300bd 0x5c0a985fb00a6 0x11340f7804a809b))) (q (q (w 0x255c33681530b8e 0xa544798177052e 0x1374383804b839e 0x5c00d85530aea) (w 0x1bec0fb80c5009a 0x6c29f801b0e9e 0x1e041d6877e809b 0x17b4034870880a7)) (q (w 0x14c38381530bf6 0x14e37d801d0002 0x14fc00d874f009a 0x1864424401b8036) (w 0xab4052404d84e6 0x6c00086fb0dfa 0x12e02587ce80d3 0x4dc06d8be7071d)))) (q (q (q (w 0x12e02582ff0d26 0x183414680bf0181 0x12c14b895704c6 0x1bec0bb81f708c6) (w 0x6c00b84dd0356 0x14c0348553003a 0x5c3a78068802f 0x6e4998a98802f)) (q (w 0x1a200ec9e3034d 0x1be400bc0170a7e 0x12a029c54d0097 0x1b3c05340698a86) (w 0x1c2c5dc870680e7 0x36c22a84ab0966 0x26a03ac5ed0252 0x24071808f808e))) (q (q (w 0x42403a87730f9a 0xbac0958129032e 0xc401b892b0612 0x1a442f681f7007a) (w 0x18a4000826302a6 0x1f1a03ac04b195a 0x1a443b687d100e6 0x4210407384c6)) (q (w 0x1dac0478008813f 0x65c084883101ce 0x27c18482eb00e6 0xb84495812918ce) (w 0x1d40008031006e 0xf431481530bda 0x1dec283874280e7 0x37422a87890352))))) (q (q (q (q (w 0x1df40398761195a 0x1afc097865109e6 0x18a40a985c704c6 0x32b203ac04b0002) (w 0xc441884450846 0x17b403a8781013e 0x13cc3be8153066a 0x18a400087610efe)) (q (w 0xbba03ac04b00e6 0xcf417181d50272 0x83c1468a670586 0x422a81a50f8a) (w 0x23e3e1849509ba 0x45204fc0290095 0x1b9c59487c5127e 0x19440418244814b))) (q (q (w 0x3742e386bf025e 0x32b422a81a90002 0x1bec018809f014a 0x1d40a982630c1a) (w 0x1ce314804b00e6 0x1b6633806d0de1 0x17b437d803103b1 0x18a4039807502a6)) (q (w 0x1ce0348053007a 0xdea03ac2070abd 0x1bfa04fc2fd0192 0x153c24080a580e6) (w 0x12c2a1870b0096 0xe5c36f40a78e0a 0x1cc00087770efe 0x11c402740b38e02)))) (q (q (q (w 0x844196872a809f 0x1c1c02786fe816b 0x1a440538083016a 0x153c05986fb0806) (w 0x29c04380730096 0x1ea43a086fe809f 0x1a4027870a814f 0x1bea027c04b0a9a)) (q (w 0x301430340b3848a 0x2d617f82c3041e 0x2fe03986570371 0x1e4c375831f0791) (w 0xa438240c18faa 0x972062c04b0076 0x135c27780d983a6 0xaf43a88b2d0e2a))) (q (q (w 0x2f4c250815705d2 0x69420f8757062a 0x253421580b50ebe 0xad430686570d7e) (w 0x1d343aa875d0806 0x43a587490ea6 0x1cc22a804f002e 0x1c3c0168020816b)) (q (w 0x4f409c83c481c7 0xbfc107851d0586 0x1da43be87c30f8a 0x183402784dd0002) (w 0x97a07bc2630d7e 0x71c2a781c917c2 0x842d9816d0026 0x1e1c59486f08027)))))) (q (q (q (q (q (w 0xaf41a583630026 0x175c1f183dd07b6 0x23cc07b80e30df6 0xa5431c884f0c1a) (w 0x125408a83ef04c6 0x1cc22a804f0002 0xcb2009c0c5016a 0x2cb439080c301b2)) (q (w 0x43be87690aea 0x2b6c1b486208187 0x83c27585090512 0x1f140b9851d05fe) (w 0x128415e82c10186 0xf543de8bd301ca 0x1df43c787c30f76 0x1ac430680010ed2))) (q (q (w 0x253440882630d7e 0x1cc14a88f3056a 0x403687868187 0x3662a7816a80db) (w 0x1b40108003000a 0x54c2f680c301c6 0x31405a80730026 0x8607180b48027)) (q (w 0x23c1ea85b10f79 0x1da43be878f0f5a 0x1afc306804f0002 0x1cc15a894d04c6) (w 0x13c08a80be811f 0x23c010826308aa 0x1bfc2398c26817f 0x2fc03683a90792)))) (q (q (q (w 0x54c2f6808f0042 0x2d4009854f0e02 0x4e0298073018a 0x156c22e4021810e) (w 0xa0422685e909ae 0x1bfc37d87070dea 0xf6c38087090696 0x101c2a6854f0222)) (q (w 0x20c0fb80730002 0x1834009804f0096 0x191415a881104c6 0x2c2604053825e) (w 0xfb42ed84e907fe 0x1c0419f81450a3a 0x1c1c37f86d50e22 0x75437d86f50a9e))) (q (q (w 0x1c417d854d03a6 0x1afc4088053016e 0x413182b50c1a 0x8426e8073002e) (w 0x13c025808303ee 0x15e417d400b8026 0x840008053016e 0x4c005808303ee)) (q (w 0x20c00940018e1e 0x1cc07780b28017 0x2c22a81530b8e 0x98c35f812f0ca2) (w 0x1c0a009c04f0002 0x153c38086f50dde 0x29400987090df6 0x12c005812f0ca2))))) (q (q (q (q (w 0x1a4025854d0002 0x1b545fb87068003 0x4656400b8dfe 0x4e32180018096) (w 0x4c10180570215 0x77448240178002 0x456e82050202 0x12e0c180008043)) (q (w 0x2027c22d0001 0x3e4000405381e6 0x1b6304800080d3 0x2039c1ff0001) (w 0x804000408f8406 0x2ce1198000814b 0x205ac2050001 0x2e400040b781da))) (q (q (w 0x2fe11580008173 0x2061c2270001 0x8c400040c581e2 0x396117800081c7) (w 0x203cc0790001 0x295400040ed81ea 0x3ce1e6800081e3 0x207acb270001)) (q (w 0x40400040f795aa 0x3fe51d800081f3 0x2080c14f0001 0x160400041039216) (w 0x42e0ac8000820b 0x2086cbc30001 0x29dc000410f9776 0x44e35980008223)))) (q (q (q (w 0x207dc0fb0001 0x584000411591be 0x47654180008233 0x2090c6050001) (w 0x16c0004123839a 0x496536800080b7 0x2094c1930001 0x99400041339852)) (q (w 0x4e61358000826b 0x20a2cca10001 0xd4400041478472 0x52e1ef80008293) (w 0x20a6c2930001 0xa74000414f901a 0x5660d0800082af 0x20adc1c50001))) (q (q (w 0x2924000415d86ba 0x5a623d800082c3 0x20b8cb710001 0x27f400041738cfe) (w 0x5ee0c2800082ef 0x20bfc2250001 0xc2c00041839142 0x5be0b78000830b)) (q (w 0x20c6c4db0001 0x2b7400040d181a2 0x64e12b80008323 0x206ac0d50001) (w 0x54400041998642 0x6260c4800082a3 0x2098c1310001 0x1ec0004015802a))))))) (q (q (q (q (q (q (w 0x57e0af800080f7 0x20d0c8bb0001 0x6b400041a3843e 0x2cb420982ca8003) (w 0xc1c0aa41a58166 0xb3c04b83e1050a 0x840c880b500ae 0x15220aac1510026)) (q (w 0x92427c83dd05ea 0x45404b8815091a 0x69e052874f0a82 0x42a0adc15b0731) (w 0xff2085c45501f2 0x1d1c5f381df01ee 0x30606087a281ef 0x38e04b80e30231))) (q (q (w 0x61208cc1310a05 0x6820c2c0350076 0x52c01d81a9806a 0x11742aa82dc8357) (w 0x11344088353057e 0x1eb43de82b5195a 0x6b63cf87bb0502 0x18e4380802f0015)) (q (w 0x2e3148131025e 0x1c12017c1a5021d 0x42c0c2400b8016 0xec4005410b8c52) (w 0xf740f28448821f 0x25b42ef8bc6830b 0x5f60be8780834b 0x66e315819b0315)))) (q (q (q (w 0x1d620c8c191012d 0x1d743ab875f07d6 0xce01982f28363 0x2b3200cc01901ed) (w 0x132033c06704e2 0x136492856b0ace 0x62207bc0db011d 0x22405441898076)) (q (w 0x4640058189040e 0x5c0448b088153 0x5340a581470106 0x24241e0874f0216) (w 0x5e03680a90016 0x1dfc3bb83950dbd 0x1b439981be80db 0x15c38580a5040e))) (q (q (w 0x21c07c890502d6 0x54c30b812f0c72 0x1d3c09887010112 0x5c314800b0152) (w 0x23ec2b581a480db 0x15c1af81a70d0e 0x5443a7815502d6 0x241400580a90262)) (q (w 0x1b43148017006a 0x4c01d819880db 0x1b5401f870881f3 0x1c0c37f870b0e0e) (w 0x2c043862900da 0xfe0988701002e 0x1054071804b0229 0x13401c842d061e))))) (q (q (q (q (w 0x2a409786390016 0xb32026c131002e 0x29c38387090366 0x81c62a81c108de) (w 0x191405a80a50d0e 0x42e0a98617025e 0x12c04b82cf17cd 0x1be437e804d0216)) (q (w 0x18a4098870101f2 0x5c00c874f00da 0x5e054803f02a2 0xbe200cc20701ed) (w 0x13c071835f102a 0x1a1c27d403f81fa 0x2c540cc803f09b2 0x48c0d0854f016a))) (q (q (w 0xcd400b803d006e 0x1a1c27e403f8016 0x133c01e810f0432 0x2d2026c00b066a) (w 0x13f41a2804f8222 0xfc02680ab030e 0xfe0058335002e 0x61416f8373156d)) (q (w 0x43c005840707ba 0x13a005c0b9120a 0x2c2c0ad404d82e6 0x440a7808f016a) (w 0xce0198786809f 0xcc0e484090205 0x6643148cad0252 0xad4408803b0022)))) (q (q (q (w 0x2d409880170356 0xce00b803b0352 0x81c005807102f9 0x1a1c0e481031202) (w 0x36c05b81990252 0x253401d8cad0022 0x6ac019803f056a 0x134027400b802e)) (q (w 0x5c019800b0156 0x25a005c0170a86 0x11ac1cc401782b2 0x32c0d840338236) (w 0x23c103870f07ae 0xdb40bf8016807f 0x239c1e340178016 0x13e29f800a809b))) (q (q (w 0x2c05b8015123d 0x384061837480db 0x1b41b6801700f6 0x5ea00bc1310016) (w 0x2c00b8095002a 0x5bc019808e802b 0x1b4098807b02e2 0x183401f40178016)) (q (w 0x5c400a801704c6 0x2c036813100f6 0x3cc01a8008802b 0x14fc036803b002a) (w 0x7a408e40158016 0x5404a804f0122 0x4c4075807a802f 0x39403880ac8067)))))) (q (q (q (q (q (w 0x6dc37c4035840e 0x14401a807302da 0x840b881530bf6 0x26438786290066) (w 0x1ec05b83450732 0x1ec02780170262 0x247c00a81310016 0x2e005854d0016)) (q (w 0x5648884271665 0x1e0200bc977036d 0x1dfc3c3874b0d42 0xbb400380768043) (w 0x2fc2f38abf0316 0x23a019c0ff0306 0xd606d84ab098a 0x12e424482ab0039))) (q (q (w 0x74430686b10196 0x31c06f8048803b 0xc0201dc5ad06ee 0x147400e403f8142) (w 0x2fc07b8376803b 0x142c0bc89388093 0xddc01d851d013a 0xa9414a88f31522)) (q (w 0x204463080a105a2 0x72408e404f856a 0x4dc00688fb0376 0xa5442b85ad009e) (w 0x318423780a105a2 0x3626e82b51022 0x1e1a027c25f0e1d 0x1b63bd877d08da)))) (q (q (q (w 0x512039c00301b1 0x13cc3be407b85b2 0x1b43c440918022 0x24e059809280db) (w 0x50438d801903d9 0x26606d81ec8033 0x1d204ec0410015 0x1d605a80a501b6)) (q (w 0x23204cc099011d 0x25403b402f805e 0x25609a80130316 0x1bf2050c15d0139) (w 0x66005870b0032 0x1bd2054c4310f79 0x2ae388870b09aa 0x4c0ae80c502cd))) (q (q (w 0x22056c00b0012 0x152c01040b382ba 0x2de51581908043 0x200408683bd1095) (w 0x2e60ed84c7105e 0x13f427d848d016d 0x1fc02280430bfe 0x55c48481690172)) (q (w 0x1c00580410016 0x2b40ab890909e2 0xf3a05bc00b0032 0xafc1a983e9033e) (w 0x1c0c3888065062e 0x165437c86ff0e0e 0x213c3288645014e 0x3bc3828065825e))))) (q (q (q (q (w 0x1c22053c53f1212 0xf4c37c87070862 0x2e6380829511e6 0x1e3c3a980a90f75) (w 0x2e40b6810100ca 0x1c0405b80a70a7e 0x2b400380470a82 0x1bf2032c0190016)) (q (w 0x1fc38886f504a2 0x4bc42780510be6 0xd6a053c1530c2e 0xd5c212827506f2) (w 0x2a65ef80a70bfa 0x1c403b8207011d 0x55c05386fd0702 0x152c22a80510152))) (q (q (w 0x10403f80450086 0x102c03840a7800e 0x1eb2054c77d0f8a 0x2f7c0ab87bd00c2) (w 0x1df43a987bb0152 0x10c2a580a70f1e 0x1c020807f008a 0x15c052404380a2)) (q (w 0x1bf40e083db040e 0x54c0fd861707c6 0x640218be100a2 0x15e00580ad00ca) (w 0x7ec07480930475 0x1c040288057019e 0x19400c804317c2 0x2ea02bc00b015a)))) (q (q (q (w 0xc3c1f1818d032a 0x7ec0678135013a 0x1c02b8157058a 0x640218be10e02) (w 0x140c00580ad00ca 0x2b403280190086 0x1732021c7050016 0x36c005802d092e)) (q (w 0x1924252890906ae 0x1400980190a82 0x121c2cd40578086 0x1c4409689110d8a) (w 0x3bc0a985ed005a 0x2c29f890900ae 0x1400980db0032 0xddc3bf40578086))) (q (q (w 0x166c09f80618e96 0x7b42f6812d0a96 0x36c005802d02a6 0xee2032c0050026) (w 0xa4203fc165182e 0x28c27a8343015e 0xaec281807f03ae 0xb4c02980190016)) (q (w 0x4c32484a5094e 0x2b9c127407f800a 0x13a051c1810f36 0xb4051805117c2) (w 0x1fc0028649057a 0x13e02b804300ca 0x7b4096813f0b35 0xb42a5807f8dfa)))))))) (q (q (q (q (q (q (q (w 0x17b4002801301b6 0x28fc14540a782a6 0x3bc263809308ca 0x33a049c0190016) (w 0x1152054c70117c2 0x1c0405480ef0126 0x2c02b804f014e 0x2c04a80430032)) (q (w 0x1c1402180050006 0xef2027c54f0087 0x23404b8133008a 0x9dc05a805b022e) (w 0x2c00481a1024a 0x1ba418286e0808b 0x10e424d40578dc6 0x1e443c5816d0752))) (q (q (w 0x4ac03a87990c36 0x1bf402b813f0e52 0x17b435888f30a9a 0x54c13182950c72) (w 0x192415e802f025e 0xb6c0228005005a 0x642a1800b009e 0x1534014402f8086)) (q (w 0x3ba022c0430a86 0x213c2f9804f927e 0xbc022802d025e 0xbe38280430032) (w 0x940c9859307b9 0x1cc0ab80090056 0xbc021800b02ae 0x1160d687c28057)))) (q (q (q (w 0x153c2a180290f1e 0x171437140578a9a 0x30418f86e90dca 0x11414a88f307a6) (w 0x23cc1e9842d0a86 0x153c09782950c72 0xc016813502da 0xac005854d00ae)) (q (w 0x164a015c043005e 0xb5454981130062 0x194c18381d6805f 0x34a021c98d0062) (w 0x75c1268333040e 0x140c22c80630062 0xdec30b80430e02 0xbf4005805d02a6))) (q (q (w 0x6401580b3005e 0x1dec21b87888087 0x166c0db40458f0e 0x29409f825902da) (w 0x185c12682070132 0x1df202bc1530bf6 0x10dc3a84045808a 0x15c3a9875d0ebe)) (q (w 0xc42a0854b008a 0xbc24a84dd0016 0x10c00c802b0166 0xe94192899e808b) (w 0xd4c1b081fd074e 0xd3436f87fb07e2 0x1763be877b0f12 0x1b9a039c2b10131))))) (q (q (q (q (w 0xc3c4dd82bd03fa 0x1b940c7827506a6 0x4dc09f80270de6 0x324018805d00e6) (w 0x125417e800b0a7e 0x1c04097884f0086 0x6401580b3005e 0x10dc3724027808a)) (q (w 0xc437886e70de6 0x9c0368073027e 0xbc02180450e02 0x6426e800b0166) (w 0xac01e84950056 0x148c0b3808e804f 0x1bf4018824d040e 0x106437e402f8a82))) (q (q (w 0xc42a0804380a2 0xea022c02b0016 0x1e241a68a910556 0x1dfc3c0894b08a2) (w 0x23cc336877d0e96 0x4ec369403b852a 0x16b454881750756 0xd3436f87fb05ee)) (q (w 0x1e044a584510f12 0x1d2c3c3877b0efe 0xa54479866d0efa 0x202ec29712ae) (w 0x96436d859b0452 0x60a985fb027e 0x232036c1210119 0x159c55c861902ee)))) (q (q (q (w 0xe617e80390ad6 0x81c2918077011d 0x140c22c8063049a 0xc401b806d0072) (w 0x6401582fd0016 0x11438081530c2e 0x10340464039804e 0x104200dc53f0036)) (q (w 0x15c37c406d94ae 0xc1c00d806d0dfa 0x25407683e107b6 0x11401380190016) (w 0xac01880370072 0x15e09f86ba8037 0x23cc09a807302da 0x14fc01d806d852a))) (q (q (w 0x6426e800b0aa6 0xdc018801b0072 0xac01380450e02 0x5b409f86b68033) (w 0xa54479813500e6 0xdc17e845900c6 0x26c02a403b8062 0x42407389110cca)) (q (w 0x7b4095889b032e 0x93400083b500be 0x11c00c803b00ba 0xdc018801b0012) (w 0x54c30b85ed0072 0xbf400580450e02 0x252000c0270056 0x40018019800a)))))) (q (q (q (q (q (w 0x242000c00b004e 0x15340f680290b0a 0x68401880b501b6 0x40058543006e) (w 0x6015803d0056 0x4a00dc157024d 0x28c3e240278046 0xae04280408053)) (q (w 0x3fc0cd80db092d 0xc6008800b0306 0x213c04082210e09 0xc40428001025e) (w 0x1c01540318002 0xae000800b0062 0x41413681630315 0xc600880bf0306))) (q (q (w 0x7b4097806f0339 0x36c040802d0062 0xac00580050026 0x3ea018c0010022) (w 0x4426381830c62 0xd5c18c85fe8073 0x884599812c8077 0x4bc0a9884f0bda)) (q (w 0x152c0188039008b 0x204009809501b6 0x4008800b005a 0xb601580050006) (w 0xaf401483230e09 0x99c37a80a90c92 0x14fc1c581428053 0x1c0406882670052)))) (q (q (q (w 0x125c01d40298022 0x14fc0548649094e 0xa406d801101a2 0x20400980db008a) (w 0x4401680d1000a 0x4005802b010a 0xac0018005012a 0xa600080110016)) (q (w 0x213c0e18049035d 0x12c019812f03da 0x3fc0c180d501b6 0x214008815f017e) (w 0xb616a89408057 0x7b40d783770385 0x3d409780db109e 0x1c4421b870e8063))) (q (q (w 0xdda01cc703092a 0x1f143dd8517006a 0x98c35f80390ea6 0x137422a80110a82) (w 0x152c22a802d0062 0x3c404080850056 0x4008800b0166 0x70a015c029007a)) (q (w 0x33404c85e7089a 0x3fc06d800b01aa 0x2fc042818302da 0x4b422081ae805b) (w 0x21ec04c804b0066 0x60c06d8085005a 0xa404080bf01fe 0x54c2f6812f109e))))) (q (q (q (q (w 0x4008800b0e12 0x17f448b8940805b 0xdc040800901da 0x3182018c03d0016) (w 0x6740e1810709ca 0x1c2c0d780150256 0x54c2f6812f109e 0x5647382950cda)) (q (w 0x113413d88730df1 0xc3c2a088af099e 0x1c2414a866d020e 0xf5400640338022) (w 0xcc3a987c50f76 0x21404088e7002a 0x1c242a5802d0062 0x44005803d0056))) (q (q (w 0x115200ac0290002 0x9cc278829b08d2 0xae06882d50bfe 0x1ac2df801f03f9) (w 0xc94381832906a6 0x19440838711074a 0x13436a8705025e 0x239c24a870105fa)) (q (w 0x21400a80d10056 0x7e00080810052 0xf1a015c87b0051 0xb622c853f0116) (w 0x78c226800d0e15 0x1c4436a87070df2 0x1c24131865701a2 0x3435740318022)))) (q (q (q (w 0x68c3a987bb07aa 0x2fb415e802d0062 0x95404080ed07c2 0xa5c4ab808501a2) (w 0x4400f800b0e12 0x36000802b002a 0x2dda015c39b03f5 0x344382802b0102)) (q (w 0xae0068001002a 0xc43dd85c50f59 0x20409a88e702da 0xa401b808501a2) (w 0x1c2414a88f3001a 0x54380801f0016 0xdc00c802b0002 0x4008800b003e))) (q (q (w 0x9c04a40018052 0x404380a0801b 0x10200ac54f0023 0x21c0004019810e) (w 0xb6c013c09d003f 0x1fbc36f4029802a 0x81c17d87770ef2 0x4bc31c800902c2)) (q (w 0x2c027854d1256 0x47c01284ae8057 0x1a40a481611612 0x7c00a802b0012) (w 0x540038040802b 0x2c0148011003e 0x1ca008c0010106 0x150437e80dd0c76))))))) (q (q (q (q (q (w 0x5600080870016 0x12ac07a84cb1611 0x1fa00fc0b5011e 0x17b400a801f01b6) (w 0x1154043800b02a6 0x1bf200ac0010a96 0x14406e870b017a 0x1bf2012c0010016)) (q (w 0x9404f892b00e6 0x9600080870016 0x1b6c379801d0de1 0x1cc05e807d027a) (w 0x116429f80510dfa 0xfc3bf401d84c6 0x1e9a014c6f900e6 0x24ac09b844516ca))) (q (q (w 0xa4281800b066e 0x7422a801f01b6 0x4043800b004a 0x40418011002a) (w 0x76309807a802b 0x37400fc92b03d9 0x20c06d805b0266 0x740d08125016a)) (q (w 0x4404380150a86 0x1bca008c0010016 0x1e1a00ac071086a 0x5200ec7890886) (w 0x44006401580fa 0x1c013400d8016 0x15c17d4025801a 0x2d4103816d004f)))) (q (q (q (w 0x6c3808023011e 0xa54479854d0dfa 0x8e00080870016 0x7aa014c0150df9) (w 0xae38886f50af2 0x9402c80230011 0x62004c0010022 0x40058009000e)) (q (w 0x24ac03980208013 0x21c01785410e16 0xa5433681530c2e 0x1c2c11e85ac8033) (w 0x1d2c010877f08de 0x15040288015003a 0xa54358866d0032 0x2c2a5808304c6))) (q (q (w 0x400480870022 0x1bf429f806c8033 0x3f40038701010e 0x2c043804301da) (w 0x6400680110002 0x14fc033806c803b 0x2c04186fd0156 0x1c0008009010e)) (q (w 0x54c30b801d001a 0x1e00c87010022 0x14437e80830029 0x4043800b000e) (w 0x21ec0044007803a 0x44004800700f2 0x7b2004c065000f 0x21c00580610af2))))) (q (q (q (q (w 0x4c06d80010a7e 0x2c82006c007000a 0x140c4a78097092e 0x2400f84c7001e) (w 0x4c02980db001a 0x40038087000a 0x14401440098016 0x21c00580830012)) (q (w 0x1c01e800d0002 0x14001800b012a 0x22140584009800e 0x3607e84070a22) (w 0x24ac0f680db16d9 0x1bf2006c00d009e 0x153c006800f8056 0xf404380050006))) (q (q (w 0x400380090106 0x81c01340058016 0x5b42a686fd011e 0x23cc0b9810100ee) (w 0x6c380800f052a 0xf404180050a9e 0x1c00180870012 0x2001c0010016)) (q (w 0x1d3c000c0030112 0x1600084168007 0x5a003c001123d 0x17ec00580a502da) (w 0xd94487400982a6 0x81c004400d85aa 0x32b4001805100e2 0x1be400386fd0002)))) (q (q (w 0x32003c001195a 0x35a004c0370002 0x1c0688081010a 0x7ea004c009001b) (w 0x2f84382800911ce 0x204001800501a2 0xf409c4009800e 0x239c1ee800d05ae)) (q (w 0x2f8438281fb07c6 0x24001800501a2 0x1c00080810016 0x70112) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h71 h76 h79 h80 h95 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u15 := (R u79 Z724 79)
  have u77 := (R u80 (R u79 (R u71 Z752 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z755 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z759 71) 79) 80)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2545478 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1496 u77 77) u95 95) u125 125),Z2351,Z3591⟩,⟨(R u80 (R u79 Z806 79) 80),Z1763,(R Z2671 u50 50),Z3806⟩,⟨(R Z1074 u81 81),(R (R Z1982 u7 7) u55 55),Z2912,(R (R Z3929 u12 12) u76 76)⟩,⟨Z1264,Z2166,(R Z3201 u61 61),Z4074⟩⟩,⟨⟨(R u65 Z226 65),Z1520,Z2375,Z3639⟩,⟨Z935,(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z3837⟩,⟨Z1129,Z2021,Z2969,Z3952⟩,⟨(R u82 Z1325 82),(R (R Z2218 u75 75) u111 111),(R u63 Z3266 63),Z4118⟩⟩,⟨⟨(R u71 Z349 71),Z1546,(R Z2460 u16 16),Z3719⟩,⟨(R u18 Z972 18),Z1855,(R Z2776 u50 50),Z3874⟩,⟨Z1191,Z2056,(R u127 (R u123 Z3050 123) 127),Z4030⟩,⟨(R u123 Z1371 123),(R Z2273 u76 76),Z3333,Z4138⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z1630 u16 16),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z1032,(R Z1903 u97 97),Z2872,Z3906⟩,⟨Z1225,Z2102,(R Z3094 u59 59),Z4050⟩,⟨Z1438,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3528,Z4166⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1501,Z2359,Z3602⟩,⟨(R u80 (R u79 Z813 79) 80),(R Z1769 u33 33),Z2680,Z3813⟩,⟨(R u18 Z1081 18),(R u71 Z1991 71),(R (R Z2933 u59 59) u61 61),(R (R Z3935 u12 12) u76 76)⟩,⟨Z1280,Z2177,Z3223,Z4078⟩⟩,⟨⟨Z261,Z1529,(R u63 Z2388 63),Z3647⟩,⟨(R Z940 u17 17),(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),Z3847⟩,⟨(R (R Z1153 u7 7) u55 55),Z2029,(R Z2990 u50 50),Z3958⟩,⟨Z1337,Z2229,(R u63 Z3270 63),Z4122⟩⟩,⟨⟨(R u1 Z417 1),(R u63 Z1557 63),(R (R Z2482 u111 111) u128 128),Z3733⟩,⟨(R u18 Z985 18),Z1872,Z2782,Z3881⟩,⟨Z1199,Z2062,(R u127 (R u123 Z3057 123) 127),Z4034⟩,⟨Z1394,Z2281,Z3341,Z4154⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u80 Z1644 80),(R u123 Z2634 123),Z3784⟩,⟨Z1043,(R u34 Z1911 34),(R Z2881 u55 55),Z3912⟩,⟨Z1231,(R u34 Z2122 34),(R u123 Z3101 123),Z4056⟩,⟨(R Z1444 u76 76),Z2332,Z3540,(R Z1444 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1507,Z2364,Z3616⟩,⟨(R u82 Z906 82),Z1782,(R Z2695 u114 114),Z3826⟩,⟨(R u18 Z1094 18),Z2013,(R u123 Z2940 123),(R (R Z3939 u12 12) u76 76)⟩,⟨Z1288,Z2185,(R (R Z3227 u125 125) u128 128),Z4108⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),Z1535,(R u63 Z2399 63),Z3680⟩,⟨Z960,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3858⟩,⟨(R u71 Z1161 71),Z2042,Z3003,Z4018⟩,⟨Z1344,Z2250,(R u63 Z3274 63),Z4128⟩⟩,⟨⟨(R u1 Z426 1),(R u63 Z1568 63),Z2525,Z3739⟩,⟨(R u82 Z1007 82),Z1881,Z2793,Z3885⟩,⟨Z1212,Z2074,(R u123 Z3068 123),Z4040⟩,⟨Z1401,(R Z2299 u61 61),Z3489,Z4158⟩⟩,⟨⟨Z637,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2652,Z3791⟩,⟨Z1057,(R u98 Z1932 98),Z2898,Z3916⟩,⟨Z1239,(R u34 Z2134 34),Z3112,Z4062⟩,⟨Z1464,Z2339,Z3561,Z1464⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z1514,Z2369,Z3620⟩,⟨Z917,(R Z1795 u97 97),Z2710,Z3831⟩,⟨(R u82 Z1109 82),Z2017,(R Z2963 u125 125),Z3946⟩,⟨(R u18 Z1303 18),(R Z2196 u59 59),(R u63 Z3236 63),Z4112⟩⟩,⟨⟨(R u71 Z342 71),Z1540,Z2456,Z3686⟩,⟨(R Z967 u81 81),(R u98 Z1839 98),Z2757,Z3863⟩,⟨Z1184,Z2047,(R Z3015 u114 114),Z4024⟩,⟨(R Z1364 u59 59),Z2257,Z3325,Z4132⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z1617,Z2594,Z3759⟩,⟨Z1021,Z1894,(R Z2804 u114 114),Z3900⟩,⟨Z1217,Z2091,Z3087,Z4046⟩,⟨Z1421,(R (R Z2323 u111 111) u125 125),Z3496,Z4162⟩⟩,⟨⟨(R u80 Z710 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2656,Z3800⟩,⟨Z1069,(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128),(R (R Z3923 u12 12) u76 76)⟩,⟨Z1251,(R u98 Z2154 98),Z3195,Z4068⟩,⟨(R Z1473 u61 61),Z2344,Z3577,(R Z1473 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1497 u77 77) u95 95) u125 125),Z2356,Z3593⟩,⟨(R u80 (R u79 Z807 79) 80),Z1764,(R Z2673 u50 50),Z3808⟩,⟨(R Z1075 u81 81),(R (R Z1983 u7 7) u55 55),Z2920,(R (R Z3930 u12 12) u76 76)⟩,⟨Z1267,Z2170,Z3220,Z4075⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1525,Z2377,Z3641⟩,⟨Z936,(R u34 Z1801 34),Z2732,Z3839⟩,⟨Z1130,Z2025,Z2971,Z3955⟩,⟨(R u82 Z1329 82),Z2223,(R u63 Z3267 63),Z4119⟩⟩,⟨⟨(R u80 (R u71 Z387 71) 80),Z1547,(R Z2461 u16 16),Z3721⟩,⟨(R u18 Z974 18),Z1866,(R Z2778 u50 50),Z3875⟩,⟨Z1192,Z2059,(R u127 (R u123 Z3051 123) 127),Z4031⟩,⟨(R u123 Z1376 123),(R Z2274 u76 76),Z3335,Z4139⟩⟩,⟨⟨Z528,(R Z1631 u16 16),(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨Z1037,Z1905,Z2875,Z3907⟩,⟨Z1226,Z2103,(R Z3096 u59 59),Z4053⟩,⟨(R Z1441 u76 76),Z2329,Z3536,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1502,Z2361,Z3613⟩,⟨(R u80 Z817 80),Z1777,Z2690,Z3816⟩,⟨(R u18 Z1083 18),(R u71 Z1997 71),(R (R Z2934 u59 59) u61 61),(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z1285 u81 81),Z2179,(R (R Z3224 u125 125) u128 128),Z4103⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z1530,(R u63 Z2390 63),Z3651⟩,⟨Z948,(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),Z3848⟩,⟨(R (R Z1154 u7 7) u55 55),Z2031,(R Z2991 u50 50),Z3959⟩,⟨Z1341,Z2235,(R u63 Z3271 63),Z4123⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z1560 63),Z2488,Z3735⟩,⟨(R u82 Z997 82),(R Z1874 u33 33),Z2783,Z3882⟩,⟨Z1200,Z2064,(R u127 (R u123 Z3061 123) 127),Z4035⟩,⟨Z1395,Z2283,Z3422,Z4155⟩⟩,⟨⟨Z625,(R u80 Z1646 80),(R u123 Z2635 123),Z3786⟩,⟨(R Z1046 u17 17),(R u34 Z1916 34),(R Z2883 u55 55),Z3913⟩,⟨Z1234,(R u34 Z2125 34),(R u123 Z3105 123),Z4059⟩,⟨(R Z1445 u76 76),Z2333,Z3542,(R Z1445 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1510,Z2365,Z3617⟩,⟨(R u82 Z907 82),Z1789,(R Z2697 u114 114),Z3828⟩,⟨Z1100,Z2014,(R u123 Z2941 123),Z3943⟩,⟨(R u18 Z1290 18),(R Z2191 u59 59),(R Z3228 u125 125),Z4109⟩⟩,⟨⟨(R u71 Z336 71),Z1536,Z2435,Z3682⟩,⟨Z961,(R u98 Z1829 98),Z2753,Z3859⟩,⟨(R u71 Z1167 71),Z2043,Z3004,Z4019⟩,⟨Z1349,Z2252,Z3317,Z4129⟩⟩,⟨⟨(R u65 Z440 65),(R u63 Z1571 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3745⟩,⟨(R u82 Z1008 82),Z1886,Z2794,Z3886⟩,⟨Z1213,Z2076,Z3071,Z4041⟩,⟨Z1407,(R Z2300 u61 61),Z3491,Z4159⟩⟩,⟨⟨Z638,(R u98 Z1735 98),Z2653,Z3794⟩,⟨Z1058,(R u98 Z1936 98),Z2901,Z3917⟩,⟨Z1242,(R u98 Z2145 98),(R Z3123 u128 128),Z4063⟩,⟨(R Z1469 u61 61),Z2341,Z3572,(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨Z194,Z1515,Z2370,Z3632⟩,⟨Z924,(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3832⟩,⟨(R u82 Z1113 82),Z2018,Z2965,Z3949⟩,⟨(R u82 Z1316 82),(R u123 Z2199 123),(R u63 Z3246 63),Z4113⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z1541,(R Z2457 u16 16),Z3697⟩,⟨(R Z969 u81 81),Z1850,Z2762,Z3866⟩,⟨Z1185,Z2051,(R Z3016 u114 114),Z4025⟩,⟨(R Z1366 u59 59),Z2261,Z3327,Z4135⟩⟩,⟨⟨Z491,(R Z1627 u16 16),Z2598,Z3760⟩,⟨Z1023,Z1898,(R Z2805 u114 114),Z3901⟩,⟨Z1218,Z2094,Z3091,Z4047⟩,⟨Z1425,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3498,Z4163⟩⟩,⟨⟨(R u80 Z713 80),Z1746,Z2664,Z3801⟩,⟨(R Z1070 u81 81),(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128),(R (R Z3924 u12 12) u76 76)⟩,⟨Z1254,(R u98 Z2157 98),(R Z3198 u61 61),Z4069⟩,⟨Z1478,Z2345,Z3579,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1499 u77 77) u95 95) u125 125),Z2357,Z3595⟩,⟨(R u80 (R u79 Z811 79) 80),Z1765,Z2678,Z3809⟩,⟨Z1076,(R (R Z1984 u7 7) u55 55),Z2921,(R (R Z3931 u12 12) u76 76)⟩,⟨Z1268,Z2171,Z3221,Z4076⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1527,Z2381,Z3642⟩,⟨Z937,(R u34 Z1802 34),Z2736,Z3840⟩,⟨(R Z1151 u55 55),Z2026,Z2972,Z3956⟩,⟨(R u82 Z1331 82),Z2224,(R u63 Z3268 63),Z4120⟩⟩,⟨⟨(R u80 (R u71 Z388 71) 80),Z1551,(R u80 Z2476 80),Z3722⟩,⟨(R u18 Z981 18),Z1867,(R Z2779 u50 50),Z3879⟩,⟨Z1196,Z2060,(R u127 (R u123 Z3055 123) 127),Z4032⟩,⟨(R u123 Z1382 123),(R Z2275 u76 76),Z3337,Z4140⟩⟩,⟨⟨Z532,(R Z1632 u16 16),(R u123 Z2622 123),Z3765⟩,⟨Z1038,(R u34 Z1906 34),Z2878,Z3908⟩,⟨Z1227,Z2109,(R u123 Z3099 123),Z4054⟩,⟨Z1442,Z2330,Z3538,Z1442⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1503,Z2362,Z3614⟩,⟨(R u80 (R Z829 u76 76) 80),Z1778,Z2691,Z3817⟩,⟨(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),(R (R Z3937 u12 12) u76 76)⟩,⟨(R Z1286 u81 81),Z2181,(R (R Z3225 u125 125) u128 128),Z4104⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),Z1533,(R u63 Z2394 63),Z3661⟩,⟨Z950,(R u98 Z1826 98),(R Z2749 u119 119),Z3849⟩,⟨(R (R Z1155 u7 7) u55 55),Z2039,Z2992,Z3960⟩,⟨Z1342,Z2240,(R u63 Z3272 63),Z4124⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z1562 63),Z2499,Z3737⟩,⟨(R u82 Z998 82),(R Z1875 u33 33),Z2787,Z3883⟩,⟨Z1202,Z2067,(R u127 (R u123 Z3062 123) 127),Z4038⟩,⟨Z1398,Z2294,Z3427,Z4156⟩⟩,⟨⟨Z627,(R (R Z1654 u95 95) u128 128),(R Z2643 u119 119),Z3787⟩,⟨Z1051,(R u34 Z1917 34),(R Z2884 u55 55),Z3914⟩,⟨Z1235,(R u34 Z2128 34),(R u123 Z3106 123),Z4060⟩,⟨Z1447,Z2336,Z3543,Z1447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1512,Z2367,Z3618⟩,⟨(R u82 Z910 82),Z1790,Z2700,Z3829⟩,⟨(R u82 Z1103 82),Z2015,(R u123 Z2942 123),Z3944⟩,⟨(R u18 Z1297 18),(R Z2193 u59 59),(R Z3229 u128 128),Z4110⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z1538,Z2449,Z3683⟩,⟨(R Z964 u81 81),(R u98 Z1836 98),Z2755,Z3860⟩,⟨(R (R Z1177 u95 95) u119 119),Z2045,Z3010,Z4022⟩,⟨Z1355,Z2254,Z3318,Z4130⟩⟩,⟨⟨(R u65 Z441 65),Z1606,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩,⟨(R u82 Z1009 82),Z1892,Z2799,(R (R Z3895 u12 12) u76 76)⟩,⟨Z1215,Z2083,Z3085,Z4044⟩,⟨Z1412,(R Z2302 u61 61),Z3493,Z4160⟩⟩,⟨⟨Z671,(R u98 Z1736 98),Z2654,Z3797⟩,⟨Z1063,(R u98 Z1937 98),Z2904,(R (R Z3918 u12 12) u76 76)⟩,⟨Z1247,(R u98 Z2148 98),Z3177,Z4064⟩,⟨(R Z1470 u61 61),Z2342,Z3574,(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1516,Z2371,Z3633⟩,⟨Z926,(R Z1798 u97 97),(R (R Z2722 u55 55) u61 61),Z3833⟩,⟨(R u82 Z1115 82),Z2019,Z2966,Z3950⟩,⟨(R u82 Z1319 82),(R u123 Z2204 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4114⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1542,(R Z2458 u16 16),Z3716⟩,⟨Z970,Z1852,Z2767,Z3868⟩,⟨Z1187,Z2053,(R u127 (R u123 Z3045 123) 127),Z4028⟩,⟨(R Z1367 u59 59),Z2266,Z3328,Z4136⟩⟩,⟨⟨Z495,Z1628,(R (R Z2615 u55 55) u59 59),Z3761⟩,⟨Z1025,(R Z1900 u97 97),Z2859,Z3902⟩,⟨Z1223,Z2096,(R Z3092 u59 59),Z4048⟩,⟨Z1427,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3500,Z4164⟩⟩,⟨⟨(R Z722 u77 77),Z1751,Z2665,Z3803⟩,⟨(R Z1071 u81 81),Z1958,(R (R Z2910 u119 119) u128 128),(R (R Z3925 u12 12) u76 76)⟩,⟨(R Z1256 u17 17),(R u98 Z2160 98),(R Z3199 u61 61),Z4070⟩,⟨(R (R Z1494 u77 77) u95 95),Z2348,Z3582,(R (R Z1494 u77 77) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1500,Z2358,Z3596⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z1768 u33 33),Z2679,Z3810⟩,⟨(R u18 Z1077 18),(R u71 Z1988 71),Z2922,(R (R Z3934 u12 12) u76 76)⟩,⟨Z1273,Z2174,Z3222,Z4077⟩⟩,⟨⟨(R u65 Z239 65),Z1528,(R u63 Z2385 63),Z3644⟩,⟨(R Z938 u17 17),(R u34 Z1810 34),Z2745,Z3845⟩,⟨(R (R Z1152 u7 7) u55 55),Z2028,(R Z2989 u50 50),Z3957⟩,⟨(R u82 Z1332 82),Z2228,(R u63 Z3269 63),Z4121⟩⟩,⟨⟨Z406,Z1552,(R u80 Z2479 80),Z3726⟩,⟨(R u18 Z983 18),Z1868,Z2781,Z3880⟩,⟨Z1197,Z2061,(R u127 (R u123 Z3056 123) 127),Z4033⟩,⟨(R (R Z1388 u75 75) u95 95),Z2276,Z3339,Z4153⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z1643,(R u123 Z2629 123),Z3774⟩,⟨Z1039,(R u34 Z1910 34),(R Z2880 u55 55),Z3909⟩,⟨Z1229,(R Z2114 u97 97),(R u123 Z3100 123),Z4055⟩,⟨(R Z1443 u76 76),Z2331,Z3539,(R Z1443 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1504,Z2363,Z3615⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1781,Z2692,Z3823⟩,⟨(R u18 Z1089 18),Z2011,(R (R Z2938 u59 59) u61 61),(R (R Z3938 u12 12) u76 76)⟩,⟨(R Z1287 u81 81),Z2183,(R (R Z3226 u125 125) u128 128),Z4105⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z1534,(R u63 Z2396 63),Z3670⟩,⟨Z953,(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),Z3854⟩,⟨(R u71 Z1158 71),Z2040,Z2997,Z4017⟩,⟨Z1343,(R Z2247 u12 12),(R u63 Z3273 63),Z4127⟩⟩,⟨⟨(R u1 Z424 1),(R u63 Z1566 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3738⟩,⟨(R u82 Z1000 82),Z1880,Z2788,Z3884⟩,⟨Z1210,Z2070,(R u127 (R u123 Z3063 123) 127),Z4039⟩,⟨Z1399,(R Z2297 u61 61),Z3488,Z4157⟩⟩,⟨⟨Z628,(R u34 Z1719 34),Z2647,Z3789⟩,⟨Z1053,(R u34 Z1922 34),Z2897,Z3915⟩,⟨Z1236,(R u34 Z2131 34),Z3111,Z4061⟩,⟨Z1452,Z2338,Z3553,Z1452⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z1513,Z2368,Z3619⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1794 u97 97),Z2706,Z3830⟩,⟨(R u82 Z1107 82),Z2016,(R u123 Z2952 123),Z3945⟩,⟨(R u18 Z1299 18),(R Z2195 u59 59),(R u63 Z3235 63),Z4111⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),Z1539,Z2452,Z3684⟩,⟨(R Z966 u81 81),(R u98 Z1837 98),Z2756,Z3861⟩,⟨Z1182,Z2046,(R Z3013 u114 114),Z4023⟩,⟨(R Z1363 u59 59),Z2255,Z3324,Z4131⟩⟩,⟨⟨(R u65 Z452 65),Z1607,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩,⟨(R u82 Z1011 82),Z1893,(R Z2802 u114 114),Z3896⟩,⟨Z1216,(R Z2086 u33 33),Z3086,Z4045⟩,⟨(R Z1415 u12 12),Z2307,Z3495,Z4161⟩⟩,⟨⟨Z681,(R u98 Z1739 98),Z2655,Z3799⟩,⟨Z1064,(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128),(R (R Z3922 u12 12) u76 76)⟩,⟨Z1248,(R u98 Z2151 98),Z3194,Z4067⟩,⟨(R Z1471 u61 61),Z2343,Z3575,(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1519,Z2374,Z3635⟩,⟨Z934,Z1799,(R (R Z2724 u55 55) u61 61),Z3835⟩,⟨(R u82 Z1120 82),Z2020,Z2968,Z3951⟩,⟨(R u82 Z1323 82),(R u123 Z2210 123),(R u63 Z3265 63),Z4115⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1545,(R Z2459 u16 16),Z3718⟩,⟨(R u18 Z971 18),Z1854,Z2768,Z3873⟩,⟨Z1190,Z2054,(R u127 (R u123 Z3049 123) 127),Z4029⟩,⟨Z1369,(R Z2272 u76 76),Z3331,Z4137⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z1629 u16 16),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z1027,(R Z1901 u97 97),Z2870,Z3903⟩,⟨Z1224,Z2097,(R Z3093 u59 59),Z4049⟩,⟨Z1433,(R (R Z2327 u77 77) u125 125),Z3521,Z4165⟩⟩,⟨⟨(R u80 (R u79 Z805 79) 80),Z1752,(R Z2670 u50 50),Z3805⟩,⟨(R Z1072 u81 81),(R Z1979 u55 55),(R Z2911 u128 128),(R (R Z3928 u12 12) u76 76)⟩,⟨Z1262,(R u98 Z2163 98),(R Z3200 u61 61),Z4073⟩,⟨(R (R Z1495 u95 95) u125 125),Z2349,Z3589,(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
