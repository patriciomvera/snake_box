import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2575935 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 102265185058846) (lf 155655) (lf 155655)) (lf 106113677893785) (lf 1679555) (lf 1085497268139327664)) (node (node (lf 17043571204107) (lf 12214640694) (lf 17043571204107) (lf 17043571204107)) (lf 8560118009301034123400) (lf 62128917192781) (lf 16980541676)) (node (node (lf 99516339658901) (lf 15033172058) (lf 99516339658901) (lf 99516339658901)) (lf 106114751733905) (lf 136904298930377) (lf 3473729)) (node (lf 102815008776331) (lf 106115288719541) (lf 57731273252903) (lf 3416479))) (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (lf 1400995) (lf 7047028807) (lf 139104664576213)) (node (node (lf 96216999387271) (lf 126456320278586) (lf 96216999387271) (lf 96216999387271)) (lf 3288703019) (lf 50033618231379) (lf 3547567)) (node (node (lf 47832446984199) (lf 138553498501216) (lf 47832446984199) (lf 47832446984199)) (lf 133603213615283) (lf 53332555817037) (lf 3293523)) (node (lf 1302559) (lf 9150449853405433495704) (lf 136905372803303) (lf 126453501706256))) (node (node (node (lf 9740205152083657170950) (lf 15704809578) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 56628540153895) (lf 7181393995) (lf 1761463)) (node (node (lf 97316511015049) (lf 133053792796736) (lf 97316511015049) (lf 97316511015049)) (lf 1360113478899417102) (lf 14832804051) (lf 3473695)) (node (node (lf 48929945346057) (lf 138553901154406) (lf 48929945346057) (lf 48929945346057)) (lf 16443154611) (lf 139103053652125) (lf 3162467)) (node (lf 1318945) (lf 35738221977629) (lf 130307900334251) (lf 117657945423896))) (node (node (node (lf 10403029131) (lf 123156980039726) (lf 10403029131) (lf 10403029131)) (lf 1384489) (lf 15906611405) (lf 1024091)) (node (node (lf 5570224147) (lf 16241279043) (lf 5570224147) (lf 5570224147)) (lf 62126769446957) (lf 53332287348761) (lf 3506479)) (node (lf 17044376608779) (lf 828762948696850582) (lf 1859683) (lf 3482023)) (node (lf 53330676293661) (lf 12953518256) (lf 139104127393965) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 117658348077086) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 1876169) (lf 7718330419)) (node (node (lf 2080514063) (lf 131953610063926) (lf 2080514063) (lf 2080514063)) (lf 102816082665643) (lf 62128917192721) (lf 139104597410012)) (node (node (lf 954862087519248530) (lf 15704342618) (lf 954862087519248530) (lf 954862087519248530)) (lf 7084346957107568115856) (lf 9150593986187843240136) (lf 3178821)) (node (lf 1286173) (lf 136902151184567) (lf 1612345298024710182) (lf 86871082516496))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (lf 10773348927599370633250) (lf 7047028745) (lf 139104664330421)) (node (node (lf 6420178585566483398790) (lf 136351925076026) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7315267629) (lf 50033618214931) (lf 3293453)) (node (node (lf 87421443301511) (lf 16107044965) (lf 87421443301511) (lf 87421443301511)) (lf 6863008549520194945170) (lf 68725718605853) (lf 3473751)) (node (lf 1288047087694594062) (lf 3959840811) (lf 136905372803241) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 16241680498) (lf 110511187435657) (lf 110511187435657)) (lf 88858040197222780681601030) (lf 1679437) (lf 66527500640313)) (node (node (lf 97317584773257) (lf 14362894422) (lf 97317584773257) (lf 97317584773257)) (lf 97318524477583) (lf 16443482325) (lf 3195173)) (node (node (lf 101715094462613) (lf 138554169589866) (lf 101715094462613) (lf 101715094462613)) (lf 1098979476296319124) (lf 1585320401323098192) (lf 3424615)) (node (lf 53328528793629) (lf 68723839311901) (lf 129758144315562) (lf 126454038577176))) (node (node (node (lf 11476885643) (lf 128654538260526) (lf 11476885643) (lf 11476885643)) (lf 3825606697) (lf 183623811153934) (lf 942139)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 53332287332377) (lf 3309875)) (node (lf 32437673615379) (lf 66524279136309) (lf 8634112179769926238370) (lf 3309941)) (node (lf 53330676293649) (lf 1597507) (lf 1974385) (lf 123155772080156)))) (node (node (node (node (lf 1335435) (lf 126454441230366) (lf 1335435) (lf 1335435)) (lf 123708011454609) (lf 1630279) (lf 134706483716275)) (node (node (lf 3154239499) (lf 105565599039546) (lf 3154239499) (lf 3154239499)) (lf 102816082649227) (lf 132506252353737) (lf 3260675)) (node (node (lf 30238650343447) (lf 16912449626) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497287824) (lf 6241869899) (lf 3342661)) (node (lf 121506572230805) (lf 136901614280857) (lf 1044962122311188646) (lf 102264245534736))) (node (node (node (lf 10134610055) (lf 14362632278) (lf 10134610055) (lf 10134610055)) (lf 1482921) (lf 14564335817) (lf 2040039)) (node (node (lf 783713206245908614) (lf 117660629778496) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879686315) (lf 1744981) (lf 3424537)) (node (node (lf 118207768879239) (lf 16643981413) (lf 118207768879239) (lf 118207768879239)) (lf 4094074931) (lf 53332555702301) (lf 3539291)) (node (lf 88521357615247) (lf 12550815914) (lf 9150634525732254580904) (lf 10200834072))) (node (node (node (lf 1812045835) (lf 16912769148) (lf 1812045835) (lf 1812045835)) (lf 96218610196615) (lf 7315628109) (lf 13872496542763149099064)) (node (node (lf 7674638256168252850316) (lf 15033983072) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 96218677297294) (lf 1540279456911474758) (lf 3326245)) (node (node (lf 119309428007061) (lf 136355683172466) (lf 119309428007061) (lf 119309428007061)) (lf 1396146674501828646) (lf 123709890961617) (lf 3211625)) (node (lf 35736342749201) (lf 35738222010417) (lf 110016824868412175078228012) (lf 136349643374616))) (node (node (node (lf 42333143965709) (lf 138550143057966) (lf 42333143965709) (lf 42333143965709)) (lf 7046766601) (lf 6510223437) (lf 13946297028757492023354)) (node (node (lf 12013723795) (lf 14362124374) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 103972048106303450790821912) (lf 3473719)) (node (lf 50031738740763) (lf 31339772715033) (lf 860261) (lf 3424633)) (node (lf 123705863954589) (lf 811075) (lf 1657386792259289136) (lf 131951865233436)))) (node (node (node (node (lf 873787397950750854) (lf 136350046027806) (lf 873787397950750854) (lf 873787397950750854)) (lf 352291) (lf 5839052807) (lf 2007157)) (node (node (lf 3154370575) (lf 12482986042) (lf 3154370575) (lf 3154370575)) (lf 6862972516324592599178) (lf 1080987069898653896) (lf 3350935)) (node (node (lf 30238650327059) (lf 128657893703776) (lf 30238650327059) (lf 30238650327059)) (lf 32439284424723) (lf 6107521051) (lf 3440975)) (node (lf 8117288054694580748428) (lf 136901614182553) (lf 66527500755017) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 15033720928) (lf 13355901063) (lf 13355901063)) (lf 1876149) (lf 14564270217) (lf 1990871)) (node (node (lf 82209907429036952849072136) (lf 15369502784) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 7852466261) (lf 3391773)) (node (node (lf 118208171532423) (lf 128658296356966) (lf 118208171532423) (lf 118208171532423)) (lf 7852204085) (lf 139103322218701) (lf 3473761)) (node (lf 87971601793174) (lf 102816283967642) (lf 7315742795) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 11677491246) (lf 5033287691) (lf 5033287691)) (lf 127005338427527) (lf 15906480331) (lf 136905641107641)) (node (node (lf 3422724115) (lf 15704342595) (lf 3422724115) (lf 3422724115)) (lf 35737416622121) (lf 972895731106496662) (lf 3244331)) (node (lf 7969822186296669536392) (lf 101717107957911) (lf 123709823844512) (lf 3285391)) (node (lf 35736342732825) (lf 1441187618913386528) (lf 139104127639757) (lf 95667980976156))) (node (node (node (lf 112710479126669) (lf 13087719478) (lf 112710479126669) (lf 112710479126669)) (lf 12416589993) (lf 5436416017) (lf 8389369917)) (node (node (lf 46731190542357) (lf 131955757547606) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849681) (lf 136903762043033) (lf 3277117)) (node (lf 102815008792731) (lf 66524816023605) (lf 1908965) (lf 3539321)) (node (lf 106113677910161) (lf 1859779) (lf 132506990739664) (lf 10603487262))))) (node (node (node (node (node (lf 155659) (lf 105563719991326) (lf 155659) (lf 155659)) (lf 123705863938201) (lf 1745091) (lf 1990771)) (node (node (lf 25839664226315) (lf 15369420854) (lf 25839664226315) (lf 25839664226315)) (lf 1400875) (lf 62127843418129) (lf 16980541660)) (node (node (lf 117108525703317) (lf 827482) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607913) (lf 123709622395033) (lf 3506497)) (node (lf 711654513434574986) (lf 101717107974297) (lf 1612345848116297798) (lf 3383707))) (node (node (node (lf 2617368583) (lf 12482723875) (lf 2617368583) (lf 2617368583)) (lf 1466531) (lf 4899528713) (lf 139104664576181)) (node (node (lf 96217938927759) (lf 128655343566906) (lf 96217938927759) (lf 96217938927759)) (lf 4094009387) (lf 63227757764691) (lf 3211529)) (node (node (lf 87421443301523) (lf 15435874405) (lf 87421443301523) (lf 87421443301523)) (lf 102816619585683) (lf 68725987057755) (lf 3342675)) (node (lf 17044242358287) (lf 1531963) (lf 132506789404873) (lf 128652524994576))) (node (node (node (lf 84122371432583) (lf 16107044899) (lf 84122371432583) (lf 84122371432583)) (lf 30239724199943) (lf 6107521035) (lf 1117025763931635894)) (node (node (lf 97317584773263) (lf 136352327729216) (lf 97317584773263) (lf 97317584773263)) (lf 1360113478899384334) (lf 14832836821) (lf 3490079)) (node (node (lf 84628054252200188107210772) (lf 131957099724906) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416622741) (lf 1008927826794610844) (lf 3309923)) (node (lf 18144022470681) (lf 68723839311925) (lf 130307900137643) (lf 10201284632))) (node (node (node (lf 10403045515) (lf 11677769774) (lf 10403045515) (lf 10403045515)) (lf 3288670247) (lf 14832738445) (lf 1024059)) (node (node (lf 3422773267) (lf 16241942642) (lf 3422773267) (lf 3422773267)) (lf 35737416572945) (lf 66526426882121) (lf 3522863)) (node (lf 32437673631771) (lf 1515577) (lf 63229100089443) (lf 3506545)) (node (lf 35736342700049) (lf 12953518240) (lf 8855504637150434525356) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 10603937822) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 1745101) (lf 7718199347)) (node (node (lf 3154255887) (lf 133053121708086) (lf 3154255887) (lf 3154255887)) (lf 129204361732267) (lf 132506252353741) (lf 3162371)) (node (node (lf 1237015) (lf 16107044954) (lf 1237015) (lf 1237015)) (lf 8855301943827497320616) (lf 8265118743802991411352) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 101717107875993) (lf 15638257891) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 1335363) (lf 10134560903) (lf 10134560903)) (lf 1384611) (lf 14027399367) (lf 9298276040563618513076)) (node (node (lf 711647915559436422) (lf 138550948364346) (lf 711647915559436422) (lf 711647915559436422)) (lf 4094009357) (lf 102158438020455122562727954) (lf 3457297)) (node (node (lf 100615985504407) (lf 16108003440) (lf 100615985504407) (lf 100615985504407)) (lf 8929043885775664726162) (lf 68725987057749) (lf 3490135)) (node (lf 1288047087694561294) (lf 3959840795) (lf 132506789159081) (lf 138548129792016))) (node (node (node (lf 110512261243017) (lf 16643981347) (lf 110512261243017) (lf 110512261243017)) (lf 88859811084653856798556166) (lf 5436448843) (lf 1693419988130267224)) (node (node (lf 6493974569610265067656) (lf 737347) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96768768688294) (lf 14832803989) (lf 3227941)) (node (node (lf 119307280507029) (lf 133057014022256) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 1585320401323098144) (lf 3457383)) (node (lf 18144022437905) (lf 95509714830349899919687724) (lf 1062978719843958954) (lf 128653061865496))) (node (node (node (lf 13624369291) (lf 131953073193006) (lf 13624369291) (lf 13624369291)) (lf 7046832169) (lf 183623811121166) (lf 876635)) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (lf 97318524526737) (lf 66526963769417) (lf 3326259)) (node (lf 50029859659795) (lf 35737953558569) (lf 8929260084949279064226) (lf 3342709)) (node (lf 88521357631641) (lf 581699) (lf 1657386792527921232) (lf 15369207836)))) (node (node (node (node (lf 1597579) (lf 128653464518686) (lf 1597579) (lf 1597579)) (lf 7084274890716363292816) (lf 5839069255) (lf 16309313715)) (node (node (lf 25840603750407) (lf 12482797626) (lf 25840603750407) (lf 25840603750407)) (lf 129205167055019) (lf 123709085524113) (lf 3285391)) (node (node (lf 47830836387863) (lf 15033213024) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827363070096) (lf 6241869851) (lf 3244363)) (node (lf 121506572230797) (lf 106115288604825) (lf 1908841) (lf 105562780467216))) (node (node (node (lf 11208351879) (lf 737315) (lf 11208351879) (lf 11208351879)) (lf 1876137) (lf 15638077641) (lf 2040023)) (node (node (lf 783713206178758790) (lf 12885639232) (lf 783713206178758790) (lf 783713206178758790)) (lf 15906218155) (lf 5973385299) (lf 3522841)) (node (node (lf 100615985488019) (lf 16644874360) (lf 100615985488019) (lf 100615985488019)) (lf 3557187605) (lf 68725987057693) (lf 3318163)) (node (lf 87421577519247) (lf 12550815898) (lf 9150666052578913616040) (lf 10939990040))) (node (node (node (lf 5033271307) (lf 100067235512366) (lf 5033271307) (lf 5033271307)) (lf 127005338443943) (lf 7315496973) (lf 1693419987324829752)) (node (node (lf 7674638256168252850312) (lf 1876163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 1540279456911474710) (lf 3211559)) (node (node (lf 6789122479188201341064) (lf 138554706460786) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146674501828630) (lf 123709890961569) (lf 3309929)) (node (lf 53328528793617) (lf 35737953509409) (lf 139104396091627) (lf 138548666662936))) (node (node (node (lf 9887797121271134789642) (lf 102266795671606) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11879653543) (lf 7583965261) (lf 2072701)) (node (node (lf 12013756563) (lf 15369683030) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 123709622509781) (lf 3506487)) (node (lf 85232590957988797898440714) (lf 66524279136297) (lf 893029) (lf 3449251)) (node (lf 88521357598865) (lf 1630403) (lf 132507057856689) (lf 133051376877596)))) (node (node (node (node (lf 1105927) (lf 138549069316126) (lf 1105927) (lf 1105927)) (lf 417827) (lf 963880284776317062) (lf 68727597867093)) (node (node (lf 87420906365067) (lf 123157785346106) (lf 87420906365067) (lf 87420906365067)) (lf 8633859947400709554314) (lf 1008921229187940496) (lf 3449251)) (node (node (lf 47832446984211) (lf 131956428636256) (lf 47832446984211) (lf 47832446984211)) (lf 92487031319405306755432466) (lf 12765561280206010400794) (lf 3457359)) (node (lf 990879889489084564) (lf 9150449853405433594024) (lf 66528037642313) (lf 9664413712))) (node (node (node (lf 7305658333200028598407) (lf 15435874339) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682631073954) (lf 8560262142083443769480) (lf 1990839)) (node (node (lf 79724190736521) (lf 126456722931776) (lf 79724190736521) (lf 79724190736521)) (lf 1062946280693907596) (lf 7852499029) (lf 3359007)) (node (node (lf 7896026202252887867526) (lf 131956831289446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 7852236853) (lf 123709890863261) (lf 3490145)) (node (lf 87971601793166) (lf 35738222026805) (lf 7315742763) (lf 105563317338136))) (node (node (node (lf 2885902347) (lf 13087653934) (lf 2885902347) (lf 2885902347)) (lf 8486322024707362447522) (lf 14832771277) (lf 1121530463204868280)) (node (node (lf 5570207763) (lf 15705071722) (lf 5570207763) (lf 5570207763)) (lf 35737416622097) (lf 1777753) (lf 3359023)) (node (lf 7969822190145161576584) (lf 12416639155) (lf 123709823778976) (lf 3375473)) (node (lf 53328528777241) (lf 1441187618644951072) (lf 139104127639725) (lf 100066027552796))) (node (node (node (lf 918828891648401546) (lf 117659958689846) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879653513) (lf 7584096337) (lf 68727329366077)) (node (node (lf 86321931657363) (lf 133055269191766) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 136904298930389) (lf 3350935)) (node (lf 102814874558611) (lf 35737953443865) (lf 1941733) (lf 3187075)) (node (lf 123705863954577) (lf 696397) (lf 132506990739632) (lf 10940039198))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603749406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677893777) (lf 1679561) (lf 7852679251)) (node (node (lf 25839664226311) (lf 126456051843126) (lf 25839664226311) (lf 25839664226311)) (lf 58827831894059) (lf 62128917192777) (lf 16980476124)) (node (node (lf 117110136316053) (lf 1876058) (lf 117110136316053) (lf 117110136316053)) (lf 132503030800529) (lf 136904298930329) (lf 3522881)) (node (lf 837755303000948874) (lf 106115288719529) (lf 1612345848116297766) (lf 83572547584016))) (node (node (node (lf 2617434119) (lf 12483584058) (lf 2617434119) (lf 2617434119)) (lf 1859747) (lf 7047159881) (lf 139104933028053)) (node (node (lf 96217938911371) (lf 131953878499386) (lf 96217938911371) (lf 96217938911371)) (lf 7315234859) (lf 47834460741651) (lf 3260681)) (node (node (lf 100615582834835) (lf 15704342629) (lf 100615582834835) (lf 100615582834835)) (lf 133603213631667) (lf 53332555816989) (lf 3359063)) (node (lf 10551681742394114621454) (lf 4094124083) (lf 132506789404841) (lf 131951059927056))) (node (node (node (lf 92919001325703) (lf 16107462768) (lf 92919001325703) (lf 92919001325703)) (lf 56628540203047) (lf 99740291233316286277107722) (lf 2039929)) (node (node (lf 97316510998665) (lf 138551351017536) (lf 97316510998665) (lf 97316510998665)) (lf 1360112928808026126) (lf 16443449557) (lf 3522847)) (node (node (lf 84628054252200188107210760) (lf 133056611369066) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443187381) (lf 1843297) (lf 3342691)) (node (lf 18144022470673) (lf 35738221912093) (lf 129758144512202) (lf 123155503644696))) (node (node (node (lf 11476787339) (lf 15369355310) (lf 11476787339) (lf 11476787339)) (lf 3825541159) (lf 15906480269) (lf 942187)) (node (node (lf 5570256915) (lf 16643981379) (lf 5570256915) (lf 5570256915)) (lf 62126769446953) (lf 66526426882073) (lf 3162419)) (node (lf 50029859676187) (lf 35737953558581) (lf 106994141370980030466244642) (lf 3539313)) (node (lf 53328528744465) (lf 12953452704) (lf 9298226494919463764140) (lf 117658213859356)))) (node (node (node (node (lf 1597575) (lf 123155906297886) (lf 1597575) (lf 1597575)) (lf 123705863905425) (lf 1876173) (lf 16443662563)) (node (node (lf 25840603750411) (lf 136351656640566) (lf 25840603750411) (lf 25840603750411)) (lf 102815948431499) (lf 123709085556881) (lf 3187075)) (node (node (lf 17044108140563) (lf 16241279066) (lf 17044108140563) (lf 17044108140563)) (lf 8855234388183685070992) (lf 9150562459341049888920) (lf 3227973)) (node (lf 121506840682651) (lf 106115288703129) (lf 128108608643239) (lf 95667175669776))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 1482915) (lf 14564270279) (lf 9150688575524852891828)) (node (node (lf 783705509597364358) (lf 12885450816) (lf 783705509597364358) (lf 783705509597364358)) (lf 7315365933) (lf 963886882651390098) (lf 3490065)) (node (node (lf 118208171548823) (lf 16241279077) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 53332555767837) (lf 3539287)) (node (lf 1288046537603203086) (lf 3959775259) (lf 136904835670185) (lf 85772107743256))) (node (node (node (lf 900812294115631238) (lf 16644333688) (lf 900812294115631238) (lf 900812294115631238)) (lf 88859811120682653817520134) (lf 7315497035) (lf 1693419988130267192)) (node (node (lf 7674566190327676371080) (lf 1597530) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96768768688270) (lf 16443416725) (lf 3260709)) (node (node (lf 119307817394327) (lf 136355548954736) (lf 119307817394327) (lf 119307817394327)) (lf 31339772698647) (lf 1585320401323032608) (lf 3506535)) (node (lf 35736342749209) (lf 95509714816837451367415836) (lf 129207784521898) (lf 131951596797976))) (node (node (node (lf 13624500363) (lf 133052584837166) (lf 13624500363) (lf 13624500363)) (lf 3825541129) (lf 183623408467982) (lf 876603)) (node (node (lf 12013707411) (lf 14362034262) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 53332287234073) (lf 3359031)) (node (lf 32437673615371) (lf 35737953558553) (lf 8929278099347788546210) (lf 3252619)) (node (lf 88521357631633) (lf 614467) (lf 1657386792527921200) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 131951999451166) (lf 1335443) (lf 1335443)) (lf 8264866511433774596240) (lf 56630687899719) (lf 16309182643)) (node (node (lf 2080497671) (lf 13087752250) (lf 2080497671) (lf 2080497671)) (lf 129204361715851) (lf 132505178546321) (lf 3293443)) (node (node (lf 47830433718279) (lf 15369764960) (lf 47830433718279) (lf 47830433718279)) (lf 1466419) (lf 6107586635) (lf 3342667)) (node (lf 121506572181645) (lf 136902151184553) (lf 66528037642343) (lf 9664225296))) (node (node (node (lf 13355835527) (lf 1335386) (lf 13355835527) (lf 13355835527)) (lf 1482925) (lf 14027399305) (lf 2039991)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 11879686285) (lf 7852433491) (lf 3244315)) (node (node (lf 118208171532435) (lf 16912449637) (lf 118208171532435) (lf 118208171532435)) (lf 7852171315) (lf 139103322218709) (lf 3375457)) (node (lf 720663361889681550) (lf 12550750362) (lf 1925227) (lf 95667712540696))) (node (node (node (lf 1812062219) (lf 102266258800686) (lf 1812062219) (lf 1812062219)) (lf 100616656707719) (lf 14027432139) (lf 16712114393)) (node (node (lf 7674638256168252833928) (lf 15435874371) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 1540279456911376406) (lf 3326247)) (node (node (lf 7969714099905612644488) (lf 138555109113976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146674501730326) (lf 123709890896033) (lf 3195245)) (node (lf 53330676293663) (lf 1441187618913452080) (lf 132507057873101) (lf 86871887822876))) (node (node (node (lf 86321394720907) (lf 105565330604086) (lf 86321394720907) (lf 86321394720907)) (lf 12416524455) (lf 6510223433) (lf 8389566557)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 123709622509769) (lf 3522871)) (node (lf 87421711769747) (lf 66524279136281) (lf 958565) (lf 3473785)) (node (lf 106113677910169) (lf 1663171) (lf 132507057660081) (lf 136349911810076)))) (node (node (node (node (lf 1543577607) (lf 11677319203) (lf 1543577607) (lf 1543577607)) (lf 811043) (lf 1646665) (lf 112434676543674628493180980)) (node (node (lf 96216999387275) (lf 12483076154) (lf 96216999387275) (lf 96216999387275)) (lf 8633913991695749628042) (lf 1080978823225868432) (lf 3482023)) (node (node (lf 30238650327047) (lf 133055940280416) (lf 30238650327047) (lf 30238650327047)) (lf 102816619602099) (lf 1810525) (lf 3490127)) (node (lf 990879889489084556) (lf 9150449853405433594008) (lf 108807456308923179341512744) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 15436374118) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 1663051) (lf 1892567)) (node (node (lf 97316511015053) (lf 128655746220096) (lf 97316511015053) (lf 97316511015053)) (lf 1433647) (lf 7852433429) (lf 3408159)) (node (node (lf 7896026205551422750854) (lf 133056342933606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416622771) (lf 139103322218653) (lf 3514795)) (node (lf 87971601760398) (lf 35738222026797) (lf 7181262891) (lf 10201096216))) (node (node (node (lf 5033517067) (lf 117659421818926) (lf 5033517067) (lf 5033517067)) (lf 8486285992611741450374) (lf 15906513101) (lf 1024115)) (node (node (lf 1812127763) (lf 16107044931) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 66526426882133) (lf 3440943)) (node (lf 7969822190145161560200) (lf 100617327796375) (lf 123709555343520) (lf 3441009)) (node (lf 35736342732817) (lf 106115288670369) (lf 139104396091597) (lf 102265050841116))) (node (node (node (lf 918828892453707914) (lf 12214550582) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637815465) (lf 6510223377) (lf 139104664527069)) (node (node (lf 117108257235091) (lf 136353804124246) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 123709622493337) (lf 3375425)) (node (lf 102814874558603) (lf 66524816023593) (lf 2007269) (lf 3219847)) (node (lf 123708011454623) (lf 11953940565911115726914) (lf 132506990543024) (lf 95668115193886))))) (node (node (node (node (node (lf 1138823) (lf 13087522846) (lf 1138823) (lf 1138823)) (lf 123705863938193) (lf 1745097) (lf 7852679219)) (node (node (lf 25840603766799) (lf 128655075131446) (lf 25840603766799) (lf 25840603766799)) (lf 90068884532266470469812234) (lf 53331750363153) (lf 139104597410012)) (node (node (lf 954862087250813074) (lf 15435874394) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607889) (lf 136903761928345) (lf 3547567)) (node (lf 837756402512576650) (lf 106115288719513) (lf 1612345848116068390) (lf 85771570872336))) (node (node (node (lf 4765048839) (lf 12885426211) (lf 4765048839) (lf 4765048839)) (lf 434221) (lf 5973286921) (lf 139104933028021)) (node (node (lf 96217938911367) (lf 133053390143546) (lf 96217938911367) (lf 96217938911367)) (lf 4094042157) (lf 63228026216531) (lf 3326217)) (node (node (lf 118207768879251) (lf 15705350250) (lf 118207768879251) (lf 118207768879251)) (lf 133603213598867) (lf 51133398229021) (lf 3424599)) (node (lf 1288047087694594070) (lf 4094124059) (lf 128108608430249) (lf 133050571571216))) (node (node (node (lf 92919001391241) (lf 16241279011) (lf 92919001391241) (lf 92919001391241)) (lf 56628003266567) (lf 112163810721930) (lf 66528306077753)) (node (node (lf 114910844559501) (lf 14362001475) (lf 114910844559501) (lf 114910844559501)) (lf 97318524510375) (lf 14564368533) (lf 3178789)) (node (node (lf 84122774184073) (lf 136355146301546) (lf 84122774184073) (lf 84122774184073)) (lf 16443154581) (lf 53332287299617) (lf 3359079)) (node (lf 35736342749213) (lf 68723839311917) (lf 129758144512170) (lf 15369175064))) (node (node (node (lf 13624270987) (lf 126455514972206) (lf 13624270987) (lf 13624270987)) (lf 2751782921) (lf 183623811153990) (lf 942171)) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (lf 62126769446929) (lf 66526963769429) (lf 3277107)) (node (lf 50031738724379) (lf 31339772813337) (lf 133606435250403) (lf 3178869)) (node (lf 53330676293657) (lf 106115221553312) (lf 9298240007367613317292) (lf 10469720092)))) (node (node (node (node (lf 1204363) (lf 15369224222) (lf 1204363) (lf 1204363)) (lf 123708011454617) (lf 1026937276964864194) (lf 16443662515)) (node (node (lf 2080497675) (lf 138550679928886) (lf 2080497675) (lf 2080497675)) (lf 129205167038635) (lf 132505178579089) (lf 3227907)) (node (node (lf 17044108140551) (lf 16643981402) (lf 17044108140551) (lf 17044108140551)) (lf 8855301943827497320592) (lf 6241869907) (lf 3293509)) (node (lf 86322065875085) (lf 136902151184565) (lf 15504007335) (lf 100065222246416))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (lf 1417385) (lf 13490512009) (lf 2040051)) (node (node (lf 783713206245908618) (lf 13087801408) (lf 783713206245908618) (lf 783713206245908618)) (lf 7315234829) (lf 1089987672217763986) (lf 3522833)) (node (node (lf 100615582834823) (lf 16242221170) (lf 100615582834823) (lf 100615582834823)) (lf 3825639475) (lf 68725987057741) (lf 3211609)) (node (lf 88521357615255) (lf 102816351084699) (lf 8855486620552901755048) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 16912449571) (lf 1138699) (lf 1138699)) (lf 100617059377319) (lf 7315529805) (lf 1693419988130136120)) (node (node (lf 7674638247921714299016) (lf 15033172035) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 96768768655502) (lf 1761367) (lf 3309861)) (node (node (lf 119307280490633) (lf 138554572243056) (lf 119307280490633) (lf 119307280490633)) (lf 30239992635415) (lf 1585320401054597152) (lf 3539303)) (node (lf 53328528793625) (lf 1581121) (lf 1941613) (lf 133051108442136))) (node (node (node (lf 15944059559947) (lf 136351119769646) (lf 15944059559947) (lf 15944059559947)) (lf 7046897705) (lf 1712209) (lf 745531)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 66526963769369) (lf 3424567)) (node (lf 50029859659787) (lf 66524816023607) (lf 827491) (lf 3375481)) (node (lf 106113677910173) (lf 680003) (lf 1657386792527724592) (lf 128653330300956)))) (node (node (node (node (lf 1597587) (lf 133051511095326) (lf 1597587) (lf 1597587)) (lf 319523) (lf 6912925767) (lf 1099011914909499570)) (node (node (lf 3154239495) (lf 117660227125306) (lf 3154239495) (lf 3154239495)) (lf 129205167022219) (lf 132506252353681) (lf 3326211)) (node (node (lf 47832447000599) (lf 126458870415456) (lf 47832447000599) (lf 47832447000599)) (lf 63225610018867) (lf 6107586587) (lf 3359055)) (node (lf 720662262378037388) (lf 136902151184537) (lf 62129454243913) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 15033172003) (lf 11208417415) (lf 11208417415)) (lf 1876141) (lf 15638143177) (lf 1990887)) (node (node (lf 82209907429036952849072140) (lf 12885729344) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906250925) (lf 6241853525) (lf 3326235)) (node (node (lf 100615985488007) (lf 16913309820) (lf 100615985488007) (lf 100615985488007)) (lf 4094107701) (lf 123709890928797) (lf 3440993)) (node (lf 720663361889681550) (lf 102816283967642) (lf 7315742819) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 105564793733166) (lf 2885804043) (lf 2885804043)) (lf 127005875364007) (lf 14832738507) (lf 16712114361)) (node (node (lf 1204243) (lf 15436636262) (lf 1204243) (lf 1204243)) (lf 62125695688749) (lf 1540278906820018198) (lf 3162411)) (node (lf 7969822190145161576596) (lf 1396146124410372118) (lf 123709823844560) (lf 3244397)) (node (lf 18143888220177) (lf 1441187618913452064) (lf 132507057873069) (lf 10940022812))) (node (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 15637749927) (lf 7583965257) (lf 8389566525)) (node (node (lf 15944596496403) (lf 128657222615126) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607919) (lf 123709622509721) (lf 3244349)) (node (lf 87421711769739) (lf 35737953542169) (lf 1876195) (lf 3506553)) (node (lf 123705863954585) (lf 1728707) (lf 132506789224625) (lf 138548935098396)))) (node (node (node (node (lf 2617319431) (lf 12214255651) (lf 2617319431) (lf 2617319431)) (lf 1368227) (lf 5436416071) (lf 139104933028083)) (node (node (lf 87420906365063) (lf 15369453626) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 1728595) (lf 3514795)) (node (node (lf 47832447049751) (lf 136354475212896) (lf 47832447049751) (lf 47832447049751)) (lf 102816485367955) (lf 53332555817045) (lf 3539279)) (node (lf 990879889489035404) (lf 9150418326558640242840) (lf 108807751488355205353373736) (lf 15369109520))) (node (node (node (lf 9740205152083120300038) (lf 15704342563) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 30239724216359) (lf 6107537483) (lf 1892535)) (node (node (lf 114908697059469) (lf 131954281152576) (lf 114908697059469) (lf 114908697059469)) (lf 1360113478899417126) (lf 14564368595) (lf 3440927)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 12148170901) (lf 139103053717661) (lf 3539297)) (node (lf 87421510402190) (lf 35738222026781) (lf 130307900334283) (lf 13087473688))) (node (node (node (lf 9597722763) (lf 11677679662) (lf 9597722763) (lf 9597722763)) (lf 8486322021408760414342) (lf 14027432077) (lf 1024107)) (node (node (lf 3422740499) (lf 16107724912) (lf 3422740499) (lf 3422740499)) (lf 62125695688721) (lf 66526963769431) (lf 3457327)) (node (lf 1269787) (lf 12282388631) (lf 1013430876934635680) (lf 3457393)) (node (lf 53328528777233) (lf 106115221553312) (lf 139104396091565) (lf 105563585773596))) (node (node (node (lf 1171471) (lf 123157516910646) (lf 1171471) (lf 1171471)) (lf 15637881001) (lf 7583965201) (lf 139104597410012)) (node (node (lf 99516339626131) (lf 138552827412566) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833297) (lf 136903762026649) (lf 3440961)) (node (lf 102815008776339) (lf 66524816023577) (lf 1892455) (lf 3342715)) (node (lf 88521223381137) (lf 1646787) (lf 132506722107568) (lf 100066161770526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x255e3ce82df10c1 0x215a4acc5730ba1 0x1e4a4adc2df05ce 0x256e4ad878d05ba) (w 0x103a4aec47b08cd 0x256c2f8495f8862 0x258e04382c092c3 0x1bf44b2c7830e8d)) (q (w 0x25a63c186ba92cf 0x25b60d3896b8dfa 0x1d244b7c7730db9 0x245c2ca891e92e3) (w 0x25d627787c892e7 0x1e0c37e49778b2a 0x246c27787cc92f3 0x194054497b929a))) (q (q (w 0x193434e87748153 0x1a84382497d8e96 0x1afa4bfc3db0e0b 0x245a4c0c7490ee6) (w 0x1c0a4bac93f12ea 0x260e36183db0d3e 0x1dc24c2c15f0765 0x262637f89878ee6)) (q (w 0x1d724c5c3db0c9a 0x263e3b8898d8ee6 0x226a4c8c2e707b5 0x1e0c36d499382e2) (w 0x6ac4b4876e932b 0x1dc43b98736932f 0x193c4cdc54f1333 0x267e0ea854e933b)))) (q (q (q (w 0x1cd24d0c5950c95 0x26960d589a392d2 0x193a4d3c7830edd 0x1cd24d4c69b0ee2) (w 0x25943b749ab8f06 0x20542448788935b 0x26c634e874a935f 0x1bb236dc9790db5)) (q (w 0x25f42c24979934e 0x26ce3c1875a92fb 0x1c940d4851709a1 0x266432749b58d76) (w 0x1b1635086c4936f 0x1db43ab49b98352 0x26f62e886cb1377 0xff42e889bb0e19))) (q (q (w 0x1ab639e86ac8ba3 0xafa386c29305a1 0x26543ad49bb848a 0x270616e83da937f) (w 0x270e48585250fe1 0x271636f87610d81 0x271e3fe82931001 0x27261fa83f90b89)) (q (w 0x272e335866d1131 0x1e724b0c59512c1 0x1f924e6c1d503a2 0x23b43e0852503d6) (w 0x153c2a684df09de 0x19242f849cf8382 0x1cd43ad83db0a9e 0xc9c00c49d18dfa))))) (q (q (q (q (w 0x7ec0de49d38446 0x1b963bd86e493ab 0x1d1a4ebc36f06a1 0x263c2f649d99366) (w 0x19c2e449db8ca6 0x27140d449dd859a 0x73c08881aa93bf 0xca619e832893c3)) (q (w 0x6f24f1c2b30d01 0x80c45a49e583fa 0x174c2fc49e78402 0x27ae2e985c493d3) (w 0x15724f6c38d0475 0x20c400c49ef8a06 0x29400c49f19192 0x27ce42888eb10e2))) (q (q (w 0x1cea4fac38b02a5 0x27e638189f78e7a 0x1d8438d49fb8a9a 0x27fe18183e693fb) (w 0x1c72500c4910ab9 0x280e370871d8e7a 0x1bba502c2c308d6 0x268c2a64a078d36)) (q (w 0x282e29e819e9413 0x283644c86611155 0x20d646688350031 0x283e44c817b02fa) (w 0x284642888eb0031 0x20a645788290031 0x20e641c88d10031 0x209644a88250031)))) (q (q (q (w 0x1c42505c2091415 0x284e36883fd0d32 0x285629c8535081d 0x285e34282b707c9) (w 0x1b7a4f6c39313d9 0x1c0416186df8d3a 0x1bb63c186ec9433 0x1bf250dc9890c9d)) (q (w 0x287e1aa8a1d8dda 0xd54510c69f0de5 0x1dcc3934a238d86 0x1354513c6bf144b) (w 0x28ae3c187249453 0x26cc35d4a2d8ede 0x28be50386be8d77 0x28c62f886a10ec9))) (q (q (w 0x28863618a2106ad 0x62519c0ef0279 0x1b8a51ac8791042 0x28de16186a18d42) (w 0x23f251cc2e907c9 0x28ee458887b06de 0x21fc43d84df1119 0x28fe5158734947b)) (q (w 0x247a34fc69f0d85 0x1b0e43f88b506de 0x214443882e90475 0x60400c4a41926e) (w 0xc6c34986e69487 0xbbc43846938d9a 0x20c411d4a419482 0x1c241fe4a4591e6)))))) (q (q (q (q (q (w 0x88411183b0948f 0x15ec2be86809493 0x27b652489ed1497 0x214649b88510475) (w 0x24de1c6839313da 0x1a6611486990da1 0x6e2368c0a50375 0x29360bf8a498246)) (q (w 0x20c641888c91485 0x290e1f082b10761 0x293e1d980690761 0xb0c528c9950e69) (w 0x2084526801894a7 0xf62410c87310f2 0x5fc41a4a5593f2 0xa4c1654a578302))) (q (q (w 0x60405281be94b3 0x297614985c894b7 0x8a252fc2f707c1 0x159c2e349bd937a) (w 0x298e50c83d894c3 0x1cd4532c7830e2d 0x29a62488a1494cf 0x29ae407881b102a)) (q (w 0x2222536c7490b0d 0x21e4441888f14d2 0x2854245855a94d3 0x22e446288bf081e) (w 0x27f43604a6f915e 0x29b2539c46b14e3 0x26c4394469b8d36 0x1bbe4b786ee94db)))) (q (q (q (w 0x6aa4b7c2fd07c9 0x6aa539c7fd14e6 0x19bc4844a759452 0x217253bc9cb1146) (w 0xb4253cc7fd14ea 0x16542c34a7b84ae 0x29fe4c181aa94fb 0x3ac26581910211)) (q (w 0x2a0e19f81089503 0x2a1616189c50355 0x16c212ec21f04b9 0x2a1e2fe85fb0866) (w 0x17fa544c31d0761 0x1d7a545c431086e 0x17242b64a8d8d3a 0x21ba547c01300d6))) (q (q (w 0x2402548c85d09be 0x14a63f489210a52 0x263e2f5898f0ca5 0xe761d082310739) (w 0xe861178235073d 0x17b2549c2db07b5 0x8d41cd4a95937e 0x9e41844a97845e)) (q (w 0x2a6e12289069533 0xc541d84a9d90fa 0x1792550c283153f 0x18e449e45e58af6) (w 0x18dc47d4aa38c7a 0xeca551caa311ea 0x1bbc1624aa5867a 0x2a9e3bd868a8ddf))))) (q (q (q (q (w 0x2aa611480050d8e 0x2aae52b809f0f35 0x23ea556c4ef0c9d 0x23f2557c62f0c66) (w 0x2abe55789510c72 0x2ac643d863b11f5 0x2ac432086391115 0xb0436d83d89563)) (q (w 0x1a3434580049567 0xd544bc86528d17 0xdb41b787d08d1b 0x96e10f825a956b) (w 0x2ade429836f10ad 0x2ab255cc3750c9d 0x9142c44aad86ea 0x8942bb856a9577))) (q (q (w 0x2afe34e86f0957b 0x2b06034806b0b99 0x1732561c5cf0b8d 0xb0a562c06500ce) (w 0xdbc1ed4ac7937e 0x2b2e2e985c69593 0x1c024d9c9b30e2d 0x186433f469d8d3a)) (q (w 0x2b3e14982cc959b 0xf6c34ec69d0ebd 0x2b4e30c868295a3 0x200a56ac5d30cfd) (w 0x18bc2b54ad786de 0x18fc2b54ad98c62 0x2a541604adb8c76 0x2b76262862c952b)))) (q (q (q (w 0xf5c56fca1d06a5 0x2b362e78acc95c3 0x1d2a571c2730599 0x1864340474b957e) (w 0x2b961c283e0957f 0x1a12573c5f50bc5 0x168c2fc4ae98b9e 0x26fe4df82c095d7)) (q (w 0x193a576c4c90d09 0x45c3e24aef8c32 0x2bce0fe81b895e3 0x2bd643582db0f49) (w 0x2bd257bc2bd05ba 0x28ac3ad4af592b6 0x2bee1ba88c295f3 0x103a57ec7730e91))) (q (q (w 0x269c38b4aff8986 0x8d418949a78c9e 0x17f413e85b09603 0x13142074b038bf2) (w 0x13cc27a840e960b 0x2c260f8855a960f 0x2bba585c501081d 0x13943274aef8ede)) (q (w 0xc44117830e961b 0x161c3a58354861f 0x1d2e30c864c8623 0x17ba587c29505a1) (w 0x28c437149bf937e 0x1efc3d980188dc7 0x8d418683e48f67 0x2a9c3844a318462))))))) (q (q (q (q (q (q (w 0x62553c3fd000a 0x9e41cf422b8456 0x103a588c3e507c6 0x10cc2074b138922) (w 0x2c5e04d81ba962b 0x14342ae845b0ab1 0xee258cc4050816 0x284c1144b1b864a)) (q (w 0x156c21885589427 0x2c7e262867e963b 0x2c8604d81fb0375 0x152a2b4c5770ad1) (w 0x12242a74a5594aa 0x2c9639e87629647 0x2172593c63b10a5 0x7dc5264b298c72))) (q (q (w 0x2cb6270854a9657 0x1e3a597ca1d07b5 0x8a2598c853010e 0xcd430386938d26) (w 0x2cd6337890a9667 0x2cde0d38a2709a5 0x152a59cc2af1425 0x2cf60d38b3b9346)) (q (w 0x156a59fc113034d 0x15aa5a0c211091a 0x2a9a2b5c6390c7a 0x6aa5a1c43f0886) (w 0xf5a5a2c353145e 0x286c1eb4b478792 0x1564103849c9437 0x2d2620584070aae)))) (q (q (q (w 0x153a5a5c3030bf5 0xf8a5a6c4d5147e 0x12845534b4f8402 0x13f42074aa78952) (w 0x13ec5854b518a06 0x2c4e2458b129617 0x153a5a9c3410761 0x266c32949a39346)) (q (w 0xb424cdc59509de 0x7cc0de4ae395c6 0x2c96592873a96ab 0x15325abc47b0bdd) (w 0x198442f4b5988f6 0x2d76330887096b7 0x7cc0da4b5f8c42 0x299c2334b618136))) (q (q (w 0x135a5b2c54f16c7 0x1b0439481ad0a2e 0xd4a5b3c71b0ec2 0x28bc1a94b69862a) (w 0x21c25b6c1a716d7 0x2dc63308b6f8ba6 0x6aa5b7cb6f10d5 0x69a5b9c4d3144e)) (q (w 0x11ec2f54b759346 0x28a40d34b778b2a 0x2dba5bcc11f1453 0x1d342c186610b2a) (w 0x2dee29a8b5c96df 0xf9a5bec4750a9d 0x15942c14b7f8602 0x2d6c43847438e86))))) (q (q (q (q (w 0xff25c0c62116b7 0x216c22347118e22 0x2e161bf88569707 0x16542c189ad0ca5) (w 0x263a5c3c86710d6 0x160a4c7c59508f6 0x11ec4ecc5eb13b2 0x1cf43954b898b2a)) (q (w 0x47c26a8b6f1717 0x2684339861c96df 0x1dec3ba85e70ece 0x17343a087610566) (w 0xda42b085650ebe 0x11ec4c78b890bd6 0x207442c886b0b2a 0x173c2da886510c6))) (q (q (w 0x214c5b884b10816 0x105c3018a910c76 0x1572258c86f10ba 0x2854341498f841a) (w 0x2e262e682b30bce 0x2adc5c6c1fd07c5 0x2dbc5c387fd06c6 0x216c4328b890ac2)) (q (w 0x2dc442988670816 0x2184437841716be 0x18e442e862f0962 0x2d7e31d886710be) (w 0x1ff4044811f14e5 0x8340fb846f0f1a 0x2dbe2ac85570382 0x136c27287b516f6)))) (q (q (q (w 0x218431d885316be 0x105c317886f0962 0x219c42f863910ba 0x274c56083b48963) (w 0x170c42d866f10aa 0x16fc5c0861710be 0x1c1c37a45bf8962 0x21565b787b48deb)) (q (w 0x136c54884e510c2 0x2dbe10783e296bf 0x4a40de802902a9 0x216c22384b096e3) (w 0x12c62df80070816 0x16fe26d84e510a9 0x12c242ac30307c1 0x1bd41ab44b18c6e))) (q (q (w 0x103c2ec8b5c96f7 0x217c432885b0962 0x17ac57c84d08963 0x2a4457cc47b082e) (w 0x2e2620b84d09703 0x1c225c7c11f034d 0x15941fe87410ef6 0x26842c184770c36)) (q (w 0x1d6c3b7874d0bd6 0x1c9439587830e7a 0x11de20b859509a2 0x187438787330ed1) (w 0x16542c1461b87fa 0x1c9c4c685ea8e13 0x105c23b84d108e6 0x174c5ad44778b2a)))))) (q (q (q (q (q (w 0x105c5af84768e4f 0x21642ec846110e2 0x173c2da8863103a 0x21ac437885d10ce) (w 0x21742e78b8088ef 0x219c437886b0b2a 0xdd410787b48e57 0x256a4c6c853156e)) (q (w 0x83c42b83db041a 0x263432984e50f6a 0x1d7c3b087010eea 0x155c0e0846f0bd6) (w 0x130439588610ab2 0x165423b840f097e 0x180c42d886510d6 0x219c258849f0b9e))) (q (q (w 0x217431d88530c6e 0x1c9c317886f0c72 0x127e30f867e88ef 0x1a542cb87330e85) (w 0x12a40108005154e 0x11ac26884d50886 0x1d3438b872512ba 0x1cec39a873d0f06)) (q (w 0x12c623d84170a92 0x165e26a81130f69 0x1c9e26a8a3f0a91 0x2572387c70f07f9) (w 0x1cd438c85490a22 0x1d1c3a487830ee6 0xaa42e8472b88f6 0x1d0e4cc864a8553)))) (q (q (q (w 0x2242348a670a99 0x11a23a4c47d03a6 0x2d0a3afc54d0a22 0x166401284a90942) (w 0x160c2c4846709a2 0x1e0c3a687170e4a 0x1c9c39d87350e7a 0x6a22ccc4170a92)) (q (w 0x1c5e38d87610d82 0xd4a38dc08908d6 0x1b42234725823e 0xf5a39dc5c70b8a) (w 0x19fa39ec6531312 0x2d7e31087758a6a 0x1dd642f877516b9 0x1474291867f10e1))) (q (q (w 0x207442c85991703 0x26ac3a34b9190c6 0x26ae5c8885e8e8f 0x15723bac4770ee9) (w 0x2e425c9c55b0986 0x1cec23d8b918ac2 0x219c23b886b10b6 0x2a44205886f10ba)) (q (w 0x18e4317877510c2 0x216c5c8873a972b 0x2e5e0bc83b29723 0x2e54581846f1721) (w 0x2174433847710ca 0x2184548840b10de 0x217c31c862f0eea 0x16fc29c8b5c8eeb))))) (q (q (q (q (w 0x19fa5aec867082e 0x216c23b8b5b142a 0x2e042584b9190ca 0x16d4431881d10b2) (w 0x219c435844910ba 0x15844d5444990be 0x2c0c23784550b8a 0x2e444308a910892)) (q (w 0x216c4328775081e 0x217443384770c06 0x1126317886f0c72 0x1dcc38c841708cd) (w 0x11bc4c6864d0ee2 0x131426485570ab2 0x219c43585950c32 0x1e0c04489b48eeb))) (q (q (w 0x8343b787fd0f1a 0x70428689a103ee 0x156c2ab841716ba 0x103c22b845510be) (w 0x216c432886b0eea 0x217431d885310ce 0x10f430c862f10de 0x18e4224860d0b8a)) (q (w 0x269c233477588ee 0x156420b898d0b7e 0x11bc58984c50992 0x216c43287751606) (w 0x217431d885310ce 0x10f430c862f10de 0x18e4224860d0b8a 0x105c4ae45bf88ee)))) (q (q (q (w 0x1dc43b987190eeb 0x1dc621e86191342 0x21ac58184551705 0x16fc4308a910ee2) (w 0x18342e385c500da 0x219c23b88650892 0x18e4317886f10ba 0x16842fc44498c6e)) (q (w 0x16fe107896088ef 0x6a23b8ca2d09a1 0x104423547838112 0x21961b683da8823) (w 0x2a0a4d3c3f91579 0x8942b449ab81da 0x12b61fb84ac8ad3 0x15b2316c57d0c59))) (q (q (w 0xfcc20d456d844a 0xcae111832a8837 0xa621fbc3f7095d 0x88414d42998442) (w 0x111e1fa84468537 0x18aa12fc21f04bd 0x88414e44af8afa 0x178e2bd85e2853b)) (q (w 0x16ca2d7c5790b5d 0x15ec2f345b38af2 0x16c62bc85b08bcf 0x2bd2194c2230651) (w 0x15f456e462b879e 0x2a0e1128ad8936b 0x15aa55ec22515b5 0x15c42ce456b844a)))))))) (q (q (q (q (q (q (q (w 0x18762ba861c8b3b 0xa1a222c3ed0889 0x15c42cf42878432 0xc6e10d831a8b3f) (w 0x12aa124c2170491 0x85c12644ab87de 0x92e10b824a849b 0x2b9a2b2c21d0ac9)) (q (w 0x201c5354ad98af6 0x2b6e29b8b4894d7 0x2a3a56ec5751665 0xfb45a14a8f844a) (w 0x2a9e1f78aa695cf 0x122ccc4df0b31 0x1a5c00246958d2a 0x1a3e34780048d2f))) (q (q (w 0x8a2002c6910009 0x1b2411446918d8e 0x1b2636582288d8f 0x8a2365c6cd0451) (w 0x1c2c1fe42298d9e 0x19c63bf867087fb 0x1ac235cc7810d71 0x1d8435546b18ee6)) (q (w 0x1abe38386ae8d57 0x1d02359c7070d65 0x1dec36b46cd8ef6 0x1b5e3be87548d9f) (w 0xff2363c77d0d8d 0x1db434743fd8efa 0x1b263b686c88d1f 0x12352c7590d49)))) (q (q (q (w 0x1d6436540058eb2 0x1aa639986a88d97 0x1a52383c7330e41 0x1ccc38746958e66) (w 0x1a9e37d86a68e17 0x1b5235bc6fb0d6d 0x1bec37546d58df6 0x1a5e37d86968dd7)) (q (w 0x6210fc21f0031 0x89400c422d845a 0x8861108018844b 0x62111c2230031) (w 0x1fec00c46fb9056 0x1c8641e80188e1f 0x62399c8490031 0x1f5c00c4741908a))) (q (q (w 0x1d6642680188eab 0x623b0c8410031 0x2c11d40198f16 0x46008823a8017) (w 0x8ea00ac0150475 0xfc42b2423b905a 0xfe42b445658ade 0x15b62bb856c8adf)) (q (w 0x2af23b6c3f91505 0xfe42b5477387f2 0x8961fc82248ad7 0x8ea37dc3e90df5) (w 0x117456c423b91a6 0x1c3e403870e8ef7 0x1cca390c8d70e41 0x237c3a0473391c6))))) (q (q (q (q (w 0x1d563f187548e83 0x1d823acc8e70eb1 0x1e5c00c476191b6 0x1df610d8adc8033) (w 0x1c2a3bfc069151d 0x26823c0c4e309ba 0x19ac42f47718ee2 0x21a23c5c44910d2)) (q (w 0xd6419447978cd6 0x44005822286b3 0x1fee1df83d68faf 0x4ea415c4610bf9) (w 0x1a414d482d8062 0x21060348182907b 0x1ba2422c1830765 0x28b426948498d2a))) (q (q (w 0x1bd41a9484d8c9e 0x2a0e0b28b8e91a7 0x1a62547c5dd1605 0x17c0cc43c7878e) (w 0x17ba55ec1770376 0x81c2ad4ad9951a 0x194a56ec53b091a 0x2bd61ed89899312)) (q (w 0x17f42fc82d30b26 0x2d0e23f85ee9667 0x61238bc71708d1 0x11fc38b41858012) (w 0x59459f4b498112 0x213608b884c96bb 0x2e06436866710bd 0xf825c1c5cf0b89)))) (q (q (q (w 0x134a5c8c2d306c6 0xcc10f4b95822e 0x21361ba884c9733 0x104e20c841315cd) (w 0x2dca20cc70b0ea5 0x1d4e27281130396 0x2b9e3b78ad30c9d 0x1d442ce4b9b9456)) (q (w 0x27c0de459d8d8e 0x2e7608581bc8ea3 0x191c1f382d30be1 0x1d6c3b7865306c6) (w 0x17ea323c76f0c96 0x1a742f84b9f8bae 0xe1c5a7469d87b6 0x6e40a581989743))) (q (q (w 0x2e9622b85c49747 0x103a5d3c51d0d09 0x2c7a5d4c53f0a82 0xc1c1f24b1f8986) (w 0x17f421985fa9757 0x194c19c861c975b 0x8434b43398c96 0x86235846700b2)) (q (w 0x134426a80e10955 0x12ac0108722975f 0x38626884d501c2 0x11ac23380590889) (w 0x17c422882a8888b 0x152a154c5950bd6 0x26825d8c3d713f2 0x8438a4bb38c0a)))))) (q (q (q (q (q (w 0xd043164021888a 0x26de4db85488e2b 0x1a125dac60d0b8d 0x11ec4358bb78ba6) (w 0x15842cc88669773 0x2e9c5dc873b0c6e 0x2164431885b0ba6 0x2ee6202885f103a)) (q (w 0x12842a489990671 0x2eee33086670a1e 0x2eec3b88acd15f1 0x160c2b286cd0ece) (w 0x219c20b85950e56 0x2ee4435847b0c6e 0x21c4333886d0892 0x217c33588690cc2))) (q (q (w 0x1cae548885d10de 0x174c39d860d0d01 0x10fc3ba476790b6 0x299431b88670962) (w 0x21ac23d85490e6a 0x218c22484050ece 0x2a4442e881d10b2 0x1984438866710da)) (q (w 0x147442f866b10d2 0x18dc43344498e56 0x69a395c4170963 0x10dc4f447679412) (w 0x1bd45b447718862 0x199c31c886c903b 0xed2224c44910be 0x21c614b886382fa)))) (q (q (q (w 0x156a548c6fd07b5 0x140c2cb4af99626 0x98c34c459789b6 0x2eee20b84d49773) (w 0x214c31b811710ce 0xa3c2f34bbd8c76 0xed25dfc5cd0b8a 0x13cc2ac4bc1851e)) (q (w 0x1dc45004bc395f2 0x168e2d189a6978b 0x1cee2e989e90e76 0x1e2c42f8bc50f2d) (w 0x2d6c22488611702 0xf6c31d8ab68f2f 0x256c0ee87650e0a 0x2ade3c6885712c2))) (q (q (w 0x176c4c3874b0d01 0x9e42f8830d0eba 0xf941f182d306c6 0x18dc4338595156e) (w 0x14f43ec846f0926 0x1d2e435878b163a 0xb9408b81150491 0xf6c26a85870daa)) (q (w 0x1c1451589650e8a 0x2e1c3bc876f0aca 0x16540ec837f0ca6 0x2c9a08ac86b10ce) (w 0x1dbc51584d5022e 0x215c1f183630ca6 0x219c2ca8417022a 0x140c42e87b50c6e))))) (q (q (q (q (w 0x1d2c2ae84db09ea 0x180c437866b10d2 0x2c7442f853d0fb2 0x11244308b810f16) (w 0x9263cb886b16b6 0x56c0ae80e90211 0x456272811481d3 0x217c3358bb710d1)) (q (w 0x45442b474b96b6 0x7dc0fe87d90f6a 0x1d6c2df411583e2 0x11ac0898a650f6a) (w 0x4543fe808914e6 0x16d431b8867082e 0x9240e0860310de 0x1e34237874b10d6))) (q (q (w 0x21845c0878b0926 0x1cac38d41158892 0x1f643c6816508fe 0x11244308203041a) (w 0x16fe12481c11702 0x19ac43481150aad 0x2ca4224886110be 0x2b342f741159702)) (q (w 0x1c044c38a8d0c9e 0x11fc1bf83db0dfe 0x7f43c6885712b6 0x2e123aec1c103f6) (w 0x1dbc3c686530422 0x165c53c8a2b0112 0x44c0e08595082e 0x21ac26d875d0ffa)))) (q (q (q (w 0x21bc5ad82490e96 0x140c3da84f510ba 0x21845c0878b022a 0x4565c084b10892) (w 0x2ef2258c5d31665 0x18ac1ed86fd1456 0x7045c084e50962 0x217c33588690aaa)) (q (w 0xdfc0fd8b5b022a 0x1ed443781fd10ae 0x1124430824903ee 0xf6a258cb811652) (w 0x18ec37e82d3131a 0x1e0c2e989690bfa 0x16fc42b878d10d6 0x2e04437820f041a))) (q (q (w 0x21a412485550382 0x12c43fe81650cd6 0x45442f853d0fb2 0x165e5ad844910c2) (w 0x1afc512872b09a9 0x1ed42728113167e 0x7045c0886f0b2e 0x12c43fe81650492)) (q (w 0x45442f853d0fb2 0x2ca45ad844910c2 0xc1c2fe41159702 0x141c27f840e8493) (w 0x12c61cb83e68893 0x165e261845b12bd 0x1a122dfc5d50bf1 0x189c34145d58bb6))))))) (q (q (q (q (q (q (w 0xed4079832a8c57 0x10f45c1472b8762 0x1d7615883088e97 0x2e223c5cb1313d1) (w 0x2c4c2df478d894e 0x1e5e08881a68b7f 0x2e023dac5df0d01 0xa6208ac1150c5e)) (q (w 0x176c34047d98566 0x21862708b9490bf 0x1a12433cb250bdd 0x21ae20788698bb2) (w 0x174c3b88b1f0a11 0x263651584d090df 0x150a4ccc9990a95 0xb9434c4a73880e))) (q (q (w 0x47c0d54a7985c2 0x2b3610283e2956f 0x69a593c38907c5 0x2bfa594c4d30a2e) (w 0xbec49b4b3f88ae 0x1a2a5adc3e307ca 0x103a5c0c69101c6 0x2e0e2e98771163e)) (q (w 0xee25a5c5a51695 0x1c2c3b44b85864e 0x17ac592854e970f 0x2ef626f854e972b) (w 0x103a3a1c7430a9d 0x102c2f14bc788ba 0x2f2e59285f09793 0x2dca5e6c4891646)))) (q (q (q (w 0x6e2253c113094e 0x45c1aa4b738266 0x2f4650a886a979f 0x15742ad85011429) (w 0x2f560888b4497a7 0x1a025ebc6230d05 0x11842fc4bd98c46 0xadc3404bdb881e)) (q (w 0x12244338b2297bb 0x2f2e5e5854e97bf 0x67a5f0c5610b09 0x27dc5ac4be382a2) (w 0x2f9e30885ca97cb 0x2fa634886cf050d 0x28d25f5c66b110d 0x198443e4bed82ea))) (q (q (w 0xf242998a5497df 0x2fc61bf888c94ab 0xee25f9c2bd0159 0x29942354bf58526) (w 0x2fe6034822097ef 0x15325fdc5670b99 0x5dc5f64bfd88fa 0x2ffe14b83b897db)) (q (w 0x3006277837f1761 0x1a42601c65f110d 0x103a602c2d505b2 0x28d2603c53b0a6e) (w 0x302644180150022 0x1e3a605c5350d09 0x2c6044c0d88fa 0x303e17c82cc9813))))) (q (q (q (q (w 0x29d2608c2930769 0x7c40dd4a758226 0x185c3214c1382f2 0xc841d84c158ad2) (w 0x6040bf8a34982f 0x171c22c84469833 0x299c2344c1b8b9a 0xce65c38338983b)) (q (w 0xf9a5c3c8831811 0xf8a604c3010726 0xbec1f24c1f871a 0x308e19383b29843) (w 0x2bd2612c17b0335 0x161a57ac2dd0b2a 0x16544d6c653135a 0x30a615b8684984f))) (q (q (w 0xf9a13bc27704bd 0x94c1654c2b83f2 0xed407983b0985b 0x214c0518c0c985f) (w 0xe341c98b86981b 0x30ce0b281a89863 0x1da418d86630c39 0x17aa374c3350dd2)) (q (w 0x1c742398467089a 0x11364b2875b0e9a 0xcaa3b4c1df0fa9 0x173c2f74c358682) (w 0x3c40188222986f 0x8bc1768a869873 0x30f635082c09877 0xf6a371c6e30585)))) (q (q (q (w 0x3c41114a1f943e 0x2aa61518aa8987f 0xb42620c2910769 0x287a621c221043e) (w 0x4d441a4a1f86da 0x79c3e141358272 0xc3413c83e28273 0x311e12282c2988b)) (q (w 0x1f662e687d90b89 0x1a0c34084610a85 0x312e16f87909893 0x2192626c6cf0d21) (w 0x1b6c15f486585ba 0x314617e83e0989f 0x314e37e86ed06a1 0x3156003800f0275))) (q (q (w 0x20d262bc245122d 0x1a1262cc1230252 0x11642e64c5b8bc2 0x11fc38d44598b8e) (w 0x31763c888010e37 0x1e2254ac2dd1529 0x231262fc08b0132 0x318e4598c618cc2)) (q (w 0x319649086611201 0x17c2633c41708d5 0x19844854c6988fe 0x11ec5ca4c6b929e) (w 0x315e62b887e972b 0x153a636c47f0f39 0x29d260ec47b183a 0x47c2694c6f882e)))))) (q (q (q (q (q (w 0x221463787b698e3 0x241c330894098e7 0x2fbe5f7888e98eb 0x22d440181d30f25) (w 0x31e60bc81b898ef 0x248263dc661111d 0x152a63ec89b0cc6 0x44453f4c7f8a66)) (q (w 0x3544e68c769903 0x47c5a24c838382 0x206c330880a990b 0x322623d8468990f) (w 0x1dd434dc69b0e31 0x2644014c8b882e 0x440058732991b 0x173c5d34c8f925e))) (q (q (w 0xbbc174800a974f 0xbbc1748c8e9923 0xbbc17487d69927 0x440058824992b) (w 0x29c0de4c97913e 0xb2a64dc1291933 0x440058221043e 0x18c5cc421f8476)) (q (w 0x325a5ccc2cd0596 0x6041da4c97802a 0x327e6178b98993b 0xed210fc015043d) (w 0x32861448c9f993e 0x1c3a651c4171021 0x54407800b0022 0x13243164ca5901e)))) (q (q (q (w 0x544144ca78d02 0x32a645c800b0022 0x1792655c0a71051 0x17962fd85ff08ba) (w 0x32b6091817f037d 0x8b605280a70459 0x193a655c0a51955 0x60441449999332)) (q (w 0xd6c1d84caf82fe 0x22c2659c28f1963 0x306a65ac8bb082e 0x9d41654cb78ee6) (w 0x329c2ea4cb984f2 0x7cc3a84ca78bb6 0x32ee4b285848ea3 0x12b2533ca670a9d))) (q (q (w 0x2bb43164cbd8982 0x32fe05681be95db 0x30ea4c6c4171319 0x176c2e34c3b8bbe) (w 0xec2661c28b1983 0x2bb42574cc5867a 0x148c29287f6895f 0x6040bf883895db)) (q (w 0x7dc0de4cc79136 0x8dc2eb8a869993 0x333623d854e9997 0x1f0a667c40b0935) (w 0x266a668c90f09de 0x33560f28cd388fe 0x17ea66bca6508d1 0x11042344cd98ba6))))) (q (q (q (q (w 0x156c22f819e99b7 0x29400c4cdd8a76 0x6fa66fc0a70146 0xcac1d94ce1814e) (w 0x32fe61f8cbe99c7 0x2bb43f385331221 0x339603283b495db 0xeca673c1810376)) (q (w 0x1a0261cc1bb1872 0x105c5a64ce98c3e 0x32fe0048cbe99d7 0x32c069845f00f9) (w 0x30e66738c3899db 0x2a9a677c08b0f1d 0x178a678c443087e 0x1a041498cf388c2))) (q (q (w 0xd146628cf58d06 0x5fc09181b499ef 0x66c231807a99f3 0xa4c60d4cfb832e) (w 0x33fe26d855c99fb 0x3052680c2930b99 0x2bb42944c158c6e 0x2bb61ca83e68a53)) (q (w 0x185c14986370ad1 0x5c61180f5185e 0x1a0467986828ad3 0xb2c14985e499e7) (w 0x33fe2378cfe8bcb 0x32f267bccf707c5 0x2f7a681c6170c72 0x1c3a682c4ef03ca)))) (q (q (q (w 0x103a683c0a1013a 0x3292246c48d0926 0x150a684c2f305da 0x13245d4845b142a) (w 0x109c00f80409a17 0x109e2038cce803f 0xb74667c5950bd9 0xbfc1828ca49a1b)) (q (w 0x344630889a69a1f 0x202a689c04902a9 0x1a1268ac8170cce 0x17ea685c6811a16) (w 0x19ac40945a18b42 0x346633488169a2f 0x346e400866f1015 0x202a68ec6270d01))) (q (q (w 0x34742e98d179a2e 0x18bc33288169a3f 0x19f413c865a9a43 0x19f62d485f90bfe) (w 0x201c50a8a6b0a02 0x29ae2f48673101e 0x27a4691c6651025 0x203c40385971a4b)) (q (w 0x317c51b4d278b52 0x7a4122854d0e7e 0xc0c3c487fd1006 0x1ffc1698d0f1a12) (w 0x336469147fd88de 0x2044693867d0ffa 0x18d43178631102e 0x16a428e8a6b101a))))))))) (q (q (q (q (q (q (q (q (w 0x336469088128cfb 0xe541f047fd8b52 0x29ae5898556946f 0x1a12684cd25102d) (w 0x16a43fe8d090bea 0x347c652862f0cfa 0x91416d8a048cfb 0x174c34047fd882e)) (q (w 0x342624a840e940b 0x16ca68fc2d312fd 0x280c16145b3886e 0x2136272884c9a43) (w 0x348e45484e50f71 0x349644684e50f6d 0x349e3d984e50eb1 0x34a626f84e50f89))) (q (q (w 0x34a43e884e1123d 0x23bc27787c09a53 0x34b61c283e69a57 0x1272697c4170b0d) (w 0x23f2698c4070816 0x1612695cd291a56 0x178c3444d339362 0x132344c40b0a6a)) (q (w 0xa544ee4d35886a 0x184232807a93bb 0x34de0cd819f0d0a 0x34e62028b511401) (w 0x34ee18182fd1949 0x1e5a69ec637102d 0xe5c5b747978386 0x18bc33389449a7f)))) (q (q (q (w 0x350e18f83b29a83 0x27343c481e91019 0x35161498b52939b 0x2d426a3cae90bdd) (w 0x11ec4444d4999ba 0x353604c81ac9a97 0x353e17d8301170d 0x5726a8cb070ab9)) (q (w 0x2640d54d538202 0x11241c88d529aab 0x48c0948a349aaf 0x15b61fc856c9ab3) (w 0x1dca3b6c5770ed9 0x15dc2b547738aee 0x1dee15b877a8ad7 0x31da618c3871861))) (q (q (w 0x80460f49cd939a 0x30261058c0898ef 0x7a59fc3f5167d 0x4ac6ac401f84ce) (w 0x1f5e00a87d684cf 0x1d42374c6070dd1 0x8dc61d47518252 0x1dfe2bb877e9877)) (q (w 0x329a5aec1c316b9 0x6846414ca7846a 0x33de11a8cf69907 0x332a52ac1e114a9) (w 0x8e46ab4ccb845e 0x1cee1ff873a9aaf 0x2be05780070161 0x17142e3806d088d))))) (q (q (q (q (w 0x1f5e11d87d68163 0x1cea193c3270ad1 0x79c6004569880a 0x11f4045846a8e77) (w 0x184c4d34c01882e 0xe841f04d598b1e 0x1c5630787149ab7 0x33ea44fc89f192d)) (q (w 0x3fe00780ff02ea 0xf820c2c0070309 0x11f43d54c978702 0x357623e878699f7) (w 0x111a6afc23d059d 0x15ec0584d6188aa 0x15e42bd85fa9ac7 0x359620b89408bf7))) (q (q (w 0x11aa6b3c1db0fbd 0x29f26b4c41708f6 0x4ac0dc4d6b882e 0x171403682989adb) (w 0x7bc1f1406d8b8e 0x105620a8aa68533 0x179a4eac0a313a9 0x25422f3c5c708b2)) (q (w 0x310a553c93d0b2a 0x32440088d6f802a 0x324617482ef0476 0x60a6b8c4171279) (w 0xa2c1654d7381de 0x1cd420b8bf69aeb 0x35de232807c97ef 0xeca6bcc0ef0765)))) (q (q (q (w 0x8d45448d7b907a 0x3bc12e83609afb 0xc0c572425d8012 0x36062ef86849aff) (w 0x360e2ef84af0f69 0x2c00880150449 0xa0c1d84d858aee 0x362618e87d69b0f)) (q (w 0x1be26c5c47f0f4d 0x30dc52e46f98d96 0xed40358182986f 0x349443d4d8d985e) (w 0x36460898ab09b1f 0x327a6c9c5950c99 0x12244334d958526 0xfd42008bbe9b2f))) (q (q (w 0x2e2c26b4bbf87f2 0x29ee53d89a69b33 0x36226cdc0a105a1 0xec26cec2fb0602) (w 0x12bc3404d9f864a 0xa3c6cf8ca69b43 0x36845e4862c9b3f 0x27dc6664bc999e6)) (q (w 0x369619183b09b47 0x36826d3cac50e19 0x171a6d4cbc9056e 0x1e226d5c5e7056e) (w 0x197c4094dad85be 0x36c620b85889b5f 0xf9a070c41701c1 0x36d61c98db3841e)))))) (q (q (q (q (q (w 0xdd427281170d19 0x331465c8d849b6f 0x4400a87b29b73 0x1f1e3e3800b0f8e) (w 0x54008800b0ec1 0x2c1104dbb924e 0x25c41614dbd802a 0x105c04585891b7f)) (q (w 0x1ccc4f882450ac6 0x28d431786330e42 0x174c46d86350c62 0x5c009800d05a6) (w 0x5c00c868110b6 0x16122b1c00d0026 0x58c3f3485b92e2 0x3706261854292e3))) (q (q (w 0x27dc332854b1239 0x24226e1c2c10dc2 0x129c3dc4d419a82 0xed44538899112e) (w 0x35046e18283050a 0x63433e811518be 0x1a0c28e8dc10532 0x18cc26d84491616)) (q (w 0x17742f9865b0c5e 0x158c340857b0ba6 0xb4c52f83e30382 0xa161f082fd060e) (w 0x88456586651b75 0x54008800b191e 0x187c3138d850476 0xbf442a82850afa)))) (q (q (q (w 0x19a444f428587c2 0x106620c859e8ac7 0x15f63368665114d 0x15f44a286691145) (w 0x167e33788ec8afb 0x21563e186670f9d 0x227a451c17112e1 0x8ec11083b10cda)) (q (w 0x1f5c00a800b1b76 0x15ec2e985df0022 0x1a041428395071e 0x1f02142c2850cae) (w 0xc4232bc11f0222 0x116c24d4311848a 0x20e429288348937 0x2c41c49718eaa))) (q (q (w 0x626a0c011002a 0x1e126ddc75503be 0x1ea6e0c1df03b6 0x370e0cf819b00c2) (w 0x59e0b381710fa9 0x195c3db811310f5 0x72c0e7879c8caf 0x371e00880189b8b)) (q (w 0xb026a0c9151a81 0x546474a5194a2 0x37261228a84991f 0x280e1608a0308d1) (w 0x372e4468245127d 0x18ec44b811f10e5 0x2644d24dcd8c72 0x2642364dcf96b2))))) (q (q (q (q (w 0xd526e9c4171ba3 0x7e41f24dd5823e 0xb745688d0c9baf 0x33061478cc095a3) (w 0x6e26ecc0991019 0xb741ec4ddb8062 0x377e18c83569bbb 0x24726f0c0991509)) (q (w 0x24026f1c9210cba 0x21c53f4de58cde 0x1bac3b54de785b6 0x105c22089388dd7) (w 0x22fa6f4c46b08d2 0xc2a57bcaf712b6 0x23245a84deb84f2 0x13dc47987e50a76))) (q (q (w 0x1f240e688109bdb 0x37c617a83e49bdf 0x2b7e1b68adf10c9 0x303a6f9c4c50a19) (w 0x7dc4f74df58146 0x9262e9824893df 0xb3a509c2611425 0x21c0d44df784a2)) (q (w 0x37ee04388089bf3 0x27c21e1c3c3078d 0x37f664d83c782ee 0x6e21e3c3c70375) (w 0x37fe0bc8c399872 0x1daa700c66711d9 0xa1a53cc61d14f2 0x14ac388405780ae)))) (q (q (q (w 0x15c161452b8a5e 0x13ac5be4057857e 0x380e16e885c96fb 0x38161b983690d31) (w 0x27c2703c0991011 0x7c461c4e0982f6 0x5ec1d94e0b82f2 0x193433d85ec9c1b)) (q (w 0x29260ba8a488cf7 0x6ea707ca3b07b5 0x19844764e118146 0x174622885d09c27) (w 0x2c5a70ac25913e1 0x7bc61c4b1782ee 0xbb45224e1782f2 0x1dc5224e1985e6))) (q (q (w 0x156429b848c9c37 0x2b745a88e1d8aba 0x23bc3cc87e51c3f 0x7040ea81d1038e) (w 0x7343e088c911e6 0x2b0e2b08ac29c43 0x1f92711c2e718d1 0x78c0ee87c11492)) (q (w 0x29c052879913e2 0x6d2712c1c10146 0x1f920dac12302ea 0x78c0ee87c11bfa) (w 0x7040de81bb01de 0x1cd45ac4dfd9c4a 0xe3c14c4e2592d2 0x38a63178a3a9c4f))))))) (q (q (q (q (q (q (w 0x2912715c11d0d15 0xf8c17782e9067a 0x2e9c2a64e2d87ca 0x1c0c54689f70bde) (w 0x167c44b4e2f8e02 0x38c63c187988b3f 0x1c0a719c66b11d9 0xcc13b4be597ca)) (q (w 0x25a41d581a684ef 0x225c33488fa9c6b 0x1894246855e9c6f 0x131c0cf46258a0a) (w 0x38ee26286829c73 0x123271ec4890bdd 0x38fe2ac855b09fa 0x2dba720c61f0d05))) (q (q (w 0x11ec4cd4e43871a 0x1cfc36287829c8b 0x11ec3b34e478a9a 0x392e24780b09c93) (w 0x17f45458461081d 0x38ae08c8e2a9517 0x2c2a726c38f07c5 0x393e2ad855d0a76)) (q (w 0x1a52728c09910b9 0x1a0a34ac093011a 0xa643f24e538c42 0x395e2e985fc9cab) (w 0x39664ca875b1a19 0x396e0fd84970ab5 0x2a2a72ec6571011 0x3d46814a8b8986)))) (q (q (q (w 0x28542ac4e5f8c2e 0x398e4e282c09cc3 0x13c2732c65d11f5 0x17221fec3fd0e5e) (w 0x3422278c2b1056e 0xbfc522472f891e 0x197c47b4d09860a 0x39a61a286809ccf)) (q (w 0x1e62735c4891c5d 0x173c5ca4e6d8116 0x39c62ec849c9cdf 0x1562739c5ab081d) (w 0x124c50a4e759616 0x38fe1068e3e9cef 0xb0273cc3831aa5 0x242273dc2db0116))) (q (q (w 0xf5a73ec6610cbe 0xdbc3ed4e7f86de 0x2554330890e9d03 0x198432e890c9d07) (w 0x244433389529d0b 0x212418d4e879d0a 0x2554291890e9093 0x300e601888e9d13)) (q (w 0x2b2233ac6751435 0x26942a74ac985b6 0x218e1488862934b 0x2e3c745ca2f1ba9) (w 0x3a3e5ac894c9d1b 0x1ad634786b502e5 0xb12748c09914fd 0x3a560d58e93938a))))) (q (q (q (q (w 0x252274bc65d12a1 0x197418d4e998cca 0x5cc35b87229d37 0x135a072c0e50956) (w 0x4520b9c3eb07de 0x38c42446b78526 0x398c55b48498436 0x3a7e5cc81149d3b)) (q (w 0xdac750c2e307b5 0x47c5b58b8e9d47 0xf3637c83cc9d4b 0x251237cc50f166d) (w 0x2aea32fc65f0cba 0xa4c6cd4b37882e 0x3a9e26f854a9b37 0x2ff42a584df0f51))) (q (q (w 0x1fd46ae8bbc97fb 0x255467d8bbc9abb 0x14ce5fe8d5d0a66 0x2ff623e847b0f49) (w 0x152c24484df1299 0x197440d4d5d8a9a 0x3a644a94ea9902e 0x3a5e74b89549d33)) (q (w 0x2442755c6610f35 0x252673e89490cd6 0x39f614482eb0599 0x1ffa756c079081d) (w 0x32143d74eaf8132 0x36bc40d4eb18f6e 0x2ad45f887b69b5f 0x2ad457d87ba97e3)))) (q (q (q (w 0x195c08b87ae956b 0x19843e94afb899e 0x19743e74eb38f86 0x3ade0898d549d6b) (w 0x36f275aceb50fa5 0x2cea11dc23b0022 0x60a59dca830a4a 0x25126dec0150022)) (q (w 0x1cca75cc6670cd6 0x3aee3338eb910e2 0x3af60468e2b148d 0x3afe3d38bdf1295) (w 0x3b0630c851d1331 0xec2761c66b1231 0x19944a54d7b9af6 0x3b1e20b8b789d8b))) (q (q (w 0x242a647c92f191d 0x1e9a764c94b0cce 0x199c4594ecb8116 0x19944844ecd9182) (w 0x22f2484ceb9121a 0x2aca75cc8b30cd6 0x1e9a767c2db0116 0xdbc3c74ed18cce)) (q (w 0xf5c16d8ed38f52 0x2b643604ed587b2 0x270276bc47b15b3 0x3b6616e847b1c5e) (w 0x250a76dc2dd16ad 0x11ec45f4edd8cca 0x3b6c5928b589dbf 0x3ac2668108964b)))))) (q (q (q (q (q (w 0x3b0e761890081d7 0x60a733ce6711fd 0x27e44e04ee180c6 0x384c47f4ee396b2) (w 0xa8c13283cc9dcb 0x14642344ee7866e 0x3ba63628a650352 0x3bae485866b1285)) (q (w 0x36f611d8dbd0771 0x3bb6298852d0e21 0x3bbe3f3866b0fdd 0x3bc61da8c2f0305) (w 0x2362779c3c107ad 0x23ea77ac8cb0cd6 0x199447b4ef78cca 0x1e6c33087aa9df3))) (q (q (w 0x3bf6335879a9df7 0x2442768ced10f35 0x2836506866f0cc6 0x161a77fc66f0f35) (w 0x34846334f019b7e 0x379444d4d21848a 0x137c1b78bb09e07 0x3c16073877c9763)) (q (w 0x3c1e448866f1165 0x1eaa784ca651801 0x15c43254f0b8cc6 0x47c43e4f0d8aea) (w 0x9b43484f0f91da 0x28746ea4f118d16 0x1be628986f8943b 0x28760ea8a1d07b5)))) (q (q (q (w 0x2ca233ac6790ce9 0x1cfc39a86c51456 0x19e437c854a8cf3 0x1be614683b48cf3) (w 0x332594c17d1c11 0x1dc0ce4e0988de 0x1c00481829e27 0x3c5e33388fa9e2b)) (q (w 0x36241d94f1991da 0x36f63eb8dbc9e37 0x371a78ec05b0d69 0x3a626e3c00b002a) (w 0x399447f465f8cbe 0x3a660b888729ccb 0x1e4278fc1010335 0x198c5084f0b9e16))) (q (q (w 0x340098017104a 0x3c8e32e88a69e43 0x392a792c66f121d 0x2c2725ce570ba6) (w 0xc8c7064f2787f2 0x5f40bd88389c1b 0x1bbe37783569e53 0x1e1a795ce630359)) (q (w 0x1cca796c1e103d2 0x1c746004f2f8cce 0x4943874f318dc2 0x3cd679788349e67) (w 0x38279bcaa113ad 0x34ba070ca651456 0x132c0aa4d2f848a 0x2fac43e4f398986))))) (q (q (q (q (w 0x3cf633588f69e77 0x1b346024f3f91da 0x342c22d8f268d9b 0x174c2198c058d0a) (w 0x662793ccd91cae 0x198447f4f418b2e 0x3a0674087f49e87 0x3b8a7a2c36f121d)) (q (w 0x543aa4f478a4a 0x3b8a7a4c0110016 0x1d1c6974f4b86c6 0x2d860bb8b608e8f) (w 0x1f625f0c59317c1 0x3d361fc801307ea 0x24827a7c2b70195 0x36643794f518cc2))) (q (q (w 0x3d4e18a83569b33 0x105426a4f558762 0x7243ef441589a6 0x3d660be88289eaf) (w 0x1f727adc2b10475 0x319c4084f5d8392 0x2f2418187d69ebf 0x3be447d4f619496)) (q (w 0x14945048c329df3 0x7240e987869413 0x3d9611a8cf29ec7 0x251e4a3866b121d) (w 0x3d9e49c866b120d 0x202277ecefd0f45 0x1b1453281a91ebe 0x20527afc73f0e6a)))) (q (q (q (w 0x19b444d4dad9b5a 0x8d41864f699232 0x1da43c44f6b8462 0x26440047699ec6) (w 0x312e62588a49ec7 0x31a277fceff0f21 0x198c4a94f6d85be 0x3c8c4554f6f8cd2)) (q (w 0x173c4df4f239ede 0x29442a749bf8506 0x3dbe0e287e894a3 0x202440c84df1799) (w 0x3dc66d688150f12 0x229a59dc1c91675 0x1eea453c6670cde 0x24327b9c1d5039e))) (q (q (w 0x3dd645388990cd2 0x3dde0ea81e70f5d 0x3de63e1866f0f71 0x21ca7bdc1791549) (w 0x19e27bec87d0cde 0x20d233cc11309c2 0x3dfe00a80110016 0x3e060e781c90f59)) (q (w 0x3e043d781db0fa9 0xf8418382149f03 0x11ec4d14f8387c6 0x105c49d49a39d6e) (w 0x11ec7af854e9d6f 0x34644004f5f8132 0x3e1616f85ee9a33 0x3dfa7c3c23b0761)))))))) (q (q (q (q (q (q (q (w 0x227c3378f7f920a 0x3e2e2ca8bcc9f13 0x1e627c6c2fb1bad 0x371a7c7c7c103ca) (w 0x7943c3479f8f3e 0x22ea6e0cdc10f5a 0x19a43e74dc78b2a 0x138447f4f918f72)) (q (w 0x19746474f938fa6 0x153423d897a9f2b 0x1eba4bdc5450a96 0x1e127cbc1d303ca) (w 0x3e5e7cb8789039e 0x21427ccc38513fd 0x22c3cd4f9b8cc2 0x3e7416f82c29f3b))) (q (q (w 0xed27cfc90b0f36 0xbf45fe4fa182f2 0xbec1ef4fa385f6 0x18fc6b24fa5840a) (w 0x3e9e0e7809914ea 0x2eaa4d1c9a31215 0x2ff44d24fa9840a 0x8d46c14fab98be)) (q (w 0x1b62e9806c9b07 0x3eb631f8d83134e 0x31ba7d7c63b1ee9 0x197449e8fb18132) (w 0x13840e78fa70c7e 0x6347c14fa78c76 0xe046be8bb707c6 0x36241d883b30476)))) (q (q (q (w 0x3e0e52582851b06 0x13840e786791345 0x3ebc7d3863b1f06 0x268e09f8545057a) (w 0xf8418083031f55 0x138408989a3070a 0x16a414049a3839e 0x3e9e1028c208b53)) (q (w 0x252a428cf9510a1 0x11f43d34f9588f6 0x307604c8c1c9f57 0x3ece320863511f9) (w 0x269604c847b1349 0x3a1a6bec31d1af9 0x197447f4fb58c76 0x1cd423e8cd69f6f))) (q (q (w 0x3e0e6bf8f8299af 0x360c7c1806d0af9 0x151415e863b0ee6 0x3ee67da8285027e) (w 0x22925eecbdd19e5 0x158c6474b35966a 0x3eee33489508ac7 0x66a7dec4ef1f65)) (q (w 0x1d2c5ca4fbf840a 0x23e477c8595183a 0x269c3208fb311ea 0x268c0e78fbd0c7e) (w 0x20524d1c63b1f72 0x18ec7544c1d88f6 0x268c31d8d149d53 0x1ee433187d29347))))) (q (q (q (q (w 0x3ee615b830c9f67 0x165424482df0be1 0x3f0662f82c09f7b 0x1e127e1c63b1e45) (w 0xf8456682d312c6 0x268c5d08f789f8b 0x3f1e4d18f789743 0xf8a7e4c4df14cd)) (q (w 0x2646b44fcb8382 0x35a27e6c94b127a 0x19a445288a11ec6 0x3eec4544d699f9a) (w 0x3d7a7ddc63b0c6a 0x1fcc47d816309be 0x35a20b1c6691296 0x225c23d84df14ce))) (q (q (w 0x3eb43208163114a 0x19145d08fc3057a 0x15f431d863f1f76 0x3f1c1c38fcb0c76) (w 0x191631d8d1882c7 0x277c160416382c6 0x299e3f58f4893bf 0x14cc5d0cf090e69)) (q (w 0x1a140c683b49a33 0x3e0c1868fb90562 0xf8c10a83e10c76 0x16c06e86b49ad3) (w 0x6a40d58667048e 0x1a8436282c31f8a 0x18d43e88fbd0eca 0x1f343e7863f0f92)))) (q (q (q (w 0x21c6b483030c76 0x1ef410a87850312 0x268c2a282bd0f62 0x7041f082d30746) (w 0x8560b18fb507c6 0xec41d9825d1081 0x91e5258c511b12 0x3dac7dc86351b41)) (q (w 0xaf431d863f048e 0x3ed410a8b4f07c2 0x38f44a6421582c6 0x317c0d447b18f52) (w 0xa0c420c3b502be 0x1d9435086c50582 0xb4c3d487b1010e 0x1ec61f181c107c2))) (q (q (w 0x153c2f784df11f1 0x2ff454687351ad3 0xb4c42086c112d2 0x21061f181c107c2) (w 0x26544fb875b1ad1 0x2ff462f82c10dc2 0x173c3d888410506 0x18ec32086351b42)) (q (w 0xb4c10a82310606 0x3ed41f181c107c2 0x2644ef421582c6 0xec41d9828302be) (w 0x70410a8d9d0f63 0x292c1f083e305a6 0x1f3a10acfb502c6 0x367c3e5863b0cca)))))) (q (q (q (q (q (w 0xe141c087c70712 0x8541c38fb502c6 0x199675482159346 0xe1c3e3c20b07c5) (w 0x18fc18182469083 0x19047b8424787c2 0x204431a88190b2a 0x1da412388150c7e)) (q (w 0xe1c4208665169e 0x268c0b182150f5e 0x19bc3f34163857a 0xae615c8d76842b) (w 0x2bda075c34701d5 0xd2c57d4665857a 0x6d60f581b49083 0x16fa4d1c1ed162d))) (q (q (w 0x3c46bc45bf881a 0x3fe11a80fe95ef 0x2a1a57dc3ff1a71 0x3cc12e4a878bf6) (w 0x15ce2b985d084bb 0x229a2e8c1ff1c3d 0x7446f34b179d76 0xce678683389a73)) (q (w 0x3fa2dfc4010b7d 0x102457d40ff83de 0x2a2e2fd8a8a8813 0x11a2504c1c91411) (w 0x11f46334afb88fa 0xec42bd87d69ad3 0x3e1a6bbca890b8e 0x32ce2fd835b1966)))) (q (q (q (w 0x4ce09b81330441 0x6fc03f8bfd14a1 0xac46c4830306be 0x292c1da83b30506) (w 0xb4c0fc81c11f6a 0x15140b181f51a56 0xa6c7b083b094a3 0x35e66be8da1056e)) (q (w 0x241c4858ccf121d 0x152c39c8667151a 0x1e6c29287869bcf 0x379c4e18bdf1c3f) (w 0x3dac6d085cf1d7e 0x379e2a28d2b05a6 0x1a0422b86290a85 0x2edc11d85c51d53))) (q (q (w 0x379c56583030ba6 0x35e46cf863f134e 0x151415e8a510302 0x7e40f781c11496) (w 0x3ed41f0816303ea 0xacc11d4a518c6a 0x3aee65389089bcf 0x36846f383b11b12)) (q (w 0x29441c283810712 0x3e1a1c4cfb51496 0xe046cf8a518fae 0xf945938d79070a) (w 0x292c1c48ce707c6 0xe267da8163057a 0x150c202845b1605 0x8e434286810992))))) (q (q (q (q (w 0x1e4416f8f8a8473 0x2c9e45288a11152 0x252c4a88fbd1279 0x1ce43348a8d0f4e) (w 0x18fc5938bfd0a9e 0x15f47da82bd1f5a 0x34ac0fc81c10712 0x58e2a2816303ea)) (q (w 0xf8a593c3890af9 0xe042b1416382c6 0x2c9c6538163070a 0x1e6a0b1c3891f6a) (w 0x3dac64b43898912 0x58e31a81628ac7 0x34b2593c2b10535 0xe041f14d2d8602))) (q (q (w 0x190431d81629af3 0x58c0fe8de282c7 0x19a444d4d9f8c76 0x35f46bf8d409d7f) (w 0x164c3004d7d9b06 0x28ac3c689008c03 0x36842e78ccf0eb6 0x23bc0fa8d29123e)) (q (w 0x255c2b18917123a 0x18fc0fe891b03f2 0x174c11c8da08f1b 0x18fc3c68ebf1afa) (w 0x7f40f782bd123a 0x319a11ccd9f02c6 0x255e2f8878d9366 0x378a11cc63b0471)))) (q (q (q (w 0x317c53a4d7d82c6 0x18fc40d87d31aca 0x139475a465d8cba 0x29d431f8d709b07) (w 0x205c3d387cf010e 0x3a5c7328d830cba 0x7046be8211041e 0x32ca32ec63b0472)) (q (w 0x91c1c2838107ba 0x35c611c8d149967 0x35c23c6c78d18d1 0x129c4804d718c76) (w 0x23bc0e08d2b0f8a 0x57c1da44a7923a 0x1b1416081a90506 0x173c2f687650d42))) (q (q (w 0x3dac48d8da112e6 0x279c1f0824705a6 0x1e7404384a7070e 0x7040b183cf057a) (w 0x29d2123c65d0472 0x3ec43e244a78132 0x245c123820b1a56 0x23bc6b881c10c7e)) (q (w 0x58c48e8ebf02c6 0x1e845d987a4848f 0xf824f3c7a70f52 0xb041c28d7d85a6) (w 0x360e52582831bce 0x25344a586050c95 0x120c3884d9f8bda 0x93425185ef0daa))))))) (q (q (q (q (q (q (w 0x10842c0893d1276 0x279c0138d9f0ae2 0x2a344c38a7509a6 0x1afc51281730d82) (w 0x243a013c1130356 0x9c27289510cce 0xe141f082d30586 0x360c1d88d8904c2)) (q (w 0x44c0d586c10dbe 0x36842e78a4b0696 0x3b42013c2bd0ac6 0x3c6442a8027010e) (w 0x70415e863f1966 0x24246538d710472 0x83c10882090cba 0x19a43c84027848e))) (q (q (w 0x2ecc26942398f4e 0x348c45488a51142 0x2a9c7b6424d8cd2 0x2894546824d1296) (w 0x6ac35f86c1130e 0x8e47c880870226 0x9c7d6863f1c6e 0x24241238211041e)) (q (w 0x35c432e81c1057a 0x319a013c6350c76 0x2e4c286423993fa 0x2c6424e82478aba) (w 0x10866918896849b 0x120e29b8e390ab1 0x202c3cd81cb0f85 0x21c0e28c328947)))) (q (q (q (w 0x205c3d3890d0fe6 0x158e5a8855c8a6f 0x2be232ec38110a1 0xf8a36ac55909fa) (w 0x36241d84851804e 0x36a42ed8de713cf 0xf947ba8a4b1b42 0x3a1c6bc8851070a)) (q (w 0x199c7bf4851804e 0x3e644b78b93991e 0x18d401388511af2 0x1e3623f878c804f) (w 0x319a0b9c173118d 0x18ec013485199fe 0x2ece1778114804f 0x93c52c4cb3804e))) (q (q (w 0x2b966598ae494b3 0x4961b081251089 0x226a422c2931aed 0x3c8a44bc89709be) (w 0x269c1f082e9108a 0xa4c5df8c9e9967 0x2b9465983dd1e46 0x18fc32f8027022a)) (q (w 0x87c2eb865e95cb 0xbdc1c08a870bf6 0x2b946bf811514be 0xf8a2fdc63f004e) (w 0xf9417482ef0cba 0x17ee01385fb022a 0x1da43ce8f6f1019 0x9e01381148cbb))))) (q (q (q (q (w 0x197e2ae8d3502b9 0x1da608a82f707c9 0x2b9649084df11fd 0x1fa22fdc63b0bf5) (w 0xb7c3d04bbf8386 0x19042fd4cb39276 0x206c04487aa8bf7 0x1f3c0e187f299ff)) (q (w 0x9e32080269a6b 0x329c42282ef14b1 0x17ec01389a71212 0x1a12013cf750c76) (w 0x19bc48345fb942a 0x18ec01348459142 0x2060408696804f 0x253447c84df1235))) (q (q (w 0x35de44b88a89ae3 0x2026bfc2ef07cd 0x1a12040c10f021a 0x14f42ad83e50ef6) (w 0x9e31f8026821b 0x8ea087c1d31645 0x173c4ee4d838512 0x367e1bf8af493bb)) (q (w 0x36a67b98f771005 0x2dca6f1c1e50f25 0x371c3294e3782fe 0x1cdc38289871382) (w 0x337a6e3c54f0e7e 0x1eca71cccab03d2 0x6ec0c08caf03ce 0x38dc6d481c11c72)))) (q (q (q (w 0x1ee271bc1c11b52 0x1c0a75ac89103ce 0x38e40de4da39b46 0x293275fc1c10256) (w 0x293475f4f0983e6 0x28c5aa4ebf8382 0x218c70688289e47 0x3d2675f8e369c1b)) (q (w 0x3c6a7afc63b1d99 0x3d6278dc3b5051a 0x200c0e487df02f6 0x9c7af4f59995e) (w 0xdfc23d8dc69ec3 0xdfc42a4dc78f92 0x9c31d8dc715ea 0x24f26e3cf61022a))) (q (q (w 0x21527b6c9070cce 0x371e6e384ef0c76 0x36a43d687bf1bfd 0x371c0e081e103ce) (w 0x2f226e3cf61004e 0xecc14b828d063a 0x3dbe7da863b076a 0x18ec1d983231e69)) (q (w 0xecc19182209e6b 0x3dbc79a4f71876a 0x242473785c89e6b 0x3db4034806b0b2a) (w 0x295a737cf350c76 0x3962797c17f1e5e 0x8f46d082bf0b9e 0x97409282830462)))))) (q (q (q (q (q (w 0xb740c183231b4a 0x5ec58b8a0e824b 0x45457a8363024a 0x3cbc7b6863b0746) (w 0x3ed479a8e6f0c76 0x3c62092cdc71ec2 0x49426f863b0c82 0xc741928bc8824b)) (q (w 0xecc7b88297051a 0x3ed46b68807076a 0x4940ea81c11b8e 0x5f43ea425d9ec2) (w 0x4ac799428d8302 0x5fc0bc87549793 0x1f540bd870e9adb 0x75412e828d1ada))) (q (q (w 0x4967b0812503c2 0x496092863b1d91 0x167a12ecc4f07b1 0x1eea146c4df0c82) (w 0x19bc41a4c4f9bc6 0x7fc0a94825904a 0x2dcc4124da581f6 0x2f240dc4b739a36)) (q (w 0x200a3d9c7b30e1e 0x4947d74bc99eae 0x5dc09587ac824b 0x4ae68d8063037a) (w 0x2d624c6c98d0e69 0x15ec78d4dc78a4a 0xa446d385c7049e 0xc944d38909049f)))) (q (q (q (w 0x23026f1c2910772 0x396644886690c76 0x17c42f582d313b9 0x11ec2a78739151a) (w 0xa3453b88450b2a 0x17324eec1251bc6 0x1ac31d8909134e 0x27764ee8de380d2)) (q (w 0x39be14983230771 0x20d4333863b0e65 0x3cbe31d89089e37 0x105c5ca874b16c9) (w 0x30ba3a5c9a708f6 0x3cce31d89090526 0x167a4bec56112f9 0x18ec320857d0e96))) (q (q (w 0x3ccc422828d0b2a 0xa3609289dd1e36 0x2f240f081d50fa9 0x218c0ea87b28afb) (w 0x3afc09f857d1c1a 0x20423a5c1c11c6e 0x15f23d9c8bb03aa 0x218e71b8ebf02fa)) (q (w 0x5ec4eec1d50e1d 0x20a25e4c57d1eb2 0x3d247d749dd93ba 0x39640ea86449c1b) (w 0x3962322c00f0e96 0x5c7b88b7303aa 0x19160e086451e36 0x4ac3a5c1d51e0d))))) (q (q (q (q (w 0x4ae0c481c110c6 0x19140958bc91f5d 0x38346d4857d027e 0x4ae0928027051a) (w 0x3b72146c0490199 0xc944d3894b049e 0x252a127c2910772 0x191645286690c76)) (q (w 0x18ec762424f849e 0x19143a08e6f1286 0x93e0958125049e 0x19146f18f330e81) (w 0x4960958125049e 0x243c333863b12a1 0x3c944544125824a 0x93e29087108257))) (q (q (w 0x3a82322c09d181d 0x2a3c207486386fa 0x2dce3308a10951f 0xeca6f1c457088d) (w 0xd043414e0d8446 0x10b421781589c6f 0x347e68f873e885f 0x39660f481e70f09)) (q (w 0x3d640c081e11ad9 0x15f40be8bc89adb 0x1d2e3a58d1a9793 0x3cb43ef81df0f25) (w 0x203c0ea88b89cdf 0x3afe5748cce9d43 0x360a086c2090219 0x360e16782d104f2)))) (q (q (q (w 0x1d6c3b7867b07a9 0xf563a789650e0a 0x17e233dc37f15a1 0x28622bcc5790af6) (w 0x1a72762c9c105ba 0x13d45e84edd85ce 0x21064208e5c9e37 0x173272ec2fd0475)) (q (w 0x7743c24f339b1a 0x7640f187869e6b 0x3cd679a87ac9e93 0x1f27abcc3f0371) (w 0xb9c5a142b5856a 0x3d860fb85589eb3 0x3db60bf81810e81 0x103a7b7c62f0e55))) (q (q (w 0x332246fc92b11be 0x604590492b8252 0x3e0e56281ba9ee3 0x3cd27c3c5d30161) (w 0x2ad443a4f359e92 0x22ec6e488749e93 0x1e1a7c5c803191a 0x20327c8c1d1038e)) (q (w 0x37167cb87c51b8a 0x3e5e48c81d51179 0x3e6640581d51165 0x1e4a7cbcf971025) (w 0x7643f34fad85f2 0x71c3f34faf8f86 0x70c4014fb19016 0x1eb27dac7df0f76)))))))))) (q (q (q (q (q (q (w 0x4e44594fbb839a 0x3f0e10883e48273 0x15326b1c5771ac5 0x335e23e808b19ae) (w 0x39643e281e30f39 0x2bb61818aec9cb3 0x391a7e2cf991201 0xbfc7bf4e4788fa)) (q (w 0x116c4154fc7860a 0x116c2308b029057 0x115c278882a9f97 0x3f36249855c9057) (w 0x9061b9824106a9 0x373a1acc0f106b1 0x3eea7e7c1cf0222 0x22c00c4fbb838e))) (q (q (w 0x3f4e23d890a9fa3 0x263a6bfc3931afd 0x71c406498f8926 0x15f62be88b50fd2) (w 0x2eb27eaca23034d 0x10145394fd78ba6 0x3f660ee879a94e7 0x3f6e45981e10fcd)) (q (w 0x313e72c8c4f1169 0x204272cc2111f99 0x38d44694fcd8e12 0x37c2469c73f0e6a) (w 0x13d450a4e35840a 0x3f7e33589269fbb 0x37126b1cd631705 0x5c4124fe19756)))) (q (q (q (w 0x1f527f1c00d0026 0x3ed47dd87af03b2 0x3eee23f869c9f6b 0x3f963fb81c71189) (w 0x31a27f3c1650f2d 0x9145314fe98eca 0x1e84122878e9fd7 0x3fbe0458a189fdb)) (q (w 0xecc19082890fad 0x274c1d94ff1876a 0x37de1798df69fe7 0x3fd60be817b0449) (w 0xe7a7fbc1111aa9 0xa441104ff98402 0x3ff61698c9e9ff7 0x3ffe230845714b9))) (q (q (w 0x2222800c1d11021 0xb74801c93b048a 0x2b1e5638c68a00b 0x391a803c149032d) (w 0x1d263a481d30a32 0x24e27efcfdf1209 0x286456450098cd6 0x288c6aa500b85b6)) (q (w 0x124c0fd855c9447 0x3eee1738fbaa01b 0x1bfa2dbc5b7199d 0x78445e500f8d62) (w 0x1b8a808c66b0fde 0x1e4c332847f0116 0x4445115013917e 0x1f540ee8788a02b))))) (q (q (q (q (w 0x2d560968b54a02f 0x20627fecffd07b5 0x1ffa80cc91f03aa 0x405280dc87f03aa) (w 0x26547e05015848a 0x407e668899ca03b 0x2f766798bdd1ab5 0x40863e5866b0f85)) (q (w 0x288a518ca311621 0x27b2811c11106ea 0x297e52f82f71942 0x2c0a650c3031cb9) (w 0x397652585d31a16 0x327c19082ef0fad 0x409652582930762 0xb427c8cf91202d))) (q (q (w 0xc8c1ae82230062 0x405e13c8c8e8647 0x2bb44b78e4d191d 0x2dee5bd874e95db) (w 0x195e32b88410ffd 0x21061fc85771625 0x17f2377c2450ddd 0x135a2ebc5d709e2)) (q (w 0x105c26b5027944e 0x20446428884a053 0xcc12f502b91ea 0xe541c7821ea05b) (w 0xb2c13b82cca05f 0x11046f488f684ef 0x40c65ea887c9bd3 0x202443d8dc911e9)))) (q (q (q (w 0x37ee6fd87989b93 0x3cca819c0890355 0x21c0d550358526 0xaee14482baa06f) (w 0x6e407a80630e65 0x13b43885039837a 0x2a2c2ae44e989d2 0x153422885ee89db)) (q (w 0x114624087350eb6 0x1532545c09908d5 0x2e281dc4710a42 0xb9c3d3503d8912) (w 0x410671783daa07f 0x6aa80bc2b1202d 0x410e0438e639cc6 0x5342328461033d))) (q (q (w 0x50a0a6c50b081e 0x3c42230c9c1201e 0x37402882ab003a 0x6ac05b80b90352) (w 0x2aa2028c337010e 0x37402d802504ca 0x6ac0d482c30582 0x119619b86c50d42)) (q (w 0x374012805b0d2d 0x35540d482c30582 0x9604c8969132a 0x16e0bc81ed0371) (w 0x1c141ed846507b1 0x6e40ba873281bb 0x1cca232cb610ea2 0x332285c09f0136)))))) (q (q (q (q (q (w 0x40c0c78aa98e5e 0x7a423287a696c3 0x79c3e781e10fe6 0x11960e081d5102e) (w 0x2aa60a381031551 0x14fc5d4872f0519 0x4a44d18732851b 0x1fcc3d384650246)) (q (w 0x7840f488170f9e 0x3dd2232c1d503ce 0x119446088e31c2e 0x4a409187329e23) (w 0x41160bc8f74a01f 0x6ec4868181114d 0x1f3c3d3900f0136 0x3c443f981db03be))) (q (q (w 0xc046474f118382 0x52408080cb1f4a 0x5f47ba4147828e 0x41261c68c8ea08f) (w 0x165c17d830102ba 0x51c06680cb033e 0x1f1a825c8e3125e 0x1dc1808c8f071a)) (q (w 0xe4c82447c78fe6 0x1f1c826c3df2093 0xc4015904b00ee 0x230407790470e66) (w 0x1cce3f987a70f9e 0x1dc8248acd0fe5 0x51c0cb47c78fe6 0x65a0a3c7f30f8e)))) (q (q (q (w 0x2f41808c8f0202 0x401c7d247c7a09a 0x1ccc0a387c700ee 0x7243e787a70fe6) (w 0x3c4440b81cf03a6 0x51e23288c10382 0x1cce0808b7f191d 0x65c61087c7a092)) (q (w 0x54c06283de96ff 0x30848248b7f0f8e 0x74c0e487a70fe6 0x23040e081b9102e) (w 0x323a062c14708ca 0x41240a9804718ee 0x1fcc7d390490e66 0x7040e981c90f4e))) (q (q (w 0x11960a384651182 0x1e9c285817f1ee9 0x6f482287f303be 0x7040628465102e) (w 0x142c0de40c5828e 0x1e9c3f981b902ea 0x73c0f281db102e 0x7040a380c50f9e)) (q (w 0x51e05e8196818b 0x11962ac8e59180d 0x1544399c1930199 0x156c063819e8aa3) (w 0x301c21c8550818f 0x131c06383e48aa3 0x2474232855b091a 0x24bc47181c1018a))))) (q (q (q (q (w 0x31448e84650aa2 0x31e49788e30382 0x156c24684c71f7d 0x24bc47181c108ca) (w 0x2122232c0c5123a 0x14f4743455182de 0x247406384650f8f 0x1f1c2ad40c7818a)) (q (w 0x1196062891d0382 0x119424680bf0905 0x247449788e3018e 0x672063c1c1018a) (w 0x704583845f208a 0x72c40b80c5123a 0x238c23285970f9e 0x2dfe06387a7125e))) (q (q (w 0x31448e81c10499 0x31c23284310bd2 0x41c66e4b7f96fe 0x13ec22f819d02ea) (w 0x24740e08e271616 0x1f3c0e58817018a 0x24bc47184650b2e 0x41e5bf80c70f4e)) (q (w 0x2be458c84c71b85 0x25bc471892f1786 0x2474083894b15da 0x1f1c0e080c7018a) (w 0x1722063c0c5123a 0x1f1c48e41078506 0x18d40134465818a 0x31c2328558898f)))) (q (q (q (w 0x31e062891d0382 0x123429a8e3b0ab1 0x24740e088e3125e 0x1fcc0eb87a7018a) (w 0x332232c0c70f9e 0x339c0bf807d0a16 0x14e421c8f751872 0x11942ae855b142a)) (q (w 0x24bc74289531f1a 0x31448e81c111c6 0x75c3d38d35102e 0x31e3e780c70fe6) (w 0x11960ab81290cbd 0x13ee2ac8a8102a9 0x31c1cb8ebb1d0d 0x2ffa32fc1c107c6))) (w 0x41241f149538302 0x31e0e080c70cbe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,1188999232510689289),(16,55497418982291613162780012704610574354),(18,1022662087549966119252370128927),(19,16644579511),(40,26127374804763130214761429541334613198299161944081),(43,747805852612901954708832616486),(45,842260552030011537),(54,76473450479738993033724076),(64,1012654900665982928595003252751),(84,6420237140058287759494),(87,95668115996815),(88,129758144512204),(98,133048558166049),(99,133053859905569),(110,71946493676246668789299004826024402958),(112,68623707732133950399835851584589807650),(114,282277532887434866873424109578),(116,534854176828936409132123234440),(117,134700644655253),(127,7121258451406152687760),(131,129758144315435),(134,1139539363686260893),(135,12987016787981636984849),(138,1425454),(146,9150666050926625734753),(149,16644522104),(153,7158160953350030549130),(154,968361341193633882),(156,864774697849143329),(163,53500871183200741863071887),(166,322625571382726615346034586046527098249364),(177,106115153797167),(179,711654509138894875),(185,188030850195478),(194,102265051635847),(218,716158662683549838),(266,10469466140),(271,8412526042313250930856),(272,873792345753075846),(273,873796743799586950),(274,124804368777350),(276,14905419600110310195234),(277,873791246241448070),(278,7158151948349799022735),(284,1914086472320417806),(285,1026919682631098536),(288,11437526317883373985814),(291,74961702814824861019668632),(292,9335137998013805895825),(293,10847144907794660253702),(294,614090803336724207551904940176),(295,1010189298781447905145468289090),(301,1035927981531660455),(302,19647258394225192691089440),(303,1035927981128999046),(307,716156463526002742),(315,8597218666330316988586),(322,139104932995265),(323,10994736881380184383498),(326,344405802942299363384357241212484979900556),(332,106115221414045),(333,1053937981860438154),(334,1053944579064422538),(340,4103505916690493054526937070523963172245274690),(346,918831641232777354),(348,130302598029450),(349,8707705472689995358348),(391,1080969475564880016),(392,31435871654542306642878486),(397,11289920815357093109778),(401,480377259277109102104450097290),(403,1099011912291967123),(404,837771247731761298),(405,1089971177462849682),(412,62476231120297846563851675032787419202),(428,102266997989527),(452,648580475258617937),(462,1116998273120780440),(464,1116994424628682904),(481,123617277192009961460531234),(483,529886699713699103678827380822),(486,2515266397298923014271456770277404),(490,888878731603387024313852297264),(507,133055135768722),(510,2434136767347830231678982132613144),(516,1085491218744606873),(520,183631797157902),(521,247615514129584100224161562642),(522,465523393786755840861655188370248951742470),(524,2434166482744992868098160277864488),(525,117661167575174),(528,9150548933144977547322),(531,123159598211216),(535,7416487435122425118868),(546,100957481266341228285886534),(547,13691871370),(548,9187505488733100589209),(550,1616854395612930118),(552,15200626076826045120544),(556,129207784546474),(560,2292130182306663800595177550299156),(562,4564077006535383658611958229401744),(571,1121528814205984976),(577,1013427024885424268),(582,8412728724089973784721),(589,1008927826593251472),(591,1139547611231781084),(593,711652313672663073),(595,26599578080268481892442137),(597,12470512453668838203410),(598,117661972979858),(599,1117027414004564148),(600,1121502421899804825),(611,1581239),(628,123314123386405014953541657),(630,72846082662024456953004192),(632,129206173704365),(637,557138306314228841378277933192),(645,8928940284290255675506),(660,138553498763357),(661,123315045737123898500644930),(665,871585959133831136440144814112),(667,86447125038232174110588975),(680,2312420019852856447709170228224006),(689,68917073689727917956006041),(690,194621209395299),(692,9335142504913780211913),(693,1859799),(694,16242262243),(695,15705358563),(697,307042076882487431396084695084),(700,16175112400),(702,1008911880251736097),(715,1026942225639678146),(716,164713781428663573040849659881202540625954),(718,2271889873848535090615370251567138),(719,14362820694),(720,1121528814205984944),(721,1090003616613032137),(724,75264524430413293931511944),(727,1080992019110232232),(728,1117020816129196200),(729,1117024664621359272),(731,111225640025577310462435376),(735,8892389116998885998797),(744,8412728714190879137937),(746,139103993299117),(747,1085496716772851885),(753,1080994218401956012),(754,623994626140594960057253593254),(755,9298240006267967209642),(765,9335115476168519254210),(768,1085497266528452713),(781,2515308503280075497729613917339700),(782,13724936101522781667380),(786,42041886293348810070098561461151539345),(789,139104932823221),(790,1117027414004367540),(802,1085463728873414795),(803,1020120928945452853645913292880),(811,963870386419859479),(814,1008893188419747873),(818,1080969473349263407),(824,15053101673180065120314),(826,37783396393906147640672288),(828,3579078225696647274521),(829,299615645646426766219938103321),(830,9335174030106943537182),(836,76473561182725834091962540),(837,14351864145614343323654),(838,36573843362457421347078166),(839,14647012050793696149510),(840,14315123789751604543522),(841,2312442300355490579888528234397714),(842,122406174417886809864421391),(843,15089733908562725388294),(844,15089887040847405711394),(845,1508763056686546982),(846,34155991687204313848217632),(847,3514655),(848,3547439),(850,3285257),(851,3350793),(852,3318029),(853,3481873),(854,3514641),(855,3547409),(856,3449113),(857,3547417),(858,1825580289944514897476308764278790),(859,129205167022126),(860,3416349),(861,3023135),(865,9150593972441799458873),(866,3547423),(867,14499591230488700059682),(868,14647165183078376472610),(869,14794739135668052885538),(870,107295856132375647535620130),(871,3186987),(872,788217906391629963),(874,72846193360509894789431449),(875,3219821),(877,2629935),(879,3481903),(881,34155991687194967395319822),(882,3186995),(884,1819518576525467666),(885,3055923),(886,3383607),(887,31131869222130632009891854),(890,3547447),(892,102815948292235),(893,80273610948675),(898,3547457),(899,3318099),(900,13208413754460270772294),(901,14942313105852063088706),(902,1058448728514674830),(903,711649014735487006),(904,15052993570294320398402),(906,136355885252787),(907,2951812335760220307470),(909,4169279430226541232145),(910,3514703),(912,1035908187906162790),(914,11437373169657520209951),(915,29319845722928921377816598),(917,1089973926376145066),(919,8892357580805304238225),(921,547232367410423296172934414472),(925,4464548965583463874585),(926,36573843362462369485094944),(928,1080944184179867760),(929,36574286156395326617550880),(931,13023869747030877724719),(932,436899747496976401),(933,864793393640513569),(936,87421443252359),(937,36573216146123571549315086),(938,702641815480746012),(940,1116972981198831736),(942,7084346957107501006992),(943,106397794988027802357596174),(944,1053922586415644778),(947,29319845686869884500394006),(948,132504104468526),(950,2040035),(952,1139543212648243401),(953,1859767),(954,12322934004627232448586),(957,130307833077937),(958,4316799350066922192914),(959,1090000867430719627),(960,122408203798455938494070850),(961,1288047087694594065),(965,626470506330048875623198916802),(966,34155991790799199368519694),(971,10551785325185745502233),(975,810742502202146832),(984,6899883950692477698079),(985,8486367051903113371681),(986,139104597450925),(995,133056008265885),(1003,1026919683100868776),(1004,8670987639222433071242),(1021,11806208973589243494429),(1022,255041945181136770822800809998),(1038,1950157048700657686),(1040,450658537199416747288189943862),(1042,102264380407942),(1044,864771402066083904),(1045,1085496717645291693),(1046,7896026202252887867535),(1048,64684431147823790921138262),(1050,80273610948698),(1052,1008886590141939808),(1054,1053937981860438171),(1056,1085492319867273425),(1058,15436562534),(1060,282270278373146871828672757766),(1062,4464634531228745654297),(1064,100953607693287276587704334),(1066,16241590296),(1069,1364647868610920486),(1071,139104597401773),(1072,12618009843415447429145),(1073,11806461178465904492561),(1074,96718234826095207838384153),(1075,1589832798117167152),(1076,139103993299149),(1077,76473229087281614337671362),(1079,76473708761182573084483798),(1080,129205166907531),(1099,8265105217604838694970),(1103,837768498281513018),(1105,85765866643483),(1107,16241868891),(1129,106689880549023540245159958),(1135,1080980472493310064),(1156,1982698),(1173,1013397337601589383),(1179,7121285487298574753916),(1187,16644915320),(1188,2064618),(1193,1058448728715944075),(1195,34155991790799201516257294),(1196,13429788191944845393964),(1197,864786795631353905),(1198,1504264404458881094),(1199,8412692695292954902722),(1200,911181903773496907051444265040),(1201,11142049619144025038865),(1202,3383655),(1203,2941249),(1204,3383583),(1205,2629919),(1206,1445673074652561430),(1207,132504104575136),(1208,8264843986837359870045),(1209,9150621011627119288416),(1210,9150621011629736509529),(1211,69518842983037269615321177),(1212,3088695),(1213,106394622792095407274688544),(1214,68611004897670781668360230),(1215,1950094376537817120),(1216,2941215),(1217,1292568830941724704),(1218,12550815771),(1219,3449209),(1220,1445722007819452472),(1221,36574286156377732283760672),(1222,1589827299216908370),(1223,1013428676904296593),(1224,11806425149669892161553),(1225,8264979067335235330075),(1226,3383599),(1227,1697874653785276430),(1228,36574286124867380446691360),(1229,299615645461932312132019552281),(1230,36574286124865180886564896),(1231,12986944725439260139551),(1232,13872496542763753201752),(1233,87421711687819),(1234,34155733468806181718056982),(1235,16242229475),(1236,1896081971361808440),(1237,116560246309013),(1238,36573843430029008950460454),(1239,8855148803293056737310),(1240,3481959),(1241,3023183),(1242,1117027414004408500),(1243,36574286124867380446887992),(1244,1950076232918056974),(1245,11142297321521979711530),(1246,2515288693821595256373964144181282),(1247,71635164107590728847581198),(1248,11806425149669892284448),(1249,1080949679992873053),(1250,2482463),(1251,8670739917045080899614),(1252,15839617219),(1253,1523819),(1254,1008911880251637793),(1255,106393368057717874364260432),(1256,1020099166546597742856454406176),(1257,8965991420966902775942),(1258,1013406134097330321),(1259,11437526296992653131814),(1260,34156139369264188121284678),(1261,36574175493949131160223792),(1262,58034269170230913495998497),(1263,14508844018487257410519054),(1264,10551974489564368805902),(1265,139104596893867),(1266,1013416029701980302),(1267,8412557571358731878568),(1268,1139543212648366288),(1269,1139543212648317130),(1270,9334921798841869369497),(1271,1013424278857834649),(1272,963850593868234838),(1273,76168193357941247314985006),(1274,55314591967526261657600136),(1275,3514721),(1276,2892097),(1277,1445708812874547232),(1278,3481935),(1279,1085473625417785504),(1280,1085491219751575712),(1281,2951812344557387202574),(1282,139104597450987),(1283,3449143),(1284,3579078221848289452046),(1285,9335065917326600863884),(1286,2064570),(1287,707150362641645626),(1288,1134987379708313724),(1289,3427974836415235819003942357270562),(1290,9335079445721964413122),(1291,1139531664957218976),(1292,1445681871819423758),(1293,36574286084320138514333728),(1294,240186664156269352916145717279),(1295,19647073926779507122053142),(1296,1292563332980850710),(1297,16926990828142991851642902),(1298,3449175),(1299,2810143),(1300,26599578080260235488083990),(1301,3383639),(1302,3088727),(1303,2547999),(1304,614090802155988457352766619792),(1305,7896026205551691227270),(1306,819735405792378934),(1307,136902151110825),(1308,106114617548960),(1309,9150548936445525671993),(1310,9150593984536427307062),(1311,2892119),(1312,9298028306845622304814),(1313,869297544769192109),(1314,963869287847886934),(1315,14315123807345938333762),(1316,720663362091032723),(1317,2072805),(1318,842261101920067731),(1319,12550815883),(1320,1026923531458674856),(1321,1589797059895279630),(1322,4612122915974116933661),(1323,842260551895662682),(1324,8670811988390934077609),(1325,842269348257251467),(1326,1062978718233223343),(1327,76473450295073266436792473),(1328,1094504467595583658),(1329,19647258394225192422604814),(1330,3383631),(1331,810742502202245148),(1332,68010231755555856700014646),(1333,72846193360509896266252482),(1334,2941271),(1335,557137098126423107632393748544),(1336,2744607),(1337,123160135016604),(1338,26599578080260235488075790),(1339,1917114),(1340,20605407258874308076646580062158987298),(1341,8929246549407895470222),(1342,13208413754460270542886),(1343,19647110820264355939139598),(1344,121508115734677),(1345,86441553801710807428620317),(1346,14508844000472858901004302),(1347,9150670557827942449320),(1348,102816619602090),(1349,1504246260704862239),(1350,3481969),(1351,5132063720829625326867595944067266),(1352,1855518784363036704),(1353,11806208971939372072977),(1354,34156139369243293977493518),(1355,1116998273120780461),(1356,7084382987553988771984),(1357,1035877396009836583),(1358,1035927975893524519),(1359,12550750259),(1360,12549775403),(1361,7651246166),(1362,102816753819802),(1363,9150675058121249792105),(1364,328070088644848200258050067685394326077580),(1365,6899798441129872670736),(1366,13872496542762679066649),(1367,8053997654),(1368,7651115062),(1369,19647258394225192691040270),(1370,1116998270905163831),(1371,10551929453568162258958),(1372,13872496542762075086873),(1373,13208332681418425950255),(1374,8117288055794293702795),(1375,16980476021),(1376,129207784136843),(1377,129204025663587),(1378,129207784038539),(1379,34155991543079228959498254),(1380,96718529974000387191210001),(1381,1139543212648317098),(1382,106115221397649),(1383,1058448728581857422),(1384,299615645646426766220542205984),(1385,16980344949),(1386,1139544862318485724),(1387,7084261359569871495198),(1388,1292595222710714416),(1389,1080987620124303517),(1390,123708816728209),(1391,279794095952431733781381193750),(1392,19647258430258388293386262),(1393,96218677321870),(1394,9298167937122211668057),(1395,15201256648396795215928),(1396,16980344941),(1397,1085497268072218825),(1399,1855617744771940408),(1400,8264825944947636494359),(1401,1013416029702013078),(1402,299615645461891771489036132384),(1403,12550594707),(1404,72846193360509895997669536),(1405,1504255606821888014),(1406,3449191),(1407,8412710712439907877058),(1408,8855301946026721869968),(1409,74962293209726508034818248),(1410,9039931536143424225474),(1411,8412728726839155589314),(1412,1013430876397363357),(1413,9187505493132019597506),(1414,13872496542762007986201),(1415,1058442130840731787),(1416,9150454355355659141272),(1417,8892357587952331268290),(1418,8597209675625951494338),(1419,1089957431285432411),(1421,1094477526070542490),(1422,123709823721632),(1423,139104060383445),(1424,1013397337668722827),(1425,12987016787981636993041),(1426,34156139337732941200875552),(1427,1053939631262097546),(1428,7896048723000072126550),(1429,1013412731167121555),(1430,12986944727638752886809),(1431,1400655221998616608),(1432,6715398548333900587023),(1433,596758433233301074223644999712),(1434,16107651184),(1435,13208332681419566800943),(1436,18112759891526742782501742838389424141),(1437,29319808829440772280672285),(1438,29319845722898681519357974),(1439,1026942225639629000),(1440,1013430876196315281),(1441,1657386792527462417),(1442,16926990841650492131688462),(1443,11806479192865420607517),(1444,4169297444625050714129),(1445,1085497268072095913),(1446,29319698144468883111936022),(1447,106115221397657),(1448,8412728726838417309849),(1449,134702725243050),(1450,968361341327909006),(1451,1657386792527863856),(1452,1585329197751697440),(1453,7121285473553404272764),(1454,10551947485558790660121),(1455,1139544312227045589),(1456,328070088644848200258123863668888419025032),(1457,194069171617862),(1458,3579064711052293357600),(1459,101250895091998261088796686),(1460,1396214294534086678),(1461,1292563883072307222),(1462,16926990841650492131721238),(1463,123708011643033),(1464,7969714103204348854407),(1465,1134987379708313691),(1466,29319698112917294823981078),(1467,13577348635934797389921),(1468,26599578080272879938953242),(1469,1616822506151526422),(1470,1585333595798052896),(1472,16616688715106468934918845048620662790),(1473,76473450479740094625972418),(1474,1094477525197996179),(1475,819754099772031030),(1476,1540287703315832914),(1477,3514711),(1478,123708011643039),(1479,10551929453568162258970),(1480,12952477745),(1481,133052987965608),(1482,4169450606599229603872),(1483,102816283877533),(1484,7158129430352400441490),(1485,12655605966224877092920),(1486,87971601694743),(1487,1085496718383251629),(1488,13023865240132715405329),(1489,544759207414955676838149693580),(1490,1062978719844114637),(1491,16979435613),(1492,9335079443521531822237),(1493,132504104468625),(1494,132506990485680),(1495,846853145309220565352855535686),(1496,299610809352780439751368302624),(1497,106114751733806),(1498,1103515515208163498),(1499,139104396075228),(1500,123616354638624696635285538),(1501,1540287703315832854),(1502,12987052816778589241376),(1503,8264843959342521901081),(1504,129205167038618),(1506,9335137998014946812064),(1507,8744783628215627874498),(1508,58035339135439730027274273),(1509,34155991763778153507848224),(1510,34155991763778151360233489),(1511,11437373169657520111641),(1512,76473229087284363116740802),(1513,76473745596118426715701408),(1514,16926990841650492131713038),(1515,139104530170037),(1516,139104530301109),(1517,596757225045801650684908077250),(1518,626472622282310626644432699544),(1519,34156139337730741036646417),(1520,1612416774937829414),(1521,66498926798986497085350028),(1522,1445717609303212064),(1523,74055672631994578025996458),(1524,2150183023526277184971203076702218),(1525,128655075008566),(1526,6715331001493094449206),(1527,16912924726),(1528,1116992773347090489),(1529,648596970684858415),(1530,1058448728716075162),(1531,1589827299149742094),(1532,873792346357121158),(1533,1094503917571096746),(1534,131951059804241),(1536,12322888965331752443921),(1537,138554170064950),(1538,9335115480017011351752),(1539,8412728729037172129949),(1540,106114214731921),(1541,139104060448981),(1542,55011991501149145550733358),(1543,1085463728873414798),(1544,129205167055002),(1545,1013412731167154318),(1546,5030641769895663112414069523923122),(1547,133603213615274),(1548,6899902026121131114550),(1549,129207784259722),(1550,1080950778497736734),(1551,106115020095641),(1552,106114483224721),(1553,133603213394067),(1554,8117409653533988520083),(1555,36574175471422335722389542),(1556,139102986313901),(1557,869295894964723857),(1558,1040428282691272873),(1559,12550750355),(1560,869296444452053046),(1561,10551947455322220896270),(1562,1103514961828012178),(1563,911194900759269116913597939760),(1564,873801142785794202),(1565,9335169526511208620205),(1566,1950085030084952078),(1567,873796744135131270),(1568,102816082509963),(1569,7158124910807975280774),(1570,72542670417323005469524112),(1571,11142297321521979711502),(1572,1139544861177446556),(1573,8855274904080005603375),(1574,11031603344631304355874),(1575,1008911879848984609),(1576,132504104665261),(1577,1445686270402904102),(1578,963870386017198219),(1579,8486511180284925698087),(1580,716156463526002778),(1581,139102986543277),(1582,460561452497207478587918385178),(1583,86871082655759),(1584,138551350747200),(1585,16913006656),(1586,16913268832),(1587,1504258906229702670),(1588,1657386792259026961),(1589,16913399920),(1590,1008885488952279121),(1591,31133086873864435977625614),(1592,12617969311018801094687),(1593,4665404864956612240083669139841038),(1594,16913317990),(1595,106115020071065),(1596,842261101920100502),(1597,138550679658550),(1598,138553499009120),(1599,12987070831177165439005),(1600,160949132097932079029763121166),(1601,554660008826812758685718421535),(1602,26296202859679909463449614),(1603,16912728094),(1604,1504264404458881038),(1605,34155991790804699544371238),(1606,864777994169081871),(1607,1089970077414260850),(1608,8412584591307564245134),(1609,73147133340642768407642226),(1610,564559297937638673671957897362),(1611,106115154485424),(1612,788217906391597191),(1613,788217906391621767),(1614,102815747006603),(1615,873801143859667114),(1616,8892357570357997478059),(1617,1035914781552861214),(1618,810742502202261534),(1619,1139547061408850093),(1620,864790096045736000),(1621,7084337941660231131200),(1622,842260551761551502),(1623,7084391984856363483200),(1624,102816753836202),(1625,8855473062466562695215),(1626,1035945574924869696),(1627,1058471269039947914),(1628,101716571013289),(1629,1860043827621675046),(1630,121510397894802),(1631,480374841093338395980365693066),(1632,1139539913509134509),(1633,1139539913509036205),(1634,102816753819818),(1635,8264857502583775559738),(1636,1013397337601654926),(1637,9150670557278186635437),(1638,1585329197751664672),(1639,13577348635934797389872),(1640,1116976276981891161),(1641,299615645461932298936269348881),(1642,36574175471427282584936465),(1643,3579082722150455705617),(1644,1139543212648366256),(1645,1504261105521393678),(1646,1013422626838913172),(1647,788217355763310608),(1648,788217356300238983),(1649,8929066404873380249746),(1650,102814673133707),(1651,102815075917963),(1652,139104933011692),(1653,31133418919791602235080726),(1654,435806883542358030672054009992),(1655,819734300642893839),(1656,247615514129579596624601300998),(1657,1139544862251368620),(1658,76473561182699992212930731),(1659,76473413397078220452782240),(1660,6899802946929194852494),(1661,1134986279256858705),(1662,1058470169796796554),(1663,1134993977180651535),(1664,1058470170803527855),(1665,9003105606939358675090),(1666,36574175493945280184918033),(1667,6457072074813548388382),(1668,8892294512816187121750),(1669,9335115476167445512386),(1670,111225640025577860217970735),(1671,8892141388778314014750),(1672,134705611301043),(1673,65289410570967669760229521),(1674,16241639454),(1675,15704768542),(1676,41875712291087372997746009915898724369),(1677,12483543070),(1678,139104932954293),(1679,1589867979603378208),(1680,31133049948863736691679246),(1681,9150422813659485626426),(1682,9150404799260976144438),(1683,74959009283906837427200087),(1684,1117015863091470423),(1685,1117015867252736089),(1686,869295344739156113),(1687,13208337187767973240879),(1688,131955691233424),(1689,1914087023150120998),(1691,76472675432724834878128272),(1692,2398328957001978265617),(1693,8892199937224012447774),(1694,127004197142558),(1695,136904298733721),(1696,1008905284121591904),(1697,102816485163155),(1698,1103511113872875695),(1699,13577943169909817737264),(1700,564568667998247442534200713364),(1701,1080963972637270070),(1702,1288055334031802390),(1703,7121262966551994310710),(1704,68917073721255315042222240),(1705,65288783476248604570755208),(1706,1288055334098952214),(1707,616555801939071663091001532552),(1708,15235178663),(1709,9150454355355390812312),(1710,871584749912597875665628561425),(1711,96768768458791),(1712,14027415690),(1713,9335137998014409965762),(1714,1135033558256771143),(1715,7084252339176946802713),(1716,12322888965331752198158),(1717,13208413754460270682150),(1718,58035339139943329654644769),(1719,4624869764775942602002249773301894),(1720,9150666047630171045977),(1721,711654513434615946),(1722,1058442681200779430),(1723,9150593984536695742522),(1724,106115154485408),(1725,1053945129088696492),(1726,12953518129),(1727,869290946692645017),(1728,139104395952301),(1729,68915671633582329186009230),(1730,124806650757288),(1731,12550815787),(1732,8412557571359201657000),(1733,1089950282312196177),(1734,914333540103209116),(1735,9150548930945954291766),(1736,513440046414766103),(1737,13872496542763753201720),(1738,1058452577610760367),(1739,13023910282176974159889),(1740,1400667318371532822),(1741,8670811983992216232071),(1742,68915893003520062491336849),(1743,299615645461891771488432029721),(1744,1139547061408858292),(1745,1445717609303179296),(1746,55616380669045303061651592),(1747,8670987630975357599883),(1748,864778000075071521),(1749,9298240006267967250602),(1750,8855148803289835233310),(1751,138554169868318),(1752,1612345298024849446),(1753,1013416031379914905),(1754,1013416030842986649),(1755,4464580488031405129753),(1756,8375664084311025746090),(1757,47153494062834282639663137),(1758,68915671611059932532818076),(1759,1616818657659502606),(1760,702645114417979425),(1762,1008893188151312417),(1763,12987016787981838319645),(1764,38219645765129442846264554911344803854),(1765,9150620988537844391975),(1766,1094476967924981783),(1767,34155733486820580227538966),(1768,1504242962169978911),(1769,12322888959833321889823),(1770,11437373169657520111647),(1771,106114684543121),(1772,1008893184392421391),(1773,720663361889624199),(1774,11806425149670160719904),(1775,11437247068317056942099),(1776,1771099121151472033814),(1777,14832722058),(1778,15033172027),(1779,1067478468093370536),(1780,827014676889547573699134709774),(1781,8855301948225745174700),(1782,8302030247994227081244),(1783,8486213926217247629345),(1784,106114617442449),(1785,9150688561780017922200),(1786,1085463728873529489),(1787,1085463728806281351),(1788,10551749296938616569873),(1789,7895918111459421577231),(1790,64683988425928083304095761),(1791,873801142785794205),(1792,14362239062),(1793,7895990152011029422129),(1794,123617129618052973334986786),(1795,963857187447627791),(1796,5903611203607747166289),(1797,1013416581336916125),(1798,7158178958401818673286),(1799,6490985156112635803088851235635232),(1800,788217906391629969),(1801,14362320982),(1802,69823362077430136337154134),(1803,873804443132616861),(1804,8892294512816187367510),(1805,64684172933940255078326358),(1806,68917073725751215135105169),(1807,702640713217318928),(1808,963817603619627039),(1809,1657386792259166225),(1810,1292595221972615200),(1812,8966081495708430155833),(1813,117570471175457090184601610),(1814,7896075756693806645334),(1815,97025631585535377879203872),(1816,86446091957475161168666650),(1817,14362173526),(1818,106114617417873),(1819,139102986346675),(1820,58034896418080613427060769),(1821,139102986641621),(1822,13577312604388260708369),(1823,8412728728487013326993),(1824,139104933011676),(1825,123708011618457),(1826,36574175471427282584993817),(1827,3579082699059637731345),(1828,34155733486812333823180822),(1829,9335137998015013716113),(1830,136902151151776),(1831,75264044999732556069077149),(1832,963865983540518927),(1833,139104530170069),(1834,7896075759441511366684),(1835,1139543212648169648),(1836,1013428676904624273),(1837,1085491220019667089),(1838,76473708761182573486997698),(1839,9003105606939358675099),(1840,76472970819351583693226144),(1841,14508844018487257410486286),(1842,138554707198038),(1843,138554170327126),(1844,139104060121269),(1845,97025631585535375731589137),(1846,963849490866233359),(1847,864776900026572833),(1848,76473413595262994215403664),(1849,72846377841457033391915177),(1850,75264044999739153810210976),(1851,76472970819354333076275345),(1852,65288746582760457151651976),(1853,1360122824748253201),(1854,842269349196734606),(1855,11806461178467179749408),(1856,9150404801458388541468),(1857,16913465464),(1858,1982589),(1859,2064626),(1860,1135043453593067613),(1861,10588822942266880737311),(1862,26296202859673312393682970),(1863,106394622792077815088644128),(1864,19647110820272602343530518),(1865,1292558934397468686),(1866,14206428078128464511811598),(1867,138555110080632),(1868,6863008500583537827867),(1869,11289970354952994185234),(1870,215418191336774992334095114254),(1871,7158129427602614665262),(1872,1031429878388105249),(1873,11806208971389213605905),(1874,26296202859679909463449626),(1875,12987052816778924843040),(1876,76473265962755912398971036),(1877,9664700432),(1878,68916594038347704447410317),(1879,819741997224288271),(1880,3691789782859409328379071029248014),(1881,16912678936),(1882,7084387477404552478753),(1883,1080990361923018823),(1884,15705047104),(1886,136126905203972540194504757103782497804303),(1887,111230510447905627165220912),(1888,74054860457265503704383520),(1889,15705309280),(1890,34154552733070276633559054),(1891,31133086873877080428503066),(1892,16242311280),(1893,1089950282311655439),(1894,16241918016),(1895,2398346971401226027025),(1896,16241524752),(1897,9150404794861318774800),(1898,792356585258722879859044245536),(1899,1292595222710853680),(1900,76468727491670855400153120),(1901,13577312604388260847663),(1902,34155991687204313848086545),(1903,1080969470195408960),(1904,711654513434574991),(1905,34155733486830477442932768),(1906,16913186902),(1907,2515266397298923036788905084207132),(1908,130881457393760040955142158),(1909,16108044400),(1910,123314123386407213708361757),(1911,15704752156),(1912,842266599411122314),(1913,11806208971939774726173),(1914,1916995),(1915,133055269134422),(1916,133056612188246),(1917,16912613392),(1918,15704653840),(1919,12483428368),(1920,31435871654537908059422734),(1921,15033909344),(1922,4316911943906366947368),(1923,12886425664),(1924,842260551761551505),(1925,138550948528144),(1926,206716307021912),(1927,963870381855465495),(1929,8117346603139205382289),(1930,86871888846983),(1931,133055269003350),(1932,16242098262),(1933,626468692683033505402126500034),(1934,1825580289944846965891783660290054),(1935,8117382631936224346265),(1936,16913031354),(1937,788217356233130129),(1938,16643981371),(1939,1139543212648333488),(1940,8264983604474263158880),(1941,14508844018486707319128078),(1942,702640713217089569),(1943,1917111),(1944,11179190832761760243729),(1945,8670987630975021990044),(1946,702645114417717281),(1947,93698650647388621143105574),(1948,8154420235271450837128),(1949,15704965174),(1950,128657222492246),(1951,15705227350),(1952,4624926718783162843926515575586956),(1953,138552827142230),(1954,1116942189973676087),(1955,279803768687221783065086132253),(1956,9150449851754151936057),(1957,55916988558237003441102880),(1958,129205704016046),(1959,71635238106271946609098888),(1960,138553498271835),(1961,1396214294466838550),(1962,11437823592292419944470),(1963,58639506906351264882311302),(1964,1657386792527601681),(1965,1026919682966642856),(1966,6862891410292029530143),(1967,12886401088),(1968,1013430876934234265),(1969,837756396002205711),(1970,1139544862251368629),(1971,15705358438),(1972,128657894359136),(1973,1080963428250927248),(1974,8855279415932480438384),(1975,1121499123767738538),(1976,1013412731167056011),(1977,864774697848676383),(1978,1982650),(1979,711652310518341665),(1980,12483493912),(1981,842274847291859101),(1982,12483739702),(1983,98967590600794),(1984,711654513232846881),(1985,8670987616130876784779),(1986,13577312604387119849489),(1987,1139543212648317132),(1988,102266662387880),(1989,4665429632826924035383116312084502),(1990,106114483216529),(1991,7895891089862395871265),(1992,711654512695713825),(1993,9298122867041077305433),(1994,1090003058870198353),(1995,8634085138376321482785),(1996,864777996384026657),(1997,1135006073687965787),(1998,79170877382671),(1999,11142914363602015477798),(2000,102815747006621),(2001,869292046472192081),(2003,106114483200145),(2004,132504104444049),(2005,1089950282312065105),(2006,8892195431974982647824),(2007,702645110793838625),(2008,711654509071835169),(2009,138550948593688),(2010,864778000343957537),(2011,138552827338838),(2012,8855504605810728960144),(2013,4169432570757491458065),(2014,111225640025575111036100625),(2016,11142545068429752524842),(2017,123708011577489),(2018,1008911880251195425),(2019,1085466478122246234),(2020,12359863518272464486432),(2021,74962293182703810289180872),(2022,886434587192676242981432901662),(2023,34155733486824979280683033),(2024,5387097863744825712655),(2025,131947905630289),(2026,16926990787607296603275286),(2027,1139543212648112304),(2028,648567828726947869),(2029,864776896872398881),(2030,76472970819354333613318338),(2031,1917157),(2032,72846045642409129272344609),(2033,1597626),(2034,9298023790048297885727),(2035,10551947467966604615705),(2036,1945617168410738705),(2037,255035295351214087569393582094),(2038,8486322008206566809616),(2039,1445681871819423761),(2040,8966144543353965183130),(2041,8965991420965225054342),(2042,1022419930287661190),(2043,10551785333982039891993),(2044,614076596982460083579682824349),(2045,7158178969948368552070),(2046,792340264944765192415425789984),(2047,1058467422225785007),(2048,8486213898726973644817),(2049,8855473083357954695207),(2050,72544035498842526474166311),(2052,128658296324187),(2053,299601136580984302433082679310),(2054,1013428676904345745),(2055,8928940288138948984946),(2056,8633941003392942563361),(2057,72542633375177580191539238),(2058,31131906138136776894832665),(2059,8929057396574412693618),(2060,9150593953745940783137),(2061,8264961087019841667105),(2062,15237722252793272983594),(2063,5030413952051843145608768050888736),(2064,15704719384),(2065,36572035396880715940618265),(2066,626471110792787526907942265004),(2067,1292580927314640918),(2068,1540287703248683030),(2069,4665484102188652763256395961466894),(2070,1035927981128999055),(2071,75264044855604722401665196),(2072,450637377197080283050817036302),(2073,1288047087694561297),(2074,8670987630975357534364),(2075,10551749296938616537105),(2076,73147797333347532121620594),(2077,1585320401255899168),(2078,673473537104535523494402834440),(2079,8928872712701510950961),(2080,626431815611835206380871352352),(2081,14508844018487257410486289),(2082,133051578556571),(2084,8929093428119875035250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575935,get4 s2575935 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575935 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140c0ee898f0f4d 0x24bc29e8a150fe6 0x2304062891d11c6 0x222a32fce87018e) (w 0x53c06a4aed86de 0x38fa0a7c0790332 0x31448e88e3125e 0x117c5d14b198cbe)) (q (w 0x7743f981d1102e 0x24bc5a88b190f4e 0x197c0e0855911c6 0x31c46080c5123a) (w 0x31448e81c10ab6 0x7743f990450cbe 0x2c643d381d1102e 0x301a32fc0c71182))) (q (q (w 0x1fca58cc559201a 0x197c3e781d90f8e 0x31448e80c71182 0x13143418e868f8f) (w 0x1f1c2ad848d16ff 0x205c3d387f31632 0x1f3c0e681e303b2 0x247406388c10cbe)) (q (w 0x238c49781c1018a 0x252c2e98e86818b 0x31e06285cf17be 0xb6c06386851d0d) (w 0x7b414987a710da 0x382c6ff83b5123a 0x238c70b88c102f2 0x197e1498ae2818f)))) (q (q (q (w 0x136c06347c7822a 0x2c32063cf751212 0xdfc35f898715a6 0x2c666d189c095a7) (w 0xecc1a086551369 0x3b9c1ec4bc38d06 0x1b7c37e82c307b6 0x6a44ef86c112d2)) (q (w 0x1a0a5ffc2dd0132 0x269c1d886310e2a 0x2ffc08a8cfd0526 0x238c4978b831296) (w 0x19cc0628847125a 0x24245e1815f0746 0x205c743890910d2 0x31e5bf8189018e))) (q (q (w 0xf8456682931ed5 0x1954316834516a6 0x31c4608bb70d06 0x3dd47438b7f1212) (w 0x24244388f74818f 0x222a063c0c70cab 0x1c144e0836f0c7e 0x2f2c2a78aa70e7e)) (q (w 0xb744a880c508f6 0x104426c471590da 0x1d440de903900fe 0x2744532812d03e6) (w 0x1f3c16e80c508f6 0x136c26f84ef11f6 0x4b643689510e2a 0x6240bc8bff102d))))) (q (q (q (q (w 0xe8c0af8847125a 0x277c28c890c8823 0x16e44a285c90506 0x1c562e7843d018a) (w 0x16f428c83ad0ce1 0x1b1401282c10352 0x17bc3b2875b0d42 0x31442388e10e2a)) (q (w 0x24bc78d45bd88d2 0x1a0a279c4f311c6 0xc6a338c4c50986 0x157a375c61d0dd6) (w 0x37722afc20d16a2 0x7d40dc47158792 0x395c7eb8d0a928b 0x252c5c1c5d316ff))) (q (q (w 0x238c49782d305ba 0x342a5e1c9091d0e 0x1256471892f092a 0x279a4b1c2df12c5) (w 0x1dfc22349e7925e 0x254a3bfca5d1ffe 0x1dcc67e8a5b06be 0x31e60f88c7886bf)) (q (w 0x6b269ac9b308d1 0x3f5c2fd4da3a04e 0x169454745fb8ba6 0x1014205848b0b7e) (w 0x370e739878a8b7f 0x215a713c46f08cd 0x19f440c4e739f5a 0x440058d6e9d77)))) (q (q (q (w 0xe641c8823a9adf 0x3b9e662872a8723 0x305630b87731829 0x156a788cbf11e91) (w 0x156278dc1fb091a 0x39827a4c53d040e 0x4527d2c1fb201a 0x4240aa4fad8e1a)) (q (w 0x14f40f885589f7f 0x28065008e60a00f 0x15a2730c9c911b5 0x6281cca150aaa) (w 0x3012822c013002e 0x11540584c058ba6 0x73450f44558b8a 0xa4c7fe50478222))) (q (q (w 0x41360358de2a097 0x111a827c66b11b5 0x2e1478c50519b4e 0x29c4f8859f02fe) (w 0x173c52e5053814a 0x2a3461b88f6a0ab 0x2d24360843d0882 0x22c42cf81d10352)) (q (w 0x1a147a14c3788fe 0x13c415b8de320af 0xa4c5cc8ae30626 0x6044f880a71192) (w 0x2d479e859f02fe 0x2e6461b88089733 0x26f25ccc15f11f2 0xcdc1e2826500e2)))))) (q (q (q (q (q (w 0xf6416180b70bde 0x1abc3ad87151382 0x1c7c53287050d42 0x2e64608407183ba) (w 0x1b3c14382c1022a 0xcdc155826d0d22 0xf641ed80b70172 0x23c438286a10d5e)) (q (w 0x17a41d188b1105e 0x23dc221859f08fe 0x1c544ac42ab8882 0x1b24354875700e6) (w 0xabc1ed83370452 0x41e08382c080e7 0x1ab41378073016d 0x265437e83d907b6))) (q (q (w 0x297442e81070dc2 0x1d9463485ef0b9e 0x22c441788f10556 0x10fc21e859f08fe) (w 0x41e22088f70886 0x7744048dff0fc9 0x232408381c103a2 0x21ea083c59f1162)) (q (w 0x298447a82450c76 0xb0c2f785cf1e2e 0x299414186a10eb6 0x11fc2348a030e3e) (w 0xa4c17b8c9e8557 0x1c5631d8e288d53 0x2986549904b0229 0x30b42c68b9f1489)))) (q (q (q (w 0x16361498e190596 0x22c44778e430f81 0x2e660ee81df03ae 0x2e7e050804301a5) (w 0x30de4f88b291a85 0x1d444d18f0913e1 0x388671088089a87 0x2cac3a88f7113e1)) (q (w 0x2a92714c8ef1012 0x2d442af8d530326 0x350c404455f80f2 0x23bc0f381d50f82) (w 0x34b46bc8a449e2f 0x332696c1c11842 0xae421c89f1013e 0x339c2cb8a1502fe))) (q (q (w 0x1a047d286830766 0xd1419e88f31dca 0x23240e0859f07c6 0x304c0bc81469af3) (w 0xf8c1a183e51af2 0x3caa0a3c1c10b3e 0x57c66282830132 0x51c4048657154a)) (q (w 0xf9417a885d05a6 0x7042cf83e3071a 0x3dec40441479a5a 0x23bc0ed81cf0fca) (w 0xf8c1c687c1028e 0xf920a3c59f0382 0x30840a38a450602 0x38a43e041478382))))) (q (q (q (q (w 0x167c0ec81e1038e 0x27c2696c1471162 0x2c8402d809f15ee 0x34b43f2859f1826) (w 0x35e60a388b11c42 0x167c6bc81791c41 0x34b43f281471162 0x22c469687e51e2e)) (q (w 0xf1a0a3c1470b3e 0x74c40481c1036a 0x3e3c3cc81df0fca 0x167a0dac14711de) (w 0x27c40318065076a 0x74c4048a49036a 0x3e3c3cc81df0fca 0x6d60e0814711de))) (q (q (w 0x25141e3c1790b3d 0x1f9440481b50252 0x77c7c781d31162 0x51c3cc88ef03d2) (w 0x4a41e381b8836b 0x2f8c5a749458382 0x2d446f6855b08be 0x6d40e088f31192)) (q (w 0x14f47724be38312 0x7444588be30ab2 0x1e640e089451012 0x1a124a2c1b5028e) (w 0xadc33088ff0a72 0xe4c27d8a4516a2 0x23241f283e31c86 0x23b40e081b511e6)))) (q (q (q (w 0x4a40de81b90052 0x7740e288b11012 0x1e640e089450fca 0x376c6094945828e) (w 0x72c404859f02f2 0x75c3f281c1036a 0x51c3cc89450f82 0x1f947d08808928b)) (q (w 0x1f047ad81d70396 0x1e644798397071e 0xf8c13c859f028e 0x27c25f1c1c107ca) (w 0x25140e08a4d193a 0x2ca41da4d2d8b3e 0x34b440481c50fca 0x1e644798b111eb6))) (q (q (w 0x131c2cf8945028e 0x7041f283e304f2 0x3fc09d4be397c6 0x72c59488090372) (w 0xe345cc87c10fca 0x1e640e083e317c6 0x131c2cf8945028e 0x102460386d481ff)) (q (w 0x37b40a58abc8277 0xaac8038e66957b 0x23e455e88ed020e 0x1fc42e82db0276) (w 0x304c6fe81b913e2 0x1f944048b29149a 0x78c0ee81d10f82 0x251407f859f1162))))))) (q (q (q (q (q (q (w 0x7040a38799036a 0x27c207fc8f31192 0x6ec094810799ca 0x7ac2cf8a4d0372) (w 0x4bc4fa4147878e 0x148c2a5412f808a 0xb4c2248e0e836b 0x67c69b80d300f2)) (q (w 0x6d4237851d11fe 0x35244778b750a96 0x23cc464815d09b6 0xc4022822f11da) (w 0x25a439a86fd1652 0x51c404810b034e 0x2d3c45880ff02be 0xb9c66742ab8b3e))) (q (q (w 0x169c47c88fd11ea 0xc3a1e3c5ab0b5a 0x10ec3bd85f50e1a 0x22c43cc83c70502) (w 0x17bc47c43c78b9e 0x3345b082d308de 0x23242e783c70196 0x2d3c594804511e6)) (q (w 0x18c46e443c7831e 0xf6c42e8a3b0132 0x1bf406582d305e2 0x57c40481a712d2) (w 0x169e0c788b101fe 0x1a1447f85231c8d 0x23b41e385a70f32 0xe40188037008a)))) (q (q (q (w 0x69c3608a8d1652 0x3fc0af88090216 0xf1e0a58191169e 0x176447b844115f5) (w 0x224723852311fe 0x415c22e80cd0f32 0x156447783c7081e 0x40c0c781910296)) (q (w 0x23b447988c90556 0x27f45948031008a 0x167c08581a70d82 0x3fc0af81471012) (w 0xcc433083cc8297 0xf5c1ed8353054e 0x52c1b183931162 0x1afc4b48a070dfa))) (q (q (w 0x20bc478810b034e 0x51c404818901fe 0x21ec476815f0746 0x26420a5c2610b3e) (w 0x14143cc88f91476 0x6d447785d10276 0x3fc47988c909b6 0xaae39a86fd1162)) (q (w 0x14221e3c393169d 0x10b62168ba91c76 0x169e07f8e311011 0x32c216818f02a9) (w 0x1fc01d85a70ba2 0x3fc47988c90352 0x1140a3815f1012 0x9d413c859f1652))))) (q (q (q (q (w 0x2a4c7d6442d8732 0x32c335879911ee 0xd8c458804501fe 0x25a437e827504f2) (w 0x11bc6f48afa8b5b 0x23e431b85ff0ba6 0x22c407f83db05ce 0x270447c45f580fe)) (q (w 0x354050872f10ba 0x18b42d685f50f32 0x64447786830d0a 0x55427d8103031e) (w 0xf3419d864f09b6 0x1bf41eb83db054e 0x1b044b4898713fa 0xe6447e842d0d7e))) (q (q (w 0x23241b1827904fe 0x3fc479882f11e2 0x8c447683a30312 0x52c594804504c2) (w 0xf1c70988ff1162 0x342406a442d8b3e 0x3b6c23785ad91f2 0x284477885d133e)) (q (w 0x202447988c90ba2 0x2c8c47c45f5828e 0x141422488ef0bba 0x136c07f88f31192) (w 0x23f451d864e8ef7 0x17d43cc877b8ef6 0x25a44c38a8d0e6a 0x1fc0d486bf0d82)))) (q (q (q (w 0x8c40af880901fe 0x56c26d818f1162 0x1a142e786830c32 0x52c21681530322) (w 0x384c47f8b29008a 0x17d62cf8147078e 0x136c39a876f0ef5 0x1dec4b485a68ef7)) (q (w 0x1a140ad815f0f32 0x54c0c886830c32 0x2ca4022814b085a 0xf1c70988ff028e) (w 0x10c45e345a78b3e 0x1a142fa85a7019a 0x56c081818f0322 0x384c47f842d02a6))) (q (q (w 0x23cc46480450296 0x29120a5c59f1652 0x10b6080818f1e9e 0xe6e32c83450735) (w 0xadc2f0895f01a9 0x2324080818f148a 0x28ec4d445a791e6 0x69c28386bf11fa)) (q (w 0x169c0a9810b029a 0x232430c84c50736 0x136c0af80ff11e6 0xb4c51d897e829b) (w 0x152c06a84490e7e 0x14742cb81930a82 0x23cc464814d0d06 0x23bc594804301fe)))))) (q (q (q (q (q (w 0x20247a184db1162 0x167c0a5814711da 0x53647988c90ba2 0x1fc085842d02a9) (w 0x57c07f81a9034e 0x169e01881548a0f 0x10c06a80d3031e 0x17d670188f88bc3)) (q (w 0x40c216872f0142 0x196602188f31192 0x5740cf83451c35 0x153428e86830cb2) (w 0x3fc16985e108de 0x10b232cc8b10086 0xd8c0ad815d0062 0x198447f865907b6))) (q (q (w 0x141c4b486fd0e6a 0x23b440480ff029a 0x2ca4021814b028e 0x23242e888ef0b3e) (w 0x1d9a0a6c8b111e6 0x10b608580311c12 0x6a42a6807f1c11 0x1bf4381896913ee)) (q (w 0x10b40ad836307b6 0x64434288ff0a46 0x23b40af80ff031e 0xf6a283cb290086) (w 0x5541b1810b12da 0x57c07f850702ba 0x6d2283cb290086 0x1a0438188ff13ee)))) (q (q (q (w 0x3fc1b1839b07b6 0x1a1232cc4db1162 0xaac06688ff0326 0x69c5ba896908de) (w 0x202407f810b0062 0x10c0a388ed02be 0x1744477859f1652 0x136c0a688f31192)) (q (w 0x54c0c890568557 0x202428386590556 0x10c0a5814711da 0x1744477859f1652) (w 0x53445888f31192 0xaec39785f48a0f 0x4040c78a4501aa 0x10c47988c90206))) (q (q (w 0x3d0a15dc2d31652 0xaac0a9839b0d02 0xaec594804311da 0x52c458814d0a0e) (w 0x1a1447f42ab8b3e 0x32c3b381930a46 0x1784085803108de 0xb4c15d82ab02aa)) (q (w 0x3fc458814d0a0e 0x51c476815f1012 0x167c59480430296 0x23cc46485d111de) (w 0x3e9c63b8a44829b 0x6a20a5c14b029a 0x23242e8414d9306 0x7fc0a542ab91e6))))) (q (q (q (q (w 0x141e05f8f408577 0xf3434886e51d35 0x1bf41eb8331054e 0x29fc09e896901ae) (w 0x42c01881ab168a 0x23c40ae815506c6 0xe8c43d80ff105e 0xf1c45882610312)) (q (w 0x178603f88090b3e 0x25a40d4851311d9 0x23e416e8ee313a2 0x217447e846f0e5e) (w 0xd8c1cc827901aa 0x8ac0ad8075013a 0x3fc47988c9027a 0x1fc40483c71162))) (q (q (w 0x11c2f080fb0206 0x17d60ff82ab11de 0x196606a843b1d59 0x6a408c85131e39) (w 0x3b8c16089691aaa 0x23e416e89d1132a 0x23f432c846f0e5e 0xd8c1cc827904fe)) (q (w 0xc401a885d02b6 0x40c2fa801b0142 0x231c41788c90bc2 0xe8c43d80ff11e6) (w 0xaac47781ff0312 0x167c1e388b1008e 0x1c4208cc07f1012 0x193c37e84bb004a)))) (q (q (q (w 0x112447e8a3b07b6 0x147447c8d09029e 0x11bc23a847b08e2 0x1cfc3bc854f0a96) (w 0x20bc47888c901ba 0x7fc07f88f3118e 0x22c411882ab11de 0x9626d82bb078e)) (q (w 0x10dc0a981030a11 0x141c2ff414f84fe 0x7fc0a7828102a2 0xe642d44437808e) (w 0xb4c16e88f9086e 0xc4019885d004a 0xaac47988c90142 0xaec1e388b1008e))) (q (q (w 0x123c06a443780fe 0x40c397448f80f2 0x265a25dc1ff0a0e 0x164c0a786530216) (w 0x23f451d84bb0bfe 0x23cc464848f0892 0x11c15581ff01fe 0x136c03f82bb078e)) (q (w 0x3be20a7c8090232 0x123e31b8c2d0526 0x1cfc2a5851d1849 0x123c42e82dd01ba) (w 0x23c4329859511ea 0x123e07f88c7105e 0x27dc2a5851d0335 0x23f451d848f0eee)))))))) (q (q (q (q (q (q (q (w 0x1e4115844901f6 0x3fc47988c900be 0x22c415588ef03fe 0x1fc15d859f078e) (w 0x202408c843709b6 0x6720a7c14f11f2 0x23240a780d50b2e 0xaec02381ff11e6)) (q (w 0x3ec0cc414f8232 0xbc4012885c8333 0x1fc08c814f05a6 0x3fc66640259012) (w 0x37208cc2ab11de 0x46439f814f8132 0x3fc463882f11e2 0xb4c40483c71162))) (q (q (w 0x338a08cc2f110ba 0x3fc4e08a3b0c5e 0x3ec21bc8b10b3e 0x3fc4e0836302ba) (w 0x52414044499162 0x10cc21582510076 0x40c07d840f0456 0xcec30388488867)) (q (w 0xd4c1aa80550046 0x23f45ba81ab133a 0xd8c1cc810b07ae 0x454219815d02aa) (w 0x23cc46388c90892 0x8c41d1887b01fe 0x1cfc37a86c50e0a 0xf1c458846f133e)))) (q (q (q (w 0x40c0cd433b8b3e 0xcec2cb8431081e 0x34c065807500f2 0x7fc47988c90232) (w 0xaec02382ab11de 0x66a08cc0251012 0xcee47988c90b2e 0x42c6aa8d830229)) (q (w 0xcec0ae815504ea 0x267c081873f0d8a 0x3424069846f0e5e 0x23cc464811911f2) (w 0xaac47781ff01fe 0xf1c45880470462 0x9440482bb0b3e 0x1541988b808233))) (q (q (w 0x6ac1a983550046 0x1d9c39f86c50dea 0xa9c0cd851d0a9a 0x93a19dc3db07ae) (w 0x15407186b50d2e 0xd4c1aa854d0046 0x1bb44fb81ab034e 0xcec37e870312d2)) (q (w 0x34c27584e708de 0xe6413c810b11fa 0x23c40ae815506c6 0x21ec07f88c7105e) (w 0x23bc0ff81890746 0x22c402382610556 0x202415d859f078e 0x93e08c84db004a))))) (q (q (q (q (w 0x8ac207842b0075 0x9d4065807500f2 0x11c0ff814904f2 0x2c5201dc0fb0206) (w 0x526065828100f2 0x10dc37e89691aa9 0xdc0a482f110ba 0xec0ad810b027a)) (q (w 0x23cc464872f11f2 0xf1c11881ff01fe 0x9440482bb008e 0x3ec081811909b6) (w 0xe421d403b849e 0x56c115840f0073 0x9e413e807500f2 0x3ec01d80d3019a))) (q (q (w 0x46426d824f0206 0x7fc47988c9004a 0x3be2012c147008e 0x30442cf88f31fe2) (w 0x7fc0a5859f004a 0x3ec37c89f08077 0x52c2cf8077032e 0x347c069407983fe)) (q (w 0x147426d85970a96 0x65c03a8c368233 0x7fc0a58a450202 0x1e603c859f004a) (w 0x1c141ed82d90675 0x3a420a3c54d0e7e 0x51c23780d305a6 0x23c41b1838d1162)))) (q (q (q (w 0x21ec07f88c7105e 0x42c42e8d431012 0x10c03b8a450a3a 0x52c0cb819b00f2) (w 0x167c01281ff0076 0x4620a3c2ab11de 0x354c5a788b11476 0x1dc5228d57028e)) (q (w 0x23240cd819708c6 0x9447780ff11e6 0x10c0ff82ab0296 0x373c47c414780f2) (w 0x1dc0ce8aa90a3a 0x42c0a38101148a 0x23bc07f88f31192 0x167c0128d431012))) (q (q (w 0xaac01d814b10ba 0x3d2c458414783fe 0x1cbc17d815b11f2 0x334065851d0b2e) (w 0x4045228077033a 0x3fc47988c90206 0x46445840cb83fe 0x1dc1b18a45071a)) (q (w 0x66c0cb815302aa 0x1e402181470196 0x23bc07f88f31192 0xec0a5885d004a) (w 0xc6a01dc1ff0556 0xf3437286731f6e 0xd5415382630d22 0x28ec1ed83d706a6)))))) (q (q (q (q (q (w 0xf941968d571162 0x1dc05e80bb148a 0x1bf40cd819708c6 0x25a406b80fb140e) (w 0x6ac594813d0d7e 0x23c4464810b0062 0xe8c43d80ff105e 0x350c40481ff0312)) (q (w 0xec03f859f004a 0x9ac33b83cc80f3 0xf6c1eb8653054e 0x1cfc39b8705130e) (w 0x23f4458854b1332 0x355c1c684db06c6 0x29140aa8153065a 0x147423180770176))) (q (q (w 0x23c4464819b032e 0x6241d180ff105e 0x9415588ef03fe 0x1e603c803b0b3e) (w 0x32e237847b0b59 0xb7406a872f11f1 0x153439f80dd05a6 0x10c050885d0196)) (q (w 0x231c41788f11192 0x41c03f80ff11e6 0x67428e8fa71162 0x3ec0808a4500ee) (w 0xec15d80790206 0x23bc0128d431012 0x962cf81ff0556 0x3efa01dc4cb0211)))) (q (q (q (w 0xc2a03cc4070862 0x327a065c231046a 0x258a081c28905d2 0x2a3436f85ef0b76) (w 0x3a42083c2df0d82 0x3d4256410985ba 0xb3481682ca81eb 0x51e0fc83e28233)) (q (w 0x5e43f28f4711d9 0xdb450f810b037e 0xb7403f80ff0f82 0x1d4441881ba8293) (w 0x39b40a5ccad03e6 0x217443d82450292 0x39520a4c59f00fe 0x122407f854d0a4a))) (q (q (w 0x23ec31788fc8337 0x1ce454686671f7a 0x51c3cc419b8336 0x52445888ed0336) (w 0x51e42e8e0710ba 0x2174736821107c5 0x1f040858a1e8293 0x3fc0fd814b037a)) (q (w 0x22c416e8e6d1c0e 0x1fc0a388ef0292 0x217443d82450b3e 0x6a40b08e2a828f) (w 0x231c41788091b92 0x27c20a4c87b01fe 0x7cc526875119ce 0x1f941e286910292))))) (q (q (q (q (w 0x1b843e0869f004a 0x298c1b6836b06ca 0x22c416e8ec50586 0x3fc41788f10b3e) (w 0x217443d82450afe 0x195c6be8dc8804b 0x941f181f90416 0x51c42e857f01fe)) (q (w 0x9c42148040804b 0x1ab4244903d0dc6 0x52616f82c30dc2 0x1b8434f8c3311d9) (w 0xb7c0a382450586 0x3fc42e80250f32 0x1420a5c80910f6 0x22c47628a6308fe))) (q (q (w 0x195c0a587e5169e 0x20bc47888091b92 0x1ab42bf80ff118e 0xb7c16186e10d3e) (w 0x21ec12280250f32 0x23f2028c14710ba 0xf8c282847f12c2 0x18c4f8802902b6)) (q (w 0x7dc5958cc90372 0x2e34458414b8f32 0x3fc0a587c110ca 0x1c420a5c10b10ba) (w 0x50425b81490d4e 0x1b8c2a6801d0852 0x1224228903d1646 0x231c478814b11de)))) (q (q (q (w 0x1b844fb86ad01fe 0xb0c4ca875b0dfa 0x2174122879905be 0x10a425b8b38803b) (w 0x17bc2a680b704e2 0x114481e8b230dc6 0x1b844fb86ad0912 0xb7c16189950eb6)) (q (w 0x25643178ef68283 0x23f436487571c26 0x17bc2ca8453055e 0x1d6c41788f10dc6) (w 0x9b412282c3132a 0x1b8435680b9016e 0x3fc12282df0586 0xd541ab832f08fe))) (q (q (w 0x1b745038051003a 0x943cc82df0586 0x21ec2cf8245028e 0x18dc78c401d90ba) (w 0x7600e802591ea 0x1532028c0991cc5 0x2a841a841478912 0x21ec0128245057e)) (q (w 0x1bf4376899505ba 0x217400e83631382 0x263a0a4c59f01fe 0x38fc50a814b8a06) (w 0x1c0c4fb8dc682c3 0x24dc1058c208337 0x18dc1418ee6833b 0x7407f8dc91cc6))))))) (q (q (q (q (q (q (w 0xb7c0d08dfb0b3e 0x3682127c85d0f32 0x2b1a138cee70566 0x1e646fd859505be) (w 0x19cc1cb819d11fa 0x67432b8a22833b 0x3fc31b88f5048a 0x741b1885d10f6)) (q (w 0x6842cf81491162 0x2ab410888ee833b 0x1afc169898707ca 0x2f540d58e630c0e) (w 0x21ec07f88fd1ca2 0xa0c47d836310ba 0x22c400e819d1dce 0x93c3e0859f0292))) (q (q (w 0x3be2127c1a10cae 0xe3c11d8281851e 0x3b9c479824f072a 0x524458801d033a) (w 0x9c449b424f8b3e 0x6741278397071a 0x5244588673003a 0x378c2e5419d8b3e)) (q (w 0x1a047198d1111ee 0x18dc15882b70762 0x9c41f28a1719ce 0xe5c1c6893703ea) (w 0x5244588673003a 0x93e0ce88090b3e 0x7e44778cd30f31 0x340a138c0ff03fa)))) (q (q (q (w 0x1a0c7b2817f0b82 0x39a46628345154a 0x23d41388b11067a 0x167c1b185e90c6e) (w 0x7478c88fd0f82 0x22c40ce8809049e 0x33a4773419d8292 0x3b9a127c2b1056e)) (q (w 0x29142cf8ce90502 0x3dba138c395071e 0xe3c52282710566 0x524458819d072a) (w 0x76772801d0b3e 0x1c141eb83310d25 0xb843be864d0ef2 0x16dc2c2414985ca))) (q (q (w 0x1bf43808965151a 0x23f42ca814907b6 0x20bc47880df0c5e 0x23d447b88fb01fe) (w 0x16145618cce833b 0x16544b28a8d0292 0x3ff455786fd0e02 0xd5406f819d0526)) (q (w 0xe8c47a88c906a2 0x526478882f01fe 0x1bb437e904b1e7d 0x1c5407f88c90292) (w 0x7443d88fb0c6e 0x52670088b10b3e 0x12240a38ba70bdd 0x179c30983b0833b))))) (q (q (q (q (w 0x40c14985e9204a 0x23240a4801d1e7e 0xa0673282718b3e 0x6040d88e1505a1) (w 0x17342c7870c8557 0x30bc1558ee11b1a 0xec47168c11031a 0x378c2e642ab8526)) (q (w 0x38dc15589a71582 0x30441d8872b0502 0x52479f829304e2 0x1a020a4c59f003a) (w 0x17bc73282718b9e 0x6a43608a8d08fe 0x8b40af83211012 0xec4617879916a6))) (q (q (w 0xbbc17a8a451822 0x40c165807f05a6 0x3fc46482930e1a 0x52411e859f003a) (w 0x369c67e42819e7e 0x8f42cf801d0eda 0xaae71988f70292 0x57c0d490531011)) (q (w 0x1c3403f80ff17ea 0x184c78c42af8526 0x25a40a4823d055e 0xaac51d904b0dfa) (w 0xa044588e3311ee 0x167c46480ff003a 0x173c6678024855f 0x1c0454682af0b8e)))) (q (q (q (w 0xaac47e8a3b2096 0x23dc14982cb05a6 0x8f414088b11c66 0x23242cf801d0292) (w 0x2d4c340401d81fe 0x5261498aca804b 0x1672140ce691b41 0x52477c426b84d6)) (q (w 0xaae00e88f90b3e 0x399209dc2030275 0x174c01242ab8556 0x269c2c682931cca) (w 0x23e42cf82ab0ada 0x164c4c542ab803a 0xabe2fe85f905a6 0x8c42e986311b41))) (q (q (w 0x20f215dc56d134e 0x39a46628aa50ba6 0x9fc66c8f3e8597 0x23e4522830307c2) (w 0x18dc54342e1803a 0x3c6411785df05fa 0xcb600e88f9050a 0xa6c60a83271979)) (q (w 0x1a0434180690ba6 0xc8431183b10766 0x2324142832d05c2 0x167c78c801d11f2) (w 0xb862e98f3e8537 0xa4c79f43278d02 0x23243118e19193e 0x23e42cf8f19064e)))))) (q (q (q (q (q (w 0x1a9c776432d803a 0x23bc4fd8ac88677 0x11bc3978b130f32 0x232434282af0a3a) (w 0x28ec17088f301fe 0x186430f862111fa 0x3c6400e88f910f6 0xcb442e829b1162)) (q (w 0x7419388f88537 0x130407a401d8536 0x7600e8ee481eb 0xa6e37e85611975) (w 0x15c1b582191899 0xb8612283db1376 0x18145d786610c39 0x1dac39184d1096a))) (q (q (w 0x2fd401b8c3e864f 0x9e47ad432d8e1a 0x1642214c3e507c6 0x2faa215c6370ada) (w 0x3df460c81bf065a 0x10ce007887910fa 0x10de1688ae304bd 0x28d47be8c191881)) (q (w 0xcb479d44338866 0x6fc7be800710f2 0x614219432d8866 0x188c3214185865a) (w 0x10ee5678bea865b 0x2fac67e8d590761 0x21f4003843b058e 0xb1c3868bea858f)))) (q (q (q (w 0x616219818510fa 0x29451a817f1ef9 0x21f2163c185014e 0xa4c5c244338cde) (w 0x19ac33388871116 0xb1c219887310fa 0x61405280a7146a 0x6147058f7c830b)) (q (w 0x199c43e418590f2 0x10ce5f681b8858f 0x308a21dc2670371 0x1126163888b02fe) (w 0x33c02d840500f9 0x94401680370b62 0xa4416785ff146a 0x222473e8df505f2))) (q (q (w 0x303423e847b0f1e 0x61443f82bd08de 0xb1c445862f0c6e 0x158467e402d8892) (w 0x110429288870b32 0x7040bc8b650fb6 0x21dc44081bd037e 0x28f4446887f103e)) (q (w 0x105c0c286390c5e 0x2ac44458637110a 0x29c43e802d058e 0x1f6a02dc449146a) (w 0x2d3429281c11bfe 0x16a067c8790e4e 0x21f4067810b14b6 0x18e43178a3d10fe))))) (q (q (q (q (w 0x18dc4428417030a 0xb41638ab11116 0x1294010402d9efa 0x28ac07084d107f6) (w 0x1cd4337866d14ca 0x2972010c4170a9e 0x2f9c42f405b8ba6 0x25b41eb40cf8bb6)) (q (w 0xb440318322830b 0x25a40d3425186ba 0xc8e7d888b2858f 0xd76454836f1121) (w 0x2ada1fdc66f0fb9 0x11064458817018a 0x5c648581711149 0x23044a8836f1381))) (q (q (w 0x3dcc45a44499116 0x123e5fa811488c7 0x129611785df150d 0x1ea2256c2dd057d) (w 0x3daa25dc78506ea 0x379a260c3e519ee 0x13041408ee704f2 0xec2283c3e507c6)) (q (w 0x184c2b786810b82 0x2f122b7c6370c1a 0x24bc4718a152072 0x17e02f807c8b1b) (w 0x24f22cccd350bdd 0x29942208c670c7e 0x2d6439f87350d8a 0x167606288170112)))) (q (q (q (w 0x141c48e820f0f9d 0x144428a859d0ea6 0x1b044fe88a708d2 0x24bc4a880270882) (w 0x252c40b87a70112 0x252c6c588fb0c62 0xbf41818c8e8883 0x9e41a28c8e8b3b)) (q (w 0x252a2d4c3e507c6 0x16b62e785d3164a 0x12622d8c1ff1a25 0x9f44f445b795b6) (w 0x80c58e45e19cae 0x17d60f88b1c8bcf 0x22c0dd81ed1da1 0x1d9435082c100fe))) (q (q (w 0x304408a82dd1db6 0x173c0bc83b50506 0xa6455284288bf3 0xa660bc83b503de) (w 0x24242e985f91d91 0x3dd42bd82991d9a 0x32fc31a8c348bf3 0x24241a084af1822)) (q (w 0x5e41d985f903da 0x2c5c46641ed9eea 0x1a02257c00d002e 0x17e42578c3903da) (w 0x410a0f6cf7502f2 0x12be3cd880b1e1e 0x1a042fcc1631869 0x199c7d5875e8c0b))))))))) (q (q (q (q (q (q (q (w 0x18fc57682ae8cb3 0x1a0472e89510c32 0x395c17f8c8f1a3a 0x196424a85e10ad2) (w 0x2f0c06e871f0e7e 0x238c49688e1108e 0x24242e980990cce 0x57c4ef44959d0e)) (q (w 0xb4c14186598766 0x36841f080250682 0x3b3434082850502 0x3a1c7ba85d3092a) (w 0x322224ac0991212 0x1b1453281a90a32 0x252c5ac873f0e6a 0x125604c8667092a))) (q (q (w 0x258c2d482110f4d 0x1a042e48283051e 0xb4c7e187a68cdb 0x3b9a353c2c112c6) (w 0x123406883e31b3a 0x1ad6471892f0422 0x1ad43d38d8b1f09 0x30bc0c1806100c6)) (q (w 0x1a9c14183b50762 0x24247ba866d0b9e 0x1b7c54680990342 0x18674385350a7a) (w 0xf04151826517d1 0xf641ed82c10586 0x110c0308ecd1786 0x16d47ba83a3087a)))) (q (q (q (w 0x26449688471212 0x25a437e86c10dbe 0x199c743853d0fe6 0xa1c0278ef080c3) (w 0xa8c13286910d9e 0x1bf41ec83db0782 0xe8c61982c312d2 0x211c48485b51eea)) (q (w 0x6845e18283125a 0x271433387f3038e 0x1fcc0e380991866 0x9963338e870a7a) (w 0x14d43c585a31595 0x168e49788e3142a 0x6ec06681810569 0x7ec609843901a6))) (q (q (w 0x2647658817201a 0x1c2a15ac40500fe 0x12a423486e908e6 0x139426985150942) (w 0x45c4a88adf161a 0x91449e8aa30c62 0x3b145328a2b130e 0x21941b686fd0dfe)) (q (w 0x24b447089ef10aa 0x107620e8667018a 0x277a239c36d1901 0x362c13284690a32) (w 0x1f3c5a8814b0aae 0x345406e871f08e6 0x15a44a582b5083a 0x211c4848f75080a))))) (q (q (q (q (w 0x238c497892d11c2 0x199c0628bc31d0e 0x155c3388bd0883b 0x24bc484841d142a) (w 0x10763338e8711c6 0x3a1c250c67110d5 0x155c471892f1212 0x3a1c471892f142a)) (q (w 0x2a346c585ee8cdb 0x1e9c17383db0e02 0x173c5ae88171e36 0x31c3428ad30fe6) (w 0x31448688e3125e 0x252c27988fb080e 0xdfc74389090ee2 0x14044a8850310aa))) (q (q (w 0x18fc20e888a8d4f 0x3144868d9f127a 0x2154280895109b6 0x24243b8894b0a06) (w 0x3e4375441d9d0e 0xd4c0a1833501ee 0x205c1af888b022e 0x261c3588b5d0c9e)) (q (w 0x1bf437f89690dda 0x1fcc20e886d2096 0x23ec1bf86a70a7a 0x140c279895110aa) (w 0x242474284db0a02 0x24344718f750746 0x1baa07cc0c51d0e 0x134c19a80db097a)))) (q (q (q (w 0x2a8c08b83530286 0x164c3c5894b0b2a 0x3a1c74286530c9e 0x24bc7ba83a31212) (w 0xb4c6ca441d91c6 0x252c2e78ccf0d4f 0x2a8c2b581490b8e 0x238c20e84e50556)) (q (w 0x24247ba8293018a 0x4142155c88b1d0e 0x45c2e68355047a 0xaac4a88aaf0eda) (w 0x28ac4c386b1151a 0x1bf437f87010dda 0x238c445836d2096 0xa4c2038405018a))) (q (q (w 0x276a155c9091eea 0x173c52c8aa705a6 0x13941bf89e71296 0x254465381490b8e) (w 0x18fc31a87731562 0x3dd414982ab0696 0x277a0a4ce871212 0x345433287f302ca)) (q (w 0x27bc2b4853d041e 0x31448685570aba 0x238c202892f16a2 0xa4c08a8ecb0506) (w 0x3a1c0a58f751212 0x17bc13680728557 0x1d6c05b80b907b6 0x10fc22186ad0dfa)))))) (q (q (q (q (q (w 0x280c76786e1132a 0x131c4ad8ecd0582 0xaac23784911296 0x24b442385b51d96) (w 0x52c3d380c5121a 0x242414981150506 0x110c039426d9eea 0x280c05b85ef087e)) (q (w 0x3b3c49688471b16 0x1bf437086ad0f4e 0x3b2c16089950eb6 0x3b2c0388468883b) (w 0x362c3d3892d108e 0x15a4620886c8ad3 0x172421e844700d6 0x15a648485b51eea))) (q (q (w 0x12c40b81f701d1 0x57c18987830462 0x24247ba8c111b2a 0x10144978b51080e) (w 0x56a025c7a711c6 0x7dc673803d201e 0x45476585370172 0x1abc1ed83630096)) (q (w 0x17bc3b287050d8a 0x3b342b485cf0bb6 0x2d4406289091eea 0x1e9c4718405125e) (w 0x252c6c5853d0fe6 0x1caa01ece870296 0x3dd47218d3f004e 0x3a621e90548097)))) (q (q (q (w 0x362c5a4814b8bde 0x5944848f7505ce 0x243461986c1151a 0x156a357c7a70112) (w 0x19b235ac53d0406 0x1104321466d81f2 0x12840fe8501004e 0x19b47668bb70422)) (q (w 0x24242ab855b09e6 0x3a1c48688e3125e 0x205c0bf850a8883 0x45c731807d019a) (w 0xa0c14b830d154a 0x3b9c13c90171116 0xf8c653802705a6 0x2c2c21c88fb07ca))) (q (q (w 0x14e406284f30aa6 0xad4484858d057a 0x3dd449788e3142a 0x18438b44a19d0e) (w 0x7f468a853702ca 0x128472c855d1b16 0xad43f980c5121a 0x3dd449788e3142a)) (q (w 0x2424743858d1296 0x59413289de80c3 0x26541bd8a9084cb 0x222a1bdc2c1083a) (w 0x6043828865196e 0x173c2f783b50eca 0x362c1bd82830ad2 0x1574132881703f6))))) (q (q (q (q (w 0x18476680f91786 0x3dd42c682b51296 0x31448689090b6a 0x3a1c50a85390fe6) (w 0x2542030c92f11c6 0xad61bf888b0c6a 0x992250c4e51b3d 0x2f0c062890d0132)) (q (w 0x19b42ab853d0fe6 0x18442a42659d0e 0x2854132881713de 0x24bc33685570a7a) (w 0x9967668e8711c6 0x1c144e088650569 0x15a42e785ef0eca 0x24242da837b0506))) (q (q (w 0x3b2c5e180c5121a 0x265437e8ea289e7 0x9b4160841d1116 0x13cc3e7803d0506) (w 0x1fcc24687a71d96 0x14f429c8535142a 0x238c49789090b6a 0x2f0c0628e87121a)) (q (w 0x994237894b1d9a 0x1b140fb853684db 0x103c3b285590bce 0x173c2ec85ef16a2) (w 0x24240b08d310d0a 0x2f0c74388e3125e 0xed220ec46f1296 0x13cc14187f30822)))) (q (q (q (w 0x10142498ecb06f6 0x24242da8e851eea 0x11bc5e180c5121a 0x3a1c434849c86f7) (w 0x1c7c2de44119212 0x2384423809901ba 0x205a279c0c5125a 0x123427986711f4a)) (q (w 0x107442a837b0822 0x3a1c471892f1d0a 0x9b4237894b1786 0x3012132cecd04ca) (w 0x3a1c484892f0922 0x19b42c6855684db 0x2424766826504da 0x16345db42659d0e))) (q (q (w 0x156c29e806084db 0x24bc0b0821110aa 0xdee743826511c6 0x385c42a80610881) (w 0x6a414188170096 0x146435086c50582 0x3b2c2f785990eca 0xdec3d382df1b16)) (q (w 0x31448688e30b9e 0x2424132826d1296 0x12a1bdcf751d0e 0x285403087cf0556) (w 0x24bc1bd86850a7a 0x12e743826511c6 0x16a4263824f0501 0x1a142aa83e507c6))))))) (q (q (q (q (q (q (w 0x3a1c7ba82650d02 0x31141f240618096 0xaae29a8555091a 0x17bc10486bb0a6d) (w 0x8440fe87a705be 0x176c15586830b52 0x12c23780610b9e 0xaf4132826d1296)) (q (w 0x3a1c471892f1212 0x163c0318b0e8097 0x7f481a8183134e 0xbd464a84c10412) (w 0xec46ca8c2f05ee 0xa4c471892f076a 0x3143578d1480c3 0x330c18942658fe6))) (q (q (w 0x6c43868ae31ab2 0x39c42ab426d8526 0x31c34288550292 0x9b4132853d0406) (w 0x3a1c0308ecd1296 0x238c6ca83b11822 0x12c43689090526 0x168c34240c79eea)) (q (w 0x163c4d342658ba6 0x81c06190350e1a 0x365413280c703f6 0x12c436829311c6) (w 0x30e74389091eea 0x11642e68ac5088d 0xa4c5678c2d134e 0x5fc7ab8bf4818f)))) (q (q (q (w 0x99605280a70456 0x3642136c36d0569 0x99468a81ab0222 0x238c4848f7500fe) (w 0x25ac8254265818a 0x314471826d04ca 0x9967ba89090cbe 0x238c49784fd17a1)) (q (w 0xad671b83b084db 0x9b442a82651726 0xa4c2ea8b1d0ab2 0x12c43680611d9a) (w 0x30c7ba8e871212 0x3b342cb80f884cb 0x2424025886d00c2 0x3a1c1328a151eea))) (q (q (w 0xf207cc92f11c6 0x15743e78493207e 0x168c4a580f90292 0x3b340618265142a) (w 0x12c436829300c2 0x238c49789091eea 0x238c6ca403d9d0e 0x1867ba89090097)) (q (w 0x1cac31f89a71835 0x122450487f30caa 0xbcc178894b0f4e 0xf448e890d191e) (w 0x30a47ba89090526 0x532030ce8700c2 0x222c0af82d306de 0x279c1da8d9512a2))))) (q (q (q (q (w 0x18411882350c56 0x242414988e31d0e 0xf448e81d51eea 0xdbc59789d680c3) (w 0x222c07cc3150187 0x18ac4f383b112a2 0x24740ea8e87046a 0xb34169865f007a)) (q (w 0x1fc386823d0526 0x5267ba890900c2 0x35bc6618a7b0e55 0x18403f865f0292) (w 0xa4c471892f1d0e 0x8aa030cf751212 0x197c05280a7185e 0x3dd4484829311c6))) (q (q (w 0x3a1c2ea8b928293 0x205c0a482b51212 0x3a1c7ba829300c2 0x3b2c16040619212) (w 0x14945748b248293 0x3a1c06281ed0fe6 0x45401e891d121a 0x3dd414b881700c2)) (q (w 0x2edc4a541ed9212 0x7b64848e8703da 0x9964848bb71d0d 0x2a3423d8d471d0d) (w 0x2f0c01e891d0e72 0x9944a58061022a 0xf423d891c84db 0x1534132c2651296)))) (q (q (q (w 0x1fcc29281e104da 0x3dd440b81ed1f42 0x7b601e891d121a 0x173c2e985ef1295) (w 0x1a14136c9091d0e 0x4545e18e870eca 0x7540a7826500c2 0x18408a8bc303da)) (q (w 0x247449688e1108e 0x2042744061807a 0x21543d381a9034e 0xa6410082051a2a) (w 0x144c29085250fe6 0x1d8c4fb854d0a9e 0x24b4470884704da 0xf448e890d125e))) (q (q (w 0x1a0c2d481c10d0a 0x24240308ecd0baa 0x247423d8f751d0e 0x24245db894b007a) (w 0xf448e8ed71d0e 0x2edc4a586850b9e 0x1e9a040ce871212 0x149424487f3040a)) (q (w 0x25442778999133a 0xd1442a8c8f146e 0xb4c1f083632092 0x18642d481c10102) (w 0x2edc34185d51296 0x242474380611d9a 0x18601e891d121a 0x3a1c2378e571f29)))))) (q (q (q (q (q (w 0x206484803d123a 0x19e468a41ed85a6 0x266c3d38dd71546 0x254466c894b05be) (w 0x7b44868a3704fe 0xa3c824885506c6 0xf448e81631dce 0x4545e18ecd07c2)) (q (w 0xb4c74389090096 0x375c40b42059eea 0xb7c3f987a71fce 0xb2c552894b031a) (w 0x99616983e507c2 0x21541328205191d 0x222c773828f2092 0x2f0c76683e102c6))) (q (q (w 0x1cfc362804b022a 0x3dd416981ed0a9a 0x247448689091d0e 0x7b6030851d007a) (w 0x81639c8a8d04d9 0x20451b854d1b42 0x147401e891d1d0e 0x99611881ed00c2)) (q (w 0xf448e82050a99 0x8160f680610a3a 0x247448485ad1d0d 0x454030851d007a) (w 0x247424a890c84db 0x18408a851d007a 0x171431889a6856b 0x368448482971bc6)))) (q (q (q (w 0x3a1c13682311eea 0x994766837b80c2 0x9964848f750096 0x2a3431f8aa70be1) (w 0x153471787390892 0x147401e891d1d0e 0x11ec1e781ed00c2 0x104608a803d123a)) (q (w 0x34742088b7f1295 0x3a1c02588e304da 0x3dd414782650476 0x39a2136c92f1212) (w 0x3b341f08081040a 0x3a1c132823b04da 0x24247ba828f125e 0xab413783cc84cb))) (q (q (w 0x3f5c4a585ef0be2 0x150c20783370312 0x115c26483d907b6 0x17243408705151a) (w 0x1534102873f0e72 0x24247438e850102 0x24b44238f750746 0xf448e88e3125e)) (q (w 0x9940f680610a3a 0xf840b18ee68103 0x45413280811d9a 0x24744848f750096) (w 0x3e54102404b807a 0x242439580250ba6 0x3dd4743803d123a 0x2a24649886c8103))))) (q (q (q (q (w 0x2474617808102c6 0x3dd4766804b007a 0x1cfc35081488103 0x252c18087a7028e) (w 0x1474497859d0476 0xa0c02581ed00c2 0x2041498115051e 0xf448e8f751212)) (q (w 0x13bc4cc41499d9a 0x82c132c85506ea 0x347430c85a912a2 0x3a1c030851d0d02) (w 0x4540b1888b051e 0x3dd448480810526 0x524766803d123a 0x81623d820484db))) (q (q (w 0x24742f4830d04da 0xa4c147804b007a 0x8c47ba89090102 0x7d4132426d8292) (w 0x25441f188170c32 0xa1416582b50d02 0x524136894b0ba6 0xa3c08a81631116)) (q (w 0x3dd476680810526 0xf448e89091d0e 0x1f3a040c0610a3a 0x5fc1bf82210ea2) (w 0x1cbc1d98951055e 0x186426483410c4e 0xdec34083090476 0x12c03088e3125e)))) (q (q (q (w 0x3a1c2e98081079e 0x205c7ba8909052e 0x109c2f04149856a 0x942a18d85060a) (w 0x115c15a88171f42 0x3dd40a48acb0b92 0x174c0258061007a 0x335a0a4ce871212)) (q (w 0xbfc27887a7087a 0xf448e89090292 0x45402580610a3a 0x3e8424a8d148293) (w 0x172426484570a86 0x3dd414785db0d02 0x247448689091d0e 0x454030851d007a))) (w 0x9b631a872a84cb 0xc2c0658f7506f6 0x2041e7814904ca 0x2b58096)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,14362787926),(15,1188999232510689289),(16,155185875094005305429377068496044394020887),(18,1139540460647653546),(19,16644579511),(22,100067303481398),(28,70125667467947568205463687),(29,995394484165582994),(30,16242188402),(37,133052719054880),(40,1771099123350495289366),(43,747805852612901954708832616486),(45,9335137998013403193519),(47,918828892453724301),(48,16242147442),(54,76473450479738993033724076),(56,3735528645998027023593271840337698645522653198),(57,1961678858904729135355793793274191221388332295640783626250),(60,4239521313466557384883049461858440),(64,133048557895712),(84,6420237140058287759494),(87,95668115996815),(88,129758144512204),(97,36572404367797585294180384),(98,16241279009),(99,8929282580404004839593),(101,1080969475833340078),(103,76473524266702093262626986),(110,71946493676246668789299004826024402958),(112,68623707732133950399835851584589807650),(114,282277532887434866873424109578),(116,1058448728514207819),(117,134700644655253),(122,121510397894811),(124,54103894832584708849975328),(127,14362001441),(129,873804443132747949),(131,86744597003439445391958033),(132,34154552733070276230897686),(134,1139539363686260893),(135,12987016787981636984849),(138,1425454),(140,8486322025807343861928),(146,9150666050926625734753),(149,16644522104),(150,5030636797278768260128403947790401),(151,6752269527285920596103),(153,7158160953350030549130),(154,968361341193633882),(156,864774697849143329),(157,8892357587951122882713),(160,153824247165768652291024141555170449432590),(163,12987016787981905428497),(164,1090003612652683296),(165,911194900205812717419707850800),(166,19647110820264355939172366),(167,8782530966338704686193726175051807),(176,9335079445720152088721),(177,106115153797167),(179,711654509138894875),(184,1080966172666748955),(185,188030850195478),(194,19647258430245742634549270),(204,66496823744058005826723980),(205,11843318655411846119453),(206,911230263720727431077590990865),(218,12987070831177367224352),(246,133048557772832),(258,8929291547466856669216),(266,10469466140),(271,8412526042313250930856),(272,873792345753075846),(273,873796743799586950),(274,124804368777350),(276,14905419600110310195234),(277,873791246241448070),(278,7158151948349799022735),(284,1914086472320417806),(285,1026919682631098536),(288,11437526317883373985814),(291,74961702814824861019668632),(292,9335137998013805895825),(293,10847144907794660253702),(294,614090803336724207551904940176),(295,76473745411448850015985837),(296,480377259277109102104450130071),(301,1035927981531660455),(302,19647258394225192691089440),(303,1035927981128999046),(306,1089966778946043936),(307,716156463526002742),(309,2271889873848535090615370587144226),(310,1121529360673046698),(312,16980541549),(315,8597218666330316988586),(320,1139547061408858297),(322,139104932995265),(323,10994736881380184383498),(326,344405802942299363384357241212484979900556),(332,1026926830463213725),(333,1445780281935847462),(334,1053944579064422538),(340,4103505916690493054526937070523963172245274690),(341,42041703709571509027373613434075988140),(343,596758433233301089616807788576),(346,1121529359800090656),(348,130302598029450),(349,1139543762806792361),(355,1860004240370647062),(357,76473450263543670596026540),(368,29233400303439875901493617949847202666942040473632),(391,1080969475564880016),(392,31435871654542306642878486),(397,11289920815357093109778),(401,864778000343449633),(403,123323051700608133906350132),(404,837771247731761298),(405,1089971177462849682),(406,76473708779194222143520949),(412,62476231120297846563851675032787419202),(413,80095025335184220712615965),(428,102266997989527),(430,9150449853946866901047),(431,1058448729051619487),(445,73146432323831168657530912),(452,648580475258617937),(456,9187505471138766872729),(461,9039881982802352586920),(462,1116998273120780440),(464,1116994424628682904),(481,123617277192009961460531234),(483,106114214764697),(486,2515266397298923014271456770277404),(490,888878731603387024313852297264),(507,133055135768722),(509,102265051111452),(510,2434136767347830231678982132613144),(516,1085491218744606873),(521,247615514129584100224161562642),(522,465523393786755840861655188370248951742470),(524,2434166482744992868098160277864488),(525,117661167575174),(528,9150548933144977547322),(532,1026926829993549984),(533,1053969871657287846),(534,217805806949117113752611850760954694590490),(535,7416487435122425118868),(537,55012028466727876987764790),(539,8486322025257252274310),(541,5903674260600472551478),(546,100957481266341228285886534),(547,13691871370),(548,6490985164575116540406651842584608),(550,1616854395612930118),(552,15200626076826045120544),(554,129758144512209),(560,2292130182306663800595177550299156),(561,8265006119717513207839),(562,4564077006535383658611958229401744),(569,19647073926776208520060942),(571,1121528814205984976),(577,1013427024885424268),(582,8412728724089973784721),(583,1058448728715903022),(589,1008927826593251472),(591,1139547611231781084),(592,299615645461887267888804659225),(593,711652313672663073),(594,9335169526511208628397),(595,26599578080268481892442137),(597,12470512453668838203410),(598,11142342363015744405542),(599,4340886313113640291566213705056288),(600,1121502421899804825),(605,9150269686871960772624),(611,1581239),(628,123314123386405014953541657),(630,72846082662024456953004192),(632,129206173704365),(637,557138306314228841378277933192),(643,42041866003515193070733563157533687952),(660,138553498763357),(661,123315045737123898500644930),(665,871585959133831136440144814112),(680,2312420019852856447709170228224006),(687,2542591241326583023667394529524868770463588488),(689,68917073689727917956006041),(690,194621209395299),(693,1859799),(694,16242262243),(695,139104530227387),(697,307042076882487431396084695084),(700,16175112400),(702,1008911880251736097),(715,1026942225639678146),(719,14362820694),(720,1121528814205984944),(723,65287897906425678936473735),(727,1080992019110232232),(728,65289410557456870878118033),(729,1117024664621359272),(731,72543519129699226295533725),(735,5132063720829809794315479663788201),(744,8412728714190879137937),(746,139103993299117),(747,1085496716772851885),(752,1139543212648169641),(753,1080994218401956012),(754,623994626140594960057253593254),(762,1013430875927601309),(764,74055635544820856545615919),(765,76473450479740095162761392),(768,1085497266528452713),(770,626470808598221600099106824239),(781,2515308503280075497729613917339700),(782,13724936101522781667380),(786,42041886293348810070098561461151539345),(789,139104932823221),(790,1117027414004367540),(802,1085463728873414795),(803,1020120928945452853645913292880),(811,963870386419859479),(812,463043373662804197161042173966),(814,1008893188419747873),(815,1058448728514699406),(818,1080969473349263407),(826,37783396393906147640672288),(829,299615645646426766219938103321),(830,9335174030106943537182),(836,76473561182725834091962540),(837,14351864145614343323654),(838,36573843362457421347078166),(839,14647012050793696149510),(840,14315123789751604543522),(841,2312442300355490579888528234397714),(842,122406174417886809864421391),(843,15089733908562725388294),(844,15089887040847405711394),(845,1508763056686546982),(846,34155991687204313848217632),(847,3514655),(848,3547439),(850,3285257),(851,1058452577610752049),(852,8892389096106017382575),(853,3481873),(854,3514641),(856,3449113),(857,3547417),(858,1139534414742790297),(859,129205167022126),(860,3416349),(865,9150593972441799458873),(866,3547423),(867,14499591230488700059682),(868,14647165183078376472610),(869,14794739135668052885538),(870,107295856132375647535620130),(871,3186987),(872,788217906391629963),(874,72846193360509894789431449),(875,3219821),(877,2629935),(879,3481903),(881,34155991687194967395319822),(882,3186995),(884,1819518576525467666),(885,307044495029234019142147137554),(886,3383607),(887,31131869222130632009891854),(890,3547447),(893,80273610948675),(898,3547457),(899,3318099),(900,13208413754460270772294),(902,1058448728514674830),(903,711649014735487006),(907,2951812335760220307470),(909,4169279430226541232145),(910,3514703),(912,1035908187906162790),(914,11437373169657520209951),(915,29319845722928921377816598),(917,1089973926376145066),(919,8892357580805304238225),(921,547232367410423296172934414472),(925,4464548965583463874585),(926,36573843362462369485094944),(928,1080944184179867760),(929,36574286156395326617550880),(931,13023869747030877724719),(932,436899747496976401),(933,864793393640513569),(936,87421443252359),(938,702641815480746012),(940,1116972981198831736),(942,7084346957107501006992),(944,1053922586415644778),(948,132504104468526),(950,2040035),(952,1139543212648243401),(953,1859767),(954,12322934004627232448586),(959,599234314308473469439971811483),(960,122408203798455938494070850),(961,1288047087694594065),(965,626470506330048875623198916802),(966,34155991790799199368519694),(971,10551785325185745502233),(975,810742502202146832),(984,6899883950692477698079),(985,8486367051903113371681),(986,139104597450925),(995,1058448728111824942),(1003,1026919683100868776),(1004,8670987639222433071242),(1021,11806208973589243494429),(1022,255041945181136770822800809998),(1038,1950157048700657686),(1040,450658537199416747288189943862),(1042,102264380407942),(1044,864771402066083904),(1045,1085496717645291693),(1046,7896026202252887867535),(1050,80273610948698),(1052,1008886590141939808),(1056,1085492319867273425),(1058,15436562534),(1060,282270278373146871828672757766),(1062,4464634531228745654297),(1064,100953607693287276587704334),(1066,16241590296),(1069,1364647868610920486),(1072,12618009843415447429145),(1073,11806461178465904492561),(1074,96718234826095207838384153),(1075,1589832798117167152),(1079,76473708761182573084483798),(1080,129205166907531),(1099,8265105217604838694970),(1103,837768498281513018),(1105,85765866643483),(1129,106689880549023540245159958),(1135,1080980472493310064),(1156,1982698),(1173,1013397337601589383),(1179,7121285487298574753916),(1187,16644915320),(1188,2064618),(1193,1058448728715944075),(1195,34155991790799201516257294),(1196,13429788191944845393964),(1198,1504264404458881094),(1201,11142342353119804121105),(1202,3383655),(1203,2941249),(1204,3383583),(1205,2629919),(1207,132504104575136),(1208,8264843986837359870045),(1209,9150621011627119288416),(1210,9150621011629736509529),(1211,69518842983037269615321177),(1212,3088695),(1213,106394622792095407274688544),(1214,68611004897670781668360230),(1216,2941215),(1218,12550815771),(1219,3449209),(1220,1445722007819452472),(1222,1589827299216908370),(1225,8264979067335235330075),(1226,3383599),(1228,36574286124867380446691360),(1229,299615645461932312132019552281),(1230,36574286124865180886564896),(1232,13872496542763753201752),(1233,87421711687819),(1234,34155733468806181718056982),(1235,16242229475),(1237,116560246309013),(1238,36573843430029008950460454),(1239,8855148803293056737310),(1240,3481959),(1241,3023183),(1242,1117027414004408500),(1243,36574286124867380446887992),(1244,1950076232918056974),(1245,11142297321521979711530),(1246,2515288693821595256373964144181282),(1247,71635164107590728847581198),(1248,11806425149669892284448),(1249,1080949679992873053),(1250,2482463),(1251,8670739917045080899614),(1252,15839617219),(1253,1523819),(1254,1008911880251637793),(1255,106393368057717874364260432),(1256,1020099166546597742856454406176),(1257,8965991420966902775942),(1258,1013406134097330321),(1259,11437526296992653131814),(1260,34156139369264188121284678),(1262,58034269170230913495998497),(1263,14508844018487257410519054),(1264,10551974489564368805902),(1265,139104596893867),(1266,1013416029701980302),(1268,1139543212648366288),(1269,1139543212648317130),(1270,9334921798841869369497),(1271,1013424278857834649),(1272,963850593868234838),(1273,76168193357941247314985006),(1275,3514721),(1276,2892097),(1278,3481935),(1279,1085473625417785504),(1280,76473450448213247899746464),(1281,2951812344557387202574),(1282,139104597450987),(1283,3449143),(1285,9335065917326600863884),(1286,2064570),(1287,707150362641645626),(1288,1134987379708313724),(1289,3427974836415235819003942357270562),(1290,9335079445721964413122),(1291,1139531664957218976),(1292,1445681871819423758),(1293,36574286084320138514333728),(1294,240186664156269352916145717279),(1295,19647073926779507122053142),(1296,1292563332980850710),(1297,16926990828142991851642902),(1298,3449175),(1299,2810143),(1300,26599578080260235488083990),(1301,3383639),(1302,3088727),(1303,2547999),(1304,614090802155988457352766619792),(1305,7896026205551691227270),(1306,819735405792378934),(1308,106114617548960),(1310,9150593984536427307062),(1311,2892119),(1312,9298028306845622304814),(1313,869297544769192109),(1315,14315123807345938333762),(1316,720663362091032723),(1317,2072805),(1318,842261101920067731),(1319,12550815883),(1320,1026923531458674856),(1321,1589797059895279630),(1322,4612122915974116933661),(1323,842260551895662682),(1325,842269348257251467),(1326,1062978718233223343),(1327,76473450295073266436792473),(1328,792352656692724644866964062225),(1330,3383631),(1331,810742502202245148),(1332,68010231755555856700014646),(1333,72846193360509896266252482),(1334,2941271),(1335,557137098126423107632393748544),(1336,2744607),(1337,123160135016604),(1338,26599578080260235488075790),(1339,1917114),(1340,20605407258874308076646580062158987298),(1342,13208413754460270542886),(1343,19647110820264355939139598),(1344,121508115734677),(1345,86441553801710807428620317),(1346,14508844000472858901004302),(1347,9150670557827942449320),(1349,1504246260704862239),(1350,3481969),(1351,5132063720829625326867595944067266),(1353,11806208971939372072977),(1354,34156139369243293977493518),(1355,1116998273120780461),(1356,7084382987553988771984),(1357,1035877396009836583),(1358,1035927975893524519),(1359,12550750259),(1360,12549775403),(1362,102816753819802),(1365,6899798441129872670736),(1366,13872496542762679066649),(1368,7651115062),(1369,19647258394225192691040270),(1370,1116998270905163831),(1371,10551929453568162258958),(1372,13872496542762075086873),(1373,13208332681418425950255),(1375,16980476021),(1376,129207784136843),(1380,96718529974000387191210001),(1381,1139543212648317098),(1382,106115221397649),(1383,1058448728581857422),(1384,299615645646426766220542205984),(1385,86749762600709384632279065),(1386,1139544862318485724),(1387,7084261359569871495198),(1388,1292595222710714416),(1390,123708816728209),(1391,279794095952431733781381193750),(1392,19647258430258388293386262),(1394,9298167937122211668057),(1395,15201256648396795215928),(1397,1085497268072218825),(1399,1855617744771940408),(1400,8264825944947636494359),(1401,1013416029702013078),(1402,299615645461891771489036132384),(1403,12550594707),(1404,72846193360509895997669536),(1406,3449191),(1407,8412710712439907877058),(1408,8855301946026721869968),(1409,74962293209726508034818248),(1410,9039931536143424225474),(1411,8412728726839155589314),(1412,1013430876397363357),(1413,9187505493132019597506),(1414,13872496542762007986201),(1415,1058442130840731787),(1416,9150454355355659141272),(1417,8892357587952331268290),(1420,34155733468816078933450784),(1421,1094477526070542490),(1422,123709823721632),(1423,139104060383445),(1424,1013397337668722827),(1425,12987016787981636993041),(1427,1053939631262097546),(1429,1013412731167121555),(1430,12986944727638752886809),(1432,6715398548333900587023),(1433,596758433233301074223644999712),(1434,16107651184),(1435,13208332681419566800943),(1437,29319808829440772280672285),(1438,29319845722898681519357974),(1439,1026942225639629000),(1440,1013430876196315281),(1441,1657386792527462417),(1442,16926990841650492131688462),(1443,11806479192865420607517),(1444,4169297444625050714129),(1445,1085497268072095913),(1446,29319698144468883111936022),(1447,106115221397657),(1448,8412728726838417309849),(1449,134702725243050),(1450,968361341327909006),(1451,1657386792527863856),(1452,1585329197751697440),(1453,7121285473553404272764),(1455,1139544312227045589),(1457,194069171617862),(1458,3579064711052293357600),(1459,101250895091998261088796686),(1460,1396214294534086678),(1461,1292563883072307222),(1462,16926990841650492131721238),(1463,123708011643033),(1464,7969714103204348854407),(1465,1134987379708313691),(1466,29319698112917294823981078),(1467,13577348635934797389921),(1468,26599578080272879938953242),(1469,1616822506151526422),(1470,1585333595798052896),(1473,9335137998015148081328),(1475,819754099772031030),(1476,1540287703315832914),(1477,3514711),(1478,123708011643039),(1479,10551929453568162258970),(1480,12952477745),(1481,133052987965608),(1482,4169450606599229603872),(1483,102816283877533),(1485,12655605966224877092920),(1486,87971601694743),(1487,62870636662092568835793031),(1488,13023865240132715405329),(1489,544759207414955676838149693580),(1490,1062978719844114637),(1492,9335079443521531822237),(1493,132504104468625),(1494,132506990485680),(1496,299610809352780439751368302624),(1497,106114751733806),(1498,1103515515208163498),(1499,139104396075228),(1500,123616354638624696635285538),(1501,1540287703315832854),(1502,12987052816778589241376),(1503,8264843959342521901081),(1504,129205167038618),(1506,9335137998014946812064),(1508,58035339135439730027274273),(1509,34155991763778153507848224),(1510,34155991763778151360233489),(1511,11437373169657520111641),(1513,76473745596118426715701408),(1514,16926990841650492131713038),(1515,139104530170037),(1516,139104530301109),(1517,596757225045801650684908077250),(1518,626472622282310626644432699544),(1519,34156139337730741036646417),(1520,1612416774937829414),(1522,1445717609303212064),(1526,6715331001493094449206),(1527,16912924726),(1528,1116992773347090489),(1529,648596970684858415),(1530,1058448728716075162),(1531,1589827299149742094),(1532,873792346357121158),(1533,1094503917571096746),(1534,131951059804241),(1535,168798831366627849915971244886378835836954),(1536,12322888965331752443921),(1537,138554170064950),(1538,9335137998015148204232),(1539,8412728729037172129949),(1540,106114214731921),(1541,139104060448981),(1543,1085463728873414798),(1544,129205167055002),(1545,1013412731167154318),(1546,614092012926716688527108096178),(1547,133603213615274),(1549,129207784259722),(1550,1080950778497736734),(1551,106115020095641),(1552,106114483224721),(1553,133603213394067),(1555,36574175471422335722389542),(1556,139102986313901),(1557,869295894964723857),(1558,1040428282691272873),(1559,12550750355),(1560,869296444452053046),(1561,10551947455322220896270),(1562,1103514961828012178),(1565,9335169526511208620205),(1566,1950085030084952078),(1567,873796744135131270),(1569,7158124910807975280774),(1571,11142297321521979711502),(1572,1139544861177446556),(1573,8855274904080005603375),(1574,11031603344631304355874),(1575,1008911879848984609),(1576,132504104665261),(1577,1445686270402904102),(1578,963870386017198219),(1579,8486511180284925698087),(1580,716156463526002778),(1581,139102986543277),(1582,460561452497207478587918385178),(1583,86871082655759),(1584,138551350747200),(1585,16913006656),(1586,16913268832),(1587,1504258906229702670),(1588,1657386792259026961),(1589,16913399920),(1590,1008885488952279121),(1591,31133086873864435977625614),(1592,12617969311018801094687),(1593,4665404864956612240083669139841038),(1594,16913317990),(1595,106115020071065),(1596,1013412731167154326),(1597,138550679658550),(1598,138553499009120),(1599,12987070831177165439005),(1601,554660008826812758685718421535),(1602,26296202859679909463449614),(1603,16912728094),(1604,1504264404458881038),(1605,34155991790804699544371238),(1606,864777994169081871),(1608,8412584591307564245134),(1610,564559297937638673671957897362),(1611,106115154485424),(1612,788217906391597191),(1613,788217906391621767),(1614,102815747006603),(1615,873801143859667114),(1616,8892357570357997478059),(1617,1035914781552861214),(1618,810742502202261534),(1620,864790096045736000),(1621,7084337941660231131200),(1622,842260551761551502),(1623,7084391984856363483200),(1624,102816753836202),(1625,8855473062466562695215),(1626,1035945574924869696),(1627,1058471269039947914),(1628,101716571013289),(1632,1139539913509134509),(1633,1139539913509036205),(1634,102816753819818),(1635,8264857502583775559738),(1636,1013397337601654926),(1637,9150670557278186635437),(1638,1585329197751664672),(1639,13577348635934797389872),(1640,1116976276981891161),(1642,36574175471427282584936465),(1643,3579082722150455705617),(1644,1139543212648366256),(1645,1504261105521393678),(1646,1013422626838913172),(1647,788217355763310608),(1648,788217356300238983),(1651,102815075917963),(1652,139104933011692),(1653,31133418919791602235080726),(1654,435806883542358030672054009992),(1655,819734300642893839),(1656,247615514129579596624601300998),(1657,1139544862251368620),(1658,76473561182699992212930731),(1659,76473413397078220452782240),(1660,6899802946929194852494),(1661,1134986279256858705),(1662,1058470169796796554),(1663,1134993977180651535),(1664,1058470170803527855),(1666,36574175493945280184918033),(1667,6457072074813548388382),(1669,9335115476167445512386),(1670,111225640025577860217970735),(1671,8892141388778314014750),(1674,16241639454),(1675,15704768542),(1676,41875712291087372997746009915898724369),(1677,12483543070),(1680,31133049948863736691679246),(1681,9150422813659485626426),(1682,9150404799260976144438),(1683,74959009283906837427200087),(1684,1117015863091470423),(1685,1117015867252736089),(1687,13208337187767973240879),(1689,1914087023150120998),(1692,2398328957001978265617),(1693,8892199937224012447774),(1694,127004197142558),(1696,1008905284121591904),(1698,1103511113872875695),(1701,1080963972637270070),(1702,1288055334031802390),(1703,7121262966551994310710),(1704,68917073721255315042222240),(1705,65288783476248604570755208),(1706,1288055334098952214),(1708,15235178663),(1709,9150454355355390812312),(1710,871584749912597875665628561425),(1711,96768768458791),(1712,14027415690),(1713,9335137998014409965762),(1714,1135033558256771143),(1715,7084252339176946802713),(1716,12322888965331752198158),(1717,13208413754460270682150),(1718,58035339139943329654644769),(1720,9150666047630171045977),(1721,711654513434615946),(1722,1058442681200779430),(1723,9150593984536695742522),(1725,1053945129088696492),(1727,869290946692645017),(1728,139104395952301),(1730,124806650757288),(1731,12550815787),(1732,8412557571359201657000),(1734,914333540103209116),(1735,9150548930945954291766),(1737,13872496542763753201720),(1738,1058452577610760367),(1739,13023910282176974159889),(1740,1400667318371532822),(1741,8670811983992216232071),(1742,68915893003520062491336849),(1743,299615645461891771488432029721),(1744,1139547061408858292),(1745,26297162157915291007500302),(1746,55616380669045303061651592),(1748,864778000075071521),(1749,9298240006267967250602),(1750,8855148803289835233310),(1751,138554169868318),(1752,1612345298024849446),(1753,1013416031379914905),(1754,1013416030842986649),(1755,4464580488031405129753),(1756,8375664084311025746090),(1757,47153494062834282639663137),(1758,68915671611059932532818076),(1759,1616818657659502606),(1760,702645114417979425),(1761,5132046387855612801634709605466281),(1762,1008893188151312417),(1765,9150620988537844391975),(1766,1094476967924981783),(1767,34155733486820580227538966),(1768,1504242962169978911),(1769,12322888959833321889823),(1770,11437373169657520111647),(1771,106114684543121),(1772,1008893184392421391),(1774,11806425149670160719904),(1775,11437247068317056942099),(1776,1771099121151472033814),(1777,14832722058),(1778,15033172027),(1779,1067478468093370536),(1781,8855301948225745174700),(1783,8486213926217247629345),(1784,106114617442449),(1785,9150688561780017922200),(1786,1085463728873529489),(1787,1085463728806281351),(1788,10551749296938616569873),(1791,873801142785794205),(1794,123617129618052973334986786),(1797,1013416581336916125),(1798,7158178958401818673286),(1800,788217906391629969),(1806,68917073725751215135105169),(1807,702640713217318928),(1809,1657386792259166225),(1810,1292595221972615200),(1811,183632468197446),(1813,117570471175457090184601610),(1815,97025631585535377879203872),(1818,106114617417873),(1819,139102986346675),(1820,58034896418080613427060769),(1822,13577312604388260708369),(1823,8412728728487013326993),(1824,139104933011676),(1825,123708011618457),(1826,36574175471427282584993817),(1828,34155733486812333823180822),(1829,9335137998015013716113),(1830,136902151151776),(1831,75264044999732556069077149),(1833,139104530170069),(1835,1139543212648169648),(1837,1085491220019667089),(1839,9003105606939358675099),(1840,15839289450),(1841,14508844018487257410486286),(1844,139104060121269),(1845,97025631585535375731589137),(1847,864776900026572833),(1849,8892195431967533416464),(1850,75264044999739153810210976),(1851,76472970819354333076275345),(1852,65288746582760457151651976),(1853,1360122824748253201),(1855,11806461178467179749408),(1856,9150404801458388541468),(1857,16913465464),(1858,1982589),(1859,2064626),(1860,1135043453593067613),(1861,10588822942266880737311),(1862,26296202859673312393682970),(1863,106394622792077815088644128),(1864,19647110820272602343530518),(1865,1292558934397468686),(1866,14206428078128464511811598),(1867,138555110080632),(1868,6863008500583537827867),(1870,215418191336774992334095114254),(1871,7158129427602614665262),(1872,1031429878388105249),(1873,11806208971389213605905),(1874,26296202859679909463449626),(1875,12987052816778924843040),(1876,76473265962755912398971036),(1877,9664700432),(1879,819741997224288271),(1880,3691789782859409328379071029248014),(1881,16912678936),(1882,7084387477404552478753),(1883,1080990361923018823),(1884,15705047104),(1885,9335137963375833579550),(1886,136126905203972540194504757103782497804303),(1887,111230510447905627165220912),(1888,74054860457265503704383520),(1889,15705309280),(1890,34154552733070276633559054),(1891,31133086873877080428503066),(1894,16241918016),(1897,9150404794861318774800),(1898,792356585258722879859044245536),(1900,76468727491670855400153120),(1902,34155991687204313848086545),(1903,1080969470195408960),(1904,711654513434574991),(1907,1089973926577488042),(1908,130881457393760040955142158),(1909,16108044400),(1910,123314123386407213708361757),(1911,15704752156),(1913,11806208971939774726173),(1914,1916995),(1917,16912613392),(1918,15704653840),(1919,12483428368),(1920,31435871654537908059422734),(1921,15033909344),(1922,4316911943906366947368),(1923,12886425664),(1924,842260551761551505),(1925,138550948528144),(1926,206716307021912),(1927,963870381855465495),(1928,1116998272919207993),(1929,8117346603139205382289),(1930,86871888846983),(1933,68917073743775511530954897),(1935,8117382631936224346265),(1936,16913031354),(1937,788217356233130129),(1938,16643981371),(1939,1139543212648333488),(1940,8264983604474263158880),(1942,702640713217089569),(1943,1917111),(1944,11179190832761760243729),(1945,8670987630975021990044),(1946,702645114417717281),(1947,93698650647388621143105574),(1948,8154420235271450837128),(1949,15704965174),(1954,1116942189973676087),(1956,1139534415279661201),(1958,129205704016046),(1960,138553498271835),(1961,1396214294466838550),(1962,11437823592292419944470),(1964,1657386792527601681),(1965,1026919682966642856),(1966,6862891410292029530143),(1967,12886401088),(1968,1013430876934234265),(1969,837756396002205711),(1970,1139544862251368629),(1971,15705358438),(1972,128657894359136),(1973,1080963428250927248),(1974,8855279415932480438384),(1975,1121499123767738538),(1978,1982650),(1979,711652310518341665),(1980,12483493912),(1982,12483739702),(1983,98967590600794),(1984,711654513232846881),(1985,8670987616130876784779),(1987,1139543212648317132),(1988,102266662387880),(1989,4665429632826924035383116312084502),(1990,106114483216529),(1992,711654512695713825),(1993,9298122867041077305433),(1995,8634085138376321482785),(1996,864777996384026657),(1997,1135006073687965787),(1998,79170877382671),(1999,11142914363602015477798),(2000,102815747006621),(2001,869292046472192081),(2002,76472970819351583290286225),(2003,106114483200145),(2004,132504104444049),(2006,1058448727910498350),(2007,702645110793838625),(2008,711654509071835169),(2009,138550948593688),(2010,864778000343957537),(2012,8855504605810728960144),(2013,4169432570757491458065),(2014,111225640025575111036100625),(2016,11142545068429752524842),(2018,1008911880251195425),(2019,1085466478122246234),(2020,12359863518272464486432),(2021,74962293182703810289180872),(2022,886434587192676242981432901662),(2023,34155733486824979280683033),(2024,5387097863744825712655),(2025,131947905630289),(2026,16926990787607296603275286),(2027,1139543212648112304),(2028,648567828726947869),(2029,864776896872398881),(2030,76472970819354333613318338),(2031,1917157),(2032,72846045642409129272344609),(2033,1597626),(2034,9298023790048297885727),(2036,1945617168410738705),(2037,255035295351214087569393582094),(2038,8486322008206566809616),(2039,1445681871819423761),(2040,8966144543353965183130),(2041,8965991420965225054342),(2042,1022419930287661190),(2043,10551785333982039891993),(2044,614076596982460083579682824349),(2045,7158178969948368552070),(2046,792340264944765192415425789984),(2047,1058467422225785007),(2048,8486213898726973644817),(2049,8855473083357954695207),(2050,72544035498842526474166311),(2051,1139534415279677597),(2052,128658296324187),(2053,299601136580984302433082679310),(2054,1013428676904345745),(2056,8633941003392942563361),(2057,72542633375177580191539238),(2058,31131906138136776894832665),(2060,9150593953745940783137),(2061,8264961087019841667105),(2062,15237722252793272983594),(2063,5030413952051843145608768050888736),(2064,15704719384),(2065,36572035396880715940618265),(2067,1292580927314640918),(2068,1540287703248683030),(2069,4665484102188652763256395961466894),(2071,75264044855604722401665196),(2072,450637377197080283050817036302),(2073,1288047087694561297),(2074,8670987630975357534364),(2075,10551749296938616537105),(2077,1585320401255899168),(2080,626431815611835206380871352352),(2081,14508844018487257410486289),(2082,107212048482320),(2083,2398324453952576544793),(2085,792352656692724705340707766304),(2086,14832722075),(2087,15705071707)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575935 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49478a81ff025d 0xed4540863f025a 0x11241bf837b0f9e 0xad44a88be507b6) (w 0x32c18782650616 0x3dd408a81491296 0x18428e803d123a 0x2041e7804b03da)) (q (w 0xbb40128b928103 0xa4c74385d305e6 0x171a092cf751212 0x252c10282930efe) (w 0x3dd40408c11024a 0x18401e891d1212 0x1f9a01ec0c50096 0x7440ee880b1f42))) (q (q (w 0x1d4452b8e108097 0x2060b0890080c3 0x12c3cd80611f32 0x23344828e87079e) (w 0x2424149803d0cce 0x3b9a030c1c11eea 0x18476683e3070e 0x3dd448482930382)) (q (w 0x24046cb814680c3 0x94721851d0b9e 0xbd464a879b1c6e 0x3654617890b05a6) (w 0x233448283b114be 0x6242a140c58526 0x9bc34083cd0992 0x17bc2f885cf055a)))) (q (q (q (w 0x3ffc0a38739151a 0x12242a283a30a3a 0x18c65b412d866e 0xc4c61a865f025f) (w 0x4b40a4c5d50d06 0x1224717904107b2 0x20cc48189051d0a 0x3a1c03080c51d9a)) (q (w 0xa4c61783b11822 0x3654092890b05a6 0x199c7ba88cd1212 0x3652096c0b5007a) (w 0x30bc1d88c110292 0x18d431641498526 0x30bc1d88b53186a 0x9440ac41ed8526))) (q (q (w 0x8c465c827b0e56 0x7b434085db0626 0x14e429a8b511356 0x4b448081490a7a) (w 0x1840628905016a 0xa4c1d88c111d0e 0x23344848d95024a 0x3167ba803d0cce)) (q (w 0x28545a8804902b9 0x10b468a412d841a 0x7fc507819302a6 0xe8c53980491f42) (w 0x240428e815f1eea 0x34520a4c03d0cce 0x5640f9810b1c92 0x494485815f02ba))))) (q (q (q (q (w 0x103c26189010a3a 0x331419f812d0292 0x3ffc48280611822 0xbc41758b931c6e) (w 0x23346ca80c50f36 0xec4743803d0cce 0x4967ba89090526 0x295c12f863d0279)) (q (w 0x324021870d02ae 0x103c26181250182 0xcfc7ff812d0292 0x2e4c6c48e37198a) (w 0x3143cd82f105d6 0x365460883b1185e 0x18414988cd120a 0x3a1c484803d0cce))) (q (q (w 0x269c67e40619eea 0xbc404e8c2d0183 0x11a204ec65f0526 0x2994546847f0296) (w 0x1a9a062c6fd0e02 0x242401e8667119a 0x31c48440c99eea 0x32406240c79eea)) (q (w 0x2743cd865f00fe 0xbcc4858f751212 0x31601e8667018e 0xf6c1bf826d121d) (w 0x2743cd81e3018a 0xa4c01e86670462 0x18442a8f751212 0x18fc43e409d8192)))) (q (q (q (w 0x128c67e8473134e 0x20d40538d9b1a2a 0x215403f82c900c6 0x23346ca80c900c2) (w 0x30bc608803d0cce 0x3167ba89090526 0x362412b89a71985 0x1f9c0ec83da818f)) (q (w 0x202c3768fa10dfa 0x21f41b6904706a2 0x314386823d018e 0x3a1c04e83b1062a) (w 0xa4c01e8667120a 0x18442a8f751212 0x196c668409d8192 0x29cc2d78bdf0986))) (q (q (w 0x7f412c89011892 0x6340e0890b14ae 0x3146ac9034818b 0x331417a879b05de) (w 0xed471b818d16a6 0x942e782f719ee 0xec44828c2f192a 0x31614988cd1b2a)) (q (w 0xb44031822d0305 0x33dc71b818d018a 0x365461782f7192a 0x27476683b50762) (w 0x3dd414980610192 0x233448289091d0e 0x3b82030c03d0cce 0x1904476409d81e6)))))) (q (q (q (q (q (w 0x444089887d018b 0xcaa063c1c31cc6 0x18140b185d31ed6 0x83c10589010193) (w 0x215449b83e107c6 0xf43338e85018e 0x3a1c03f8061022a 0x4964848f750506)) (q (w 0x31c214820b10a9 0x494004831f0152 0x2745e083b50506 0x199c48289090fce) (w 0x1fc0308115007a 0x2d3a054cd151eea 0x58c43e40c7926e 0x82473189010222))) (q (q (w 0xcf421441258382 0x2154092812d87c6 0xed45e08283018e 0x199c48289091d0a) (w 0x3dd40308115007a 0x3dd46588ee6824b 0x24042fc86828293 0x5241f18209031a)) (q (w 0x2a409280f3075e 0x45401e86671a2a 0x3a1c7ba807f00c2 0x32840ce890a8153) (w 0x27dc3ad80c9063e 0xa0c16086e1132a 0x7f43cd83b51202 0xf8c0e081f90362)))) (q (q (q (w 0x199c482890907c2 0x1fc0308115007a 0x242a092ce871eea 0x368466c85cf1a0a) (w 0x2e4c1ca827f121e 0x1e6c42a8bc11202 0x7d40d883dd03fa 0xf4333890903f2)) (q (w 0x5220a5ce871eea 0x49419e814b0852 0xf433389050152 0x242c13f8cd88153) (w 0x1e6c5e082df1726 0x199c4848dd70362 0xf940308115007a 0x3dd474382d307c2))) (q (q (w 0x21541c29030824b 0x3a1c7ba89ed1726 0x52e1b1803d0cce 0x2f042ea818d0139) (w 0xcf40928d150296 0xb4c1f283e10382 0x1fc48483150152 0x241a054ce871eea)) (q (w 0x49612288ed0c7a 0x181c43e890f161a 0x8ec0a58385072a 0x45401e8667120a) (w 0x27b442a836300c2 0x24247ba828f1d0e 0x2ab410889008327 0x2f5416f86070f36))))) (q (q (q (q (w 0xe3c43e890b121e 0xb140c98c970596 0x1afc36089870dbe 0x7041ee89df0352) (w 0x18408a803d0cce 0xd8c1d9815f0506 0xec414789ed10aa 0x64e4848f751d0e)) (q (w 0x2f44808a0b0fcd 0x277c18681cf0386 0xb4c13c82cb0686 0x24140c983e50852) (w 0x18408a803d0cce 0xecc0af828300fe 0xec414789ed10aa 0x2f64848f751d0e))) (q (q (w 0x2d413c82cb0619 0x6c455583e50852 0x199c48280bd1016 0xa3c1d98061007a) (w 0x24247ba8e870762 0x6c44ef8d14817b 0xf841f182d30382 0xecc141815f017a)) (q (w 0x1fc03081150762 0x1722054c0a91eea 0xa3c2ed86851bc6 0x24247438f751726) (w 0x7b60e68bd4817b 0x6e2102c0610165 0x18c41ce422d8382 0x24041c489ce84a3)))) (q (q (q (w 0x243c0dc863d1e12 0x241c12883991656 0x3b14381824513ee 0x1fc7ba822d07b6) (w 0x2a476682dd10fa 0x33644858205022a 0x3cc05e827904fe 0x199c4848e8700c2)) (q (w 0x2400780f1007a 0x2f61b1833d0656 0x2f2102ccd91215 0x241409740bd86b6) (w 0xf43338909076a 0x165454a412f9eea 0x36842e785d31216 0x18fc31a8907121e))) (q (q (w 0x94618e807f0506 0x23b448384a11215 0x190431f8acb121e 0x4ba12bc7730c6a) (w 0x4540548ecd04a2 0x242401e866700c2 0x23b2097cf751d0e 0x21542b58adf022e)) (q (w 0x12c0a9890b1836 0x2aac0d985d30052 0x940318a570362 0x3dd419583b5067e) (w 0x18408a89091d0e 0x2f418a80a91d9a 0xf4333812f10fa 0x2ca025cf75185e))))))) (q (q (q (q (q (q (w 0x184128c009001e 0x11cc42a42658096 0xa47cc82dd02a6 0x20d4480890b0062) (w 0x2740c6853d0ba6 0xcfc71b802500c6 0x3454132832b076a 0x24247438f750096)) (q (w 0x3b3403f8061022a 0x4bc43e80bd0152 0x2152025c03d0cce 0x2760e081cd02a6) (w 0x2bfa0f6c36d03d9 0x9960a981570872 0x17bc229805300e5 0x1bf43ad80b71d46))) (q (q (w 0x280c37089950d5a 0x8b455982c108fe 0xc4485879b0cca 0x30d41108a05013e) (w 0x240c46685b51d0e 0x1fc03081151066 0x4bc43e80a91d9a 0xa5c141803d0cce)) (q (w 0x3dd402583af1212 0x18c454d814080a7 0x3c2448789010f36 0x21541b783651656) (w 0x265437e88651382 0x232c48182dd0582 0x3b3403f81151066 0x8b4141812f10fa)))) (q (q (q (w 0x12c1d7805301e2 0x199c03080a91eea 0x11542f04073807a 0x242c05bc5d30576) (w 0x14c18f801500e6 0xf433389051d0e 0x3dd40258909051e 0x18400480b280a7)) (q (w 0x24247ba804b052e 0x3d144e0407380a6 0x265478786fd09f2 0x56416e82c11cc6) (w 0xc4014890b013a 0x30d4110833f140a 0x7b442a80730656 0xa0c14b80531a2a))) (q (q (w 0x2f4097887d0096 0x24247438f75062a 0x45401e8667119a 0x2a4766807f00c2) (w 0x18432c81148097 0x361c7ba804b00fe 0x3b3416e8d150096 0x3dd403081150152)) (q (w 0x2fc05d855e80a7 0x2404080853d033e 0x7447cc88550f36 0x14c0e08323039a) (w 0x23344828e871eea 0x2a4766803d0cce 0x13340aa40739a2a 0x11c5a8862d0062))))) (q (q (q (q (w 0x3dfc2ec8625106a 0x17543428683149e 0x21543cd89010a7a 0xc8c0e681d11f32) (w 0x24247438f750382 0xf433388cd120a 0x345402580a91d9a 0x57c14189de8177)) (q (w 0x14a05ec3b30762 0x2ba029c0730176 0xb4c05e40738e5e 0x281426480731cae) (w 0x23344828f750d0a 0x12c03f8061022a 0x14c48585d31a2a 0x3a1c484803d0cce))) (q (q (w 0x240429e8bb680e7 0x242c03983231f32 0x199c4848e8700a6 0x18412880a9007a) (w 0x1ce0bf83b280a7 0x243c07584ff1891 0xd8c1b7815302b6 0x1cc41a80291d0e)) (q (w 0x199c0548ecd18b2 0x24240258953007a 0x3dd402981790362 0x108c19d801e815f) (w 0x11ac05c854d0a9e 0x299435589f70586 0x1bf43808703132a 0xd8443e401f88fa)))) (q (q (q (w 0xf6c1b180af0177 0x232c4818901003e 0x5e43f38033027e 0x27c3cd82db0766) (w 0x254c62c8073106a 0x1fc03081151212 0x14c0548ecd0096 0x7e01e86671eea)) (q (w 0x3ac5a885390d05 0x2334482815302b6 0x3dd40bc803d0cce 0x361c16040af9d0e) (w 0xd8c54986fd132a 0xecc0d8801f015e 0x27c3cd82db0052 0x1fc62c8073106a))) (q (q (w 0x3dd4484804b12a6 0x45401e866700a6 0x7e0548ecd00c2 0x8b40ee81790fcd) (w 0x20d404f879b003e 0xf43338c5900e6 0x12c4a980a91d9a 0x7e7ba890900a6)) (q (w 0x7644808e0b0fcd 0x2ea039c8cd0272 0x1bf41ed836306da 0xcc16d82c1132a) (w 0x295c55581b30506 0x1cc03f83b30762 0x12c029801f10aa 0x199c7ba80a91d9a)))))) (q (q (q (q (q (w 0x7e0308115007a 0x173c2e985ef1215 0x3a1c234843d0b92 0xce01e86671212) (w 0x243a025cc59037d 0xa5c64e40538c62 0x2a44828cb68153 0x3dd401e86671212)) (q (w 0x2ee433854c815f 0x38dc012851d0b9e 0x30d4502890b0912 0x3a1c1d880af0656) (w 0xb6c66489010382 0x31640de81f51d9a 0x20d43a8879b022a 0x7c65689090152))) (q (q (w 0xf433380611eea 0x136426f88ec815f 0x189c01783f7121e 0x136c1a481590c52) (w 0x3ac0828c48805f 0x1a0a017c901005e 0x1140ac80eb0076 0x199c743802f1726)) (q (w 0x242a017c4db007a 0xa0454985d31cd6 0x241474383630722 0x45416d803d0cce) (w 0x24247ba828f00c2 0x1167ce82c08077 0x3bb2078c6fd132a 0x27dc2a5854f090e)))) (q (q (q (w 0x18c448382e10dc2 0xd941e2890f0d32 0xf6c1ec8ac91d46 0x232c48185b501e2) (w 0x4163cd82db1066 0xe8c082803b005d 0x24040e081790fce 0x6f40fa8ecd1992)) (q (w 0x1d443cd811518b2 0xa3c1418cad106a 0x2a402580af075e 0x18400f8f751212) (w 0x3dfa017c03d0cce 0xafa01dc38b0706 0x18fc11e89071e62 0x1904476803b06c2))) (q (q (w 0xa3c1d7802f10fa 0x3b3416d80af0506 0x33243cd81f51202 0x20d462c8751037a) (w 0xf43338cad0096 0x2a400f8061022a 0x2cca017cf751212 0x242c2e985c51ac2)) (q (w 0x7641bf84e51b3e 0x1f9c476890f1d9a 0x2e5c3208635004e 0x18408a8e871b12) (w 0x241c4d3802f10aa 0x242414780a90c7e 0xf433389051eea 0xd8412a8a568077))))) (q (q (q (q (w 0xebc0df404b8766 0x2334099803b0096 0x2a400f803d0cce 0x3b3201dcf751212) (w 0x242c2e781c10cf6 0x171c0de8027121e 0x269c48386351596 0x7c03081150c7e)) (q (w 0x20d409b802f10aa 0x199c743803b185e 0x3dd448480a9007a 0xdb46298864804f) (w 0xc3201dc3cf00e6 0x12e1f083e303f2 0x2b7c01d81170249 0x242c0258ecd00e6))) (q (q (w 0x30d41188235140a 0xec4617872b062a 0x18408a89091d0e 0x21f401788551eea) (w 0xee01e8667004e 0x2812057c0c90765 0x3682082cbb71d82 0x242c7b58bdf0b9e)) (q (w 0x2404169879b020a 0x3a1c4f283e103f2 0x70400f80611212 0xbc42a890f06ea) (w 0xf4333802710fa 0x181c305884c824b 0x4ce5778a04825f 0x2b7c1a9890b0dda)))) (q (q (q (w 0x13940928ecd025e 0x18f41ba88ed022e 0x6f431881c1121e 0x18408a89091d0e) (w 0x21f40178855003e 0x49601e8667004e 0x4de43286db0959 0x174c3428de30b89)) (q (w 0x1a120a0c0a90273 0x24240548e871bc6 0x67e48485c51eea 0x38f20d9c1c10379) (w 0xafc3cd89950eb6 0x12c48082d30602 0x4dc76689e507c2 0x242c0cf85cf0366))) (q (q (w 0x269c48382450282 0x18408a8e87024a 0x21f40178855003e 0xec1478283004e) (w 0x3dd4484803d0cce 0x182c5158860824b 0x67e4328adf0dfa 0xf8c18081af015d)) (q (w 0x67c76683e10096 0x18408a8e871216 0x9c43e802f10aa 0x23b4085803b051e) (w 0x24240548125026a 0x12e01e86671eea 0x29cc2c58d0b13d1 0x50461a89a7172e)))))))) (q (q (q (q (q (q (q (w 0x12c2e98685140a 0x23344828e871202 0x242401e8667004e 0x162c3c5404b9eea) (w 0x174c0a08c0b134e 0x4bc0298906815f 0x199c09b8adf048a 0x4bc5c68ecc825f)) (q (w 0x3a1c02580af1216 0x18408a88cd120a 0x9c43e802f10aa 0x23b4085803b0506) (w 0x24240548125026a 0x9e01e86671eea 0x199c7ba80731d99 0xee0178855007a))) (q (q (w 0x6fa025c1c107c6 0x12c013817f15ee 0x3b62013cf75003e 0x9c1b18ecd0076) (w 0x242c7438061022a 0x13c2025c03d0cce 0x11dc2d08f7f1ac2 0x39a414089a70576)) (q (w 0x1ce05485d30282 0x172424682830089 0x35842f785cf1816 0xb74466890508de) (w 0x1bf44ca804b1202 0x242c4e08701151a 0x3a1c48480a900e6 0x3b3401e86671eea)))) (q (q (q (w 0xd8c03081150076 0x16042354045804e 0x3e747cf847f18d2 0x241c5e981fb0f36) (w 0x242c46689050c62 0x173c6678906815f 0x243c1ce82810c7e 0x265402280ae824b)) (q (w 0x2a3409286fd14ca 0x24041b189c10e02 0x1cc48582dd0096 0x18408a8ecd0076) (w 0xf4333802f004e 0xee7ba8e871212 0x2e4c1ca901f121d 0xd8c0178619068a))) (q (q (w 0x1e6c23e81c1004e 0xec0fe890103f2 0x2ea017c03d0cce 0x242c2e7851d05be) (w 0xbc50286810d06 0x7e4480879b08fa 0x199c48481c103fa 0xec0308115007a)) (q (w 0x29cc24c402f9d0e 0xae434180cd0556 0xd147b5802b0bb2 0x10a452b82cb1cd2) (w 0xbc0de81bb07ca 0x7c03088cd051e 0xa6401389090152 0xf433389050076))))) (q (q (q (q (w 0x9a015ce871eea 0x2cf2013c02b0292 0x3dfa015c1cf19a2 0xc42017c3850702) (w 0xc540a5403b8b2a 0x10a40e080990326 0x34540308115120a 0x24247ba828f004e)) (q (w 0x332022c03d0cce 0x141c2ae84390572 0x64c1558a150a7a 0x147401580991202) (w 0x2a941c7868302be 0xcf41658e69068a 0xbc43e8111008a 0x2414742893710aa))) (q (q (w 0x45401e8667119a 0x9c68a801f00c2 0x3dd414782971d0e 0x444028401f9212) (w 0x9c68a8061022a 0x7041f082d30506 0x3282022c01f07c6 0x3ef4064890b063e)) (q (w 0x26540af875b0766 0x18f416089df120e 0x1e6c2578901010e 0x11442a820b041e) (w 0x18408a89051212 0xb4c14180271a2a 0x7c1f181c107c2 0x199c43e8e871eea)))) (q (q (q (w 0x18cc2574045807a 0x9c03081150602 0x7041f082d30506 0x114487801f07c6) (w 0x2152025c03d0cce 0x82c28e89011f9e 0x3dfc186862b0422 0x243c142890b0096)) (q (w 0xf4333887d008a 0x9c68a8061022a 0xf8c1f08909051e 0x1167438f75003e) (w 0x1e6c82181130189 0x2404107821110aa 0xb4c0e0804502c6 0xa0c00f83e107c6))) (q (q (w 0x18408a803d0cce 0x242a00fc0271a2a 0x17242e785d31686 0xf433389091b1a) (w 0x3dd4743801f004e 0xf8c2ea802e808b 0x1d92017c2090a7a 0x1f9c02281c51372)) (q (w 0xed40af803d0cce 0x34540438f75003e 0x1160308115004e 0x8240178ee707c5) (w 0xb4c0648901008a 0xec403081151212 0x3dd4743801f185e 0xbe01e86670f36)))))) (q (q (q (q (q (w 0x23b2022c01f0291 0x1cd40158b2d0c66 0x1e5c71b89690a3a 0x215443e872b0222) (w 0x82c6ce87e71202 0xbc0e08acd0422 0x57c02283e107c6 0x3dd400f83b1076a)) (q (w 0xf433389051d0e 0x32a00fc0271a2a 0x1cac61a802b940a 0xcaa017c3b1185e) (w 0x2b7a015cc350056 0x130c62440458222 0x5646d28153041a 0x242c187804510aa))) (q (q (w 0x24247438a050d06 0x18408a803d0cce 0x3b340138d15013a 0x3c3c4d2404b803e) (w 0x26d410686331202 0x21540ac815309b6 0x454485830f008a 0xf4333887d00c2)) (q (w 0x3b340138d15013a 0x12c05b8045803e 0xc7c0768f5b04f6 0x241418a802b15ee) (w 0xbc01e866710fa 0x3a1c4848061003e 0x1ec47ba402b9eea 0x9c68a8061022a)))) (q (q (q (w 0x14f4480404b85a6 0x12c028c3231f32 0x242474385d30d0a 0x7c013803d0cce) (w 0x1ce0c687328097 0xb1a04ec0510f61 0xf6412e86fd069e 0x1a5418b8229078a)) (q (w 0x199c04e8e86815f 0x9c68a8115007a 0x7c7ba806105a6 0x21542e88900813b) (w 0x6245ff81cd1f32 0x24147ba83a31d0a 0x4544198903119a 0x3b340138d1500c2))) (q (q (w 0x57c01e8667003e 0x35c0578044816f 0x60c6b980eb017a 0x1a0c05b87e71f62) (w 0xc2c130827b013a 0x12c48580cb061e 0x240c01583b302be 0x345408a88331196)) (q (w 0x199c43e8ecd004e 0xa5c14182d3007a 0x18400f802f051e 0xae4848f751d0e) (w 0x37ac54c82cb1f8d 0xa3c01e86670056 0x3a1c030801f005e 0x11ca015c9091eea))))) (q (q (q (q (w 0x2cda017c8550132 0x182412280991b7e 0x18cc4768f0f06ae 0x242466c890b05ba) (w 0x7c76680271a2a 0x18408a82450056 0x3a1c01e866710fa 0xb0c1e981aa808b)) (q (w 0x16143a786a10d8a 0x9141ab83550c12 0x2763198f0e8097 0x1142c980990096) (w 0x7c76680271a2a 0x199c43e8061022a 0x27468a4045807a 0x12e01e8667004e))) (q (q (w 0x199c4808f991aa9 0x34540308115007a 0x1bcc34f801f004e 0x40da04ec04b008a) (w 0x58404e40af83a2 0x1e6c74388cd120a 0x1bcc34f804b015e 0x345400f8ecd008a)) (q (w 0x199c0308115004e 0x7346aa409d807a 0x1a7c025809d10aa 0x9c68a80450de6) (w 0x18408a801f1d9a 0x1846aa8114808b 0x242a025c0271a2a 0x1a142fd85cf1a1a)))) (q (q (q (w 0x12c7cc80511202 0x1bc43798a8d0d3e 0x24144848e8706aa 0x9140158027119a) (w 0x3b341b78061022a 0xf4333887d003e 0x3e64040879a8097 0x206466890503a2)) (q (w 0xb6c0438a1914c1 0x233448281610f36 0x21c50c8a92813b 0x165410240af85b6) (w 0x113c75e40b78b26 0x3b1434e84eb09ce 0x242c16e8af515a2 0x240c04e89011c96))) (q (q (w 0x2bc3cd88331196 0x20405b824506de 0x243c025811110aa 0x3dd42bf89a7008a) (w 0x18408a89091d0e 0x7c76680271a2a 0xac01e866710fa 0x12e16e9040808b)) (q (w 0x3a1c025836f00a5 0x3e647668061022a 0xf4333801f004e 0x11ec01e8667120e) (w 0xf4333887d008a 0xa0c31e84ae8097 0x37438f87650066 0x3a1c0b0879b010e))))))) (q (q (q (q (q (q (w 0x232c48188cd120a 0xb740138d151066 0x18408a801f1d9a 0x12c4808045120e) (w 0x3454017803d0cce 0x3b3416e887d004e 0x199c0308115003e 0x58442a402f807a)) (q (w 0x26423f84730f36 0x23344828e87005e 0x3b3416e80271a2a 0x21f40308115003e) (w 0xf4333804b1202 0x215471f879a805f 0x3a1c0e681d100a2 0x9c68a88cd120a))) (q (q (w 0x12c480801f1d9a 0x452019c03d0cce 0x9c68a80610132 0xbe019802e808b) (w 0x3a1c0178b831215 0x199c46689051212 0x1e6a015c02b007a 0x18d4015402f82c2)) (q (w 0x12e3b285f08067 0xb7404c847b01ba 0x2063b9802a80a7 0x20456582970271) (w 0x2064848f751d0e 0x74404380dd1fd1 0x584483879b0b2a 0x240c46689050c7e)))) (q (q (q (w 0x9c68a88331196 0xac7438033121e 0x199c040890b05ba 0x45400f8ecd007a) (w 0x1654029409d80c2 0x24047cc863f120e 0x20cc4658903013a 0xcc48780271a2a)) (q (w 0x199c040890b0056 0x45400f8ecd007a 0xb4c05b403380c2 0x398c1bf84e50ca6) (w 0x18fc141890f120e 0x1afc4c382570c6a 0x199c4848e870356 0xac0308115007a))) (q (q (w 0x34540198855039a 0x7e00f8ecd004e 0x7a015c6410055 0x11401588ed0226) (w 0xf4333803310aa 0x35200fc0271a2a 0x409c55b40278416 0xbb43eb402b823e)) (q (w 0x23bc63787c48067 0x129a01ec917101a 0x118a022c417039e 0x36a43e2880d039a) (w 0x2b741038e7480a7 0x14e462d4061980e 0x35545388dd08103 0x2be7508914813b))))) (q (q (q (q (w 0x2ff405dcc6d1235 0x31614985c6817b 0x2502064c1f507cd 0x11aa065c8a10cc6) (w 0x2243c740d788fe 0x9d4552823a81d7 0x16442e0842a81db 0x2d2c12985a5185a)) (q (w 0x49608b84d48227 0x6346c6412f89c2 0x4d61d883b51c6e 0x268209bc2350e55) (w 0x314c4e0413989be 0x52628e8ea68283 0x3faa0a5c2f90bfd 0x1e0a0b1c2db010e))) (q (q (w 0x6120c9c2e715b2 0x61640588b30646 0x1e4a0cfc57b1bcd 0x3e443ef8803038a) (w 0x6ce8088fda835f 0x3e64102c66b1f2d 0x29dc2a281b3172e 0x1f2c0b087a2841b)) (q (w 0x204c0e681d1045b 0x236c4938a77172e 0x7640ee822c84a3 0x236c45e82510fde) (w 0x8b61068ec3124e 0x7640ee802f2041 0x22cc48288cd0fce 0x35ec1788b9e805f)))) (q (q (q (w 0x379c810879b091a 0x188c3108a0f0566 0xecc1d881cd03a2 0x14f4342880b0d06) (w 0x2414459802f172e 0x3b0c116866b119a 0xe8c0e08909041a 0xbdc67b402f94ee)) (q (w 0xecc0348b270852 0xbc1d883e51496 0xbe4a48a770382 0x3dba106c53d1611) (w 0x15e4581422d8c6a 0x94e5258d0a84a3 0x370a12ac4051f95 0x10342df42338466))) (q (q (w 0x9762b8826a84af 0x1e2130c2350595 0x7440b14079886a 0x9ae20385b682c7) (w 0xa320c9c47f0325 0x103412a41ff83fe 0x95e200825684ab 0x64a135c40b04d5)) (q (w 0x7dc232419383a2 0x134c782864e84db 0xe4c1c6800a84f7 0x105c044802a84ff) (w 0xa360948ce08503 0xcd425e80d90dd5 0xdd455c814306a6 0x1bd435984e5022e)))))) (q (q (q (q (q (w 0xa5e515876f0e5a 0xaae48486371271 0xaac3358637120d 0x139414b84d5082e) (w 0xbc301862f128e 0x24241d189490ce6 0xaae7978f3b022e 0x408215ac66b0ec1)) (q (w 0xad452b42ab8556 0x3d434142bb82fe 0x266430c80f5982a 0x242433587ef0a4a) (w 0x3cec1b78949005e 0x2422163c9471e5e 0x284a07ac94901ea 0xf042968531090e))) (q (q (w 0x26644ce823b078a 0x3d430c86231436 0x232c48187e70f36 0xdbc16389051066) (w 0x7d47618eb909be 0x340538c9b1992 0xbc79183b30576 0x3cec1558b97099e)) (q (w 0xa4431789471e5e 0x3d648489490512 0x48c62c81290569 0xec4155829101ea) (w 0xb6c0788ac881eb 0xbc26f82c70f36 0x3cbc79d8b97099e 0xaec3a8800d022a)))) (q (q (q (w 0xaac07a83b30302 0x2a0413640f1928e 0x3b0c040868516a2 0x3cbc1e78a9701e2) (w 0x1d440068d7b045e 0x3d41d981810576 0x25244848ce90556 0x3ae40fa83e481e3)) (q (w 0x35ec52582b301e2 0xa0c07a82ab1292 0x3d41588d7a81e3 0xaae11a8d7a84db) (w 0x3d4155826d01e1 0xfe430b40f18762 0x2e6c26940f5982a 0x3c60788a7684db))) (q (q (w 0x914155c5951b6d 0x188c17b8f64858f 0xf9415884291af6 0x242453b83b11496) (w 0x15bc72f42cb9292 0x2662168c3b30d06 0x2e3c65142e189be 0xa5c3bc84d50d8a)) (q (w 0x251c81084e5161a 0x195c48486031e76 0x413c466430b899e 0xd8c49b830a861f) (w 0x67c6bd82ef07c2 0xbc79786850566 0xec41d180f10ce6 0x188c30c83b302be))))) (q (q (q (q (w 0x252416886370c3e 0x3c54055430b9212 0x266476140ab831a 0x2ac1088d29128e) (w 0xd8c49b8275059e 0x35ec11d82ef07c2 0x292c0788673005e 0x188c30c83b100d2)) (q (w 0x147448482d10c3e 0x25241d9830b0596 0x22346e58e8c8157 0x83c76182e11032) (w 0xa241cf8363022a 0x1474055822f1486 0x188c30f86370616 0xecc0af82d10c32))) (q (q (w 0xbc79789090762 0x29dc165894901e2 0x251c31789088157 0xc2e56b87fe8597) (w 0xf5c212833104b9 0x261c37e864d0c9e 0x25a410b82d505ba 0x288c53f8c850d7e)) (q (w 0x97608f80991aaa 0x2122189c11f2051 0x1c941e080550046 0xf5c55b8b8f1baa) (w 0x8e38286c50dea 0xcc415382630799 0x25a437e83d707b6 0x47c7528fd5171e)))) (q (q (q (w 0x19cc01782a7930a 0xdbc53b83a31292 0x345c16580ab1d72 0x20fc7978f3b01e2) (w 0x146a18bc66b124a 0xc6c293843f0952 0x8a413d86e70f02 0xf041e282630d96)) (q (w 0x1de437e83d707b6 0x3f544b4872d0e62 0x59454180231d4a 0x20fc49288d9062e) (w 0xbc48486030cd6 0x3ae41b78a770746 0x345c08f82cb0156 0xc5e7978f3b01e2))) (q (q (w 0x135c20b825d0495 0x187418d800101ce 0x1dac37386d309ba 0x1a6436586c704f6) (w 0x25a437e83db04c6 0x3f545c783c1078a 0x20cc08f81851d4a 0x1de439681891206)) (q (w 0x61b788cb0046 0x40af83b314ed 0x19cc01789090c06 0x3cec53b83a31292) (w 0xb2c0558eb91e5e 0xa9c18b80f11a2e 0xe8c4a48673005e 0x2ac75c836f14ee))))))))) (q (q (q (q (q (q (q (q (w 0x3cec0788d170596 0xc5c48188331e5e 0x31dc10084288003 0x431c801c8047) (w 0x1562017c9091e5e 0x328c53e40ab8412 0x202440c88151022 0x6165258a5081e3)) (q (w 0x2832125c63b003d 0x19bc452425d8ce6 0x9ee317801e84c7 0xa9e20b869b18cd) (w 0x226a04ec4170139 0x2efc3e242cb9d6a 0x38dc3eb43179f02 0xb366d582cc863b))) (q (q (w 0xcae3e1811110f9 0x19843e98111111d 0x82c026432b8656 0x462026c15902ae) (w 0x18c0c341578516 0xbec7d180ba8517 0xcbc42440bb87c2 0xcee80c88c28663)) (q (w 0x21ca1a4c30b1031 0xdbc4a6434f86ba 0x266a1adc889117e 0x391445f435d86fe) (w 0x22d445d88c30f76 0xdee1ba8cd486c3 0xe062348c8918d9 0x20521c1c3151af5)))) (q (q (q (w 0x31ec54e43858132 0xca1c3cc75048a 0x18e400f403385e6 0x9148048a9c85e7) (w 0x7546ff8d168713 0xc3c53b81c10366 0xe2479d41b39d72 0x29dc00f802f064a)) (q (w 0x17140cf85cc864b 0xe266cc8356833f 0xe2e442811f1021 0xe3e261859717b5) (w 0x134c44281170f91 0x7743ce43919712 0xe5673787e9116a 0xe662a48a3f09a1))) (q (q (w 0x5521cec47b1149 0x16121e6c04303e6 0x2e2c5dd43d396f6 0x79c6f282ca87bb) (w 0x24ea165cf071ef2 0x105c1c543f79a42 0x33321c5c4d309a2 0x9ec0954407931a)) (q (w 0x153c23a852a8257 0xbc465244118a96 0x365468b441d85d6 0x124c0304423900e) (w 0xc8448440619c9e 0x108e0178423083a 0xec4213c321003d 0x271c6ca841d0857))))) (q (q (q (q (w 0xe8c40382bd0846 0x108e1a0802e883b 0x2c1c246849704d5 0x2c12135cadd1aa2) (w 0x10b629e8f49163a 0xd241ba8b6f0f5d 0x10e640c87ff06c6 0xc42220c59512ad)) (q (w 0x1e82224c417023e 0x3482229c78f1a42 0x7a22cc08b05be 0xdbc157446399d2) (w 0x11ce19280c288cb 0x56e0ad834302a9 0x59e0b281670fb9 0xd0e45788b91429))) (q (q (w 0x14f43f587e31429 0x228c0b3889888eb 0x17e02f80d282cf 0x7a23bc315005d) (w 0x2d7c11944878c06 0x7443c742338ba6 0x7443cd449390ea 0x3a6443e44959166)) (q (w 0x11742f588de8933 0xed2250c5cf08de 0x328c7e644a39e2a 0x6b2253c8151032) (w 0xebc01744af945e 0x206427287ae8983 0x1ea40b0891e899b 0x7640ee81e10fa2)))) (q (q (q (w 0x1732267c93311ce 0xa4c269c3f907ea 0x10a2277d04b09b3 0x13ce1d983b50642) (w 0xba27cc11b1bbd 0x394a27fc9090642 0x7843dd45018a7e 0x1fa2283c7ad0f8a)) (q (w 0x3a94406450b83b2 0x8e4360451b90fe 0x8e6819847d0112 0x2c22293c9e9117d) (w 0x48c5fc452b980e 0x3c8c7088df51936 0x158456588c48a63 0x2cdc33082830cca))) (q (q (w 0x1a8457e82c50586 0x14de122871f0e32 0x318472b85e10611 0x10f445f846f0bae) (w 0x14dc23680d708d6 0x3ae420b80b5057a 0x18ec43a45378f26 0x45431c88b10a6e)) (q (w 0x1fc053809f1166 0xe2229bc6371176 0x145c1db8315196a 0x18ec43a811f02be) (w 0xc14343899162 0xa8434886930d9e 0xd54161832f04d2 0x1b0450386df06ae)))))) (q (q (q (q (q (w 0xa0c1c481ad0d7e 0x22dc2da860300fe 0x200c08f866f104e 0x21d412288b10a6e) (w 0x9a631b88bb0c76 0xd540d6832f0aa1 0x1b743708a070d3e 0x9a412282c50dde)) (q (w 0x19bc31d8875023e 0x22b4301807f1e0e 0x22cc29b88030036 0x45431b88bb1162) (w 0xe2628c8da284d3 0x319c236847919e2 0x18ec43a811f16ce 0x9a40508793196a))) (q (q (w 0x209c45b807f1162 0x200c31b88bb0036 0x6e31c88b30a6e 0x149a134c9d317e9) (w 0x3e1a23cc5930b2a 0x173228cc5d3174a 0x2052293c5c5137e 0x14de45f87a503a2)) (q (w 0x27a2249c4930ffd 0x4a40db4551980a 0xf243f64553813e 0x125440543c99282) (w 0x1e940438814892b 0x1f440e688188aaf 0x13944c489c08abf 0x71c3f5456986fe)))) (q (q (q (w 0x3f922bcc8b9101e 0x15f43f181610cc2 0xf3c7c88fb50af2 0x16361e783230faa) (w 0x6da2ccc2311601 0x227a0bbc1770136 0x305c4d3459d9472 0x2b3c17b8c91059a)) (q (w 0x26cc63442cd8526 0x168e2ca878c8b43 0x21fc3e28db7123d 0x9ae103826a8b4b) (w 0x12ae37487070955 0x10b424180770d11 0x14f42ad8add091a 0x16a626f8c7e8907))) (q (q (w 0x4443cb837516d5 0x16be0e28df88b5b 0x51e16f8a53028d 0x16de2ac8b411615) (w 0x1352276c4ed0ab5 0x10622dec41709be 0x106613784250c92 0x1c322dfc44f1379)) (q (w 0xd5201bc0370062 0x139409245c786ea 0x17561498908824b 0x158a064c2f70191) (w 0x17cc13b4563841e 0x17862638f5e8baf 0x35a2f3c1cb2065 0x281c7a940d78b42))))) (q (q (q (q (w 0xee616186dd0772 0x14322d0c53d0ab1 0x17ae2e98771163e 0x291a2f7c637003d) (w 0x15222fcc51f0a42 0x37fc165460396c6 0x1f147bb81c10f7e 0x1352165c3cf0a0e)) (q (w 0x1cd40ce45078a8e 0x29c7f9419d8eb6 0x130464f45478362 0x183c67944c19b2a) (w 0x29d420b902a8c0b 0x2f5469286050226 0xc547588a4b205e 0xf940e08639003a))) (q (q (w 0x44e26383e106c6 0x2e2c26a86371945 0x1ffc27283530de6 0xd475881131032) (w 0xecc7f8831513a6 0x7041b1807f0982 0x327c1488d9507ca 0x292c081902f003a)) (q (w 0x18e4263865707c2 0x61431182d08227 0x292c0768275075e 0xb3c2a3811281db) (w 0x40c64f829101da 0x40c49b83e507c2 0x1942081c3e10ce6 0x3f5435f8581130e)))) (q (q (q (w 0x186440381a516f2 0xb4403f81b111ae 0x3b41d782cf0c6e 0x239c1f281c106c6) (w 0x18bc00680131a4e 0x24dc3df8117002e 0x21e400e83e10ce6 0x44e0af84c70206)) (q (w 0xec465c8c170fad 0x105c23e8726834b 0xa6466f88d112e2 0xc545ea880703fa) (w 0x18dc1d9807f11ae 0x6940768113059e 0x24dc3df8d27022e 0xf841b18a4b0ce6))) (q (q (w 0x4c00683e50382 0x131c00e8879002e 0x201a076c1030c5e 0x7d40af83151d4a) (w 0xa241d08ff10762 0x21e40e08363045e 0x40c31780ed098e 0x131c00e83e107ca)) (q (w 0x188c67a40ed9496 0xbbc1748185182e 0x3402076c0ed05ee 0x1a0c6088ac11bc6) (w 0x18c6ac8b0e8207 0x44e14983b11822 0x96438681b10945 0x40c4d381130446))))))) (q (q (q (q (q (q (w 0x6341d88c2f09b2 0x1a0c6798c110526 0xbbc0c28cf701da 0x3514211410385ee) (w 0x40e17781850206 0xf8426385d51dcd 0x4da081c0ed0206 0x131c07681030512)) (q (w 0x4dc147890881db 0x187c6ad4103898e 0x44e26389e30562 0x345c4a385ad1ddd) (w 0x4de30f90211e76 0x131c09b862f17b9 0x4341d8831502be 0x4de0818113076a))) (q (q (w 0xf8c1f2824f1621 0x356a0d2c235098e 0x131c3428e411f72 0x36340674223845e) (w 0x844111818d026e 0x44c1da83b1034a 0x13ea067c10301da 0x158c50a8b51086a)) (q (w 0x60c78a8013027a 0x285c214853d185e 0x292c263820f09e6 0x4de0408103046a) (w 0x33c14283a118a1 0x1e2067c4c7026e 0x1e64e98a150252 0xfd409bc5cb0575)))) (q (q (q (w 0x1e60bf8079001a 0x158c59f800d026d 0x184403c855d13de 0x69415b83b10d02) (w 0xf9467384f30852 0x33c0fe8299142e 0x40c11a8a4b0102 0x10045b889d280f3)) (q (w 0x29cc31085090a86 0xadc54083b10d02 0x339c2798429072e 0xa6450b83e307ca) (w 0x40c11a8a4b03ea 0x3a9440c408180f2 0x33e28d82e1111a 0x20643d481d3123d))) (q (q (w 0x193c4bc8724826f 0x60e0e984df0f1e 0x1c9408f8087095d 0x60e0c1887f0f3a) (w 0x20344d784df136d 0x186406781370306 0x14741d88681062a 0xd8c1cb82b702be)) (q (w 0x13cc6108a170852 0x741f183e512de 0x1e408182351496 0x20407684c7022a) (w 0x60e59881a8826f 0x26bc3bc8ea50d8a 0x14744ce864f1b02 0x33e28d80cf09be))))) (q (q (q (q (w 0xc541d8828f005d 0x1e4076801d019e 0x4dc10581c10102 0x33e263839706c6) (w 0x1e7440680871909 0x1a1428e82e110fe 0xed41d982b3062a 0x1e400e80cf02be)) (q (w 0x70404080ed022a 0x131c1b181370416 0x93e7528182819f 0x36b43c48bdf1029) (w 0x137c39f86c5049e 0xed40af851b1d4e 0x278c2e7851d062a 0x1a0434187b505a2))) (q (q (w 0x40c00e80cf0c32 0x3b4263811500f2 0x4dc10581c10102 0x18dc6e540cf86c6) (w 0x6ac35f8a071baa 0x20643d4811f010e 0xd8c1cb80cf111a 0x131c08a8103003a)) (q (w 0x82c0e0808101da 0x357448f40cf826e 0x2ec083424f8f52 0x3a9c3ce89191236) (w 0x2ee4b48735049e 0x131c05d8b8f0305 0x16ec7e040bb822a 0x137c0ce8bdf132a)))) (q (q (q (w 0x205440688191026 0x18442e580bb0f12 0x33a40af851d1b1a 0xadc1da86850d02) (w 0xf8462882d30562 0x80410580cf1486 0x45404081370382 0x40c07684c7003a)) (q (w 0xdd479d408180f2 0x251c76182e12042 0x18442a184570b96 0x14740c686190c42) (w 0xadc111868119d2 0x741f08c5105f6 0x70403c80ed098e 0x44c1d883b5034a))) (q (q (w 0xe7a03cc1030102 0x1e411782350c5e 0x1e626381030102 0x246c48b80bd08b1) (w 0xf82040c87f0f3a 0x131c3958ee71ed6 0x33e2638a308177 0x40e7318aa11689)) (q (w 0x1ea47f682ab0f41 0x41e2ab80870f0a 0x372c12283750f91 0x40e0838a850206) (w 0x205440c82c71021 0x3752089c7af0ffe 0xf841228a0706c6 0x6ac1698cb30d7e)))))) (q (q (q (q (q (w 0x131c08981070206 0x41e30c82708207 0x261c546864b0bda 0x165416f86bf0d82) (w 0x1e3c44488850356 0x40c6928b31111a 0x7f408a86570226 0x3b400e80cf0382)) (q (w 0x31ca067c4c704f6 0x9ec00e8d251662 0x4de26380ed0382 0x1afc1418a071ea9) (w 0x60e12281ab1d2a 0xcb4650418d98be 0x35ec1d885fb140a 0x21c1ba8bd5062a))) (q (q (w 0x24fc3d088d70f92 0x1e45258137031a 0x4540e080cf04f6 0x131c0fe865701da) (w 0x2e2c65184d4826f 0x139412283550de6 0x1ffc75d88110872 0x45432b81370f5e)) (q (w 0x1e4076801d03fa 0x4de06784c704f6 0x4dc1f182611621 0x9ec07684c7019e) (w 0xcf41688642819f 0x8441f18b11068a 0x33e13d84c7019e 0xd1419e82d1003d)))) (q (q (q (w 0x131c1f18b11026f 0xc84168418d84f6 0x1ec408a41a58c46 0xf46e790028447) (w 0x38dc28e80991bc2 0x195c08a81130446 0xf841698f6b03f2 0x34ac263801d026e)) (q (w 0x33c13d818d0382 0x16542d2403d81da 0x247c62b89171236 0x88e3078642826f) (w 0xf841b180991689 0x131c08981030602 0x40c4d288888207 0x6340e08d2b062a))) (q (q (w 0x4dc03c803d030a 0x4540898657019e 0x131c00e827b01da 0x28a44d28eb6807b) (w 0x44c01e83b302be 0x6340e08d2b0cae 0x33c0768115026e 0xf6263801d04f6)) (q (w 0x40e3e681171111 0x1f443c28fbd0f91 0x22147de878e8227 0x40c0898117111a) (w 0x2ae40838b568207 0x44c442893f1966 0x40c5a68eb7082e 0x1ce439b8a8d130e))))) (q (q (q (q (w 0xf40fc80bd0a9e 0x131c00e8115026e 0x9ec0c681c11a56 0x153a01ec0ed019e) (w 0x1e140e081039742 0x4543e4865703f2 0x33c13d8d2b031a 0x11f407684c7003a)) (q (w 0x131c32b81f90f0a 0x11f40814107831a 0x41c08b88850f1e 0x9ec69581150382) (w 0x7e4076801d019e 0x40e0c684c70cae 0x740818af110fd 0x1bca081c0cf098e))) (q (q (w 0x44e1aa810787ba 0x245c43f87c506ea 0x34ac08a891f18ae 0x131c00e80cf04f6) (w 0x2d12127c10301da 0x2641ba81050706 0x96608a8811127e 0x3fdc1aa83751d75)) (q (w 0x135439686c50dea 0x1e412c8245082e 0x63401e81150382 0x74067827b1a56) (w 0x93c08180ed098e 0xd5460084ba84b3 0x1cb439486f513fa 0x986122841709aa)))) (q (q (q (w 0x33c13d8d2b022a 0x40c07684c7003a 0x63412c81f9049e 0x35ec40e873e84e3) (w 0xdd423e81050a9e 0x7e4138893f0f42 0xf40e0807904b2 0x33c13d8d2b031a)) (q (w 0xf6127810301da 0x93c08181f904c1 0x63408a803d0f92 0x74067827b1a56) (w 0x60a082c0ed098e 0x1f2408287af0132 0x63408a81c1007a 0x1ffa01ec10301da))) (q (q (w 0x746958115008a 0x9ec067824f01da 0x131c01e88850f6e 0x105c23e8b4c820b) (w 0x4140fc878f0307 0x40c127803d110a 0x33c695818d0382 0x17bc263827b003a)) (q (w 0x33e2e18134807b 0x33e0678ea90d09 0x40e5918e1f0a95 0x33e2e980cf0b89) (w 0xc340d2858f1212 0x31c139818504b6 0x83c1f084c70ce6 0x27b41f181f50416)))))))) (q (q (q (w 0x41601e80ed00f2 0x28cc217838f0099 0x17cc2c883f31e2a 0xebc71b833f004a) (w 0x69432180cf1af6 0x131c1428303030a 0xf8433980c71496 0xf8c08281f5041e)) (q (w 0xf4076807913da 0x190c20d8590819f 0x277c2938814826b 0x3ccc0c2c2830b86) (w 0x57c08a80bd18be 0x35ec1118cf2831b 0x4d609a8637031a 0x61605e8c5f0309))) (q (q (w 0x178c560822b185e 0x45409a83ff080a 0x614593413582be 0x45409a822d00d2) (w 0x9f47b5815f05a6 0x31c2638f15061a 0x83c0e083e10ce6 0xf8c08281f50416)) (q (w 0xf4076807913da 0x183c61a4069819e 0x29cc20740cf81e6 0x35ec2e289c908ae) (w 0x1a1434084c9019e 0x31c52584c700d2 0x27b41f1820f0ce6 0x1a601e80ed00f2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704932439),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,8966176071297988091968),(14,14362787926),(15,242),(16,155185875094005305429377068496044394020887),(17,1026926829389455513),(18,1139540460647653546),(19,62871263855890825760309384),(21,26297162157928485549760526),(22,100067303481398),(23,1917106),(25,8892357563211104788655),(27,1058448728514551943),(28,70125667467947568205463687),(29,299615645461810701747874029590),(30,1139528366422450328),(34,31133418919791600020480025),(37,1945617168411000880),(38,4381495708741934918596408827347078),(40,9335047902378402201633),(41,1008911880251703329),(43,747805852612901954708832616486),(45,9335137998013403193519),(47,4219246330294658346999938901188744),(48,75264044999724857205956753),(52,9335070432473516564635),(54,76473450479738993033724076),(56,3735528645998027023593271840337698645522653198),(57,66800826086393288456257672),(60,1139528366422450349),(64,594280740356571452454466150447),(78,31133049921837739807072278),(84,129205166923915),(85,1013430876934512797),(87,1031447472856350753),(88,129758144512204),(91,76473228853040000707387482),(93,73148867393137989752537232),(94,131956428898385),(96,8929282604044243034250),(97,36572404367797585294180384),(98,1062978719843836079),(99,7121285480150742540412),(100,8892199939422901493913),(101,138553901662310),(107,4169432573505733533710),(110,71946493676246668789299004826024402958),(112,68623707732133950399835851584589807650),(114,282277532887434866873424109578),(116,1058448728514207819),(117,819734300642762767),(118,1139528366422450351),(120,886440030384621484789832400926),(122,74962403921718345767469234),(124,54103894832584708849975328),(127,14362001441),(129,106391228158818840012849184),(131,1400676114867347478),(132,34154552733070276230897686),(134,1139539363686260893),(135,12987016787981636984849),(137,31133086873877631727878166),(138,1425454),(140,8486322025807343861928),(146,12618117929805699014681),(149,1523832),(150,1026926829926441120),(151,12618009843414642122777),(153,124528694558304812961300536),(155,5030631862445970836595770831593519),(156,113643491678320666228826199),(157,8892357587951122882713),(160,279794095989347741577211330592),(163,279803768724034196522601160718),(164,12987503189936136970272),(165,1085495067505189009),(166,19647110820264355939172366),(167,8782530966338704686193726175051807),(171,71032878224385271357874344),(173,7969808679346279465096),(176,9335079445720152088721),(177,31132238202052500856758289),(179,837756402578743323),(184,1080966172666748955),(185,188030850195478),(187,5903674262249538723979),(193,31133418919791599013773329),(201,4169450585154323169297),(204,66496823744058005826723980),(205,11843318655411846119453),(206,124528693981768189456154641),(207,1058470170803470504),(215,864778000343892001),(217,128655746146337),(218,12987070831177367224352),(246,2398324455051618361358),(255,42041723991979902756866033048003657868),(258,8634085138376321359905),(262,1139534414742806685),(266,10469466140),(271,8412526042313250930856),(272,873792345753075846),(274,124804368777350),(276,14905419600110310195234),(281,626471111014333120970506125481),(284,31133418915257762749530129),(285,1026919682631098536),(288,11437526317883373985814),(291,74961702814824861019668632),(292,9335137998013805895825),(293,183),(294,614090803336724207551904940176),(296,9150670557827942711496),(297,1139540462124204226),(298,1117025214175879373),(299,76473708761182573151494313),(302,1523837),(303,1035927981128999046),(305,131953878499419),(306,4624936620792319960538468557439124),(307,716156463526002742),(308,601709890642776143012215996550),(309,8412728725738234290321),(310,626464155262989654142744985622),(315,8597218666330316988586),(317,249),(319,8412584594056007590023),(320,31133049957870934872547345),(322,139104932995265),(323,10994736881380184383498),(325,837756402512576655),(326,788217356300263559),(331,6957173539756478022558477596229657),(332,1026926830463213725),(333,1445780281935847462),(334,1053944579064422538),(339,3837386685927330725902),(340,4103505916690493054526937070523963172245274690),(341,36574175471421784959795225),(343,596758433233301089616807788576),(346,1053922586415644763),(348,130302598029450),(349,8633918487047965851782),(357,1008889883777048600),(358,623992812678263218750029684878),(368,36574286124867380379582496),(377,215),(389,7084369466306188484638),(391,1917123),(392,31435871654542306642878486),(393,12618036865013211652127),(395,8264852999535111446559),(397,11289920815357093109778),(398,9335079442970366541992),(401,864778000343449633),(402,128658295873575),(403,123323051700608133906350132),(404,837771247731761298),(405,1135007171856293911),(408,282270278373169389826809610246),(412,62476231120297846563851675032787419202),(413,9150593972440189042721),(417,9335065932722649694272),(420,9150449851754554531870),(423,9150449853955188408377),(428,102266997989527),(429,9150666030035837517881),(430,299615645461932312132623532057),(431,1058448729051619487),(432,5030631862445970881631764957560864),(445,36574175471427282517827601),(448,12323433926726932578318),(450,1080950779504091151),(451,1135033562148757543),(452,225331384312119664761597247502),(453,103371643899066700337438802),(456,103371643899063401802555474),(458,1008911880117420065),(460,29319845722928921512116294),(461,9039881982802352586920),(462,1080966171660525626),(476,3793231542041892811781556156940302),(481,123617277192009961460531234),(483,106114214764697),(484,9298194926832661831741),(486,65287861012938631364616327),(489,31435871780642546117820438),(490,888878731603387024313852297264),(507,4868347791147605219670446240555022),(509,102265051111452),(510,2434136767347830231678982132613144),(515,34155954870290006558785568),(516,1085491218744606873),(520,1010265462141132823407404531744),(521,247615514129584100224161562642),(522,465523393786755840861655188370248951742470),(524,277330306792439746886575341625),(526,842269348190101534),(528,9150548933144977547322),(531,12550840499),(533,12550840490),(534,5132056289260196125301374752891025),(537,55012028466727876987764790),(539,8486322025257252274310),(541,5903674260600472551478),(544,36574175471421786637598734),(546,100957481266341228285886534),(547,13691871370),(548,31435871731103500308176927),(550,1616854395612930118),(552,15200626076826045120544),(553,4665404862538723675837768451358734),(554,129758144512209),(556,34155954825249610090799121),(560,2292130182306663800595177550299156),(561,16980582636),(562,596758433233301089616807780384),(569,4746653336244966521927695692324896),(570,1139534415615557660),(571,1916979),(572,626468691945015070882100207680),(577,5132043911673302775960603955798161),(579,115),(582,8412728724089973784721),(583,1058448728715903022),(585,7084369466307731963937),(586,864777999538143265),(588,837769589873172507),(589,1008927826593251472),(591,1139547611231781084),(592,111230030909170938604486760),(594,9335169526511208628397),(595,886440030384621453999480692766),(597,35365286486746860660088850),(598,11142342363015744405542),(600,1121502421899804825),(611,1581239),(614,9150296712869919252510),(615,9335169459979681013789),(617,15772180650),(620,129205704024239),(628,123314123386405014953541657),(630,8892344067806392090784),(631,96722736381154319414001696),(632,129206173704365),(633,8966144546653305307290),(636,11437373171306787553299),(639,15705006261),(640,139104530112669),(643,103366736637258796590440470),(645,8264843959344669401113),(652,1139543212648317149),(660,138553498763357),(661,68917073689725718932742301),(664,72844938756699913473695889),(665,871585959133831136440144814112),(667,8855301933380123099169),(680,9335137998015416795336),(681,5903674260600472608903),(683,8855148803294063091727),(687,9150296712871999447073),(690,194621209395299),(692,299615645498780756036223762457),(693,1859799),(694,16242262243),(695,139104530227387),(697,307042076882487431396084695084),(700,1031429878388588577),(702,1008911880251736097),(710,711654507393851420),(715,1026942225639678146),(716,1080969475833340048),(718,58337533795945429102493754),(719,14362820694),(720,1139534415279685789),(721,36574175471421784489861134),(723,65287897906425678936473735),(724,106390084357094681826557981),(727,10551749296388726538257),(728,65289410557456870878118033),(729,1117024664621359272),(731,616563056637863142515623067793),(734,12618117938603604238358),(735,2515288693821595278891962281033762),(739,11437526291493953937430),(744,8412728714190879137937),(747,72846525437937515333279914),(752,1499200),(754,623994626140594960057253593254),(755,1288046537536094225),(757,76473708761182572614697112),(759,231),(762,1013430875927601309),(764,117269494288334069109948482),(768,1085497266528452713),(769,3579082729849252036678),(781,2515308503280075497729613917339700),(802,1085463728873414795),(803,1020120928945452853645913292880),(811,963870386419859479),(814,1008893188419747873),(815,1058448728514699406),(818,1080969473349263407),(826,37783396393906147640672288),(830,9335174030106943537182),(837,14351864145614343323654),(838,36573843362457421347078166),(839,14647012050793696149510),(840,14315123789751604543522),(841,2312442300355490579888528234397714),(842,122406174417886809864421391),(843,15089733908562725388294),(844,15089887040847405711394),(846,34155991687204313848217632),(847,3514655),(848,3547439),(850,3285257),(852,8892389096106017382575),(853,3481873),(856,3449113),(857,3547417),(858,1139534414742790297),(859,129205167022126),(860,3416349),(865,9150593972441799458873),(866,3547423),(868,14647165183078376472610),(870,107295856132375647535620130),(871,3186987),(872,788217906391629963),(874,72846193360509894789431449),(875,3219821),(879,3481903),(881,34155991687194967395319822),(882,3186995),(886,3383607),(887,31131869222130632009891854),(890,3547447),(893,80273610948675),(898,3547457),(900,13208413754460270772294),(902,1058448728514674830),(903,711649014735487006),(907,2951812335760220307470),(909,4169279430226541232145),(910,3514703),(912,1035908187906162790),(914,11437373169657520209951),(915,29319845722928921377816598),(917,1089973926376145066),(919,8892357580805304238225),(925,4464548965583463874585),(926,36573843362462369485094944),(928,1080944184179867760),(929,36574286156395326617550880),(931,13023869747030877724719),(932,436899747496976401),(933,864793393640513569),(936,87421443252359),(938,702641815480746012),(940,1116972981198831736),(942,7084346957107501006992),(948,132504104468526),(950,2040035),(952,1139543212648243401),(954,12322934004627232448586),(975,810742502202146832),(985,8486367051903113371681),(986,139104597450925),(995,1058448728111824942),(1003,1026919683100868776),(1004,8670987639222433071242),(1021,11806208973589243494429),(1022,255041945181136770822800809998),(1040,450658537199416747288189943862),(1042,102264380407942),(1044,864771402066083904),(1045,1085496717645291693),(1046,7896026202252887867535),(1050,80273610948698),(1052,1008886590141939808),(1056,1085492319867273425),(1058,15436562534),(1060,282270278373146871828672757766),(1064,100953607693287276587704334),(1069,1364647868610920486),(1073,11806461178465904492561),(1079,76473708761182573084483798),(1080,129205166907531),(1099,8265105217604838694970),(1103,837768498281513018),(1129,106689880549023540245159958),(1156,1982698),(1173,1013397337601589383),(1187,16644915320),(1188,2064618),(1193,1058448728715944075),(1196,13429788191944845393964),(1198,1504264404458881094),(1201,11142342353119804121105),(1202,3383655),(1203,2941249),(1204,3383583),(1205,2629919),(1207,132504104575136),(1209,9150621011627119288416),(1210,9150621011629736509529),(1211,69518842983037269615321177),(1213,106394622792095407274688544),(1214,68611004897670781668360230),(1216,2941215),(1219,3449209),(1222,1589827299216908370),(1225,8264979067335235330075),(1226,3383599),(1233,87421711687819),(1235,16242229475),(1238,36573843430029008950460454),(1240,3481959),(1245,11142297321521979711530),(1248,11806425149669892284448),(1249,1080949679992873053),(1250,2482463),(1253,1523819),(1254,1008911880251637793),(1255,106393368057717874364260432),(1256,1020099166546597742856454406176),(1257,8965991420966902775942),(1258,1013406134097330321),(1259,11437526296992653131814),(1260,34156139369264188121284678),(1262,58034269170230913495998497),(1264,10551974489564368805902),(1266,1013416029701980302),(1268,1139543212648366288),(1269,1139543212648317130),(1270,9334921798841869369497),(1271,1013424278857834649),(1272,963850593868234838),(1273,76168193357941247314985006),(1275,3514721),(1276,2892097),(1278,3481935),(1279,1085473625417785504),(1280,76473450448213247899746464),(1282,139104597450987),(1283,3449143),(1286,2064570),(1288,1134987379708313724),(1290,9335079445721964413122),(1291,1139531664957218976),(1294,240186664156269352916145717279),(1295,19647073926779507122053142),(1296,1292563332980850710),(1297,16926990828142991851642902),(1298,3449175),(1299,2810143),(1300,26599578080260235488083990),(1301,3383639),(1302,3088727),(1306,819735405792378934),(1308,106114617548960),(1310,9150593984536427307062),(1312,9298028306845622304814),(1315,14315123807345938333762),(1316,720663362091032723),(1317,2072805),(1318,842261101920067731),(1322,4612122915974116933661),(1323,842260551895662682),(1325,842269348257251467),(1326,1062978718233223343),(1330,3383631),(1331,810742502202245148),(1332,68010231755555856700014646),(1333,72846193360509896266252482),(1334,2941271),(1335,557137098126423107632393748544),(1337,123160135016604),(1338,26599578080260235488075790),(1339,1917114),(1340,20605407258874308076646580062158987298),(1342,13208413754460270542886),(1343,19647110820264355939139598),(1346,14508844000472858901004302),(1347,9150670557827942449320),(1349,1504246260704862239),(1350,3481969),(1351,5132063720829625326867595944067266),(1353,11806208971939372072977),(1358,1035927975893524519),(1359,12550750259),(1366,13872496542762679066649),(1368,7651115062),(1370,1116998270905163831),(1371,10551929453568162258958),(1373,13208332681418425950255),(1375,16980476021),(1376,129207784136843),(1380,96718529974000387191210001),(1381,1139543212648317098),(1383,1058448728581857422),(1385,86749762600709384632279065),(1386,1139544862318485724),(1390,123708816728209),(1391,279794095952431733781381193750),(1392,19647258430258388293386262),(1394,9298167937122211668057),(1395,15201256648396795215928),(1397,1085497268072218825),(1401,1013416029702013078),(1402,299615645461891771489036132384),(1404,72846193360509895997669536),(1406,3449191),(1411,8412728726839155589314),(1413,9187505493132019597506),(1414,13872496542762007986201),(1416,9150454355355659141272),(1417,8892357587952331268290),(1420,34155733468816078933450784),(1421,1094477526070542490),(1422,123709823721632),(1423,139104060383445),(1424,1013397337668722827),(1427,1053939631262097546),(1429,1013412731167121555),(1433,596758433233301074223644999712),(1434,16107651184),(1435,13208332681419566800943),(1437,29319808829440772280672285),(1440,1013430876196315281),(1442,16926990841650492131688462),(1443,11806479192865420607517),(1444,4169297444625050714129),(1446,29319698144468883111936022),(1448,8412728726838417309849),(1449,134702725243050),(1450,968361341327909006),(1451,1657386792527863856),(1452,1585329197751697440),(1453,7121285473553404272764),(1458,3579064711052293357600),(1459,101250895091998261088796686),(1460,1396214294534086678),(1462,16926990841650492131721238),(1465,1134987379708313691),(1466,29319698112917294823981078),(1467,13577348635934797389921),(1468,26599578080272879938953242),(1470,1585333595798052896),(1475,819754099772031030),(1476,1540287703315832914),(1477,3514711),(1479,10551929453568162258970),(1480,12952477745),(1482,4169450606599229603872),(1483,102816283877533),(1485,12655605966224877092920),(1486,87971601694743),(1488,13023865240132715405329),(1489,544759207414955676838149693580),(1492,9335079443521531822237),(1493,132504104468625),(1494,132506990485680),(1496,299610809352780439751368302624),(1497,106114751733806),(1498,1103515515208163498),(1499,139104396075228),(1500,123616354638624696635285538),(1502,12987052816778589241376),(1506,9335137998014946812064),(1508,58035339135439730027274273),(1509,34155991763778153507848224),(1510,34155991763778151360233489),(1511,11437373169657520111641),(1513,76473745596118426715701408),(1515,139104530170037),(1516,139104530301109),(1520,1612416774937829414),(1526,6715331001493094449206),(1527,16912924726),(1528,1116992773347090489),(1529,648596970684858415),(1531,1589827299149742094),(1533,1094503917571096746),(1536,12322888965331752443921),(1537,138554170064950),(1540,106114214731921),(1541,139104060448981),(1543,1085463728873414798),(1544,129205167055002),(1545,1013412731167154318),(1549,129207784259722),(1550,1080950778497736734),(1551,106115020095641),(1552,106114483224721),(1553,133603213394067),(1555,36574175471422335722389542),(1556,139102986313901),(1557,869295894964723857),(1560,869296444452053046),(1561,10551947455322220896270),(1562,1103514961828012178),(1565,9335169526511208620205),(1566,1950085030084952078),(1567,873796744135131270),(1569,7158124910807975280774),(1571,11142297321521979711502),(1573,8855274904080005603375),(1574,11031603344631304355874),(1575,1008911879848984609),(1576,132504104665261),(1578,963870386017198219),(1579,8486511180284925698087),(1580,716156463526002778),(1582,460561452497207478587918385178),(1583,86871082655759),(1585,16913006656),(1586,16913268832),(1587,1504258906229702670),(1588,1657386792259026961),(1589,16913399920),(1591,31133086873864435977625614),(1592,12617969311018801094687),(1594,16913317990),(1595,106115020071065),(1596,1013412731167154326),(1597,138550679658550),(1598,138553499009120),(1601,554660008826812758685718421535),(1602,26296202859679909463449614),(1603,16912728094),(1605,34155991790804699544371238),(1606,864777994169081871),(1610,564559297937638673671957897362),(1612,788217906391597191),(1613,788217906391621767),(1616,8892357570357997478059),(1617,1035914781552861214),(1618,810742502202261534),(1620,864790096045736000),(1621,7084337941660231131200),(1622,842260551761551502),(1623,7084391984856363483200),(1626,1035945574924869696),(1632,1139539913509134509),(1635,8264857502583775559738),(1636,1013397337601654926),(1637,9150670557278186635437),(1639,13577348635934797389872),(1643,3579082722150455705617),(1644,1139543212648366256),(1645,1504261105521393678),(1646,1013422626838913172),(1653,31133418919791602235080726),(1654,435806883542358030672054009992),(1655,819734300642893839),(1657,1139544862251368620),(1660,6899802946929194852494),(1661,1134986279256858705),(1662,1058470169796796554),(1663,1134993977180651535),(1667,6457072074813548388382),(1671,8892141388778314014750),(1675,15704768542),(1676,41875712291087372997746009915898724369),(1677,12483543070),(1680,31133049948863736691679246),(1681,9150422813659485626426),(1682,9150404799260976144438),(1685,1117015867252736089),(1687,13208337187767973240879),(1689,1914087023150120998),(1692,2398328957001978265617),(1693,8892199937224012447774),(1694,127004197142558),(1696,1008905284121591904),(1698,1103511113872875695),(1701,1080963972637270070),(1702,1288055334031802390),(1703,7121262966551994310710),(1705,65288783476248604570755208),(1706,1288055334098952214),(1711,96768768458791),(1712,14027415690),(1713,9335137998014409965762),(1714,1135033558256771143),(1715,7084252339176946802713),(1716,12322888965331752198158),(1717,13208413754460270682150),(1718,58035339139943329654644769),(1720,9150666047630171045977),(1722,1058442681200779430),(1723,9150593984536695742522),(1727,869290946692645017),(1728,139104395952301),(1730,124806650757288),(1735,9150548930945954291766),(1737,13872496542763753201720),(1738,1058452577610760367),(1743,299615645461891771488432029721),(1744,1139547061408858292),(1751,138554169868318),(1752,1612345298024849446),(1753,1013416031379914905),(1754,1013416030842986649),(1755,4464580488031405129753),(1756,8375664084311025746090),(1757,47153494062834282639663137),(1758,68915671611059932532818076),(1760,702645114417979425),(1762,1008893188151312417),(1765,9150620988537844391975),(1766,1094476967924981783),(1768,1504242962169978911),(1769,12322888959833321889823),(1770,11437373169657520111647),(1771,106114684543121),(1772,1008893184392421391),(1774,11806425149670160719904),(1776,1771099121151472033814),(1777,14832722058),(1783,8486213926217247629345),(1784,106114617442449),(1785,9150688561780017922200),(1787,1085463728806281351),(1791,873801142785794205),(1794,123617129618052973334986786),(1797,1013416581336916125),(1798,7158178958401818673286),(1806,68917073725751215135105169),(1807,702640713217318928),(1809,1657386792259166225),(1810,1292595221972615200),(1811,183632468197446),(1813,117570471175457090184601610),(1818,106114617417873),(1820,58034896418080613427060769),(1825,123708011618457),(1826,36574175471427282584993817),(1830,136902151151776),(1831,75264044999732556069077149),(1835,1139543212648169648),(1837,1085491220019667089),(1840,15839289450),(1841,14508844018487257410486286),(1844,139104060121269),(1849,8892195431967533416464),(1851,76472970819354333076275345),(1852,65288746582760457151651976),(1853,1360122824748253201),(1855,11806461178467179749408),(1856,9150404801458388541468),(1857,16913465464),(1860,1135043453593067613),(1861,10588822942266880737311),(1863,106394622792077815088644128),(1864,19647110820272602343530518),(1865,1292558934397468686),(1866,14206428078128464511811598),(1867,138555110080632),(1870,215418191336774992334095114254),(1871,7158129427602614665262),(1874,26296202859679909463449626),(1875,12987052816778924843040),(1877,9664700432),(1879,819741997224288271),(1881,16912678936),(1883,1080990361923018823),(1884,15705047104),(1885,9335137963375833579550),(1887,111230510447905627165220912),(1889,15705309280),(1891,31133086873877080428503066),(1897,9150404794861318774800),(1898,792356585258722879859044245536),(1902,34155991687204313848086545),(1903,1080969470195408960),(1907,1089973926577488042),(1908,130881457393760040955142158),(1909,16108044400),(1911,15704752156),(1913,11806208971939774726173),(1914,1916995),(1917,16912613392),(1918,15704653840),(1919,12483428368),(1920,31435871654537908059422734),(1921,15033909344),(1923,12886425664),(1924,842260551761551505),(1925,138550948528144),(1926,206716307021912),(1927,963870381855465495),(1928,1116998272919207993),(1929,8117346603139205382289),(1933,68917073743775511530954897),(1935,8117382631936224346265),(1936,16913031354),(1937,788217356233130129),(1938,16643981371),(1939,1139543212648333488),(1940,8264983604474263158880),(1942,702640713217089569),(1943,1917111),(1946,702645114417717281),(1947,93698650647388621143105574),(1948,8154420235271450837128),(1949,15704965174),(1958,129205704016046),(1960,138553498271835),(1964,1657386792527601681),(1965,1026919682966642856),(1966,6862891410292029530143),(1968,1013430876934234265),(1969,837756396002205711),(1971,15705358438),(1972,128657894359136),(1973,1080963428250927248),(1974,8855279415932480438384),(1980,12483493912),(1982,12483739702),(1983,98967590600794),(1984,711654513232846881),(1985,8670987616130876784779),(1988,102266662387880),(1989,4665429632826924035383116312084502),(1990,106114483216529),(1993,9298122867041077305433),(1997,1135006073687965787),(1998,79170877382671),(1999,11142914363602015477798),(2000,102815747006621),(2002,76472970819351583290286225),(2003,106114483200145),(2004,132504104444049),(2006,1058448727910498350),(2007,702645110793838625),(2009,138550948593688),(2010,864778000343957537),(2013,4169432570757491458065),(2018,1008911880251195425),(2020,12359863518272464486432),(2024,5387097863744825712655),(2025,131947905630289),(2027,1139543212648112304),(2028,648567828726947869),(2030,76472970819354333613318338),(2031,1917157),(2032,72846045642409129272344609),(2033,1597626),(2034,9298023790048297885727),(2038,8486322008206566809616),(2039,1445681871819423761),(2040,8966144543353965183130),(2041,8965991420965225054342),(2042,1022419930287661190),(2043,10551785333982039891993),(2044,614076596982460083579682824349),(2045,7158178969948368552070),(2046,792340264944765192415425789984),(2047,1058467422225785007),(2048,8486213898726973644817),(2049,8855473083357954695207),(2050,72544035498842526474166311),(2051,1139534415279677597),(2053,299601136580984302433082679310),(2054,1013428676904345745),(2057,72542633375177580191539238),(2058,31131906138136776894832665),(2061,8264961087019841667105),(2062,15237722252793272983594),(2064,15704719384),(2065,36572035396880715940618265),(2069,4665484102188652763256395961466894),(2073,1288047087694561297),(2077,1585320401255899168),(2081,14508844018487257410486289),(2082,107212048482320),(2083,2398324453952576544793),(2086,14832722075)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575935 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15343ce90431019 0x11bc39f81590216 0x27a462f8c3d086a 0x3dac141886f0aa2) (w 0x368428e8b53068e 0x45452586850d02 0x83c0e083e105a6 0x27b41f181f50416)) (q (w 0x33e01e80ed00f2 0x33c2e985c10175 0x15b43b689a70b16 0xf8c10580690ade) (w 0xf4076807913da 0x258c4ca819c80d3 0x47c62f8e628177 0x40740ce40cf8f1e))) (q (q (w 0xa0c3c48815101a 0x2ec0674105876a 0xed41418115098e 0x22242ab8e9c8177) (w 0xa0c08a84c70176 0x47c82140bb876a 0x41405d887f0f3a 0xa0c1698115098e)) (q (w 0x130c02640bb876a 0x1c2a18a73027a 0x1a0450285dd164e 0xc741a0831f067e) (w 0xecc05d83031942 0x82c0fa8069076a 0xf841f181c1041e 0x1e401e80c713da)))) (q (q (q (w 0x131c00e8a4b01da 0x289420a404d8ce6 0x22c1fb40698dba 0x195a03cc8890f4a) (w 0x3cc57940bb85e6 0x33e26383590652 0x25ba076c0990ddd 0x8d41178c511ff2)) (q (w 0x94a082c285098e 0x16da09ac5fd175a 0x6161088bd31cee 0xf2a0c6c9c50b5d) (w 0x1b520cec6c90dee 0xc0c6da41a5841e 0x88e1838c2a8423 0x19fa115c60d003d))) (q (q (w 0x353c677422d976a 0x11fc22c424f898e 0x1b1408885e684b3 0x31a40ac87650fa2) (w 0x5662c9894d0b66 0x3a5a12dca051d2d 0x5642c8856b009a 0x3654169825b0b32)) (q (w 0x3b9c3d4803711ce 0x1cac19f8231111a 0x18fc61a82930c6e 0x96a0acc8190c6e) (w 0x24cc0198d450642 0x64a118c8e71b2a 0x230c0e88b4901d2 0x25340608321192a))))) (q (q (q (q (w 0x3cc0af89330462 0x20644738c111b2a 0xd401481590f52 0x1d6416480a70142) (w 0x18c47380f31b2a 0x251c14983b11822 0xbc4e989088053 0xc8a01ac00f0012)) (q (w 0x22bc0b08fe50cc2 0x15f40d78fb50af2 0x18c0e3858c80c7 0x201c0b08c8680c7) (w 0x15f40d78fb50af2 0xb2c3dd406380c6 0x1e240e687848183 0x78c0e887ae81d3))) (q (q (w 0x18ec00e40e981d2 0x566209846881e7 0x3aaa0c9c2ed1ae9 0x26440341c78116) (w 0x8c630b801e83c7 0x7a12dc567003d 0x184c00f42618c22 0x9ce310801e84e3)) (q (w 0x7a13ac615003d 0x308c00f427d893e 0xa466e6801e851f 0x7a159cbfb003d) (w 0x3fcc00f42b79fe2 0xb2658d801e858f 0x7a07ac0f5003d 0x2f5c00f42338466)))) (q (q (q (w 0xb46279801e859f 0x7a177c501003d 0x9a400f401b8036 0xbee5ec801e84d3) (w 0x7a116c22d003d 0x3b4c3c9401f81e6 0x3df41b7812a81e7 0xc0e15289ba8603)) (q (w 0xed20bac1750729 0x10da147c28f1ff6 0x1e00380a5052a 0xa5648084df121d) (w 0x2d92186ca210359 0x99c219431d88f6 0xc866338884863f 0x31a191c1610f1d))) (q (q (w 0x1f6c3db878f1842 0x7240e781d310ea 0x3ba2194c1c103aa 0x153439f87351d5e) (w 0x21f47be86610652 0xca628e87ff08de 0x1e3c03885ef0641 0x14f416e848d0fb6)) (q (w 0xca443f8a690a6a 0xbcc00e804d10ea 0x220c40f88811d5e 0x19ac7be846f10f2) (w 0x1c643e8661111e 0xc861f18fa71861 0x28543ed81db10fd 0xca643c88831752)))))) (q (q (q (q (q (w 0x1f6c14cc2991ef9 0x79c0ed87ff10ea 0x3df2196c883039e 0x40347ee833f809a) (w 0x70c43a878f0ffe 0x14f43ed81d903ae 0x1edc194832d10fe 0xf8a194c8791106)) (q (w 0x21fa196cf8d1862 0x7840ee83238646 0xc8a0f0c8791106 0x21e444181c9038a) (w 0x21d4179833e8647 0x21d219fc32903c2 0x74c0f487ff0532 0x1f6c29e887f1106))) (q (q (w 0x3ec51a4299867e 0x99a0bbc1770b62 0x220c5d481771346 0x6442d8417790f2) (w 0x2ea40bb85530252 0x1ca0bbc88310f2 0x99a039c553013e 0x6460db80cd00ea)) (q (w 0x2fb40c8809b0875 0x1240bb859700e6 0x1ce44188791752 0x5de80d832110e9) (w 0x14f414c878f00e6 0x704194833f0fb6 0x5840e0817680e7 0x28d20bbc8791106)))) (q (q (q (w 0x26c04f8bed0332 0x2fb205fc1bb017e 0xe6a05fc0bf0ea2 0xf340a9868304f2) (w 0x1d45f6818f04ce 0xcb406980cd0322 0x27c18f40bf817e 0x2e1a05fc0bf0136)) (q (w 0x11c5f68f131e3e 0x7040bb80bf0086 0xcb43ff404780e6 0x1f6c0f0832310ea) (w 0x8c2023c1c1008e 0xf9c4ec80cf0ac2 0x22146a784170b2a 0x1342e785ef059e))) (q (q (w 0x131425f8c0b003a 0x2224446846f160e 0x156c7d28b411e36 0x1ffc43f8e5b030a) (w 0x7640e181db10ea 0x70443c88830fb6 0x2fe02387b700e6 0x21e4066cdff1ef9)) (q (w 0x1a0a067c0bf0382 0x73c43f8add085a 0x1edc05f80cf0ffe 0x70443c8883008e) (w 0x54466e404780e6 0x21fc2ac83e316a2 0x124c0e581d30f6e 0x70443c88830ffe))))) (q (q (q (q (w 0x334023878f00e6 0x221205fc1c110f2 0x214c12784410bde 0x2e1c6d98d7f05a6) (w 0x744468a171862 0x13dc2828e431112 0x156c7b081a508de 0x1edc3ff887f10ea)) (q (w 0x75c0e281df03ba 0x11c3c780bf0fb6 0x70443c888300e6 0x1ce1cb83e2808f) (w 0x2fe43c88830a55 0x3872066c04717dd 0x1a0c5f740cf840e 0x17442188df30b2e))) (q (q (w 0x33c135820700c2 0x31ea0a8c88310f2 0x5de43e81538a7a 0x54610381510ab6) (w 0x61620582f30a19 0x1ffc00e80eb18dd 0x54406685f509ea 0x29d43ff418f89b6)) (q (w 0x2fba0c8c01d019a 0x6440f8824d0bd6 0x7420b84db02a2 0x1edc0c78185160e) (w 0x221443c888302ee 0xb43ff41858bde 0x614045808910a6 0x61679d81510f1e)))) (q (q (q (w 0x3df20c7d00717dd 0x2fc22f8ba302f2 0x6145a885030a76 0x7c443c8883031e) (w 0x117413e8bee817f 0x2fc7278b0b0b2e 0x2fe441887903e2 0x21f405f900718f5)) (q (w 0x1a142ec8b50817f 0x824055810d1622 0x117434240ab8a7a 0x2d4463d810d8d6a) (w 0x220c43c887d0ab2 0x15620c7c87d02a6 0x9ec43e818502a6 0x13bc6014153831e))) (q (q (w 0x25a442986fd15a6 0x7432b90331a72 0x2234788817705e6 0x3df405f87ff019a) (w 0x82443a81510f1e 0x9ec0a982030f6e 0x3ae42328946817f 0x54e300858682a3)) (q (w 0x1fd20bbc5ef0949 0x3bfa0c2c8c3099e 0x63e7838f0303d2 0x8d417e8f5b1f42) (w 0x4d20c8c237045e 0x4d60d985df11a2 0xe544e6819102ed 0x4d20c8c1c112de))))))) (q (q (q (q (q (q (w 0x64417f82371e4e 0x411209ac1c112de 0xd0c23a800d03ba 0x124458984970323) (w 0x14e40c8840e8333 0x6de0ec90208323 0x2f142048eef1d72 0x6642fe82ff0322)) (q (w 0x9cc4b781350a7a 0x177c11b86850d02 0x19ac73041358382 0x9ec09a4191919a) (w 0x76e2ef84628333 0x3ae400e836f05c1 0x7861a582f31d86 0x1a1429e851d0332))) (q (q (w 0x251c2ef86810c32 0xedc78141f183b6 0x35844fb854d00d6 0xf6c157870308de) (w 0x335c3c9420986de 0x82621e8209116a 0x82448f8cd70f51 0x10f408a8acb04c2)) (q (w 0xb4c17f82ed1eb6 0x8d40f88f2709e2 0x76c0cc8237045e 0x1864342853d0a3a) (w 0x41608285df0d02 0x10042fe85550a85 0x29cc12985fc83b7 0x76c628839f041e)))) (q (q (q (w 0x8d434286810992 0xbf414285df045e 0x2cec40041db92de 0x1f7444c889b112e) (w 0x76a0f8c34b003a 0x4620edc1050696 0x251a08cc22f0512 0x116c0a8420983c2)) (q (w 0x177c34084c90a86 0x36040ed81050332 0x150c1398a0482a3 0x4146c081511056) (w 0x18643da415184f6 0x9ec0bb415182a2 0x3c1c18082ae82ef 0x76c0cc834b0256))) (q (q (w 0x177c34086190746 0x2c4c2a8830e8463 0x5dc11885f70922 0x5442ef8c0b046e) (w 0x224455f82ae82ef 0x8c62ef88a9069e 0x3ae4660847912f9 0x1194127c8bb048a)) (q (w 0x45411886810c32 0x360450a8aeb1876 0x302c589819902ee 0x54413d82370bbe) (w 0xa1a129c1db0696 0x62c162866b00de 0x1af436086b90dbe 0x1b3c0b280870b5e))))) (q (q (q (q (w 0x27bc34887930692 0x2ad41b9836902c2 0x1f7c45d824504a6 0x119445b88271166) (w 0x45428e8105053e 0x2bac34086191876 0x302c5898d81142a 0x54413d8177046e)) (q (w 0x177c1a5819903b6 0x3cc0b1834880df 0xd2c55a816113de 0x33045f089e882c7) (w 0xf5c37e894712ca 0x230c49f8dcb02c6 0x30ec08a823100de 0x8dc50a8b1315d6))) (q (q (w 0x360413d85df1816 0x6640ed815102ee 0x1be2ef81910696 0x3c1a0a8c5df0321) (w 0x45430c88c3049e 0x2c4c50a8aeb1876 0x1a1434084c902a2 0x76c2ef8463046e)) (q (w 0xf6c14d8aca82c7 0x3d6c2c9893f1b96 0x332c4f482af05a6 0x177c11b822f046a) (w 0xb4c4d8815282ef 0x275c06184170de2 0xbc1798315003a 0x5dc7b38325128e)))) (q (q (q (w 0x45430c819902c6 0x2c4c50a8aeb1876 0x1a1434084c902a2 0xd2c2ef8463046e) (w 0xb0c0b2818c82a7 0xf44740890f1b96 0x58e043834b06de 0x230c33783730339)) (q (w 0x58c45b88271166 0x5844f780f30692 0x4540a98337156a 0x28545898aeb1876) (w 0x8dc1a5867302a2 0x118c0ed8105053e 0x1bc34286810992 0x20ac104406f8bbe))) (q (q (w 0x1864264806f0a86 0x1a1434084630a3a 0x177c0cc810503b6 0x41617b8f2680df) (w 0x15220a8c2f30099 0x277446841538902 0x8120b1c00d0026 0x14602882fb0ba6)) (q (w 0x1de17f807701a9 0x5418285ab0bfd 0x1cbc024805100ee 0x273405780531752) (w 0x14629f80170382 0x9941c683930029 0x3bc52580af802e 0x371403d80fb032e)))))) (q (q (q (q (q (w 0x14414281351756 0x14600781c10a82 0x245440781c90fd5 0x103c024802681df) (w 0xfea013c3070e5e 0x2ba07dc127009a 0x9c3f380fb01fa 0x3ee007801700fa)) (q (w 0xc1c2ee845b0bf9 0x13433781f082ef 0x247c0578127824e 0x9c0e480fd1202) (w 0x3bc00b831701f6 0x70432e817700fa 0x11c1428135001e 0x3ee028857d098e))) (q (q (w 0x3f405781271015 0x3aec4068f81004e 0x3bc0bb807d01f6 0x131c1428047026a) (w 0x3c028857d0cba 0x572023c1c1002e 0x42028c27f0086 0xf7c057c38d0726)) (q (w 0x132c028870f01f7 0x12402f40518986 0x144397840f004e 0x11c403880d1f02) (w 0x19740bb830701de 0x15f414281350382 0x20e40e4875480a3 0x3ce40188cec80bf)))) (q (q (q (w 0x17c0068043004e 0x14418b80fb00fa 0xa141838177026a 0x7042be865d01de) (w 0x74c00c4027808e 0x27fc00540199072 0x65c080801904fe 0x7040c38bab00f6)) (q (w 0x9c0638541008e 0x10e14281350ce6 0x70402180af07c5 0x3f82021c285026a) (w 0x10e02180518382 0x17e0ea8fd71d71 0x1ee0ea87711d71 0xd1419e8a05005d))) (q (q (w 0x40403d815d00fb 0x75402f83051952 0x2734029804900ee 0x20e202fc1c1004e) (w 0x65403a81550262 0x4c4794828a80f7 0x3504080815b032e 0x1ec64181ff060a)) (q (w 0x704029804900ee 0x103c4e6872f00be 0x14fc2a0804702c6 0xe203dc043004e) (w 0x354c734813d0be6 0xc146a08e7902b6 0x9c0248077008e 0xc441c40398382))))) (q (q (q (q (w 0x34c0ca807502aa 0x70403d80391906 0x1cbc02f80530092 0x11c0b1840f139a) (w 0x10c013853f0a82 0xe43b88ec28073 0x58c207872f00be 0x14fc0238043139a)) (q (w 0x345a01cc0270a82 0x201c2a0840f0ee2 0x10e01c80270a7e 0x1d468385a70165) (w 0x17e06a80d3032a 0x17c687807d1aa5 0x14c39780490086 0x103c02381c1139a))) (q (q (w 0x14fc2a08039100e 0x31dc69d4043804e 0xf7c13f870e8093 0x14409a804901f6) (w 0x70401c8043050a 0x9e5258027008e 0x22d201cc1e70a15 0xe606080391ace)) (q (w 0x10e3cf81df14cd 0x3ae2023c67316b5 0x32bc164401b8036 0x19c1598eb88093) (w 0x14600d882900ca 0x22ec12c82f31161 0x1e4c024887500a2 0x6c414809b00ca)))) (q (q (q (w 0x2e2200dccab10ae 0x28ac23d80e1096a 0x29c71c88388093 0x7d43684051814a) (w 0x17e52d818118aa 0x2c2033c4d91b29 0x3f7c2bd840d0aee 0x1de152828680eb)) (q (w 0x1ee1228417184d 0x194a03ec10b13a9 0x75445f40a5945a 0x2c65728954815f) (w 0x1ee200cc0190e1d 0x9aa059c801039e 0xe4c4ff40c780ea 0x35603a8a1481a7))) (q (q (w 0x52077c0751625 0x1d4008401580ea 0x2e03a800a8023 0x1f5a07dc07515f1) (w 0x1d424640fd80ea 0x49e03a8a6a8203 0x393a098c075043d 0x1d42e8413580ea)) (q (w 0x55603a823a827b 0xada0adc075151d 0x1d4397415d80ea 0x5de03a8dbc82c7) (w 0x28020c3c0751f49 0x1d409d418b80ea 0x58603a81608277 0x9fa011c0750045)))))))) (q (q (q (q (q (q (q (w 0x1d4168418d80ea 0x18603a80608323 0x120a019c0750065 0x1d4166419580ea) (w 0x4b603a812c832f 0x3c9a0ccc0750349 0x1d4067419d80ea 0x2ae03a80aa819f)) (q (w 0x171a03ac0750209 0x5642354105822e 0x231c08f817282b3 0x72633788ca834b) (w 0x76e47486611195 0x6720efc6631125 0xdbc1ed81f185a6 0x7260e4889283ff))) (q (q (w 0x11bc2c9814b0f29 0x11b423385830112 0x5cc39489fd1362 0xfc41f683eb023e) (w 0x52e2f788d5118e 0x27a4449866311d1 0x1fc23785930e1a 0x119c102c583047a)) (q (w 0x27f44d8835508da 0x5cc39687290dea 0x23541f883ed07d6 0x8142c442098bde) (w 0x27f44d8846d08ce 0xfc41f683eb0e52 0x87e13d88e4840b 0x8c666488cf09be)))) (q (q (q (w 0x160c2c989e903b5 0x1fc236871915fa 0x13441f883ed0462 0x8c61f583ef040a) (w 0x336447485e503bd 0x1f8409d88ce83bf 0x1e541ed81dd03d2 0xb4c17b82f9115a)) (q (w 0x8f42c9819303be 0x1c1457e85890b06 0x11bc233871f0e32 0x42c08b87bd0462) (w 0x231c0a588050412 0xfc41f483ed07d6 0x64e17985ef11aa 0x1bd41a88a9f0391))) (q (q (w 0xfc412285890e9e 0x23540c9885907d6 0x389c72b41df8bde 0x77c14182bf05a6) (w 0x1c74465866111d2 0x16243a7874d0d42 0xfac0c98859048a 0x17bc46a83f107da)) (q (w 0x77e1b7821e8327 0x64c2ff82f7115a 0xdbc3b688e48413 0x175c17b80c5115a) (w 0xa4c2f7834b04ee 0xd341798172818b 0x119c38c8afd0b12 0x814062820908de))))) (q (q (q (q (w 0x64c1f883ed07d6 0x5ca062c5ef11aa 0x8165aa81f3173a 0x1ef41b682231159) (w 0x22c4028795040a 0xfb42368dd100fe 0x1d345c5871d06c6 0xfc442c82450b12)) (q (w 0x64c2f788d507d6 0x32440240c5818a 0xdd417987bd0296 0x77c456827b11ca) (w 0x1e52064c19306c6 0x11b4237808b0492 0x23a41f683eb08ce 0x1c740ef8663115a))) (q (q (w 0x216412285890e9a 0x64c06288930192 0x17bc46a83f107d6 0x3cdc4dd40c59dea) (w 0x1c243a786a10dea 0xb741f883eb048a 0x2352064c0c511ba 0x9ec47280c90bde)) (q (w 0x76a064c859115a 0x72417980c9009a 0x5cc03e88048193 0x11fc3ca80c9034a) (w 0x2e2c4ae8467119e 0x23741f683eb0e3a 0x9a203ec2f3018a 0x1c05386fb02fe)))) (q (q (q (w 0x1c6451281a5100a 0xfb4386807f08da 0x724064834b07d2 0x1d342c4823d05e6) (w 0x23541f583f100fa 0x21da03ec5ef1dea 0x127203ec07d0496 0x584086855b0276)) (q (w 0x6a2062c53d163a 0x17f2064c08f02de 0x197c12f410d82c6 0x55a0a5c1150e1a) (w 0x1541984157845e 0x2e3c55b83571baa 0x58e03e86c50dea 0x1eec3c981cb1005))) (q (q (w 0x2adc43c40e981d2 0xbc408a416f900e 0xe1c5e7888e82e7 0xc720c9c6611d66) (w 0x4920d2c4070a2a 0x25543e98d65052e 0x148428f861a8393 0x14541c441db80fa)) (q (w 0x77e04c8b6708da 0xc5408a82930761 0x1cb437a83530326 0x23fc6b28125022e) (w 0x2444506894905e6 0x25541ba813f0696 0x2eda0c9c5ef04f6 0x36c441d42058a32)))))) (q (q (q (q (q (w 0x17e2104c217043a 0x304210fc0c91c56 0x1532111cb8f02be 0x7ac48d89c3017a) (w 0x29345958f090382 0x336c4a1422f966a 0x8c413482628463 0x6fc0fb807f017a)) (q (w 0x5c0048f230372 0x2994091890b001e 0x3c240568cac8463 0x8c40078009166a) (w 0x2cd2007c22f0e6a 0x2400780ad9eda 0x8be1228104801f 0x8c673f896b156d))) (q (q (w 0x31ac59a82f30079 0x6d419a81da807b 0x261c39a864f0a96 0x3a9435f8969083e) (w 0x47c5c78b7916ea 0x22fc1ad81d5036b 0x76e4a688891252 0x87e5be807d043d)) (q (w 0x1211ac07d0d1d 0x1f434b400580fa 0x8ee03e82a8846f 0x1a2a124c07d148d) (w 0x1f419c424f80fa 0x97e03e869484a7 0x15ca131c07d1c55 0x1f4424426580fa)))) (q (q (q (w 0x38603e80e084cf 0x13a206ec07d01b9 0x1f41fe426b80fa 0x8603e802084ef) (w 0x10420a7c07d029d 0x1f420c427980fa 0x12603e804884fb 0x9f203ec1a102cd)) (q (w 0x35b45e441678ae2 0x2ee0d080ba84fb 0x11202fc4c700bd 0x7f4039404589c2) (w 0x93e127824880e7 0x23fa13fc1f50379 0x25043d5825905e6 0x1f4c0eb81c8850b))) (q (q (w 0x726125888f0746 0x6364b7818d07c5 0x63446281dd2015 0x9ec47f89550392) (w 0x914142894f05e6 0x29c04f81150f56 0x92c447807f0362 0x60450881790fee)) (q (w 0x180a04fc94102fe 0x2c467d83990a2a 0x4a466489210a52 0x5fc04f8a111222) (w 0x1fdc0e48d650302 0x1eac17988ff04f6 0x24840588182831b 0x6fc0dd810b03ee))))) (q (q (q (q (w 0xb6c1dc41b191fe 0x28444f98065048a 0x1fc08581230062 0x33ec5fb853280cb) (w 0x1940dc81f71242 0x223c0c681b100fe 0x9ec0e4824b1282 0x1eac0ee82f311fe)) (q (w 0xb8c34940658fee 0x321407383c50782 0x47c140823114fe 0xdbc032881b19fe) (w 0xe8c427893503ba 0x23fc4a0824b111e 0x1eac13d895505e6 0x214426a40658fee))) (q (q (w 0x248451289fd041e 0x2adc11c86bf0d82 0x206c67f811f038a 0x4a413f40e78f56) (w 0x29340c0809f1422 0x39c0fa819103ea 0x1fdc0e48065118a 0x9ec1258941111e)) (q (w 0x1eac17988ff1aca 0x23fc7c9818280cb 0x27e47f87d3022e 0x39341698d211481) (w 0x1cd42a780b10962 0x151447f8c6714ca 0x2842058c4c7111e 0x9fc08a812900be)))) (q (q (q (w 0x2c403f808b19f2 0x2504263888f013e 0x326c0c08a1080bf 0x22c67c81150376) (w 0x60436840b180fe 0x39e5268c9b1422 0x2c407387fd0229 0x27c47f805f118a)) (q (w 0x19bc488405f9282 0x15fc23e805f1156 0x199c0328a0c80bf 0x7ac2bf80b51222) (w 0x8e202fc09f00be 0x23fc02f881b023e 0x17c125888e80bf 0x2e5c09683b480bf))) (q (q (w 0x35fc3cf406582f2 0x205204fcc771472 0x75446240af815e 0x36140cf40b19036) (w 0x4b626c830e81cf 0x22ba0c6c7d90539 0xc3c11041919bae 0x12842ca8740833f)) (q (w 0x9ec06888e7092e 0x3f4460981fb0572 0xb14169807f03c6 0x2594350875b1376) (w 0x91420183ff0e9e 0x1d046b589f081a3 0x198447589eb05e6 0x89413d883511ce))))))) (q (q (q (q (q (q (w 0x91414180d107ea 0x17bc390824b146a 0x6340cf85c5022a 0x34611083f5044a) (w 0x319c0b7811f0a0d 0xbcc4f8416f882e 0x289434f871d02de 0x78c16286dd0dc2)) (q (w 0x45451a82450e1e 0x2ddc3a0416f9072 0x1d6c13d89eb11ce 0x636330899511d6) (w 0x9141fa8225058a 0xfd4112818c8363 0x1d042568190831b 0x2dcc1fa822513d6))) (q (q (w 0x3f440c689bb05a6 0x20e40b788350362 0x67c2e285cf01a2 0x92c51a82450506) (w 0x1c84112822107ea 0x2092068c1150bde 0x34611080d1025a 0x24d434f89f7043d)) (q (w 0x922096c523109e 0x3d74400416f89ce 0x2ae16780aa831b 0x2e00580110031) (w 0x245a00cca9d1f3d 0x64645d87a103d2 0x3c0a0cfc7b3122d 0x2c449041b18e96)))) (q (q (q (w 0x726057891a8163 0x4520ebc55f1185 0xbe408a41e38c8a 0xbcc026894883d3) (w 0x6ce0d9821f94ee 0x3d2118c23b16b1 0x1cfc30c86f516d2 0x240207ac54b05c2)) (q (w 0x1f9c459891114aa 0x8ee14481148473 0x2e6a124c4e51e49 0x11bc599427f8a3a) (w 0x860108b4c8503 0x19d439d867705c1 0x96c102428586fe 0xa26111811484b7))) (q (q (w 0x192145cffd0229 0x304408a406583de 0xa4e10f8eb883df 0x55a14cc4ef0229) (w 0x240214dc4c705d2 0x25ac277429d9326 0xbb408c42238446 0x86410b82c48233)) (q (w 0x2e00a800a853f 0x2ada00ac2eb02ad 0x8dc3a241579d16 0x74446242378aca) (w 0x77a154cefb0cc2 0xb3c44f42af882e 0x387c3ce42b39b02 0xae61318690856f))))) (q (q (q (q (w 0x153215fc1250f75 0x9e2164c4710a5e 0xddc34c826b84d6 0x3a9c74742798592) (w 0xb3e08e81aa859b 0x85e10b84ad1085 0x16fa02fc05f0f55 0xf4466785f1055a)) (q (w 0xab62ca837906fa 0x652168c2030b41 0x95c1194195840e 0x40458e82468467) (w 0x14f40b080c7040e 0x35dc4c68ea68203 0x4ac2a282f30b3e 0xaca123c5ef108a))) (q (q (w 0x91c44d853d0466 0x91e44a8a0d14ee 0xbcc2cf8d77080d 0x5c42f788450a8a) (w 0x22642898517048e 0x2a3475f425780fa 0x19041a783db0e02 0x2254063879105ce)) (q (w 0x14f42f788450256 0xb4469140c7941a 0xd3c08f826d09b6 0x31c2cf824b10e6) (w 0x5c412b889b0a7a 0x22642898517048e 0x31e095807d141a 0x1264787830115c1)))) (q (q (q (w 0xeac1d382f30496 0x3a9a063c0c70cde 0x27f43ba41718e6a 0x25a414881a6848f) (w 0x95e43981ff0dfa 0x13ac54689f70461 0x1cf4380870309ce 0x8c623d85951cfe)) (q (w 0xbcc2cf8d770369 0x21cc44c889d0a8a 0x348a0dac8a90496 0x105c5148c5d02c2) (w 0x226c179859f023e 0x22ac44a81a1036a 0x229412588731142 0x9b62448edc836b))) (q (q (w 0x22a453b82570369 0x121c063824b069e 0x2cd20dac5ef1156 0x193425c83bb14f2) (w 0x2dc3298e7f03fe 0x25a416989870dfa 0x29dc0d4814d0d7e 0x240c419812b141a)) (q (w 0xbe40ce40b78cde 0xb9415c8b6c829b 0x1a741d283bb077a 0x240c4198fd30462) (w 0x3b1a118c5950cde 0xbcc7bc859f0492 0x2cd41188f0302c2 0x23c08a8eff029a)))))) (q (q (q (q (q (w 0x283453b80990112 0x19bc466812b1396 0x92c7be8301016e 0x31c0da85ef108a) (w 0x16e418e4089890e 0x47c2de408f972a 0x2860508114816f 0x226783825d0111)) (q (w 0x31e04481a10361 0x1e443dc81611155 0x19bc466414d912a 0x3de4339813d029a) (w 0x31c0d8ca0d1dfe 0x7340e881a100c6 0xf6a044cf070112 0xb3a063c36b05ca))) (q (q (w 0xac40ce4095812a 0x27a036cacb00da 0x4c204fc7850402 0x31dc6bf800b05ea) (w 0x1672005c1c11472 0x1ee43ee8d7f18ee 0x4c60e081cb038a 0x3a4a0cec1b31231)) (q (w 0x6ce18681ad0752 0x2e4446941b58132 0x1e6c14a810f179a 0xbcc71a859f1e1e) (w 0x2cd403e812b0b2a 0x9ec2f784c7108a 0x131c14e84990cde 0xa547e98b74821f)))) (q (q (q (w 0x131c179859f1e1e 0x19bc087890104f6 0x72e10e8236821f 0x2a742ca885b0589) (w 0x72c4228b350256 0x34ca08ec11d0346 0xd5c04986f10396 0x4ac54e86ef0b2a)) (q (w 0x4740d1c845166a 0x5b40b483ab075a 0x47633786690b6a 0x73608f82f30b3d) (w 0x24c04683190395 0x16540d983570b0a 0x211459a812b153a 0x69c35f8a0715fa))) (q (q (w 0x16d4263811d039a 0x17bc0878115043e 0x131c7be866f0cd2 0x27e04f865c821f) (w 0x27c08ec1c11be1 0x43c0e781d30342 0x27c0d18114813f 0x47c10f85b50bde)) (q (w 0x131c06682f301fe 0x5b4087866f0cd2 0xa741d683ab02d2 0x3714005865c813f) (w 0x241a08ec1a1023a 0x9140da41698bde 0xbcc07f811f02d2 0x45404f84c7019a))))) (q (q (q (q (w 0x27e087866f023a 0x27c10f80751419 0xbcc2638f0e813f 0x167c2de812a821f) (w 0x3b47be416985e6 0x4542f784c7108a 0x19bc1d583ad021e 0x5b6337810e81db)) (q (w 0x19bc7be8a9d0369 0x5b42f784c70347 0x27e04f80ed022a 0xd5c1aa832f04cd) (w 0x15602a82450126 0x33aa076c09f0521 0x3b4179859f1aee 0x17bc450889b073a))) (q (q (w 0x6aa0b6c09f04f6 0x1b1437a81a700aa 0x2a2c08e81148367 0x16f420b872913fa) (w 0x22a42f788a1073a 0xbcc07f811f04f6 0x226c0b684c710e6 0x357c0b1411d813e)) (q (w 0x167c0d5809500fe 0x5a439682f30d8a 0x131c43988a105ee 0x47424380ed1136) (w 0xc6a04ac5ef013e 0x1b941ab82870006 0x1afc3488a070d9e 0x3a54150836906e6)))) (q (q (q (w 0x3d8c6f08a231aaa 0x121c04a8115048a 0x208c44e81a101da 0x131c43985ef1142) (w 0x16d404f827b1152 0x38c1978692812b 0x9041ab83550542 0x1bd416282c31a9a)) (q (w 0x16f439686a10d8a 0x121c08a82451ec6 0x634059800b023e 0x68404a82f301fe) (w 0x17bc4508823113a 0x22a444d84c710e6 0x2e10f809f04f6 0x25626381cd10e5))) (q (q (w 0xdd404fc0a50249 0x167c45487b90842 0x35fc7218f888167 0x167c20b80b3041e) (w 0x2284005829b05e6 0x9ec26388730bde 0x1ee40b08a0c81c7 0x9146f090231896)) (q (w 0x165404a80e3022a 0x21cc452827b1152 0x17bc26388951142 0x14f405540958016) (w 0x5847bc40ab898e 0x28a438d84e51dfe 0x167c20b80ab00fa 0x283409588cd05e6))))))))) (q (q (q (q (q (q (q (q (w 0x19bc0878845166a 0x2c2f7809504f6 0x3b61ba8652812b 0x1bc11982fb1f11) (w 0x131c7be8a0d0ba6 0x43e13d80950016 0xfe41fa89eb1e41 0x1e4204ac095021e)) (q (w 0x1654071410f8262 0x9ec2f788a11152 0x228412c879081c7 0x19bc0e187e6823b) (w 0x2540b080e31ef2 0x2c13d8a0d0156 0x43c0e2821481c7 0x2ac04a80e31dfe))) (q (q (w 0x38e005827b141a 0x3de40b081a30239 0x38c08a82451b6e 0x4ac055859500fa) (w 0x17bc4228b35141a 0xbcc07f811f0016 0x9ec2638095019a 0x944420845480fb)) (q (w 0x28342e98bc51816 0x70400585ef00fa 0x29dc7f1827b012a 0x1f65608f828017) (w 0x12aa04ac00b1a35 0x12d40a1835301b6 0x1cb437a822e8157 0x694419804881b7)))) (q (q (q (w 0x137c20b86470e86 0x11ec2ca82f30b3e 0x4ac2438b35108a 0x2812024c5ef1e06) (w 0x43e10280e38456 0x12653b8049141a 0x134a08ec4c71ef9 0x5c006801301a2)) (q (w 0x22c16f8c468263 0x58e3f887870fda 0x1e44454837b1141 0x105c01041698f72) (w 0x45c0558aac82db 0xe443e4893f06ea 0x25944c3820902da 0x1cdc35986f51456))) (q (q (w 0x34ac2a7873f0e6a 0x5a433782f30b3e 0x7e405e81f5098e 0xf42438049012a) (w 0x9ec024809503ea 0x1b2055cf030bde 0x3b47bc407580ea 0x38c03a40ed8256)) (q (w 0x60a071c0ab00eb 0x32c7d98f0b022e 0x7d4179859f1a56 0x38c024809503f2) (w 0x12610f85ef04f6 0x12463e80751ed1 0x111c07340498156 0x28e46bf8f8880eb))))) (q (q (q (q (w 0x2cd477f8259022a 0xbcc2cf81fd02c2 0x3b2055c0951c86 0x4942ca8a2b0ede) (w 0x3de4095841709ca 0x329201ec59f007a 0x1bc005823305f6 0x122c128400b8ba6)) (q (w 0x32e0c58bc51ac6 0x2e2e9800b03fa 0x452071c07f0375 0xaf418440a7814e) (w 0x28e051811481cf 0x452076ca5d0229 0x326c08a41699886 0x60e67e811482db))) (q (q (w 0x4520c6cc0f0229 0xaf47a641a19b72 0x69636881148347 0x452036c2bd00d9) (w 0x3ffc08a415d82ba 0x6d66f881148357 0x4520e1c2bd0eb9 0x35fc08a41c586be)) (q (w 0x73635481148397 0x452016c02d0229 0x16c08a41d19b2a 0x74e6fb811480b7) (w 0x4520fccacf0229 0xa3408a41fd9e46 0x87620e8114842b 0x452019c0330229)))) (q (q (q (w 0x9a408a422f8a62 0x65e0cb81148463 0x45201bc0370229 0x3fec08a40298052) (w 0x46608c8114846f 0x452120c28f0229 0x14408a4007800e 0x92664c811480a3)) (q (w 0x45212bc29b0229 0x88c08a406780ce 0x5600a81148447 0x3e2207fc2f301fd) (w 0x7947bc81cb183e 0x95c0da8f031dfe 0x3e2208ac0490382 0x1240e08c1f1812))) (q (q (w 0x3de204ac0951f1a 0x9140958b350556 0x2cd412c8efe836b 0x12407f81b5012a) (w 0x28340878115108a 0x37040b68dba8093 0x12453b40958382 0x20b40dd40498bde)) (q (w 0x45617981c10372 0x12626380491ef9 0x12442280ab0079 0x283201eca0d05e6) (w 0x17bc024803d0016 0x47453b813104f6 0x2c0448d1a8017 0x2bd41798d76807b)))))) (q (q (q (q (q (w 0x2c1a5834f1122 0x2c78340499152 0x1d4409181688113 0x1ee43c880a303fa) (w 0xe742ca835d04da 0x7f477f40ab9142 0x16547bc826d18b2 0x2ac33788451c8a)) (q (w 0x1c098808906de 0x27a055c03d0696 0x27e47787c51a56 0x2ae59a80ab1e05) (w 0x63a08ec05102d1 0x5b408e812303fa 0x70400581e70596 0x6e40fe817482d3))) (q (q (w 0x27c0b688390246 0x245c48d8973082e 0x3fc044836f02d2 0x2c05581c105e6) (w 0x4c401e834b000e 0xea40a0409f8256 0xb7412280491376 0x21144e086fd132a)) (q (w 0x2241b78b35013e 0x13e411a87128093 0x113437a871d088a 0x16404b874f0e9a) (w 0x322c1538a7d0cde 0x3b7c65a8595048a 0x209c45d88b5117e 0x1ea02cc00b1122)))) (q (q (q (w 0x211459a84df06de 0x12417980ff00b2 0x93a04bc5b5013e 0x24422684dd09c6) (w 0x34bc4d6811b0242 0xb7420b83111e02 0x245c48d8c5712e6 0xdbc04b88371226)) (q (w 0x12417980ff00b2 0x4ac04f85b50696 0x11f47398e568093 0x32d426f802108de) (w 0x224441388bb116a 0xa045de40218016 0x27dc781805989be 0x841b781ff0e06))) (q (q (w 0x124179801d0ba6 0x472010c34b090e 0x8bc0b68f2d1492 0x3c0c0e081e70596) (w 0x4c400580210112 0xd2c01e8049000e 0x2cdc48b40218256 0x27dc179801d00b2)) (q (w 0xdbc37e870312ca 0x15842e9834b03fe 0x224024802100da 0x259409940918256) (w 0x21141b780ff166e 0x1b42b080ff09be 0x24402480211e06 0x86506812b0112))))) (q (q (q (q (w 0xafa024ca490729 0xb9c0d8406d996a 0x16545cd81250d3a 0x2114180801d082e) (w 0x11bc1798b351e0e 0x401c106853d09b6 0x292048c34b0016 0x53204bc12509ca)) (q (w 0x105c059813f1f76 0x22942ca82f3003a 0xdbc339834b1142 0x61c7118efe813f) (w 0x1cf438084db151a 0x1f9c2ca83bf0ff6 0xdbc0488131166a 0x84044809f0cde))) (q (q (w 0x72048c845007a 0x3de4272809f85e6 0x3bc0ad8b3313de 0x4c478383011816) (w 0xd2c00580910ba6 0x25a005c03d0042 0x2c5064091882e 0x25e2e980ca8017)) (q (w 0x48c06b807f0379 0x5b477f882505ce 0x105c0488f7902c2 0x2cd4422836f0b2a) (w 0x4c400380ff0112 0x8401e800b0382 0x70409880970696 0x61a04bc0210016)))) (q (q (q (w 0x9644d68eff09b6 0xdbc1228595082e 0x3fc4228b350112 0x8401e800b012e) (w 0x3bc128403d8262 0x2f140d1818b163e 0x8404b803d0ba6 0x2e506800b0382)) (q (w 0xb6c27684970f41 0x4aa010c8d705a6 0x125c276400b8016 0x2260fb816c807b) (w 0x2e2f7827b0015 0x1660ff89f900b1 0x25e3fb81dd0f55 0x3152052cfd90fcd))) (q (q (w 0x12462740ab83e6 0x12605181c100a2 0x17d2005c00b14ed 0x70479a824d0a7a) (w 0x7643f8405185e6 0x13f453740b38f9a 0x17a40fb818b0812 0x13b2065c8af0ce6)) (q (w 0x6ba06bc49703d2 0x2c7be40ef8276 0x2ce05988be8017 0x231208dc2c904d5) (w 0x47646188b50b52 0x2502005c24b0015 0xe8c005405f80be 0x48e0a8800a8243))))))) (q (q (q (q (q (q (w 0x20541ad822311f1 0x2c1e7888905e6 0x4c6213800a8257 0x2a099c6b70015) (w 0x5f400541418302 0x5460bc800a829b 0x2a0adc17f0015 0xec4005416982f6)) (q (w 0x5e61da800a82eb 0xc6a0bdc121050d 0x8ec005417d8242 0x606526800a82ff) (w 0x20820c7ca570015 0x2cac00541a38242 0x6c6438800a835f 0x331a076c0ed0015))) (q (q (w 0x32bc00541b58242 0x60e0c1800a83cb 0x15a0f4cfad0015 0xecc00540578242) (w 0x6860d0800a83fb 0x2a072c12101c9 0x383400541ff9e52 0x8be784800a841b)) (q (w 0x2a11dcff50015 0xa2c005424d9c16 0x5760ae800a849f 0x2a0d5c1ab0015) (w 0xb1c005406580ca 0x7160e2800a84bb 0x2a0bbc1770015 0x123c005426792a6)))) (q (q (q (w 0x96012800a84d3 0x2a0e6c1cd0015 0x16c00541d183a2 0x9ae3e3800a80b7) (w 0x2a054c0a90015 0x48434941f983f2 0xa065cb800a84db 0x2a143c121052d)) (q (w 0x874005428b8576 0xa3614c800a843b 0x2a147c4ff0015 0x8c400542918856) (w 0x65e0cb800a8463 0x2a01bc0370015 0xd4005404d809a 0xa6014800a806b))) (q (q (w 0x2a14bcdff0015 0x8dc005427d84fa 0x1de0908076846f 0x2a08cc1190015) (w 0x11c00542418482 0xa6663c800a808f 0x2a00dc01b0015 0x7bc005414b8296)) (q (w 0xa26144800a83df 0x2a033c0670015 0x48402a400b8446 0x48609081b280ab) (w 0x28f42ca8417011d 0x22244468885110e 0xc4c49f408f803a 0xe2c51e84df1032))))) (q (q (q (q (w 0x17c49041b3803a 0x88e099821e80bf 0x7c26f811f19d5 0x251c1798f6708f6) (w 0x4cc7758f3b1a2e 0xa6e3358fc4803f 0x88c00f829d833a 0x7e0998ec30266)) (q (w 0x5e2095c12b117d 0x2b040c1401f803e 0xaae7448b588447 0x111a144c289013d) (w 0x3b4343806b0356 0xb4c1308b570b9e 0x1b0454681d102ea 0x1ae11181330512))) (q (q (w 0x9ac00a8291170d 0x3ae099807f01d6 0x1c5c0d485111c49 0x1ac6a5887d01d6) (w 0xb4c0e8406b82be 0xd2440185950d3a 0x4ac0358811183a 0x147c13b406b8246)) (q (w 0x15342a7811f084a 0x1cd418a83570b0a 0x5d42288a0715fa 0xb4c35f8969208e) (w 0x7e4144847b047a 0x2234461890f03d2 0x24c440c8029127e 0x4cc091812b00d6)))) (q (q (q (w 0x19a014c2230ac2 0xa4412b8d851766 0xaaa033c2230266 0x2c4b4836f0e6a) (w 0x318c179801d171e 0x31ac6438bef00ce 0xa600f815f0052 0xc541b78ea50039)) (q (w 0xa4c79d8d1705e6 0xa4033c947005e 0x91a014c01f02be 0x16f439387290a22) (w 0x11ec20b821d023e 0x3f1405789cd09be 0x1ae07f833b033e 0xa4475981cb1b09))) (q (q (w 0x4cc1118257039e 0x1ac026821f190e 0xa40e082f3019a 0x1bf41464029803e) (w 0xa2436188b512d2 0x3b0c7a8887f0246 0x4c46a0406b9202 0x4cc00a826b02ea)) (q (w 0x27340ff80a11d86 0x3d44179804d0afa 0xa4406890100d6 0x7ba00fc27b003e) (w 0x9a2014c1a702be 0x16c138822d209a 0x16e0998acb0ba6 0x4b4131816f0a95)))))) (q (q (q (q (q (w 0xa40648b7d2076 0x1bf4381896913ee 0x2554462836f051a 0x223c4278911126a) (w 0xdbc005809e8053 0x198443e890f1166 0x73402d8c870052 0x9ec02d8c65003e)) (q (w 0x8ec118400b803e 0x78c0c681830142 0x734005857d139a 0x22ea005c01f0266) (w 0xa64618875016e 0xdbc2de827f01e9 0x251c13a811f09be 0xbc1498f3b1ece))) (q (q (w 0x2c68b82f3003a 0x2c761800b1292 0x1da414d405b84f6 0x2c02d81c1033a) (w 0x1a1a005c24b003e 0x36142ed84f11bc6 0x7e0ba813104c2 0x1cfc1b78705049d)) (q (w 0x4cc7418ea718c6 0x7c294819718ca 0x88c11280a704d6 0x7bc0a8815b1d3e) (w 0x740168133000e 0x49202dc00b05e6 0x854120406b850e 0xc9c1048bb88143)))) (q (q (q (w 0x28ac4b283db13ae 0xf042ba87050dea 0x78439f8735078a 0xbc18a8ea71762) (w 0x3d9c20b829306de 0x1cd44e740af89be 0x14b423e883301c2 0x5b40578e1f0a4a)) (q (w 0x5041458eef0ea2 0x1ac81080a102a2 0x3d9c4a3841709be 0x121c179801d1e76) (w 0x2c091867300b6 0x16c4a4805b1d86 0x2de13e81b480b7 0x12401c81bb02da))) (q (q (w 0x1260e08123052e 0x16c02481ef1291 0xdc0a540c98016 0x25405181bd1292) (w 0x3240a8814102b6 0x2c02d80490382 0x2c02d804918ca 0x2c0e28f2e8093)) (q (w 0x287a005c27b0092 0x4c40fe4049822e 0x18643b78d9280b7 0xdbc3928cf30dda) (w 0x3bac79d801d062a 0x251c01782931ece 0x5fc09982f31a2e 0x74a04ac1331292))))) (q (q (q (q (w 0x8dc18a8c8500fe 0xbc1498f3b06de 0x740998947006a 0x16c0aa8d1705e6) (w 0x5e404a817f0266 0x540b980fc806b 0x16e2ca83d4802b 0x129c18588031036)) (q (w 0x5d204ac8111032 0xd4111813304e2 0xd601a815f00ce 0x6846c28bb307cd) (w 0x28e09982570522 0x7c062817301d1 0x32603181330382 0x3fc29b82a90129))) (q (q (w 0xcc24a82230ac2 0x3240ba8131002a 0x5a40a68e9f05a6 0x7bc11180a300c6) (w 0xd40e0800b0266 0x35c07780e8802b 0x65407440338382 0xcc4a481c1018a)) (q (w 0xd4005821f00c6 0x318a00ac27b002a 0x7c7598117143e 0x9ac4f28cc9047a) (w 0x29c01b82d303d2 0x60c0ad82251d3e 0x4cc003802d03de 0x54179801d0016)))) (q (q (q (w 0x2840489020800f 0x3bac79d836f0b2a 0x744a382931ece 0x7e003801505e6) (w 0x574016c0a703a5 0x7e00a801f0482 0x7dc0b682b5031d 0x540ad81410016)) (q (w 0x24404490208067 0x3bac79d836f0b2a 0x251c1498f670516 0x1c179801d0016) (w 0x2e00a801f0282 0x3f201ac06d1185 0xbc145828f005a 0x7c0a0800b0232))) (q (q (w 0xba003c015000e 0x6ec0538c3f04d2 0x70400a81a50372 0xdc124400b800e) (w 0xcc00fc183044a 0x704005814102b6 0x3bba016c015000e 0xb41498033836e)) (q (w 0x5440a0815b003e 0x5400381c10016 0x1e2f7824b04f6 0x55a005c2950471) (w 0x946c2401586de 0x15a00fcacb0ba6 0x1da012c2a3189a 0x11a016c2a5189a)))))))) (q (q (q (q (q (q (w 0x946ee40378416 0x9616e80c7095a 0x11e10c8217104d 0x1f7a02bc1f114fd) (w 0xde4779406d823a 0x9e41e183d680ef 0x22608d82d505b2 0x2566aa8a270b79)) (q (w 0x3dfa050c4db019d 0x1e6c7218c091842 0xc45f940a38f86 0x832018c1bb0372) (w 0x6ea053c1bb0136 0x26e04d81bf0156 0x22fa00dc01b117d 0x21d445d879304b2))) (q (q (w 0x21fc02287b68157 0x55a063cb452056 0x20541c288892006 0x3c441b081371632) (w 0x7469585ef00a6 0x32613d800705e6 0x22d43dd80451175 0x26402b40459006)) (q (w 0x2064143812e80af 0x1ebc40687ff1946 0x11402b80cf8ce6 0xbcc00e865704b6) (w 0x121c00380530192 0x22ea022c27b1e22 0x1eec4018875202a 0x288c8028a7e8193)))) (q (q (q (w 0x35e2668d250132 0x253444490030029 0x2062070c109070a 0x38440a881115ea) (w 0x35e78880c901ae 0x18c07482ef0201 0x361417f821281c3 0x62c09382fb0a7a)) (q (w 0x8142f58c0b150e 0x38406b85d30466 0x17bc179801d0cae 0x92c13d8007008a) (w 0xa8434c811a808b 0x25a47c58e950e6a 0xdc41b38111048a 0x323445d80c913c2))) (q (q (w 0x22d443a87bb118a 0x14c4018827116e 0x248c044894081af 0x288c62b82450f92) (w 0x1cd437e809914fe 0x223a075cd5512d2 0x220443f87b70112 0x1bf439a829f01d6)) (q (w 0x355436089690dbe 0x1c195809914fe 0x9ec5f84089990e 0x14c06b808901d7) (w 0x2262f78045000e 0x1b64136800302f5 0xa8450386c906ae 0x9147c586bf1d2a))))) (q (q (q (q (w 0xdc405d83671fee 0x1eec64688bb0192 0x200c41388b710ea 0x1f6a001c007090e) (w 0x35e44780bf168e 0x3fb41e482070041 0x35c5119003048a 0x29fc4b486fd07ae)) (q (w 0x2646aa81091a72 0xc02280070176 0x321c2da85ef0112 0x17bc00180eb008a) (w 0x36c01a40038b6a 0x1352010c7bb1176 0xd543798b8b0142 0x846f78245082e))) (q (q (w 0x195c0308f1103ae 0x3fc03180cd01d2 0x22400181c105e6 0xe12580070bde) (w 0x17bc064827b1e21 0x2b7a01ac053000e 0xc54063404588ee 0x1c04c80eb0002)) (q (w 0x17bc1798657003a 0x601a80530006 0x1bc33e85ef019d 0x195c0228daf102a) (w 0x1ebc3ff82f3003a 0x121c02980350002 0x7b2000c0070006 0xa4a01ac09908ee)))) (q (q (q (w 0xd481040538006 0xc0298f3b000e 0x17bc651806a806b 0xbcc00e827b1032) (w 0x1ffc3d784870ce6 0x3846d740539b5e 0x70403180e900c2 0xc000803500a6)) (q (w 0x972000c0031e5e 0x54404d81150012 0x82001c039189e 0x7413d88c30bde) (w 0x2643a800705e6 0x8600d81e50375 0x302004c5e10011 0xc0c446403583ce))) (q (q (w 0x12dc212897704ca 0x2c645ab869d12ea 0x265416e897b08f6 0x27dc3808a8d0dfa) (w 0x253201cc9c10e06 0x1f34029ceb700d6 0x4dc24380391112 0xa144a64039800e)) (q (w 0xd401c8b190f9a 0x7469585ef026e 0x16d413d8f1105e6 0x11201ac0070012) (w 0x2c643e2887f022e 0x740018d2b1dd6 0xd413d8f1105e6 0xd60048001000e)))))) (q (q (q (q (w 0x31d475981170225 0x3c44003810f070e 0xbcc2f78d2b003a 0x223a01cc03504f6) (w 0x21fc4468285021e 0x2401c80cd0f6e 0x9ec1798d2b003a 0x105c0354035806a)) (q (w 0xe67b389472042 0x252424386730bde 0x7401a80031e76 0xe000827b05e6) (w 0xe1c75982dd0091 0x1a9401f403598d6 0x3640be81450dce 0x61c26d84610666))) (q (q (w 0x1bfc3588487016a 0x56201fc0071382 0x12f423f808b01ee 0x139478687ed0286) (w 0x166c01f8fed0502 0x261c3588569161a 0x2a7411f824514ca 0x86c18a82431b96)) (q (w 0x2b7c50f86fd0dfe 0x45c02982dd1382 0xfe3398007090e 0x16544e089671a5d) (w 0xfc3e887cd0f92 0x70a01ac007006a 0x1bc00f8a87030e 0x1c2e982330bd6)))) (q (q (q (w 0x3bec0fd803c803f 0xe1c50f82d305b6 0x7c7598117000e 0x17bc179801d006a) (w 0x478880030012 0x105c01d403584f6 0x3fc0ec81170fda 0xf403d87c8807b)) (q (w 0x61c059818509b6 0x240008051052e 0xf600380ff0382 0x198448785950121) (w 0x3fc0c98c6b18ea 0x3c44001803d1d66 0x19841268fae807b 0x400180090326))) (q (q (w 0x17bc01e801f1d66 0xc000803505e6 0xbcc6c7401f84f6 0x1edc06680071b3e) (w 0x21045994035911a 0x31ec2e982051816 0xd44448ab11a4a 0x22342f7888510fa)) (w 0x9ec788801f019a 0xe0018009090e 0x2400082970065 0xc1c10006)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,873803893041201185),(1,1058452577946353816),(2,1805962143481282566),(3,1589294),(5,623996741465653887476272128048),(7,1080951332012187760),(8,98967590600843),(10,299607786041963093164753674254),(12,91282754853987862792847407),(13,8855301933930013384768),(14,14362787926),(16,72542633447265416302870592),(17,106114348982425),(18,3568530311641635819797157393001582385713922080),(19,9335137991967364071457),(20,6937198172228675830880256253231135),(21,26297162157928485549760526),(22,269902968788015713165857013770),(23,1917106),(24,5903674260599868571695),(27,139101174177937),(28,5030617007162842819656188154011680),(29,299615645461810701747874029590),(33,54408008319310177917214753),(35,1360219041746509859),(37,1945617168411000880),(38,16980295873),(42,6287829258592844106737360927113231),(43,5132046387849598401867622012674070),(44,344405803104593280469449782231131922817056),(45,888878731603387023764096483376),(47,76170813146919518340087840),(48,9187491965286881665169),(49,105563720744993),(50,12953313437),(51,9150639002938903887898),(52,412439344547089440561368749610893110755334),(54,7140032177226853643116908523290656),(55,139104395567159),(56,8154402232967904018479),(57,1121520015226691737),(58,8670888547935063441546),(59,11806461178466709798941),(60,4868347812305910135883642096189487),(61,299615645461891783583664103471),(62,1058470167984726155),(64,594280740356571452454466150447),(71,41210936227062728346210791443539607584),(74,299612622925977292534741983254),(75,9297861653864643043361),(77,7896026206101379883147),(78,31133049921837739807072278),(79,1491030),(81,8301904115864350949392),(82,702640712747327521),(83,58638805925570114976096390),(84,15771885707),(85,594280739175979831736450678831),(86,1080951332146298992),(87,318542515286612374899709504070694010617885),(88,9298167925029865488417),(91,8265006123571911639073),(94,131956428898385),(95,123707273224246),(97,36572404367797585294180384),(98,9335065917876558078105),(101,76473450434684303250235456),(102,12214255649),(104,94018043199622),(105,1085473624411078809),(106,1139534415615557826),(110,8782530966035846037480816169443342),(113,87971601793039),(114,34457706651298199509360650),(115,7084346956007787855919),(120,886440030384621484789832400926),(121,9150449851753615007760),(124,54103894832584708849975328),(125,8892344074404669964448),(127,704545),(129,106391228158818840012849184),(130,11437526309087280939033),(131,1400676114867347478),(134,8892393609601316421777),(144,1072090532207275337998464704534),(145,2072769),(154,9187491972985744785565),(156,113643491678320666228826199),(157,1085491218274820249),(158,1013416579323601041),(160,10671579275),(163,279803768724034196522601160718),(164,12987503189936136970272),(167,1072086299564922611997169942559),(168,10671595675),(169,12987016787981905887309),(171,26296202859673312393682958),(176,1139534413803233425),(177,747788327763751478406345515036),(179,4132543599405718667321),(184,15200662105624071036960),(187,810742502202261660),(189,1342130966025822218),(190,1378164161628233746),(192,87971601784979),(194,9335169499568207233057),(197,9335137992516784636064),(200,8486511185785705512993),(204,8892344074403461996697),(205,11843318655411846119453),(207,8486511185786645037089),(209,55012028466725677159202870),(215,123705729687699),(216,15771869323),(217,6937198172229856566662895749570642),(227,79173226192911),(228,8855446067260836151329),(237,2765619107595204950145381918234197714673066010),(239,3357699273068780970006),(258,139104396075234),(262,873782999904239750),(264,1085491218207809689),(271,1917121),(272,873792345753075846),(274,124804368777350),(276,14905419600110310195234),(277,2007267),(279,87421443268753),(281,76473708761182573151404201),(282,1787947744971800582),(293,183),(296,9150670557827942711496),(297,7626493056676983223126425174900808),(298,1117025214175879373),(300,4169428079252425007121),(301,139104396075239),(303,14942074387581001416719),(307,129204562944139),(310,282280554021248159845097685010),(312,1859763),(313,16980549845),(317,249),(325,1053929734382108806),(329,1916992),(331,106663366615197),(332,123705729720470),(334,1053965470993203233),(339,3837386685927330725902),(342,500916249596007452945182747851300016693282),(343,3800439154582168526870),(347,1008892088102395920),(358,106394622792065170369339424),(377,215),(391,1917123),(402,128658295873575),(413,9150593972440189042721),(420,9150449851754554531870),(429,9150666030035837517881),(448,12323433926726932578318),(450,1080950779504091151),(451,1135033562148757543),(458,1008911880117420065),(483,106114214764697),(489,31435871780642546117820438),(516,1085491218744606873),(522,465523393786755840861655188370248951742470),(548,31435871731103500308176927),(553,4665404862538723675837768451358734),(569,4746653336244966521927695692324896),(579,115),(589,1008927826593251472),(611,1581239),(660,138553498763357),(665,871585959133831136440144814112),(690,194621209395299),(721,36574175471421784489861134),(759,231),(814,1008893188419747873),(818,1080969473349263407),(838,36573843362457421347078166),(840,14315123789751604543522),(847,3514655),(848,3547439),(853,3481873),(865,9150593972441799458873),(866,3547423),(870,107295856132375647535620130),(871,3186987),(875,3219821),(879,3481903),(881,34155991687194967395319822),(886,3383607),(898,3547457),(912,1035908187906162790),(914,11437373169657520209951),(928,1080944184179867760),(931,13023869747030877724719),(932,436899747496976401),(936,87421443252359),(1052,1008886590141939808),(1073,11806461178465904492561),(1173,1013397337601589383),(1187,16644915320),(1188,2064618),(1196,13429788191944845393964),(1203,2941249),(1204,3383583),(1207,132504104575136),(1209,9150621011627119288416),(1216,2941215),(1219,3449209),(1226,3383599),(1240,3481959),(1245,11142297321521979711530),(1248,11806425149669892284448),(1256,1020099166546597742856454406176),(1275,3514721),(1278,3481935),(1283,3449143),(1294,240186664156269352916145717279),(1297,16926990828142991851642902),(1298,3449175),(1301,3383639),(1330,3383631),(1334,2941271),(1337,123160135016604),(1343,19647110820264355939139598),(1346,14508844000472858901004302),(1347,9150670557827942449320),(1350,3481969),(1353,11806208971939372072977),(1371,10551929453568162258958),(1373,13208332681418425950255),(1380,96718529974000387191210001),(1386,1139544862318485724),(1395,15201256648396795215928),(1402,299615645461891771489036132384),(1424,1013397337668722827),(1435,13208332681419566800943),(1451,1657386792527863856),(1477,3514711),(1479,10551929453568162258970),(1488,13023865240132715405329),(1509,34155991763778153507848224),(1527,16912924726),(1529,648596970684858415),(1536,12322888965331752443921),(1540,106114214731921),(1549,129207784259722),(1551,106115020095641),(1552,106114483224721),(1556,139102986313901),(1561,10551947455322220896270),(1579,8486511180284925698087),(1583,86871082655759),(1585,16913006656),(1586,16913268832),(1587,1504258906229702670),(1589,16913399920),(1592,12617969311018801094687),(1594,16913317990),(1595,106115020071065),(1603,16912728094),(1606,864777994169081871),(1626,1035945574924869696),(1636,1013397337601654926),(1637,9150670557278186635437),(1639,13577348635934797389872),(1675,15704768542),(1676,41875712291087372997746009915898724369),(1680,31133049948863736691679246),(1692,2398328957001978265617),(1694,127004197142558),(1696,1008905284121591904),(1701,1080963972637270070),(1702,1288055334031802390),(1716,12322888965331752198158),(1717,13208413754460270682150),(1720,9150666047630171045977),(1730,124806650757288),(1765,9150620988537844391975),(1769,12322888959833321889823),(1770,11437373169657520111647),(1772,1008893184392421391),(1776,1771099121151472033814),(1777,14832722058),(1794,123617129618052973334986786),(1809,1657386792259166225),(1825,123708011618457),(1835,1139543212648169648),(1853,1360122824748253201),(1857,16913465464),(1864,19647110820272602343530518),(1875,12987052816778924843040),(1879,819741997224288271),(1881,16912678936),(1883,1080990361923018823),(1884,15705047104),(1889,15705309280),(1898,792356585258722879859044245536),(1911,15704752156),(1917,16912613392),(1918,15704653840),(1943,1917111),(1949,15704965174),(1964,1657386792527601681),(1997,1135006073687965787),(1998,79170877382671),(2004,132504104444049),(2018,1008911880251195425),(2020,12359863518272464486432),(2038,8486322008206566809616),(2039,1445681871819423761),(2048,8486213898726973644817),(2049,8855473083357954695207),(2057,72542633375177580191539238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575935 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xbcc00e80391e75 0x121c2f780030ce6 0x4001894904f6 0x16440c40018496) (w 0xe2e987ff101a 0x41a004c08b028d 0x3a0c08b810509ca 0x7463a8eb3070e)) (q (w 0x17bc13d82f3009a 0x7e00084c7000e 0x7c179804d17dd 0x2aea000c001098e) (w 0x3adc49d8ab71302 0x1b3200fc815070a 0x55c542856506ca 0x400c494801f023e))) (q (q (w 0x205445f83851086 0x378200fc007090e 0xb74748836f1b96 0x1bf41b280248067) (w 0x206426f8af4804b 0xd244068811102a 0x4343c740359006 0xe600382d305b6)) (q (w 0x1bb401ec055171d 0x47c243800712d2 0x281c34f803c807f 0x121c00386dd0dc2) (w 0x143c753403d823e 0x484396873f18e2 0xbcc00e811f09be 0x22d446188bb1166)))) (q (q (q (w 0x17bc003848710ea 0xf4012404584f6 0x247c5428a1d007e 0x24c449f884b1b96) (w 0x9608f800705ba 0x245c48385131d4d 0x25a401f89f7171e 0x270453f86fd0e06)) (q (w 0x7408f802506de 0x9ec2f785b505e6 0x96003804505ba 0xb746a5814f0095) (w 0x22342ca8881103e 0x114012887f110a 0x9613d85ef000e 0x9ec0128035013d))) (q (q (w 0x5c2012c0070bde 0x76c0ab8513007e 0xd6c49d9003003a 0x25346b8890b1236) (w 0x121c40a82f31112 0x9ec2f78025000e 0x47c0ef40258496 0x21d4179801d196a)) (q (w 0x1c012825b1166 0x243c08f82ae806b 0x74003888d127e 0xf612d827b05e6) (w 0xfe08f836f00ad 0x395c139807115a9 0x174c00382d30072 0x374c28a81b28073))))) (q (q (q (q (w 0xe406e871f0e5a 0x207c13d82f3003a 0x3abc442887f1102 0xf401f887d000e) (w 0x96c00382f3003a 0x27a01ac025006a 0xd440183490006 0x59a001c02504f6)) (q (w 0x13542c3844b0966 0x1cb43a78c670056 0x105c511809d0e3e 0xe1c63a81210132) (w 0x121c319801d023e 0x17bc00380030bd2 0x321c0018bef004a 0x25463a40258006))) (q (q (w 0x7408f8c651d06 0x1c015cbef05e6 0x321c01285ef0006 0x2a1a001c24b0006) (w 0x1c2e9823301ce 0x962f7800102c2 0x47c0038033003d 0x22fc2ca9012803f)) (q (w 0xd603780248067 0x463181610066 0x22ec122827b1186 0x1c43a80030bde) (w 0x7401a801e8073 0xc2f785b505e6 0x5200fc03904f6 0x741c38e830132)))) (q (q (q (w 0x17bc003801f05e6 0x378a00ac03904f6 0x5ec34285c9009e 0x1a4444486cf0ba6) (w 0x2a4c4318283055a 0x1dc3c783c51cf6 0x1b7c37e81611daa 0x1b044b4888f151a)) (q (w 0x3abc3ed8c330cc2 0x21f444680bf110a 0x1c00a881f1102 0xc2f785b50002) (w 0x16a00ac03904f6 0x5ea00fc0f105ba 0x1b9c36c817d044e 0x20c06f8005046a))) (q (q (w 0xb0c4dd8355010a 0x30c37e89950dda 0x9ec1a488191526 0x40b0878905b6) (w 0x200c3fc80030b6a 0x121c69e8811048a 0x321c00380150ffe 0x6b2001c24b002a)) (q (w 0x1d3c13686c502d6 0x1d142b2858507a6 0x161b483731c0a 0x4e412984b518e1) (w 0x120436e8987144a 0xb5c37182c3090a 0x16543468487000a 0x47c26f8007048a)))))) (q (q (q (q (q (w 0x16145368c70800b 0x1d1412f85650952 0xdcc2438e050452 0x1c122868d06d2) (w 0x143c0a94015823e 0x28ac4fb8c71082a 0xd608f875b0ec6 0xa9422780691375)) (q (w 0xb5c01a8ccf0be2 0x14049808d002a 0x1c26f811f0b2a 0x174c0138684800b) (w 0x67c0028fc4802b 0x209c45b88b50bde 0xcec33980ff0b6a 0xc00a81c904f6))) (q (q (w 0x67c4b98448800b 0x140ea836f0bde 0x9ec19d80ff019a 0x1c00180150392) (w 0xd2426f807a800b 0x1469e880d1022 0x9ec19d80150392 0x3fc0668487000e)) (q (w 0x15842e640058006 0x374c59b8283087a 0x1a844fe89b1058a 0xa4646872d0e52) (w 0xc066824501fe 0x17bc0cf827b000e 0x39200ac003116a 0x135426b805d09ba)))) (q (q (q (w 0x105c6e98d4d058a 0x1a7c5c586611bb2 0x1bc437986df13fa 0x9ec19d86c31baa) (w 0x7542f7819f18ae 0x624003811f002a 0x3fc066848700c6 0x321c00180050162)) (q (w 0x34848004005800a 0x1994055846f08a6 0x17bc030813518be 0x33407f81c1000e) (w 0x412580050276 0x31d200ac00300c6 0x40e080c50bde 0xc031824b000a))) (q (q (w 0x31ac1b7803a804f 0x3fc08f84171d06 0x540038c63004e 0x409d81c1018a) (w 0x18c12580cd000a 0x91400f40278006 0x206c1a488151032 0x9c4018d3d1022)) (q (w 0x1409d80c5002a 0xbcc031824b019a 0x121c00380030382 0x1614980038002) (w 0x1bb44fb814915cd 0xc5439284df0de6 0xbc761836f003a 0xc002894705e6))))) (q (q (q (q (w 0x25240018f3b04f6 0x560018d170006 0x5600a80031e5d 0x5600a80030539) (w 0x47c0b28d390f35 0x3cec777801d06de 0x14179894700ce 0x40b08003000e)) (q (w 0x312002c01504f6 0x1400fc0010406 0x345c0018949002a 0xc4a440058006) (w 0x540e08063018a 0xc79780050002 0x2b404d87408007 0x3482002c00f0ea2))) (q (q (w 0x1c840d1807f08f6 0x7cc003809b0376 0x74000822f0ea2 0x8841128c1a801f) (w 0x3c41c40158282 0xb7400a800f8136 0x8bc17980050042 0x400381f30ea2)) (q (w 0xca013c5ef0006 0x21d445d88c3048a 0xb422183808053 0xb045ab826f066e) (w 0xf644e080470032 0x1c143508a65151a 0x1cfc39a87390ae2 0x2f433281031796)))) (q (q (q (w 0x1494004402d8052 0x372c3fa890f0f52 0x27040cd81628013 0x22144e8899506de) (w 0xb45e58f9d0b2a 0x19942da800909be 0x740408029017a 0x9c003827b05e6)) (q (w 0x7ac14b40098bde 0x2403c402d8002 0x199405e82f3003a 0xb42f78007004e) (w 0x50414540098006 0x7cc3a8822f014e 0x251a013c0030002 0x74040808f08e6))) (q (q (w 0xa401782f3062a 0x2401386650bde 0x3cea004c00704f6 0xbc4a3832501f2) (w 0x41798004805f 0x43a8800e800b 0x1401082dd016e 0xbcc2f780070ea2)) (q (w 0x400481c10302 0x544071400f8006 0x19941ca80bd1a42 0x3fc066800f0322) (w 0xc00380090382 0x26c10640098bde 0x1d44179800f802a 0x9c019c001045e))))))) (q (q (q (q (q (q (w 0x126c12840278006 0x8141158ad514e6 0xc13d802d0ba6 0xe1c7f78ac8806b) (w 0x1b201cc2db1d06 0x22d445d87931742 0xb6c330800a807b 0x3bea005c03d1df6)) (q (w 0x9c413340398072 0x5440f5803100fa 0xbcc00e805f0016 0xc000827b006a) (w 0x17bc00380270012 0x11f47e48c008013 0x22d445d87931186 0xb6c15b80ae8017))) (q (q (w 0x3cec0178ec31dde 0xc0168009128e 0x9ec179801d0016 0x2600385ef004e) (w 0x2e01782db1df9 0x241ca81c1052d 0xa2004c003004e 0x9ec0b080070196)) (q (w 0x9e00180090002 0x270420b89670b0d 0x3cc7f687a10b2a 0x2532014c7a90f4a) (w 0x52016c93f04b2 0x6bc66481bb0252 0x1a8a017c00103ee 0x10fc02089590dae)))) (q (q (q (w 0x166c15284690172 0x8fc7118f5908fe 0xb0c16090030486 0x299454686ab0032) (w 0x2b2437e8701132a 0x409f8007005a 0x22342d188848033 0x199401480191112)) (q (w 0x9ec00381610ce6 0x742f780270b6a 0x4179802f00fe 0x332a00cc0030012) (w 0x102401280d51852 0x9ec0fb85ef0032 0x6600180090002 0x6bc010801b1255))) (q (q (w 0x13f407d401b83ee 0x86204818b01aa 0x642f7800b1d71 0x24003816104f6) (w 0xe45f7400b8002 0x17bc13d803318c6 0x25240058003000e 0x2a45f9400b8016)) (q (w 0x35ac3d04019800e 0x1fb2012c7a51fda 0x3fc0ee87f104b2 0x42c03f8cc88053) (w 0x1d3c350803b0586 0x3fb43d08025082e 0x3fc33280290f4a 0x9c1b7800102c2))))) (q (q (q (q (w 0x61406680070bde 0xc004827b003e 0x240fb80210016 0x83200fc0010006) (w 0x1d444a480151642 0x29200ac001035e 0x62010c0970cc2 0xbc01082990252)) (q (w 0x7c00a80010036 0x252400180090016 0x846314019803e 0x4ec005801f002a) (w 0xc00480190002 0x2609180038496 0x2adc3c48d691021 0x1cfc39a86c514ca))) (q (q (w 0x307c0bb400b8a66 0xc1058c091842 0xac64340158002 0x17bc13d80070012) (w 0xa9a00cc003098e 0x31d41c38e830b2a 0x6e00184c7000e 0x2646358c6508f6)) (q (w 0x321c07f8009000e 0x17bc13d80090032 0x647d480148033 0x51c635401f8006) (w 0x14a46328efb070e 0x1c0048003098e 0xb7c2ca86e28043 0x1c77d8c75070e)))) (q (q (q (w 0x306a012c003098e 0x8c1e381b11b0a 0x4100896f18ee 0x1d2443e40238006) (w 0x319400587ff0f1e 0x9ec2f7801f18be 0x131c179801d000e 0x6401185290006)) (q (w 0x64011865d0012 0x2e0048949003e 0x3a0c16685950e8d 0x2fbc2f78c6518ea) (w 0x14179801d04f6 0x242948007098e 0x16001800b00ca 0x17bc02f81c70041))) (q (q (w 0x194004800505e6 0x1600380030016 0x131c3a8800f1291 0x400181f50302) (w 0x22c00d400f85e6 0x660038efb18d6 0x3c05e85ef04f6 0x2c004800501fe)) (q (w 0x131c0198948800b 0x3e00580030012 0x319477d8d1918e9 0x7400380650012) (w 0xbcc13d85ef098e 0x26001800b001e 0x6e0018c1f0001 0x2400d80431a81)))))) (q (q (q (w 0x14069896f001e 0x4005806503ea 0x4f400a40058006 0x92004c0050002) (w 0x9ec6358e8308fe 0x321c77d80870bde 0xc00482f3009a 0x25bc0bb4007800e)) (q (w 0x390c107813b0422 0x1c0008003000a 0x30847cd80a2800f 0x4fc05a80371812) (w 0xc0028e43041e 0x11fc00c40098002 0x7400380730bde 0x1346358efb098e))) (q (q (w 0x4002800905e6 0x4403a40098006 0x664108896f04aa 0x87c2f780730012) (w 0x40028e43041e 0xfe4000c003000e 0x1600680008007 0x2003c0130001)) (w 0x1c00280d1002e 0x460d830e800b 0x280070006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h39 h55 h59 h61 h94 h95 h109 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575935 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3965,(R u1 Z9 1),(R u1 Z9 1)⟩,Z815,(R u98 Z1731 98),(R Z2911 u128 128)⟩,⟨⟨Z302,Z4042,Z302,Z302⟩,Z1021,Z2025,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z497,(R Z4124 u109 109),Z497,Z497⟩,Z1225,Z2266,Z3617⟩,⟨Z658,Z1421,Z2604,Z3875⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),Z2997⟩,⟨⟨Z332,Z4059,Z332,Z332⟩,(R u18 Z1077 18),Z2065,Z3339⟩,⟨⟨Z532,Z4140,Z532,Z532⟩,Z1268,Z2331,Z3704⟩,⟨Z724,Z1445,Z2678,Z3912⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4008,(R Z165 u2 2),(R Z165 u2 2)⟩,Z926,(R u39 Z1866 39),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z385,Z4076,Z385,Z385⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3464⟩,⟨⟨Z574,Z4157,Z574,Z574⟩,(R u82 Z1323 82),Z2375,Z3765⟩,⟨Z777,Z1512,Z2733,Z3929⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4025,(R u65 Z225 65),(R u65 Z225 65)⟩,Z970,(R u98 Z1948 98),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4097,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1197,Z2230,Z3542⟩,⟨Z620,(R Z1388 u95 95),Z2488,Z3830⟩,⟨Z793,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2799,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,Z819,(R u98 Z1737 98),(R u61 Z2930 61)⟩,⟨⟨(R u39 Z309 39),Z4046,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1051,Z2031,(R (R Z3229 u94 94) u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4128 u109 109),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1229,Z2270,Z3632⟩,⟨Z671,Z1427,(R (R Z2620 u55 55) u59 59),Z3897⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3988,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),Z3010⟩,⟨⟨Z347,Z4063,Z347,Z347⟩,(R u18 Z1089 18),Z2077,Z3378⟩,⟨⟨Z543,Z4145,Z543,Z543⟩,Z1282,Z2339,Z3721⟩,⟨(R (R Z748 u31 31) u47 47),(R u61 Z1465 61),Z2691,Z3916⟩⟩,⟨⟨⟨Z185,Z4012,Z185,Z185⟩,Z938,Z1905,Z3091⟩,⟨⟨Z396,Z4082,Z396,Z396⟩,Z1161,(R u98 Z2160 98),Z3489⟩,⟨⟨Z594,Z4161,Z594,Z594⟩,(R Z1337 u94 94),(R (R Z2456 u47 47) u64 64),Z3787⟩,⟨Z781,Z1516,(R (R Z2750 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4029,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z981 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u65 Z434 65),Z4101,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1210,Z2236,Z3560⟩,⟨Z630,Z1398,Z2537,Z3848⟩,⟨Z797,Z1659,Z2859,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3975,(R u65 Z29 65),(R u65 Z29 65)⟩,Z823,Z1746,Z2947⟩,⟨⟨(R u39 Z316 39),Z4050,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1063,Z2054,Z3323⟩,⟨⟨Z518,(R Z4132 u109 109),Z518,Z518⟩,Z1233,(R u61 Z2284 61),Z3641⟩,⟨Z704,Z1436,(R Z2643 u119 119),Z3902⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3996,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z907 82),(R u98 Z1836 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R Z351 u103 103),Z4068,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u82 Z1103 82),Z2117,Z3434⟩,⟨⟨Z547,Z4149,Z547,Z547⟩,(R u18 Z1293 18),Z2344,Z3741⟩,⟨Z752,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2697,Z3920⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4016,(R u1 Z199 1),(R u1 Z199 1)⟩,Z949,(R u34 Z1922 34),(R Z3095 u59 59)⟩,⟨⟨Z403,Z4086,Z403,Z403⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3496⟩,⟨⟨Z607,Z4165,Z607,Z607⟩,(R (R Z1363 u31 31) u59 59),Z2472,Z3794⟩,⟨Z785,Z1617,Z2778,Z3938⟩⟩,⟨⟨⟨Z262,Z4033,Z262,Z262⟩,(R u18 Z986 18),(R u39 Z2013 39),(R u61 Z3149 61)⟩,⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,Z2247,Z3577⟩,⟨Z634,Z1402,(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨Z807,(R u34 (R u1 Z1669 1) 34),(R (R Z2884 u55 55) u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3979,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 (R u1 Z836 1) 18),(R u39 Z1764 39),Z2965⟩,⟨⟨(R u39 Z320 39),(R Z4055 u109 109),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1070,(R Z2058 u103 103),Z3328⟩,⟨⟨Z524,Z4136,Z524,Z524⟩,Z1247,(R u61 Z2296 61),Z3683⟩,⟨Z719,Z1440,Z2655,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z914 82),(R u98 Z1840 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z378,Z4072,Z378,Z378⟩,(R u82 Z1121 82),(R u34 Z2131 34),Z3452⟩,⟨⟨Z556,Z4153,Z556,Z556⟩,(R u18 Z1303 18),Z2369,Z3761⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1499 u95 95) u125 125),(R u61 Z2708 61),Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4020,(R u1 Z207 1),(R u1 Z207 1)⟩,Z962,(R u98 Z1937 98),Z3113⟩,⟨⟨(R u1 Z414 1),Z4093,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1187,(R Z2218 u111 111),Z3521⟩,⟨Z615,Z1370,(R (R Z2484 u111 111) u128 128),Z3823⟩,⟨Z789,(R (R Z1630 u31 31) u64 64),Z2787,Z3943⟩⟩,⟨⟨⟨Z288,Z4037,Z288,Z288⟩,(R u82 Z1007 82),(R u39 Z2018 39),(R u61 Z3187 61)⟩,⟨⟨Z472,Z4120,Z472,Z472⟩,Z1218,Z2259,Z3602⟩,⟨Z647,Z1407,(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨Z811,(R u98 (R u65 Z1695 65) 98),(R (R Z2906 u119 119) u128 128),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3966,(R u1 Z12 1),(R u1 Z12 1)⟩,Z816,(R u98 Z1732 98),Z2912⟩,⟨⟨Z303,Z4043,Z303,Z303⟩,Z1023,Z2027,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z498,(R Z4125 u109 109),Z498,Z498⟩,Z1226,Z2267,Z3618⟩,⟨(R Z666 u109 109),Z1423,(R (R Z2615 u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3985,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1803 34),Z2998⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,(R u18 Z1081 18),Z2067,Z3352⟩,⟨⟨Z539,Z4141,Z539,Z539⟩,Z1273,Z2332,Z3706⟩,⟨Z735,Z1447,Z2679,Z3913⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,Z934,(R u39 Z1867 39),(R u123 Z3068 123)⟩,⟨⟨Z387,Z4077,Z387,Z387⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3465⟩,⟨⟨Z588,Z4158,Z588,Z588⟩,(R u82 Z1328 82),(R Z2377 u109 109),Z3773⟩,⟨Z778,Z1513,Z2736,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4026,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z971 18),(R u98 Z1949 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u1 Z423 1),Z4098,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1199,Z2231,Z3543⟩,⟨Z621,Z1394,Z2499,Z3831⟩,⟨Z794,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2802,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3971 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z820,(R u98 Z1739 98),(R u61 Z2931 61)⟩,⟨⟨(R u39 Z310 39),Z4047,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1053,Z2051,Z3317⟩,⟨⟨Z512,(R Z4129 u109 109),Z512,Z512⟩,Z1230,Z2271,Z3633⟩,⟨Z695,Z1428,(R u123 Z2622 123),Z3899⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3991,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z901 82),(R u98 Z1826 98),Z3013⟩,⟨⟨(R Z348 u103 103),Z4064,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u18 Z1093 18),Z2089,Z3395⟩,⟨⟨Z544,Z4146,Z544,Z544⟩,Z1285,Z2341,Z3722⟩,⟨(R (R Z749 u31 31) u47 47),(R u61 Z1466 61),Z2692,Z3917⟩⟩,⟨⟨⟨Z187,Z4013,Z187,Z187⟩,Z940,(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z400,(R Z4083 u109 109),Z400,Z400⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3491⟩,⟨⟨Z595,Z4162,Z595,Z595⟩,Z1341,(R (R Z2458 u47 47) u64 64),Z3789⟩,⟨Z782,Z1522,(R Z2751 u125 125),Z3935⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4030,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z983 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R u65 Z437 65),Z4102,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1211,Z2240,Z3561⟩,⟨Z631,Z1399,Z2538,Z3849⟩,⟨Z804,(R u34 (R u1 Z1663 1) 34),(R (R Z2880 u55 55) u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3976,(R u65 Z30 65),(R u65 Z30 65)⟩,Z824,(R u39 Z1751 39),(R u123 Z2953 123)⟩,⟨⟨Z317,Z4051,Z317,Z317⟩,Z1064,Z2055,Z3324⟩,⟨⟨Z519,Z4133,Z519,Z519⟩,Z1234,(R u61 Z2286 61),Z3665⟩,⟨Z706,Z1437,Z2647,Z3903⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3997 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z909 82),(R u98 Z1837 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R Z352 u103 103),(R Z4069 u109 109),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z1109 82),(R u34 Z2119 34),Z3439⟩,⟨⟨Z550,Z4150,Z550,Z550⟩,(R u18 Z1296 18),Z2345,Z3756⟩,⟨Z761,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2699,Z3921⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4017,(R u1 Z201 1),(R u1 Z201 1)⟩,Z950,(R u34 Z1924 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z404,Z4090,Z404,Z404⟩,Z1182,(R (R Z2193 u47 47) u59 59),Z3500⟩,⟨⟨Z612,Z4166,Z612,Z612⟩,(R (R Z1364 u31 31) u59 59),Z2474,Z3799⟩,⟨Z786,Z1623,Z2781,Z3939⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4034,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z997 82),(R u39 Z2014 39),Z3177⟩,⟨⟨(R u65 Z449 65),Z4117,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1215,Z2250,Z3578⟩,⟨Z643,Z1403,(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨Z808,(R u98 (R u65 Z1689 65) 98),Z2898,Z3958⟩⟩⟩,⟨⟨⟨⟨Z88,Z3980,Z88,Z88⟩,(R u18 (R u1 Z838 1) 18),(R Z1794 u103 103),Z2977⟩,⟨⟨Z328,Z4056,Z328,Z328⟩,Z1072,(R Z2059 u103 103),Z3333⟩,⟨⟨Z528,Z4137,Z528,Z528⟩,Z1260,(R Z2298 u47 47),Z3684⟩,⟨(R Z720 u94 94),Z1442,Z2664,(R Z3908 u109 109)⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,(R u82 (R Z916 u66 66) 82),Z1850,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z380,Z4073,Z380,Z380⟩,(R Z1126 u94 94),(R u34 Z2134 34),Z3460⟩,⟨⟨Z562,Z4154,Z562,Z562⟩,(R u18 Z1306 18),Z2370,Z3762⟩,⟨(R (R Z774 u95 95) u111 111),Z1501,(R u61 Z2709 61),Z3925⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4021,(R u1 Z211 1),(R u1 Z211 1)⟩,Z965,(R u98 Z1942 98),(R Z3123 u128 128)⟩,⟨⟨(R u1 Z415 1),Z4094,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1190,Z2223,Z3536⟩,⟨Z616,(R u123 Z1371 123),(R (R Z2485 u111 111) u128 128),Z3826⟩,⟨Z790,(R (R Z1631 u31 31) u64 64),Z2788,Z3944⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4039,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1008 82),(R u39 Z2019 39),Z3195⟩,⟨⟨Z486,Z4121,Z486,Z486⟩,Z1222,Z2261,Z3613⟩,⟨Z650,Z1411,(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z812,(R u34 Z1723 34),(R (R Z2907 u119 119) u128 128),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3967,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z817,(R u98 Z1735 98),(R u61 Z2918 61)⟩,⟨⟨Z306,Z4044,Z306,Z306⟩,Z1038,Z2028,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z501,(R Z4126 u109 109),Z501,Z501⟩,Z1227,Z2268,Z3619⟩,⟨(R Z669 u109 109),Z1425,(R (R Z2616 u55 55) u59 59),Z3895⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z3003⟩,⟨⟨Z340,Z4061,Z340,Z340⟩,(R u18 Z1083 18),Z2068,Z3355⟩,⟨⟨Z541,Z4143,Z541,Z541⟩,Z1274,Z2333,Z3716⟩,⟨(R Z746 u47 47),(R u61 Z1454 61),Z2680,Z3914⟩⟩,⟨⟨⟨Z175,Z4010,Z175,Z175⟩,Z935,Z1877,Z3071⟩,⟨⟨Z391,Z4078,Z391,Z391⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3467⟩,⟨⟨Z590,Z4159,Z590,Z590⟩,(R u82 Z1329 82),Z2435,Z3774⟩,⟨Z779,Z1514,(R (R Z2747 u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4027,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z972 18),(R u98 Z1950 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u1 Z424 1),Z4099,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1200,Z2233,Z3553⟩,⟨Z622,Z1395,Z2513,Z3832⟩,⟨Z795,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2804,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3972,(R u65 Z27 65),(R u65 Z27 65)⟩,Z821,(R u98 Z1740 98),(R u123 Z2940 123)⟩,⟨⟨Z314,Z4048,Z314,Z314⟩,Z1057,Z2052,Z3318⟩,⟨⟨Z513,(R Z4130 u109 109),Z513,Z513⟩,Z1231,Z2273,Z3635⟩,⟨Z701,Z1432,Z2624,Z3900⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z903 82),(R u98 Z1827 98),Z3015⟩,⟨⟨(R Z349 u103 103),Z4065,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u18 Z1094 18),(R Z2112 u109 109),Z3397⟩,⟨⟨Z545,Z4147,Z545,Z545⟩,Z1288,Z2342,Z3724⟩,⟨(R (R Z750 u31 31) u47 47),(R u61 Z1467 61),Z2693,Z3918⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4014,(R Z190 u66 66),(R Z190 u66 66)⟩,Z941,(R u34 Z1911 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z401,(R Z4084 u109 109),Z401,Z401⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3493⟩,⟨⟨Z598,Z4163,Z598,Z598⟩,Z1349,(R (R Z2459 u47 47) u64 64),Z3791⟩,⟨Z783,Z1525,(R (R Z2752 u119 119) u125 125),Z3936⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4031,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z984 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u65 Z440 65),(R Z4114 u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,Z2241,Z3572⟩,⟨Z632,Z1400,Z2539,Z3854⟩,⟨Z805,(R u34 (R u1 Z1666 1) 34),(R (R Z2881 u55 55) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3977,(R u65 Z31 65),(R u65 Z31 65)⟩,Z825,Z1754,(R u123 Z2954 123)⟩,⟨⟨(R u39 Z318 39),Z4052,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1065,Z2056,Z3325⟩,⟨⟨Z521,Z4134,Z521,Z521⟩,Z1235,(R u61 Z2293 61),Z3670⟩,⟨Z715,Z1438,Z2652,Z3904⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3998 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z910 82),(R u98 Z1838 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z353,Z4070,Z353,Z353⟩,(R u82 Z1114 82),(R u34 Z2125 34),Z3445⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,(R u18 Z1297 18),Z2367,Z3758⟩,⟨(R Z771 u95 95),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2700,Z3922⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4018,(R u1 Z205 1),(R u1 Z205 1)⟩,Z951,(R u98 Z1932 98),(R u123 Z3100 123)⟩,⟨⟨Z405,Z4091,Z405,Z405⟩,Z1184,(R (R Z2195 u47 47) u59 59),Z3506⟩,⟨⟨Z613,Z4167,Z613,Z613⟩,(R (R Z1366 u31 31) u59 59),Z2476,Z3811⟩,⟨Z787,(R (R Z1628 u31 31) u64 64),Z2782,Z3940⟩⟩,⟨⟨⟨Z275,Z4035,Z275,Z275⟩,(R u82 Z998 82),(R u39 Z2016 39),(R u61 Z3183 61)⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,Z2254,Z3579⟩,⟨Z645,Z1404,(R u34 (R u18 Z2561 18) 34),Z3862⟩,⟨Z809,(R u98 (R u65 Z1692 65) 98),Z2901,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3981,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 (R u1 Z840 1) 18),Z1799,Z2990⟩,⟨⟨Z329,Z4057,Z329,Z329⟩,Z1075,(R Z2060 u103 103),Z3335⟩,⟨⟨Z529,Z4138,Z529,Z529⟩,Z1262,Z2329,Z3686⟩,⟨(R Z721 u94 94),Z1443,Z2670,Z3909⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,Z917,Z1852,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z382,Z4074,Z382,Z382⟩,Z1129,(R u34 Z2137 34),Z3462⟩,⟨⟨Z564,Z4155,Z564,Z564⟩,(R u82 Z1316 82),Z2371,Z3763⟩,⟨(R (R Z775 u95 95) u111 111),Z1502,(R u61 Z2720 61),Z3926⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4023,(R u1 Z213 1),(R u1 Z213 1)⟩,Z966,(R u98 Z1943 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u1 Z417 1),Z4095,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1191,Z2226,Z3539⟩,⟨Z617,Z1381,(R (R Z2486 u111 111) u128 128),Z3828⟩,⟨Z791,Z1649,Z2793,Z3945⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4040 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1009 82),(R u39 Z2020 39),Z3220⟩,⟨⟨Z489,Z4122,Z489,Z489⟩,Z1223,Z2262,Z3614⟩,⟨Z652,Z1412,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨Z813,(R u34 (R Z1729 u2 2) 34),(R (R Z2909 u119 119) u128 128),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3968,(R u65 Z24 65),(R u65 Z24 65)⟩,Z818,(R u98 Z1736 98),(R u61 Z2919 61)⟩,⟨⟨Z308,Z4045,Z308,Z308⟩,Z1048,Z2029,(R (R Z3228 u94 94) u125 125)⟩,⟨⟨(R Z509 u66 66),(R Z4127 u109 109),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1228,Z2269,Z3620⟩,⟨(R Z670 u109 109),Z1426,(R (R Z2619 u55 55) u59 59),Z3896⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3987,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z894 18),(R u34 Z1814 34),Z3004⟩,⟨⟨Z343,Z4062,Z343,Z343⟩,(R u18 Z1087 18),Z2076,Z3359⟩,⟨⟨Z542,Z4144,Z542,Z542⟩,Z1280,Z2338,Z3719⟩,⟨(R (R Z747 u31 31) u47 47),(R u61 Z1457 61),Z2683,Z3915⟩⟩,⟨⟨⟨Z184,Z4011,Z184,Z184⟩,Z936,(R (R Z1900 u103 103) u109 109),Z3086⟩,⟨⟨Z395,Z4081,Z395,Z395⟩,Z1156,(R u98 Z2158 98),Z3488⟩,⟨⟨Z593,Z4160,Z593,Z593⟩,(R u82 Z1334 82),Z2453,Z3784⟩,⟨Z780,Z1515,(R (R Z2748 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4028,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z973 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R u1 Z426 1),Z4100,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1202,Z2235,Z3559⟩,⟨Z628,Z1397,Z2525,Z3842⟩,⟨Z796,(R (R Z1657 u95 95) u128 128),Z2805,(R Z3951 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3974,(R u65 Z28 65),(R u65 Z28 65)⟩,Z822,(R u98 (R Z1745 u66 66) 98),(R u123 Z2942 123)⟩,⟨⟨(R u39 Z315 39),Z4049,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1058,Z2053,Z3321⟩,⟨⟨Z517,(R Z4131 u109 109),Z517,Z517⟩,Z1232,(R u61 Z2282 61),Z3639⟩,⟨Z702,Z1433,(R u123 Z2635 123),Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z906 82),(R u98 Z1829 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R Z350 u103 103),Z4066,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u18 Z1095 18),(R Z2115 u109 109),Z3399⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,(R u18 Z1290 18),Z2343,Z3726⟩,⟨Z751,Z1490,Z2696,Z3919⟩⟩,⟨⟨⟨Z194,Z4015,Z194,Z194⟩,Z948,(R u34 Z1917 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z402,Z4085,Z402,Z402⟩,(R (R Z1180 u95 95) u119 119),Z2170,Z3495⟩,⟨⟨Z606,Z4164,Z606,Z606⟩,Z1355,(R (R Z2460 u47 47) u64 64),Z3792⟩,⟨Z784,Z1606,Z2753,Z3937⟩⟩,⟨⟨⟨Z249,Z4032,Z249,Z249⟩,(R u18 Z985 18),Z2011,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,Z2242,Z3575⟩,⟨Z633,Z1401,(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨Z806,(R u34 (R u1 Z1668 1) 34),(R (R Z2883 u55 55) u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3978,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 (R u1 Z833 1) 18),(R u39 Z1763 39),(R Z2963 u125 125)⟩,⟨⟨(R u39 Z319 39),Z4054,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1069,Z2057,Z3327⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,Z1239,(R u61 Z2295 61),Z3680⟩,⟨(R Z718 u94 94),Z1439,Z2653,Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3999,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z912 82),(R u98 Z1839 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z377,Z4071,Z377,Z377⟩,(R u82 Z1115 82),(R u34 Z2128 34),Z3449⟩,⟨⟨Z555,Z4152,Z555,Z555⟩,(R u18 Z1299 18),Z2368,Z3760⟩,⟨(R Z772 u111 111),(R (R Z1498 u94 94) u125 125),(R u61 Z2705 61),Z3923⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4019,(R u1 Z206 1),(R u1 Z206 1)⟩,Z961,(R u98 Z1936 98),(R u123 Z3101 123)⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,Z1186,(R (R Z2196 u47 47) u59 59),Z3517⟩,⟨Z614,(R (R Z1367 u31 31) u59 59),(R (R Z2482 u111 111) u128 128),Z3813⟩,⟨Z788,(R (R Z1629 u31 31) u64 64),Z2783,Z3942⟩⟩,⟨⟨⟨Z287,Z4036,Z287,Z287⟩,(R u82 Z1000 82),(R u39 Z2017 39),(R u61 Z3184 61)⟩,⟨⟨Z460,Z4119,Z460,Z460⟩,Z1217,Z2256,Z3601⟩,⟨Z646,Z1406,(R u98 (R u82 Z2577 82) 98),Z3863⟩,⟨Z810,(R u98 (R u65 Z1694 65) 98),Z2904,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),Z2992⟩,⟨⟨Z331,Z4058,Z331,Z331⟩,Z1076,Z2064,Z3337⟩,⟨⟨Z531,Z4139,Z531,Z531⟩,Z1267,Z2330,Z3688⟩,⟨(R Z723 u94 94),Z1444,Z2673,Z3911⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4007,(R Z164 u2 2),(R Z164 u2 2)⟩,Z922,(R u39 Z1854 39),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z383,Z4075,Z383,Z383⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3463⟩,⟨⟨Z565,Z4156,Z565,Z565⟩,(R u82 Z1322 82),Z2374,Z3764⟩,⟨(R (R Z776 u95 95) u111 111),Z1503,Z2732,Z3927⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4024 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,Z967,(R u98 Z1944 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u1 Z420 1),Z4096,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1192,Z2229,Z3540⟩,⟨Z618,(R u123 Z1383 123),(R Z2487 u128 128),Z3829⟩,⟨Z792,(R (R Z1653 u94 94) u95 95),Z2794,Z3946⟩⟩,⟨⟨⟨Z300,Z4041,Z300,Z300⟩,(R u82 Z1011 82),(R u39 Z2021 39),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z491,Z4123,Z491,Z491⟩,Z1224,Z2265,Z3616⟩,⟨Z656,Z1413,Z2594,Z3872⟩,⟨Z814,(R u98 Z1730 98),(R (R Z2910 u119 119) u128 128),Z3964⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
