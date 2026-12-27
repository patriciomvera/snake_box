import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2576201 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117658213859356) (lf 90119) (lf 90119)) (lf 1876137) (lf 1876181) (lf 68727060930637)) (node (node (lf 7674638256168252833928) (lf 123156980039726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 132505178546321) (lf 876635)) (node (node (lf 119307817394325) (lf 16107044931) (lf 119307817394325) (lf 119307817394325)) (lf 7852204085) (lf 53332287234073) (lf 3522863)) (node (lf 87421577519247) (lf 3959775259) (lf 15101305049) (lf 3506545))) (node (node (node (lf 109962438312073) (lf 105563719991326) (lf 109962438312073) (lf 109962438312073)) (lf 127005875364007) (lf 13490512009) (lf 1990771)) (node (node (lf 14161207443) (lf 12214640694) (lf 14161207443) (lf 14161207443)) (lf 96768768655502) (lf 133605092909203) (lf 2040001)) (node (node (lf 32437673615379) (lf 123159932829786) (lf 32437673615379) (lf 32437673615379)) (lf 1396146674501828630) (lf 136903761928345) (lf 3227973)) (node (lf 53330676293663) (lf 35738221977629) (lf 958565) (lf 3383707))) (node (node (node (lf 1171471) (lf 12214255651) (lf 1171471) (lf 1171471)) (lf 15637815465) (lf 5167996941) (lf 68727597867123)) (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 14832836821) (lf 3383707)) (node (node (lf 981871590655615122) (lf 15435874405) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558553) (lf 120960977551514) (lf 3359063)) (node (lf 106113677910169) (lf 35738222010417) (lf 127558852591782) (lf 133050571571216))) (node (node (node (lf 44532435656719) (lf 15436374118) (lf 44532435656719) (lf 44532435656719)) (lf 1417261) (lf 183623811153934) (lf 1693419988130136120)) (node (node (lf 100615985488019) (lf 133053792796736) (lf 100615985488019) (lf 100615985488019)) (lf 133602945179827) (lf 972895731106496662) (lf 3522847)) (node (node (lf 121508719730837) (lf 133056611369066) (lf 121508719730837) (lf 121508719730837)) (lf 101717107875993) (lf 121510733389981) (lf 3342691)) (node (lf 1335331) (lf 680003) (lf 136904835915945) (lf 10201374744)))) (node (node (node (node (lf 9518817198302440800262) (lf 15369207836) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1026919682631073954) (lf 6912925767) (lf 132507057873069)) (node (node (lf 3422724115) (lf 128654538260526) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 47834460741651) (lf 8389566573)) (node (node (lf 119309428007049) (lf 16643981379) (lf 119309428007049) (lf 119309428007049)) (lf 12685058227) (lf 119311441764505) (lf 3424567)) (node (lf 87971601760398) (lf 102816351084699) (lf 15101272273) (lf 3252619))) (node (node (node (lf 2885902347) (lf 119857371365406) (lf 2885902347) (lf 2885902347)) (lf 1384489) (lf 14564270217) (lf 7718199347)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688749) (lf 8929206032956583854226) (lf 136355549806784)) (node (node (lf 85232590957988797898440714) (lf 128657491050586) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 101717107957911) (lf 6241869907) (lf 3162443)) (node (lf 35736342732817) (lf 68723839311901) (lf 2007269) (lf 10939924496))) (node (node (node (lf 2080497675) (lf 12885426211) (lf 2080497675) (lf 2080497675)) (lf 8560118009301034123400) (lf 7315628109) (lf 112434676543674628493180980)) (node (node (lf 47830836371475) (lf 136351925076026) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607919) (lf 14832803989) (lf 3522833)) (node (node (lf 85837127663781805736280084) (lf 16241279077) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279136281) (lf 53332555817037) (lf 3539287)) (node (lf 123708011454623) (lf 1441187618644951072) (lf 62129454243913) (lf 86871619387416))) (node (node (node (lf 114908697059469) (lf 16241279011) (lf 114908697059469) (lf 114908697059469)) (lf 7315234859) (lf 6510223437) (lf 16712114361)) (node (node (lf 819742003801809042) (lf 14362894422) (lf 819742003801809042) (lf 819742003801809042)) (lf 102816619585683) (lf 118211594469526) (lf 3260709)) (node (node (lf 8117414157133615939732) (lf 136355548954736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 1008927827197329564) (lf 3506535)) (node (lf 811043) (lf 1728707) (lf 1925227) (lf 131951596797976)))) (node (node (node (node (lf 1006706695) (lf 133051376877596) (lf 1006706695) (lf 1006706695)) (lf 56628540153895) (lf 1646665) (lf 1657386792527921232)) (node (node (lf 3422773267) (lf 11677958190) (lf 3422773267) (lf 3422773267)) (lf 1360113478899384334) (lf 120410953392339) (lf 8389500989)) (node (node (lf 7969822186296669536392) (lf 119861129461846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622741) (lf 136903762043081) (lf 3350935)) (node (lf 18144022470673) (lf 846779546229620890) (lf 106994141370980030466244642) (lf 3506553))) (node (node (node (lf 24740957921293) (lf 126454441230366) (lf 24740957921293) (lf 24740957921293)) (lf 7046832169) (lf 99740291233316286277107722) (lf 134706483585203)) (node (node (lf 117108525703317) (lf 105565599039546) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446959) (lf 7852433491) (lf 3285391)) (node (node (lf 102814874558611) (lf 14630748250) (lf 102814874558611) (lf 102814874558611)) (lf 101167352135830) (lf 6107586587) (lf 3440975)) (node (lf 53328528744465) (lf 103916399665309) (lf 1612345848116068390) (lf 105562780467216))) (node (node (node (lf 3154239495) (lf 1335363) (lf 3154239495) (lf 3154239495)) (lf 102816082665643) (lf 13758980237) (lf 1117027414004498644)) (node (node (lf 47832447049751) (lf 117660629778496) (lf 47832447049751) (lf 47832447049751)) (lf 106114751733905) (lf 48934106488855) (lf 3326235)) (node (node (lf 121506572230805) (lf 1015909) (lf 121506572230805) (lf 121506572230805)) (lf 66524816023593) (lf 68725987057749) (lf 3440993)) (node (lf 106113677893777) (lf 12953559201) (lf 66528037642281) (lf 100065759117336))) (node (node (node (lf 114908697043081) (lf 1335420) (lf 114908697043081) (lf 114908697043081)) (lf 7315365933) (lf 6510223377) (lf 1121530463204868280)) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (lf 6863008549520194945170) (lf 53332287348809) (lf 3162411)) (node (node (lf 1302559) (lf 16644014200) (lf 1302559) (lf 1302559)) (lf 9150449853405433594024) (lf 1843297) (lf 3309929)) (node (lf 1859747) (lf 1646787) (lf 130307900137643) (lf 86871887822876)))) (node (node (node (node (lf 92919001391241) (lf 10940039198) (lf 92919001391241) (lf 92919001391241)) (lf 88859811120682653817520134) (lf 7047159881) (lf 16175177961)) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (lf 97318524477583) (lf 120410819158163) (lf 68726792364093)) (node (node (lf 17044376608787) (lf 131955757547606) (lf 17044376608787) (lf 17044376608787)) (lf 9002857885867424759956) (lf 136903762026649) (lf 3506497)) (node (lf 35736342749209) (lf 35738222026797) (lf 8929278099347788546210) (lf 3219847))) (node (node (node (lf 112711552966797) (lf 136350046027806) (lf 112711552966797) (lf 112711552966797)) (lf 11342766217) (lf 1679437) (lf 134156727763122)) (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 14564368595) (lf 3449251)) (node (node (lf 120407194820755) (lf 131956428636256) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 121510733373595) (lf 3162451)) (node (lf 88521357631633) (lf 864795044787683500) (lf 127008828350631) (lf 123154966773776))) (node (node (node (lf 10604380303) (lf 14631067738) (lf 10604380303) (lf 10604380303)) (lf 837765199746654370) (lf 15906611405) (lf 2039929)) (node (node (lf 118207768879251) (lf 15369502784) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 1540278906820018198) (lf 3408159)) (node (node (lf 121506840682645) (lf 133056342933606) (lf 121506840682645) (lf 121506840682645)) (lf 136901614297269) (lf 123709890978005) (lf 3539297)) (node (lf 123705863905425) (lf 869298094524989600) (lf 136905372803303) (lf 13087473688))) (node (node (node (lf 7674566190327676371080) (lf 11677491246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218155) (lf 62128917192721) (lf 1024059)) (node (node (lf 84122774184073) (lf 15435874371) (lf 84122774184073) (lf 84122774184073)) (lf 4094074931) (lf 66526426882073) (lf 3359023)) (node (lf 1288047087694561294) (lf 4094124083) (lf 1585320401323098192) (lf 3375473)) (node (lf 1417379) (lf 1745097) (lf 129758144315562) (lf 102265050841116))))) (node (node (node (node (node (lf 155659) (lf 119857237147676) (lf 155659) (lf 155659)) (lf 1482925) (lf 1026937276964864194) (lf 68727060930605)) (node (node (lf 1204243) (lf 11677769774) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 132506252353681) (lf 876603)) (node (node (lf 101715094446217) (lf 16107724912) (lf 101715094446217) (lf 101715094446217)) (lf 4094074901) (lf 66526963769369) (lf 3277107)) (node (lf 720663361889681550) (lf 103916399648939) (lf 123709890961569) (lf 3539313))) (node (node (node (lf 1812062219) (lf 10603749406) (lf 1812062219) (lf 1812062219)) (lf 819750800968704162) (lf 14564335817) (lf 7852679251)) (node (node (lf 12013756563) (lf 15369420854) (lf 12013756563) (lf 12013756563)) (lf 96218677297294) (lf 133605361344659) (lf 1974497)) (node (node (lf 32437673615371) (lf 14630559834) (lf 32437673615371) (lf 32437673615371)) (lf 1396146674501730326) (lf 9150593986187843240136) (lf 3260741)) (node (lf 18143888220177) (lf 68723839311925) (lf 1876195) (lf 83572547584016))) (node (node (node (lf 25840603766799) (lf 12215148598) (lf 25840603766799) (lf 25840603766799)) (lf 12416524425) (lf 6241787981) (lf 66528306159669)) (node (node (lf 30238247673863) (lf 128655343566906) (lf 30238247673863) (lf 30238247673863)) (lf 97318524493969) (lf 16443449557) (lf 3293455)) (node (node (lf 981886983952621714) (lf 15705350250) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524816023607) (lf 120410617757850) (lf 3424599)) (node (lf 123705863954585) (lf 1441187618913452080) (lf 127008761233574) (lf 136349106503696))) (node (node (node (lf 82209907429036952849072140) (lf 15704809578) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288703019) (lf 183623811121166) (lf 1693419987324829752)) (node (node (lf 118208171532435) (lf 136352327729216) (lf 118208171532435) (lf 118208171532435)) (lf 102816485367955) (lf 118761685926038) (lf 3178789)) (node (node (lf 121508719730829) (lf 136355146301546) (lf 121508719730829) (lf 121508719730829)) (lf 136901614297257) (lf 123709890928797) (lf 3359079)) (node (lf 319523) (lf 811075) (lf 132506789159081) (lf 15369175064)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 127008023060679) (lf 130307900154029)) (node (node (lf 1812127763) (lf 131953073193006) (lf 1812127763) (lf 1812127763)) (lf 26941189316623) (lf 63228026216531) (lf 8389566557)) (node (node (lf 6789122479188201341064) (lf 16644595832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170901) (lf 123709622509769) (lf 3473719)) (node (lf 87421510402190) (lf 103366643826858) (lf 15101272225) (lf 3375481))) (node (node (node (lf 5033385995) (lf 123155906297886) (lf 5033385995) (lf 5033385995)) (lf 3825541159) (lf 15638012041) (lf 63228563054643)) (node (node (lf 86321931657363) (lf 133053121708086) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 1744981) (lf 3162371)) (node (node (lf 87421711769747) (lf 131956025983066) (lf 87421711769747) (lf 87421711769747)) (lf 101717107859607) (lf 6241869899) (lf 3244363)) (node (lf 53328528777233) (lf 106115557187765) (lf 1892455) (lf 95667175669776))) (node (node (node (lf 3154239499) (lf 12886237248) (lf 3154239499) (lf 3154239499)) (lf 1400875) (lf 14027432139) (lf 136905641320661)) (node (node (lf 47832446984211) (lf 12483264570) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849681) (lf 9003002018649834406036) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 16242221170) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35737953542169) (lf 68725987057755) (lf 3318163)) (node (lf 88521223381137) (lf 11806208974138999439392) (lf 62129454243881) (lf 10200834072))) (node (node (node (lf 97316511015049) (lf 16241680498) (lf 97316511015049) (lf 97316511015049)) (lf 4094042157) (lf 7583965261) (lf 136905641238713)) (node (node (lf 963857191877664914) (lf 14630469699) (lf 963857191877664914) (lf 963857191877664914)) (lf 133603213631667) (lf 1777753) (lf 3309861)) (node (node (lf 8117414157133615939724) (lf 16107143280) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288604825) (lf 1008927827197264028) (lf 3539303)) (node (lf 1368227) (lf 1859779) (lf 7315742795) (lf 133051108442136)))) (node (node (node (node (lf 1543626759) (lf 136349911810076) (lf 1543626759) (lf 1543626759)) (lf 30239724199943) (lf 7047028807) (lf 1657386792527921200)) (node (node (lf 5570256915) (lf 102266795671606) (lf 5570256915) (lf 5570256915)) (lf 1360112928808026126) (lf 133605092925651) (lf 8389369917)) (node (node (lf 7969822190145161576584) (lf 123159664394326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16443187381) (lf 119311441666201) (lf 3375425)) (node (lf 35736342749213) (lf 102816283967642) (lf 133606435250403) (lf 3539321))) (node (node (node (lf 42333143965709) (lf 128653464518686) (lf 42333143965709) (lf 42333143965709)) (lf 7046897705) (lf 129207314784459) (lf 133605898215603)) (node (node (lf 954862087250813074) (lf 12482797626) (lf 954862087250813074) (lf 954862087250813074)) (lf 62125695688721) (lf 6241853525) (lf 3293443)) (node (node (lf 120407060603027) (lf 15369764960) (lf 120407060603027) (lf 120407060603027)) (lf 101167352037526) (lf 6107521051) (lf 3457359)) (node (lf 53330676293657) (lf 103916399599773) (lf 1612345298024710182) (lf 9664225296))) (node (node (node (lf 3154370575) (lf 1597603) (lf 3154370575) (lf 3154370575)) (lf 129204361732267) (lf 14832771277) (lf 1117027414004498612)) (node (node (lf 47832446984199) (lf 119859653066816) (lf 47832446984199) (lf 47832446984199)) (lf 132503030800529) (lf 1540279456911474758) (lf 3391773)) (node (node (lf 103914386186381) (lf 1876092) (lf 103914386186381) (lf 103914386186381)) (lf 66524816023577) (lf 53332555767837) (lf 3473761)) (node (lf 123705863938193) (lf 12953526449) (lf 108807456308923179341512744) (lf 102264782405656))) (node (node (node (lf 114910844559501) (lf 100067235512366) (lf 114910844559501) (lf 114910844559501)) (lf 11879686315) (lf 7583965201) (lf 1024115)) (node (node (lf 48930482233367) (lf 827459) (lf 48930482233367) (lf 48930482233367)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3244331)) (node (lf 17044242358287) (lf 9150418326558640242840) (lf 53332555800657) (lf 3342697)) (node (lf 827437) (lf 1679555) (lf 129207851638955) (lf 10940022812)))) (node (node (node (node (lf 110511187435657) (lf 95668115193886) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 14027399367) (lf 16175177905)) (node (node (lf 14161191059) (lf 117659958689846) (lf 14161191059) (lf 14161191059)) (lf 96218744414351) (lf 133604958691475) (lf 14020088509751603462204)) (node (node (lf 17044376608779) (lf 133055269191766) (lf 17044376608779) (lf 17044376608779)) (lf 1499191) (lf 136904298930377) (lf 3522881)) (node (lf 53328528793625) (lf 35738222026781) (lf 827491) (lf 3342715))) (node (node (node (lf 94568470151309) (lf 10604216350) (lf 94568470151309) (lf 94568470151309)) (lf 15637749927) (lf 5436448843) (lf 1099011914909499570)) (node (node (lf 17044108140563) (lf 123157785346106) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783085) (lf 14832804051) (lf 3482023)) (node (node (lf 120409073901723) (lf 133055940280416) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 120410684874907) (lf 3277139)) (node (lf 106113677910173) (lf 851282596235411612) (lf 127558852821190) (lf 126453501706256))) (node (node (node (lf 11678122127) (lf 15033720928) (lf 11678122127) (lf 11678122127)) (lf 1053937981860438178) (lf 15906480269) (lf 66527500640313)) (node (node (lf 100615985504407) (lf 126456722931776) (lf 100615985504407) (lf 100615985504407)) (lf 63225610018867) (lf 119311441748167) (lf 3440927)) (node (node (lf 121508719763613) (lf 136354877866086) (lf 121508719763613) (lf 121508719763613)) (lf 106115288719529) (lf 123709890977997) (lf 3162467)) (node (lf 123708011454617) (lf 1597507) (lf 132506789404873) (lf 117657945423896))) (node (node (node (lf 7674638247921714299016) (lf 13087653934) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 123709085556881) (lf 942187)) (node (node (lf 101715094462613) (lf 15436636262) (lf 101715094462613) (lf 101715094462613)) (lf 7852171315) (lf 66526963769429) (lf 3440943)) (node (lf 1288046537603203086) (lf 4094124075) (lf 1585320401323098144) (lf 3441009)) (node (lf 1482915) (lf 1876169) (lf 129207784521898) (lf 105563585773596))))) (node (node (node (node (node (lf 548875) (lf 123155772080156) (lf 548875) (lf 548875)) (lf 1876141) (lf 1630279) (lf 110016824868412175078228012)) (node (node (lf 1543675923) (lf 15369355310) (lf 1543675923) (lf 1543675923)) (lf 15906218125) (lf 1080987069898653896) (lf 745531)) (node (node (lf 119307280490633) (lf 16241279043) (lf 119307280490633) (lf 119307280490633)) (lf 7852236853) (lf 123709622509781) (lf 3309875)) (node (lf 87971601793174) (lf 103916399648923) (lf 15101305041) (lf 3178869))) (node (node (node (lf 2885804043) (lf 13087522846) (lf 2885804043) (lf 2885804043)) (lf 1035923583082487970) (lf 15638077641) (lf 7852679219)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 8043744303020015894674) (lf 1974465)) (node (node (lf 50029859659787) (lf 15369715802) (lf 50029859659787) (lf 50029859659787)) (lf 1396146124410372118) (lf 9150593986187708924056) (lf 3293509)) (node (lf 35736342732825) (lf 35738221912093) (lf 1908965) (lf 85771570872336))) (node (node (node (lf 2080514063) (lf 12482723875) (lf 2080514063) (lf 2080514063)) (lf 15637881001) (lf 7315529805) (lf 68727597867061)) (node (node (lf 47832447000599) (lf 131953878499386) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 14564368533) (lf 3457297)) (node (node (lf 1286173) (lf 16107044965) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 1810525) (lf 3473751)) (node (lf 106113677910161) (lf 1441187618913452064) (lf 1908841) (lf 9664692240))) (node (node (node (lf 79724190736521) (lf 16107044899) (lf 79724190736521) (lf 79724190736521)) (lf 4094009387) (lf 183623408467982) (lf 16712114409)) (node (node (lf 118209782145171) (lf 12885917760) (lf 118209782145171) (lf 118209782145171)) (lf 133603213615283) (lf 972895731106496662) (lf 3195173)) (node (node (lf 6936696433977169445004) (lf 15704490090) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614297241) (lf 123709890863261) (lf 3424615)) (node (lf 352291) (lf 1630403) (lf 9150634525732254580904) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 128653330300956) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 117661167575234) (lf 1080994217999302828)) (node (node (lf 3422740499) (lf 133052584837166) (lf 3422740499) (lf 3422740499)) (lf 1360113478899417126) (lf 50033618214931) (lf 8389566525)) (node (node (lf 7969714099905612644488) (lf 1015875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443154611) (lf 136904298930391) (lf 3506487)) (node (lf 1318945) (lf 103366643826842) (lf 1013430876934635680) (lf 3424633))) (node (node (node (lf 5033517067) (lf 10604027934) (lf 5033517067) (lf 5033517067)) (lf 3825606697) (lf 1663051) (lf 134706483716307)) (node (node (lf 99516071190675) (lf 136351656640566) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688745) (lf 5973385299) (lf 3187075)) (node (node (lf 102815008792731) (lf 133055537627226) (lf 102815008792731) (lf 102815008792731)) (lf 100617327796375) (lf 6241869851) (lf 3342667)) (node (lf 53330676293661) (lf 106115557187757) (lf 1612345848116297798) (lf 100065222246416))) (node (node (node (lf 25840603750407) (lf 548899) (lf 25840603750407) (lf 25840603750407)) (lf 25841543503883) (lf 14832738507) (lf 136905641320629)) (node (node (lf 30238650327047) (lf 12885450816) (lf 30238650327047) (lf 30238650327047)) (lf 106114751766673) (lf 1761367) (lf 3522841)) (node (node (lf 86322065875085) (lf 16643981413) (lf 86322065875085) (lf 86322065875085)) (lf 66524816023605) (lf 53332555816989) (lf 3375457)) (node (lf 106113677893785) (lf 12953559225) (lf 66527500755017) (lf 10939990040))) (node (node (node (lf 114908697059465) (lf 16644333688) (lf 114908697059465) (lf 114908697059465)) (lf 3288702989) (lf 6510223433) (lf 16712016089)) (node (node (lf 963870386017198226) (lf 14631329882) (lf 963870386017198226) (lf 963870386017198226)) (lf 133602945163411) (lf 53332287348821) (lf 3326245)) (node (node (lf 8117414155484147122316) (lf 136355683172466) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136902151184537) (lf 995415378645057692) (lf 3178857)) (node (lf 1400995) (lf 696397) (lf 7181262891) (lf 136349643374616)))) (node (node (node (node (lf 2617368583) (lf 10469998620) (lf 2617368583) (lf 2617368583)) (lf 56628540203047) (lf 5973352521) (lf 1657386792527724592)) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (lf 97318524510375) (lf 118211795902611) (lf 68727329366077)) (node (node (lf 7969822190145161560200) (lf 126458199326806) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685058197) (lf 136903762043033) (lf 3440961)) (node (lf 53328528793629) (lf 1548349) (lf 8634112179769926238370) (lf 3162491))) (node (node (node (lf 95118293082253) (lf 131951999451166) (lf 95118293082253) (lf 95118293082253)) (lf 11879653543) (lf 119860459299010) (lf 134156727894226)) (node (node (lf 954862087519248530) (lf 13087752250) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446957) (lf 5973385237) (lf 3326211)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 100617260679318) (lf 121510733439179) (lf 3490127)) (node (lf 53330676293649) (lf 106115557138589) (lf 128108608643271) (lf 13087408144))) (node (node (node (lf 81604190059559036492267526) (lf 14362632278) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 129205167038635) (lf 15906513101) (lf 1103514964915290292)) (node (node (lf 87421443301523) (lf 123158187999296) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607889) (lf 1540279456911474710) (lf 3522845)) (node (node (lf 121508719730843) (lf 128658296356966) (lf 121508719730843) (lf 121508719730843)) (lf 106115288719541) (lf 68725987057741) (lf 3490145)) (node (lf 123708011454621) (lf 12953526433) (lf 108807751456828358694338600) (lf 105563317338136))) (node (node (node (lf 114910844690577) (lf 102266258800686) (lf 114910844690577) (lf 114910844690577)) (lf 12684992683) (lf 62128917192781) (lf 1024107)) (node (node (lf 84628054252200188107210772) (lf 1597541) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8929061901273685835922) (lf 53332287348761) (lf 3309867)) (node (lf 1288047087694594070) (lf 9150449853405299277976) (lf 53332555800609) (lf 3244397)) (node (lf 10773348927599370633250) (lf 1745091) (lf 129758144512202) (lf 95667980976156)))) (node (node (node (node (lf 110512261243017) (lf 100066161770526) (lf 110512261243017) (lf 110512261243017)) (lf 127005338443943) (lf 14564270279) (lf 16175145137)) (node (node (lf 10403111059) (lf 119858981978166) (lf 10403111059) (lf 10403111059)) (lf 96768768688294) (lf 133605361377491) (lf 2040049)) (node (node (lf 32437673631771) (lf 136353804124246) (lf 32437673631771) (lf 32437673631771)) (lf 31339772698647) (lf 123709622395033) (lf 3547567)) (node (lf 35736342749201) (lf 68723839311931) (lf 860261) (lf 3391869))) (node (node (node (lf 112161729937549) (lf 11677319203) (lf 112161729937549) (lf 112161729937549)) (lf 12416589993) (lf 6241755211) (lf 133605831098546)) (node (node (lf 30238247673875) (lf 12483076154) (lf 30238247673875) (lf 30238247673875)) (lf 97318524526737) (lf 16443416787) (lf 3514795)) (node (node (lf 120409073868947) (lf 136354475212896) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136309) (lf 120960977617098) (lf 3293523)) (node (lf 123705863954589) (lf 864795044384964764) (lf 127558852821158) (lf 128652524994576))) (node (node (node (lf 11678236815) (lf 1335397) (lf 11678236815) (lf 11678236815)) (lf 1053944578930204834) (lf 8707854109071898132620) (lf 1693419988130267224)) (node (node (lf 118208171548823) (lf 128655746220096) (lf 118208171548823) (lf 118208171548823)) (lf 92487031319405306755432466) (lf 118211661586583) (lf 3473695)) (node (node (lf 103914386137229) (lf 15436054630) (lf 103914386137229) (lf 103914386137229)) (lf 106115288719513) (lf 123709890977949) (lf 3228003)) (node (lf 123708011454609) (lf 581699) (lf 132506789404841) (lf 119856968712216))) (node (node (node (lf 7674638256168252850316) (lf 117659421818926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 132505178579089) (lf 942171)) (node (node (lf 101715094462601) (lf 15704342595) (lf 101715094462601) (lf 101715094462601)) (lf 4094107701) (lf 53332287332377) (lf 3457327)) (node (lf 88521357615255) (lf 4094124059) (lf 1585320401323032608) (lf 3457393)) (node (lf 1417385) (lf 1745101) (lf 1941613) (lf 10469531676))))) (node (node (node (node (node (lf 548883) (lf 10469810204) (lf 548883) (lf 548883)) (lf 1876149) (lf 5839069255) (lf 132507057873101)) (node (node (lf 1812111379) (lf 126455514972206) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486540) (lf 1728595) (lf 13946297028757492023354)) (node (node (lf 119309428007061) (lf 16241942642) (lf 119309428007061) (lf 119309428007061)) (lf 12416622771) (lf 136903762043093) (lf 3359031)) (node (lf 87971601793166) (lf 103916399583387) (lf 15101304993) (lf 3309941))) (node (node (node (lf 5033287691) (lf 117658348077086) (lf 5033287691) (lf 5033287691)) (lf 1035927981128999074) (lf 15638143177) (lf 64329148424243)) (node (node (lf 14161436819) (lf 128655075131446) (lf 14161436819) (lf 14161436819)) (lf 35737416622125) (lf 8929188018558074372242) (lf 1843393)) (node (node (lf 50031738740763) (lf 126458467762266) (lf 50031738740763) (lf 50031738740763)) (lf 101717107957927) (lf 1794139) (lf 3342661)) (node (lf 53328528777241) (lf 68723839311917) (lf 1941733) (lf 86871082516496))) (node (node (node (lf 3154255887) (lf 12483584058) (lf 3154255887) (lf 3154255887)) (lf 15637749897) (lf 5436448781) (lf 66528305913909)) (node (node (lf 30238650327059) (lf 133053390143546) (lf 30238650327059) (lf 30238650327059)) (lf 106114751783057) (lf 16443482325) (lf 3490065)) (node (node (lf 51129237069837) (lf 16108003440) (lf 51129237069837) (lf 51129237069837)) (lf 66524279136297) (lf 53332555817045) (lf 3490135)) (node (lf 123705863954577) (lf 1441187618913386528) (lf 66528037642343) (lf 85772107743256))) (node (node (node (lf 97316511015053) (lf 16107462768) (lf 97316511015053) (lf 97316511015053)) (lf 3020251149) (lf 1712209) (lf 16712114393)) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (lf 133602810945683) (lf 118761685827734) (lf 3227941)) (node (node (lf 8117288054694580748428) (lf 133057014022256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288703129) (lf 1008927827197329612) (lf 3457383)) (node (lf 417827) (lf 1663171) (lf 9150666052578913616040) (lf 128653061865496)))) (node (node (node (node (lf 13020446866) (lf 131951865233436) (lf 13020446866) (lf 13020446866)) (lf 56628003282983) (lf 126457260597442) (lf 1974385)) (node (node (lf 5570224147) (lf 136351119769646) (lf 5570224147) (lf 5570224147)) (lf 1360113478899417102) (lf 102158438020455122562727954) (lf 8389501021)) (node (node (lf 7969822190145161576596) (lf 1597564) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685090997) (lf 123709622509721) (lf 3522871)) (node (lf 18144022470681) (lf 103366643761306) (lf 1859683) (lf 3449251))) (node (node (node (lf 15944059559947) (lf 15369224222) (lf 15944059559947) (lf 15944059559947)) (lf 3288670217) (lf 7181393995) (lf 134706483716275)) (node (node (lf 99516339658901) (lf 12214829110) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622097) (lf 6241820755) (lf 3227907)) (node (node (lf 120407194837147) (lf 136354072559706) (lf 120407194837147) (lf 120407194837147)) (lf 101167352135846) (lf 6107586635) (lf 3359055)) (node (lf 35736342700049) (lf 106115557187741) (lf 1612345848116297766) (lf 102264245534736))) (node (node (node (lf 2080497671) (lf 1597475) (lf 2080497671) (lf 2080497671)) (lf 90068884532266470469812234) (lf 15906480331) (lf 134706483601589)) (node (node (lf 47830836371463) (lf 13087801408) (lf 47830836371463) (lf 47830836371463)) (lf 132503030833297) (lf 48934106587159) (lf 3244315)) (node (node (lf 103914386186389) (lf 16644874360) (lf 103914386186389) (lf 103914386186389)) (lf 35737953443865) (lf 68725718605853) (lf 3408225)) (node (lf 123705863938201) (lf 12953559217) (lf 66527500754985) (lf 95667712540696))) (node (node (node (lf 97316510998665) (lf 1015843) (lf 97316510998665) (lf 97316510998665)) (lf 7315267629) (lf 7584096337) (lf 16712016057)) (node (node (lf 963870386419851410) (lf 15033172035) (lf 963870386419851410) (lf 963870386419851410)) (lf 133603213598867) (lf 66526426882133) (lf 3162407)) (node (node (lf 8117414157133615890572) (lf 16241361010) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136901614182553) (lf 1008927826794610844) (lf 3211625)) (node (lf 1466531) (lf 11953940565911115726914) (lf 130307900334283) (lf 10201563160)))) (node (node (node (node (lf 2617434119) (lf 10603487262) (lf 2617434119) (lf 2617434119)) (lf 56628540137479) (lf 7047094345) (lf 1657386792259289136)) (node (node (lf 10403094675) (lf 12214362166) (lf 10403094675) (lf 10403094675)) (lf 97318524510351) (lf 133605361361107) (lf 68727329235005)) (node (node (lf 1269787) (lf 128657222615126) (lf 1269787) (lf 1269787)) (lf 16443220149) (lf 123709622493337) (lf 3473729)) (node (lf 18144022437905) (lf 35738222026805) (lf 8929260084949279064226) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 133051511095326) (lf 112710479126669) (lf 112710479126669)) (lf 12416524455) (lf 128656552321218) (lf 134156727894194)) (node (node (lf 954862087519273109) (lf 117660227125306) (lf 954862087519273109) (lf 954862087519273109)) (lf 62126769446953) (lf 7852499029) (lf 3350935)) (node (node (lf 102815008776339) (lf 128657893703776) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 121510733439131) (lf 3539279)) (node (lf 88521357631641) (lf 106115557073053) (lf 128108608643239) (lf 119856431841296))) (node (node (node (lf 96217938927759) (lf 14630469667) (lf 96217938927759) (lf 96217938927759)) (lf 129205167055019) (lf 14027432077) (lf 1117027413064843444)) (node (node (lf 100615582834835) (lf 12885729344) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827363070096) (lf 1540279456911376406) (lf 3359007)) (node (node (lf 103914654638229) (lf 131956831289446) (lf 103914654638229) (lf 103914654638229)) (lf 101717107974297) (lf 68725987057693) (lf 3514795)) (node (lf 106113677861009) (lf 12953460897) (lf 108807751488355205353373736) (lf 10201096216))) (node (node (node (lf 6493974569610265067656) (lf 105564793733166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611234445) (lf 62128917192777) (lf 1024091)) (node (node (lf 84628054252200188107210760) (lf 1876163) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825639475) (lf 66526426882121) (lf 3326251)) (node (lf 1288047087694594062) (lf 1531963) (lf 53332287299617) (lf 3285391)) (node (lf 1384611) (lf 1679561) (lf 129758144512170) (lf 100066027552796)))) (node (node (node (node (lf 109962438246537) (lf 102265185058846) (lf 109962438246537) (lf 109962438246537)) (lf 127005875314855) (lf 15638012103) (lf 1085497268139327664)) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (lf 96768768688270) (lf 120410953375891) (lf 2040033)) (node (node (lf 50029859676187) (lf 14362312790) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501828646) (lf 136904298930329) (lf 3178821)) (node (lf 53328528793617) (lf 68723570860061) (lf 893029) (lf 3416479))) (node (node (node (lf 112161730035853) (lf 11678277678) (lf 112161730035853) (lf 112161730035853)) (lf 11879653513) (lf 7315497035) (lf 2007157)) (node (node (lf 30238650343447) (lf 15369453626) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 14295916693) (lf 3547567)) (node (node (lf 837756402579759250) (lf 15033401440) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558569) (lf 120960977617050) (lf 3342675)) (node (lf 88521357598865) (lf 1581121) (lf 1044962122311188646) (lf 131951059927056))) (node (node (node (lf 1187857) (lf 1876131) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 183623811153990) (lf 1693419988130267192)) (node (node (lf 118209782161559) (lf 131954281152576) (lf 118209782161559) (lf 118209782161559)) (lf 102816619602099) (lf 118761685926086) (lf 3490079)) (node (node (lf 121506572181645) (lf 131957099724906) (lf 121506572181645) (lf 121506572181645)) (lf 136902151184567) (lf 121510733455517) (lf 3309923)) (node (lf 8265006124671490523280) (lf 614467) (lf 136904835915977) (lf 123155503644696))) (node (node (node (lf 7674638256168252850312) (lf 119858445107246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 123709085524113) (lf 942139)) (node (node (lf 119309428007063) (lf 15705071722) (lf 119309428007063) (lf 119309428007063)) (lf 3825639445) (lf 66526963769417) (lf 3506479)) (node (lf 88521357615247) (lf 3959840795) (lf 1585320401054597152) (lf 3482023)) (node (lf 1482921) (lf 1876173) (lf 68727060930667) (lf 13087506460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18124b9c49d09bd 0xae443b49758b3e 0xac43d849778566 0x117a4bbc9770f56) (w 0x108c201497988de 0x25f64bb861692f7 0x1d8a4bfc043051d 0x1e8436b49818f42)) (q (w 0x5d44c1c7130daf 0x261e3c786fa930b 0x171c49e49898eca 0x1e84389498b926a) (w 0x24e428187e8931b 0x1afc38d498f92d2 0x1b6a4c8c3c90e37 0x1c624c9c7650f1e))) (q (q (w 0x265636f83c90d7a 0x1e324cbc1170719 0x266e38a89998f1e 0x1e3c3bd499d8cbe) (w 0x164c2dd499f8f1a 0x268e28984029343 0x1e2a4d2c7a10df1 0x1e3c3a849a78dae)) (q (w 0x15fc3c6c78d1353 0x15fa4d6c6611357 0x171c32e49af8342 0x26ce36b874c9363) (w 0x1e843c549b582f2 0x26e63d0874c936f 0x16b44ddc9810f15 0x1c524dec5c71362)))) (q (q (q (w 0x1aec3b349bf8f1e 0x26364c686f89383 0x179a4e1c9b70e0d 0x1e843bc49c58476) (w 0x35c1768330938f 0x18f42dc83349393 0x1afc37049cb85da 0x1b9c3c487748dc3)) (q (w 0x1d5c36346058c0a 0x273612b82a28d8f 0xcc24e7c2150519 0x26943bc49d185d6) (w 0x2756175838a93a7 0x203a4ebc2b10791 0x1b724ecc92b0a9a 0x61a4edc6fd0efe))) (q (q (w 0x207a4eec189013a 0xcc24efc81b04ae 0x82c19a49e18172 0x1a0c45c49e38b66) (w 0x4e429f49e58d02 0x25f62e3897c93cf 0x27a60d0819d0f71 0xf242bf865b0c2d)) (q (w 0x27ae389874d0ef2 0x27b60f782ef001d 0xc7a4f7c1c70311 0x130c31a49f18686) (w 0xf0a4f9c49309c6 0xc4c32b49f5873a 0xab42e8861293ef 0x27e64e387628ba3))))) (q (q (q (q (w 0x198c4cfc99f0c25 0x27f64ed817693f7 0xf140bb8395132d 0x1b0435d87130dba) (w 0x5e2360c6f90dfa 0xbc237cc19b017e 0x8842de4997860e 0xf1c4c1817893ff)) (q (w 0x280e06e81889403 0x21564748855001d 0x281644c8843001d 0x1c64503c7570ea9) (w 0x1cca505c57d1413 0x1d5c39a4a0d8efe 0x1c22508c6ff141f 0x26cc2be4a138d72))) (q (q (w 0x285e099800e942b 0x286645c86771195 0x22d44238a171171 0x23b442c800e942f) (w 0x285c09a813110b3 0x285e50583c691db 0x286e438890f001d 0x212e467884b001d)) (q (w 0x216e42d88f1001d 0x211e45a8847001d 0x1bb41f786b70e4d 0x268e28489a2943b) (w 0xa4437ec6bb0df9 0x3409f4a1f8e2e 0x217e42f800e827f 0xfa429e4a218806)))) (q (q (q (w 0x1e843834a2387ce 0x289e4cd8660944b 0xc8c514ca250e25 0x28b635e870c9457) (w 0x1d0a517c6df0646 0x28ce36d8a318f1e 0x1e843a04a3589ae 0x1b6a51bc78b0e83)) (q (w 0x1afc3c14a399426 0x28b41924a3b8c2e 0x2740774a3d8dbe 0x1afe35f870081df) (w 0xcd251fca310e61 0x13cc4564a418442 0x1d32521c89f1136 0x1e7c3ce4a458e82))) (q (q (w 0x1af635e86de8f3b 0x227c46a83431279 0x224415d82088dbf 0x1c0a523c95310e2) (w 0x1ac637482dd0d62 0x1ba652382c11121 0x822381c71f07dd 0x1bb2438c95310e2)) (q (w 0x1c9c35bc1f50d6e 0x612376c3ef05fe 0x292609b8a4781aa 0x168c525c5a90c6d) (w 0xa444d2874c949b 0x210c524800e949f 0xf1a421c8931132 0x4ec0c54a519412)))))) (q (q (q (q (q (w 0x295624f84e294a7 0x295e0f581ef0669 0x296609d813710b1 0x13a252dc2570539) (w 0x17e252ec3e507d2 0x28c0074a5f84ae 0x181630281f494c3 0xf1a531c5930bed)) (q (w 0x4e40c24a65943e 0x29a63d0872e94cf 0x29b62318a6b8e9a 0x16c2537c5930c79) (w 0x283436e4a718eca 0x29c253ac46314e7 0x27043a246b98d72 0x261e4c3870894e3))) (q (q (w 0x29de40d8a7502f1 0x24a253cca3502f1 0x27964f288c30d0a 0xa8a53dc78f0e61) (w 0xe6c40a4a7d8442 0xea44484a7f873a 0xfac2e14a818fea 0x171c2d84a8387ca)) (q (w 0x2a1e4ca8178950b 0x2a2641f887b001d 0x295e52e8a57001d 0x18d2545c30b0169) (w 0x5e2546c5a30b52 0x138a547c29113b6 0x892548c509092a 0xb7c1c5422583d6)))) (q (q (q (w 0xba41984a938756 0x1aec3be4a9581ae 0x223a54cc617152f 0x248254dc87d09e6) (w 0x153e402893f0a9e 0x2a7613a82830bf1 0x150a54fc2af0791 0x6dc0c24aa1890e)) (q (w 0xdc2552c0dd1547 0x1382553c1fd0406 0x249a554c3e507d2 0x1382555c89d042a) (w 0xb641c54aad9346 0x612558c24b155f 0x1e2c3314ab38256 0xc1c187838c956b))) (q (q (w 0x2ae64c38292956f 0x2437187970d55 0x140c3304abb83ea 0x2afe214801e957b) (w 0x2b06147898d078d 0x1aae35686ab0011 0x198a356c13910b5 0x9724e1c3231386)) (q (w 0xd0c3f6425d84e6 0xd0c43b4ac38682 0x4ec29f4ac590e6 0x2af61a48abc958f) (w 0x165a564c2150b65 0x1c2a2cbc1f10b46 0xd0c1e44acb8d76 0x2b3e2e38662959b))))) (q (q (q (q (w 0x1c5a4e3c9c70e5d 0xf2435dc77d0d76 0x2b461a188208efb 0x2b4e09e849f0a85) (w 0xc8256ac0a10309 0x2b661e28ad79452 0x344d180d909c1 0x2b7609e853e95b7)) (q (w 0x2b7e13a827b053d 0x1d9a570c235053d 0x274c14747679596 0x16fe11c85be93a7) (w 0x1c2638489bf0789 0x150a4dfc215063d 0x1ce2565c3e707d2 0x2b8e38f87398f2e))) (q (q (w 0x1f7a394c7970e51 0x4e450d4ae5818a 0x222c15787be95cf 0x238a574c2890562) (w 0x12742a14aeb8692 0x2bbe2ff861495db 0x1d922c1c58309c5 0x156c2014af18f1e)) (q (w 0xe7e1cf87fa95e7 0x14fa57ac4c10805 0x107427145838b06 0x26de4db872e95ef) (w 0x14fa57cc44d0a7d 0x142c2014afb813a 0x162c0c24afd8a0a 0x2bfe25d84028b17)))) (q (q (q (w 0x1982580c55915e5 0x161c0c34b0389f2 0x16c43b38322960b 0x2c2631f865e960f) (w 0x1c024e9c9d30c29 0x8dc11247019476 0xcd4585c3311477 0x3840c280a3161b)) (q (w 0x1f643e6800e961f 0x2c4618b86568f9b 0x18da0fbc1f7001d 0xbac19a4b138b1e) (w 0x2c5e1758392962b 0x165250eca1d03e9 0x107420645958b46 0x2c6e528857a9633))) (q (q (w 0x15a62b483fd0ad5 0x1e022b5c4790afd 0x12742714b1d8eae 0x2c862638634963f) (w 0x2922591c4970a7e 0x10244434b258386 0x157429f4b278b26 0x2cae27a857a9653)) (q (w 0x7d257bcaf709d1 0xbec31286b18d62 0x5d451984d4965b 0x2be657c8542965f) (w 0x18f2598c0c102e9 0x16e42cb4b3385d6 0x2cde21b853c966b 0x2ce61908a3902f1))))))) (q (q (q (q (q (q (w 0xf1259dc3a90789 0x4ec1c64a27944e 0x2cfe2f98392967b 0x15e25a0c13b0a86) (w 0x11bc2308b4394d6 0x2d1e2108020968b 0x2d2626b8a450afd 0x2d2e28e85170805)) (q (w 0x2d3618683170715 0x5dc5a7c9b30afd 0x2d4e08e817496a3 0x171c28189ab0cc5) (w 0x30427a8a349357 0x840404b559662 0x2b8657082a28043 0x6225abc6a70779))) (q (q (w 0x2c743aa4b59837e 0x2c7617586368eab 0x2d6e2e484770c21 0x61a5aec46f0c29) (w 0x11bc2be4b5f825e 0x117a5b1c74d16c3 0x2d9e2bf8b6594d6 0x1fd2516ca2d0e8d)) (q (w 0x26a42bd4b698a9a 0x28cc0bc47438e86 0x2d3c0ba49a989aa 0x2db6237861096d7) (w 0x28d60688a3502e9 0x2dbe10f85dd0b79 0x1eaa5b8c46d0afd 0x19dc4484b7388e2)))) (q (q (q (w 0x1c9e39383ee96eb 0x17ea5bbc6791121 0x26e43834b798b1e 0x684190857b0e0f) (w 0x2dee4398877158a 0x2df606281b31691 0x27e630889f90b59 0x21fa3a3c7570e8d)) (q (w 0x103c26f4b7f96ea 0x2e0e33c88749703 0x18e441f887b14c1 0x2dfc2a1853d098e) (w 0x2e1e33b887e970b 0x2dfc530ca610a7d 0x20fc31a863d098e 0x2e165c285ef10f6))) (q (q (w 0x2e263ac871b1675 0x1c3a5c5c18d030d 0x2df43e7470f8e3a 0x2e265c4857a96fb) (w 0x15e25c6cb7710e9 0x21da5c7c6110eaa 0x8941974b918d42 0xcbc0ff82249727)) (q (w 0x2dd429e887e972b 0x2e142018459089e 0x5d25c2c88510f6 0x20fc0074b9781a2) (w 0x2e145ba887f0946 0x7643e74b8590f6 0x1d6c3cb871e9733 0x125c5bf471f87de))))) (q (q (q (q (w 0x1d2c3c34b9b8806 0x2e761f786490e4a 0x1eaa5cfc5c70b59 0x10b422f4ba183b2) (w 0x1d4451884d49747 0x2e9e1ad832e974b 0xfba5d4c0a10661 0x10342dd47218e42)) (q (w 0x16ec4e285c29757 0x2eb618b838c938b 0x2ebe219855b0a79 0x19e443a813d001d) (w 0x21ec2018af9107e 0x2ec633b887f110a 0x2ece32682e10c71 0x15e25d8cbb11121))) (q (q (w 0x14925dac4d7148a 0x2ede26f84e901be 0x14f2392c72507dd 0xc3432b4bb98866) (w 0xf125ddc6350c7a 0x19725dec353034a 0x6542bd4bbf8f1a 0x138c06c87ce9783)) (q (w 0x15f25e1c4eb0a06 0x1145e2c46114d6 0x2f262958460978f 0x15fa571cae307dd) (w 0x141c5c04bcb94da 0x1e843978978979b 0xe261c48b82979f 0x2df25e8c5f90a86)))) (q (q (q (w 0x15f25bec4eb0a32 0x14fc0c28545031a 0x2e4068881b0276 0x2df433883370642) (w 0x171443a82eb10e6 0x1c2c3b485ad0cf2 0x1e843bf87570e9a 0x25e439787330e6a)) (q (w 0x2f44216840908de 0x224416c86350b1e 0x2f3443e864b0c72 0x1a84440888b10ee) (w 0x2dd443f869f0d3a 0x2ec44438b8510f6 0x2d0e5a189788e67 0x26c25bec0d10641))) (q (q (w 0x132a4dbc979136e 0x14145c04bcd8162 0x2f4e21a85f497a3 0x222a5eac20b065d) (w 0x2e025ebc887173e 0x266c1e24bd98986 0x27b443a4bdb8cc6 0x22445eec87b0cf2)) (q (w 0x2e842c64bdf8c72 0x2e0a5d0c46708e6 0x2f5c562858f1666 0x1d5c3c587690cbe) (w 0x117c39787350f42 0x1cd6443888b0b8e 0x13e41a98a81144d 0x1eac3e7818d03a6)))))) (q (q (q (q (q (w 0x119c2398ba10b1a 0x1a9c44588770e6a 0x221c20488910d46 0x187c2338b668e6b) (w 0x7f413d81a10bca 0x2d0409a83bd1036 0x19e42f988750716 0x2e144428bdd0c7a)) (q (w 0x102421688910e66 0x21fc3528877110e 0x2a6c4db888b16ea 0x10b420487351102) (w 0x193c263853d0a7e 0x223c5d88bdf0c7e 0x2dd443f88870e66 0x29ec3b2473390fa))) (q (q (w 0x1ccc2618bde8e6b 0x130453047339762 0x21fc399883f1702 0x18e443d8bb116ea) (w 0x2ec443d873317b2 0x1d5e4dc87628e67 0x4b43b1c3af0719 0x10242378b428ecb)) (q (w 0x150c29f842d0a8a 0x26e62048978936f 0xff42638a610869 0x962530c63d0c6a) (w 0x298253dc38304ea 0x2eea530c87b107e 0x17d44428a610d3e 0x29865c287330b26)))) (q (q (q (w 0x2eac54d85c50cb9 0x3a5a1c88f10f6 0xe245914b83813e 0x21ec21a88910c7a) (w 0x164c2fa8a6307fa 0x2da21c4c733170a 0x28c04c857902da 0x1e2c5a1800f1786)) (q (w 0x25e439787a10e9a 0x20fc44789c5080a 0x222c237887b110a 0x2eac5c184e282db) (w 0x21ec0b686670cca 0x18f453d86350c7e 0x1a745dd416d907e 0x1134228887f02da))) (q (q (w 0x22041c484030866 0x10b443d888514c2 0x1ccc53185930bea 0xd4c513416d970a) (w 0x199e02281768713 0xf22397c40508c5 0x29d40bb47338682 0xfac2cb47a1808a)) (q (w 0x20fe04c8a8a8b2f 0x1652530c3e51669 0x7ac111459583e2 0x19462d486508447) (w 0x1952252c3e90949 0x7c42cc46558b52 0x10361f2840c8b33 0x12a2179c1ef05e5))))) (q (q (q (q (w 0x7b412c44a987d2 0x96e0f6825a84b3 0x129a21ac3e70869 0x7ac11344a787d2) (w 0xbd60f782f4844f 0x194a207c3e5081d 0x7bc17846538b52 0x27de2d489f685e3)) (q (w 0x97a32bc5a90cad 0xf9c21b425f83da 0x179e2d285e6886f 0x1792306c5a70c19) (w 0x7bc4cb45e58b4a 0x9760f6825c932f 0x2c4253ac3e51631 0x16742e94a7b898e))) (q (q (w 0x19262d086488ba7 0x93a218c3df0861 0x16742ea424f83ca 0x175e2ce85d68bab) (w 0x123a16ec1e705b9 0x78c10c448f87c2 0x16460f485908433 0x2cb2545c0d91521)) (q (w 0x1acc0044a918b42 0x1ad635a80088d67 0x7d2004c6af0011 0x1b940fa46af8dc6) (w 0x1b9637381f48dc7 0xfba0fac6eb03e9 0x1e6c34343ef8e46 0x1a1e3ca86868dcf)))) (q (q (q (w 0x1b2a369c79f0da5 0x1dfc36246cb8f1e 0x1b2638e86c88d8b 0x1b52366c71d0d99) (w 0x1e5c3ad46d58e3a 0x1bbe3cb86ee8dd7 0x1a1a378c7970de1 0x1e6437146878f2e)) (q (w 0x1c763c4875c8dc7 0x1b92004c7890011 0x1e2439046e58f12 0xfbe3bb83ee8e43) (w 0x1cf2361c74b0d85 0x1d2c35947238e96 0x1c963a587248d67 0x1bda368c7110da1))) (q (q (w 0x1c4435a46f78e22 0x7ae0f5800e8d6b 0x3a0fdc1fb001d 0x78400741f183e2) (w 0x7b60f6800e83c3 0x3a0f7c1ef001d 0x214400741f983f2 0x1cf642e800e8e23)) (q (w 0x3a3a5c819001d 0x21ac007475b90c2 0x1dde433800e8ebb 0x3a3bfc7f3001d) (w 0x218c007478990da 0x3e3d4800e8f1f 0x822005c00b0411 0xf8c2c8420990a6)))))))) (q (q (q (q (q (q (q (w 0x23dc42f45918b36 0x1e561f585948b37 0x29ea2ccc5a30b31 0xfac0f845a98b52) (w 0x78642781e083e3 0x1cf2388c3db0e21 0x23dc104473d91ea 0x1d2e412874a8413)) (q (w 0x1d723adc8fb0eb5 0x240c3bb475d920e 0x1dfe3ff877e8eef 0x1e3a3c4c90b0f11) (w 0x1ed4007478f91fe 0x1e5e0f38a90801f 0x16b23ccc19b16a9 0x2e6c0b6479b94e2))) (q (q (w 0x1c923cfc88510f6 0x25f23d4c4f709de 0x16423f9c46708f6 0x76401d48198ebe) (w 0x13e422e858d0f9e 0x95426987f309d6 0x21d43a3877b026a 0x2f5c33c876915e2)) (q (w 0x1a8c34f888b111e 0x156c2a088870d4e 0x10cc2fa858f0bf2 0x21f42fa8b271122) (w 0x2e145bf849d0866 0xee3cf816d090e 0x117620184970869 0x7aa3cfc0a703dd)))) (q (q (q (w 0x9641c685bd014a 0x7fc10183170bce 0x1a7c3cf86370cae 0x21ec22e83fd0d46) (w 0x17d4531816d110a 0xee01d8b850b26 0xf1222ec329132d 0xd4c1e447f38736)) (q (w 0x17342e78a1c909f 0x214e0508b0c90a3 0xe4c1c6827504b5 0x185242fc0a510bb) (w 0x1c12430c3c70d76 0x28dc26a48638d66 0x19d444848678cc2 0xee01d886b9112))) (q (q (w 0x10426b8a3f08c9 0x12ec590486d8172 0x18dc25e863c91eb 0x2876539817691f7) (w 0x32435a4a7188ca 0x1ada53dc179019e 0x2a041e34a91874e 0x3840f84b1192ee)) (q (w 0x2c861a983c49633 0x198a593c0a70949 0x2a224cdc3c91336 0x11cc30a4b2d8016) (w 0x287650e8460966b 0x2c4a5a1c04508e6 0x3841984b1385b2 0x4d443a4b5585da))))) (q (q (q (q (w 0x2cec1e287f5073a 0x219e062886696d3 0x18325c1c9830789 0x2e862fd8b9b84f2) (w 0x13525d8c0b909cd 0xd244334bc3818a 0x2f76392877090cf 0x13e406081971351)) (q (w 0x1b8c3b785d297bf 0x2f8e09d854097c3 0x138c5f2c09d1511 0x138c5f2853e97cf) (w 0x206c0228bde97cb 0x2f7e0ed81c90f9e 0x15025f4c1c31405 0x14f25f5c42d022e))) (q (q (w 0x185a5f6c487085a 0x214a5f7c3c90d76 0x213c3e74853814e 0x7540e7887712ee) (w 0x2cb2427c1d3031a 0x8cc2e94b2d910a 0x2fce06e84e297e3 0x16ea5fac1b30789)) (q (w 0x2fde2c9840b0bb6 0x2eea5fcc7230ebd 0x164c2fa4bfb8b26 0x198c180864897fb) (w 0x10f422f43018cba 0x4c35a4bff8886 0x3006231845f004e 0x134c26b808f091d)))) (q (q (q (w 0x123c600873e9807 0x23e26984d7011e 0x1cec0b6841107dd 0x220c2698c03090e) (w 0x5b21f7c88d10f2 0x221443d8403092e 0x30162518a888e77 0x2fc632e8bf10cc1)) (q (w 0x301e30384330be9 0x118c22f80270861 0x2f9624e8be49813 0x1cea3b9c6b70ee5) (w 0x28242bd4c0b8866 0x5b2607c3c5181b 0x30464428bfb07f2 0x304e44686731121))) (q (q (w 0x1cb2124c0190491 0x10b42304c019802 0x305e6028c10982b 0x2e1413c83f70c19) (w 0x30662c98bfd0bf6 0x16f260bcc171825 0x15ea60dc5c3083e 0x305c4354ba5974a)) (q (w 0x5b41fc8656982f 0x18e42ca85f3169a 0x165643d82eb1666 0x6542ca8a3510e5) (w 0x4d409d87f51036 0x102429f853d022e 0x304c60b8b8d110e 0x2e522cac87d1536)))))) (q (q (q (q (q (w 0x26c251ac65713ee 0x266404784d30962 0x1d343a88a690e82 0x2d36204846f0af2) (w 0x15bc2d481350719 0xbac1fb83f90c72 0x19e4444887502da 0x2e362b888910cea)) (q (w 0x21b60c3886d0309 0x6340dc8b7316cd 0xb645bd486d90da 0x17cc40d839301a2) (w 0x10b43528bbb10da 0xfe42b781350a86 0x222443a816d07ee 0x221444886750cf2))) (q (q (w 0x2e3443984090ae2 0x221c2a28b4d1116 0x223c43e85270c42 0x305c2ca8879107a) (w 0x195a2caca9b1826 0x155c5e0486d862e 0x4d409d87f51036 0x16546028c129537)) (q (w 0x11345e9459596fe 0x13a25a6c59317fa 0xbca5b9c4050172 0xe4c1c78b7b8612) (w 0x1b5c3a68a9a971b 0x13a405c81751122 0x2f94275816d083a 0x4d43fa8195022e)))) (q (q (q (w 0x127429f813b1036 0x304c5bb887510d6 0x28540ba486b8b2a 0x2e5631283209537) (w 0x17cc5e0c9ed0725 0x15bc09a8aed182f 0x5b41fb83f91776 0x21ec44886751112)) (q (w 0x307624e8571110a 0x304a60fc3491355 0x21ac5bb8875183a 0x2a22cacb7f0b2a) (w 0x294253486b8156 0x10cc5d78b778a82 0xcc25bfc3fd0ab6 0x1a8c4404c1d8146))) (q (q (w 0x121c2694c218b2a 0x217e053885e9847 0x2ef2588cb1110ed 0x2c42540c7f51502) (w 0x1eac3fa88770352 0x2c445408b989623 0x17fc4444b9990ee 0x2ef64d088868bff)) (q (w 0x221c30a89a10bfd 0x109420d897d12ee 0x17fe01d846708fe 0x2e62612c2550c19) (w 0x14d45fd484f909e 0x2a025ccc8851832 0x198c3e787930e36 0x25f2613c4eb0a3a))))) (q (q (q (q (w 0x119c23f8b110d76 0x22146028bfa92fb 0x1d046114b1187f2 0x198c09a878b0a7e) (w 0x14743e78353184e 0x29a45d14c0589d6 0x17fc09a87790a82 0x30142c6846712fa)) (q (w 0x2c4444384090b8e 0x19e443a887d111e 0x308443b888b0076 0x19cc44686751112) (w 0x2204448867710fe 0x2a5454445ff8b2a 0x2a224bec337158a 0x2cec0c9881b164a))) (q (q (w 0x224454087cf12fa 0x25f643b855d0fea 0x2a062fd8c250be9 0x2f5c2c78bbb0a6a) (w 0x10244be87131302 0x22142ff8b99110e 0x19dc43f887d111e 0x19e443a86751112)) (q (w 0x223401d83f907ee 0x165444088910ce6 0x9541c745ff9842 0x1a9c2ff4ac5875a) (w 0x18422ffc5951102 0x1ea45ccc46b0c02 0x2eec3af848709a6 0x171c5eb858f0b22)))) (q (q (q (w 0x221458888870812 0x222443e88791106 0xfe433b887f0cea 0x2244339888d0076) (w 0x2a5c38989810e82 0x222c2ff884f0e2e 0x223c2ca88811842 0x10246088886909f)) (q (w 0x11cc5ef8a77090e 0x1f3c3d580c1008a 0x7240ed81dd1036 0x222c2ff818d109e) (w 0x19d444688891842 0x2204447887d0ce6 0x2e1a0e4c8910b2a 0xec285889117ca))) (q (q (w 0x165444081c91826 0x21d438d897c83bb 0x163c5eb86790ed6 0x25cc5dd84050816) (w 0x22444478885093a 0xec28586a307f2 0x72460981dd170e 0x72644885951102)) (q (w 0x7220eec42d0a81 0x7262ca88810d4e 0xcba2cac4370a81 0x157c20145ff85d6) (w 0x11645cd47ab8ac2 0x1c0a427c5f50bf6 0x221660487298e52 0x26e42788409087a))))))) (q (q (q (q (q (q (w 0x1752447c4b308de 0x13d43e7497d97ba 0x2a2407180d510fa 0x1a744454a77830a) (w 0x2c4602081869513 0x100a5c3c2230b79 0x15e25cdc5110a0e 0x2eaa5d1c55109da)) (q (w 0x100a5ebc5bb083a 0x10c25efc5210a32 0x114c4bd4c058e5a 0x2ddc29e497b8982) (w 0x30461ce83c496ef 0x185420c823112f9 0x4cc29f497d8c22 0x308e1ce83c69843))) (q (q (w 0xe2c1c780a305e5 0x66c0608b48984b 0x30a635a872c984f 0x206a615c045150d) (w 0xba419a4c2d94ee 0x30c618b8654985f 0x30ce1b780190225 0x10745eb84db02d9)) (q (w 0x30d643d89a10b26 0x12740b6841f09bd 0x177c6058c18986f 0x30e6251863c9817) (w 0x222261dc2eb0719 0x14440b68c3d8cea 0x19dc43f81c9093a 0x163c2fa4c3f9826)))) (q (q (q (w 0x134c3a289c10b5a 0x10cc5fe88870812 0x5b45c2873b090e 0x17142138c3d10fe) (w 0x21f4609867709d6 0x4ec4db473b987e 0x14843e78c271036 0x1ca20b6c4eb02da)) (q (w 0x10f43478c0916b6 0x1d444dc85791746 0x1d145188a0d152e 0x21d40b6848709a6) (w 0x21e4441846f0cf2 0x19dc43f84eb1102 0x30d444384090bd2 0x21f460981c90e76))) (q (q (w 0x5b60e48a89187e 0x30f2394cba3011d 0x29da0b6c89102da 0x6843fa881b025e) (w 0x6343508877035a 0x26de09a8c2c8e77 0x29de20284091779 0xfbc39584f10e41)) (q (w 0x220c2f48a771812 0xfba5c2c62110f2 0x188453b8b850ae6 0x134c2448c008ae7) (w 0x29a43a083ef1812 0x2ed45c7874d0c02 0x222441e88790af2 0x68402a4b8588de))))) (q (q (q (q (w 0x15f43618015036a 0x2604503875f0b62 0x27e43bc87810b22 0x9c44286011732) (w 0x21e444189b908c6 0x2e1427684f108de 0x1c7c2c840558812 0x2bc43bc85ad1732)) (q (w 0x2e42361c73114d2 0x13c427686c300aa 0x302c4438409170a 0x188443c88830c1e) (w 0x30dc43e85c51122 0x1ca202ac88910fe 0x29a43a08a07111e 0x102430887790f02))) (q (q (w 0x11bc02a88870d1e 0x21f434e888b1816 0x21e444185c5186e 0x222443f8621107a) (w 0x18f202ac8910cea 0x2f9c4f68aed182e 0x10c2361c87b093a 0x4c1f684891852)) (q (w 0x118c04784d3004e 0x1d34534874112f2 0x4e2378579176a 0x2da412a8a9d071d) (w 0xda41b78877165a 0x19c439d86a1066e 0xd403b40279122 0x150c316884e8e3f)))) (q (q (q (w 0x21dc1e08b690a82 0x18fc34d86a10e76 0x2a5c3ce8615004e 0x1d643a9874f0e36) (w 0x61a013c60f1122 0x6843fa881b026a 0x15f21e0c18d035a 0x10430083c1004e)) (q (w 0x25e42318885085a 0x13b4278846f1106 0x13d43e786a110ee 0x20f43108a770026) (w 0x21d4361887d10f2 0x224433a88890cf2 0x22045ba805510fe 0x9e0e48c1302da))) (q (q (w 0x6b40d089b70fe9 0x28343a9857d031a 0x4c3508877004e 0x188441e887908de) (w 0x21d4361887d14ee 0x19d4444887f0cf2 0x5b45ba80551122 0x2a2460981c91102)) (q (w 0x306444340138392 0x25e4442842d16b6 0x21e44418a0d152e 0x9e237860f1112) (w 0xcdc19c85ff10e5 0xad41e2820b0d6e 0x164443b85cb0b66 0x1a84308861512fa)))))) (q (q (q (q (q (w 0x1c9457887790ebe 0x15d43988a690e4e 0x1d141f7857309e2 0x220c23780270e2e) (w 0x188432c883d10f2 0x1a3c349867910ea 0x21f453b85550aa2 0x21fc009854517ca)) (q (w 0x15444886751112 0x724440816d16ea 0x4e0e48a891826 0x9e31a8b270c6d) (w 0x4a02ac2eb1725 0x962009c1c90d3e 0x13d45e1416d84f2 0x5dc08d8a7a8393))) (q (q (w 0xfbe3aa86148783 0x15ea2b9c7ab0a81 0x8442d745758f1a 0x189c19045cf8b9e) (w 0x1a6e06881788c4f 0x1b0e26a853102e9 0x138a394c44d15e9 0x150a39dc4a101ca)) (q (w 0x1d623a7c4a3027a 0xff4291478d9322 0xc24178479d87ee 0x206e17783928feb) (w 0x15fa41ec44d15fd 0x15fa43ac6110eaa 0x128c610487b89e6 0x22065df857e90fb)))) (q (q (q (w 0x15ac441c7550c2d 0x122c26a488788f2 0x22264f6838c8917 0x592445c0e10309) (w 0x314191488f876a 0x25f605f8b389123 0xfbe23c83ef0ad5 0x271201ec4510079)) (q (w 0x80c306456b8b26 0x2840f549918cae 0x27e606a8a04936f 0x6840d9881d0fa2) (w 0x2a265a0863c94ef 0x19e433988931156 0x22742a18af9086e 0x28404f88af0cee))) (q (q (w 0x227257fc181140a 0x22ba593c8930d0a 0x19cc4574b2d8cea 0x2da61c7889296b7) (w 0x19dc4574b75872a 0x1bb25c8c89d170b 0x8b41368447096a 0x2aca0a5c14b0292)) (q (w 0x1fdc40e8a0514ee 0x9b60c681ad0342 0x2dd2223c12b1409 0x227225ac3c71846) (w 0x19e433b88930276 0x29de125828e8ddb 0x12d2559c50f09cd 0x12d638d86bf14ee))))) (q (q (q (q (w 0x17c5bac28900b5 0x4e409b8b26977b 0x2e262ab8b88964f 0x6e43e887f706a6) (w 0x9b457f8185037e 0x227c52188af115a 0x2efe26686a30d3a 0xe6c5b4c24b16d1)) (q (w 0x1afc1e3828f072a 0x13d42bf87590e36 0x6fc0dc87d10fee 0x9b457f846f030a) (w 0x2c9c5df88a90562 0x2ef43d68041140a 0x18fc31c88aa95ff 0x1e4c5e1c6610ce6))) (q (q (w 0xa3c1ca8b6897cb 0x1c6c35f83c313ea 0x1f4427c835317ca 0x61406a80a1013e) (w 0x1a7c0e388af115a 0x22a41588aff113e 0x1eb45028b27177e 0x206a4fac041177a)) (q (w 0x224c45388ab04ae 0x19e433a86730dda 0x21cc50288af15ff 0x1d3c44e49f593ea) (w 0x17c57f805a964f 0x19e44494b69915e 0x61404f8765177f 0x1eb40e288af088e)))) (q (q (q (w 0x2da64fa889516d2 0x22ac2168b271125 0x19cc5a286790cee 0x1045b487f70aae) (w 0x13343508a43115e 0x1a9c44f86a51152 0x27d650289f5112a 0xe541ce838d1125)) (q (w 0x61409587f6964f 0x22b25b4c18d0356 0x2cec34e8be586a6 0x1d64158871b1152) (w 0xea42ab857b1636 0x7143e887f7112a 0x6125f3c1bf0372 0x15e25f3cbe70dda))) (q (q (w 0x155c202846f14da 0x1a943fb84e91152 0x61444a812b014a 0x1eb45f3818d04da) (w 0x226c0718041177a 0x1f42536c8af13ea 0x1a840e088ad0a06 0x12d43ac857c977b)) (q (w 0x22a445782b108de 0x140c2a688ad0d3a 0x6fc0dc87d10fee 0x6345de889516ea) (w 0x29424f8185113a 0x10453684eb09c6 0x12d64fa889b01c6 0x127c455867d1139))))))))) (q (q (q (q (q (q (q (q (w 0x162c2718a6d8942 0x22bc376858b81c6 0x27d444d84b5113e 0x1bb637688ae896b) (w 0x2f2a25ac4b51409 0x138c27484eb080a 0x2f2e12b8392977b 0x11c45b48a6d1779)) (q (w 0x38c02b87ad0082 0x226c25a8873140a 0x162c5024a6d93ea 0x29b444f89f51136) (w 0x1c4c53484628b17 0x13a40d48c23080a 0x4dc05287f71126 0xae4239858b0256))) (q (q (w 0x1a8c44a88af1152 0x38c536889f0d4e 0x21cc02b87ad140a 0x1044fa889b096a) (w 0x162e2c985fa896b 0x15f24fac6a11129 0xe345df4a6d88e2 0x61c45783d1013e)) (q (w 0x281425a86ed0316 0x28404f8bc296d3 0x62c44d80ed09f2 0xd4c1e587151332) (w 0x70c3e8869f115a 0x1eb435188a90572 0x22bc1d4818d038e 0x6f43fb8b69112a)))) (q (q (q (w 0xf2e25a86ed030e 0x62c1e580e31409 0x22721e5c4b50dda 0x227c2a2854b13ce) (w 0x1bb40c580a10796 0x1bb45934bc3896a 0x226a593cb69112a 0x35407187d109ea)) (q (w 0xac457f887297cf 0x2c9c5b488951636 0x2f9c4578bc3013e 0x1bb40c3818d0316) (w 0x2bfe1e5889f096a 0x22a434e8b211159 0x15ec3ac871b15fe 0x1f444578bc3164e))) (q (q (w 0x62c06a809f17ce 0x12d43768187031a 0xf2c44f8b69112a 0xd4c60743cb940a) (w 0x263414744b58a06 0xd341d183c48ddb 0xa9c15586ae95ff 0x15942b184029637)) (q (w 0xa9c15581f49643 0x2da609d8542964f 0x2f0e1c783090725 0x2f9e451800b1409) (w 0xe3a605c6a31151 0x12e431a4c0f826a 0xb2c14f4c138986 0x306612b838e982f))))) (q (q (q (q (w 0x62a611c5931825 0x2bca613c13901aa 0x9741514af38982 0x29429e425d8542) (w 0x30453c4c298a82 0x30b616582a094f3 0x207261ac21d0b79 0x6f40c34c378796)) (q (w 0x15142bd4c3d825a 0x150c12b8436987f 0x3106050839315f2 0xe2a55ac7411569) (w 0x113c21a4c4385ca 0x311e2fd8c458bee 0xe32535ca6b08c1 0x8fc5a34c4985de))) (q (q (w 0x2f9a5a3c07900fa 0x266a625c3b7076a 0x16c24cdc2b10b8e 0x5ba4ddc6631376) (w 0x82626c16b012e 0x8604082470856 0x1a24627c9991361 0x171c2bc8b8f0ea2)) (q (w 0x2ff42c98ba0971f 0x2f5c21384029743 0x30e25ebc5931846 0x314644c8a0513da) (w 0x314e172864d0c6d 0xe2a62ac21d0539 0x2f9a62bc38f0146 0x5da62cc36706d6)))) (q (q (q (w 0x19e43244c5b823e 0xbec382878705ba 0x117c21f86108c93 0x1de43b48a0f08d6) (w 0x14543ef47879302 0x1fc262ec3410dbe 0x17f430a4c5f8356 0x171410589c298c3)) (q (w 0x7ba631c5bb0b86 0x130429f4c65813e 0x1c06380829098cf 0x319e57c8c670805) (w 0x9ec634c3090779 0x28ae51583c898d7 0x18f431a830d05e1 0x299e0718a6698db))) (q (q (w 0x13a4271841d081d 0x18f2638c49f18df 0xc3431e4c73893a 0x2aea63ac49d0c6a) (w 0xbc431e4c7784ca 0xcca63ac49d18ea 0x7ac1514c798442 0xd045154c7b83da)) (q (w 0x31f607188589457 0x16ec2e1823b0445 0x31fe0d987dc8447 0xbca62ecc5d113d) (w 0x32061c783930756 0x5b62fd816d0be9 0x1f32641c0e30309 0x321e3ed8c8581c6)))))) (q (q (q (q (q (w 0x1aba644c40b0805 0xac43994c8b8de2 0x26364c6828c8e67 0x32363898a25063d) (w 0x1832647c84f0a81 0x102c6334c918506 0x324e52e84e909c6 0x138a64ac40b09cd)) (q (w 0x62a64bc4950982 0x215264cc1390142 0x31941974c9b81c2 0x129a64fc333193b) (w 0x85449a4ca18976 0x329605086389947 0x289a2ecc5d90b79 0xc455d4ca78c7e))) (q (q (w 0x113c2fd402f805e 0x14c3d340318bee 0x1024231444f808e 0x32ae23986169953) (w 0x234a43ac46f10e9 0x328c44f4cad8cee 0x32be23987b89947 0x11bc535ca6b0afd)) (q (w 0x32ce06884d49963 0x2354410819f0f61 0x10cc2ad8540996b 0x32e60968184996f) (w 0x17da65dc5570af5 0x34459c4cbd8c12 0x33062378460997f 0xc42fb8c91071d)))) (q (q (q (w 0x1ae635c87309923 0x2082661c4091372 0x1acc37a4cc580a6 0x1f0416388e0998f) (w 0x332e09d83929993 0xa72666c139148d 0x8240f68ccf83d6 0x334e005884699a3)) (q (w 0x334266acc57199d 0x94466a4cd18016 0x20944178cd119af 0x13cc271882699b3) (w 0x10244184cdb89d6 0x14dc25d84a899bb 0x20bc005874a8953 0x2364005884a99bf))) (q (q (w 0x18dc47d89f699c3 0x35409b818a99c7 0x339e2ba866099cb 0x1032674c1371095) (w 0x28c4454ceb9836 0x164c2e14ced866a 0x236c20488d099df 0x33ce2c985bc99e3)) (q (w 0x18e267ac30f0715 0x8dc14e4cf7814a 0x12ec2524cf9847a 0x150c57c843699f7) (w 0x33fe02d818a99fb 0x34061288adf071d 0x2052183c30719e9 0x216a67ac54b0a9a))))) (q (q (q (q (w 0x15fa681c8bb026e 0x140c3ee4d0588de 0x11cc4d54d07925e 0x10bc2304d098362) (w 0x34360958c829a17 0x320a687c4a118dd 0x15c0074c83826e 0x344e11b82a09a23)) (q (w 0x15fa68ac0e714ad 0x5fc1c74d1788e2 0x346e09d838e9a33 0x33fa68eccb715f9) (w 0x155c4984d1f98ca 0xe3267accf51006 0x10245a44d2198ca 0x349620488a49a47))) (q (q (w 0x1dc03f8457007d 0x34a60f783929a4f 0x311a695c0ed0309 0x95c2fd4c4784ae) (w 0x34be27a8bb49a5b 0x15b2698cad519f9 0x153a699c3f707f2 0x13d45a2454f99ea)) (q (w 0x150c053838c968b 0x33dc6244d35827a 0x34de07484e299ef 0x2094667882503d9) (w 0x11ec23f84029a73 0x7f41018cd888f7 0x32f223fc28304fe 0x2c044144d3b84a6)))) (q (q (q (w 0x20bc412883b0cee 0x34fe2e386129a7b 0x6c0864d418562 0x28fc22f4d4383ae) (w 0x19f44144d4589a6 0x1afc3a44d47906e 0x352e24084029a93 0x26826a6c1350a7d)) (q (w 0x5b26a7c427083a 0x337c2ee85bd043a 0x17ec5d0827913da 0x35462c9882517fa) (w 0x20a26a9c6771075 0x306c20686851926 0x20bc66f8259043a 0x2eea6aac81f0b26))) (q (q (w 0x1034649843507fa 0x7f41298b87083e 0xbb4051809f1aaa 0x164c41780a705ce) (w 0x355641289ed0e96 0x1d2a6abc4a10e95 0xfdc5e98d598946 0x355431e8d57081a)) (q (w 0x2f4e2c988250be2 0xa426aacd590869 0x35545dd4d599422 0x2f4c018882f07f2) (w 0x324c2064d5b8b26 0x125c3a580a3013e 0xc46ad840311f6 0x164c412882f17a6))))))) (q (q (q (q (q (q (w 0x354e6a9882897a7 0x193c6a84bd397a6 0xff447d84930c6a 0x20bc6ab8bbb0b26) (w 0x2f4e2068bd30b26 0x354640f86791075 0x219a6adc4a31775 0xcc440e4d5d89f2)) (q (w 0x4443e484f910ce 0x121c05389b70136 0x9c31f8bbb13ee 0x306c413874b1ab6) (w 0xfe420e840b0842 0x20bc412883917a6 0x1a745d040278b26 0x103401383f71aaa))) (q (q (w 0x19dc41440279aae 0x2f4e33c881e90cf 0x2094013863d13da 0x10d2013c83b0b26) (w 0x29c3a54d5587fa 0x356e31a86371aaf 0x357e30385db0805 0x357c2f383f71741)) (q (w 0x19363268d5a9ac3 0x19346ad864f1ac1 0x209413c85f119be 0x164c2e1823b105e) (w 0x219a6b0c0271342 0x2ff412c838d0a76 0x2eec41d83171ac2 0x356c186882f0c9e)))) (q (q (q (w 0x19362c982030c9a 0x1934144867913bd 0xcc4111464d9076 0x12f431886570cd6) (w 0x8ec3268cdf04a6 0x9c2e189b71342 0x355c31b88250b26 0xbb411144bd8b26)) (q (w 0x12f431e46318e96 0x193466f82530c62 0x26842c985c30476 0x1a1441444bd804e) (w 0x88423f82f08c9b 0x9c318447f8406 0x195c31b847f0b26 0x170c11d85e707f2))) (q (q (w 0x183410180271342 0x164c25e85f70062 0x18d424b886688ff 0x26842ef84030c96) (w 0x164c25e8031004e 0x20ec23f8825105e 0x17dc01389a10c32 0x23ea23fc593097a)) (q (w 0x32f46af8cdf05ce 0x170c11d882f104a 0x12f42fb80271342 0x15aa173c47f0b26) (w 0x100a30cc3f90c96 0x18d430c8bbb0bbe 0x26844178825014e 0x164c25e8031004e))))) (q (q (q (q (w 0x264223fc2e708fe 0x18dc47d84030bbe 0x17dc01882e708fe 0x164c01389a1097a) (w 0x1f4a013c82f104a 0x1e22173c8c909f2 0x1f7a23fc7cd09f2 0x24f225ec4f309f2)) (q (w 0x186625e87ed09ea 0x18c648985030fb5 0x16c2335c0e119d9 0x244e4c088678812) (w 0x24724c8c13903d5 0x2592676c6190c62 0x295c42a442f885e 0x137c20f8b809aaf))) (q (q (w 0x20e4281882a9ab7 0x20843e486a10d4e 0x36424f8cda9abf 0x20da66dc4f3104e) (w 0x14fc2a74d61804e 0x1a3c30a4d638a8a 0x29a43a687790af2 0x359e34785789acb)) (q (w 0x10c412786f70e59 0xa3c33b8679005a 0x180c6b387590d7e 0x93a300c6150c02) (w 0x1cb439086f703e6 0xb42aa84310e56 0x19dc33c8ba30af2 0x1e0435f8a07051e)))) (q (q (q (w 0xf7c20386010f06 0x11bc6b2846108c6 0x1806210801e83e7 0x27a43d381b51055) (w 0x1e0623788a88e43 0x5ea228c45102d5 0xb445f349e980a6 0x2bc08a4ba3859a)) (q (w 0x359e02981789acb 0x285a6b4c05302ed 0x35921cdc39b035a 0x2bca50bcbdf06d2) (w 0xfac2cc4af38a16 0x26de1f489b68b33 0x12a2618c4c71861 0x39c64d44a9814a))) (q (q (w 0x31661ae8c589937 0x18c2390c7211969 0xf9c39444bd897a 0x1ca61f4883c8c63) (w 0x7ba41ec0db13f1 0x189432449f98016 0x1e7e1f4879e8c93 0x2cda62ec3bf18b9)) (q (w 0x2a345dd4b379446 0x32d609c8d309777 0x214250bc207142d 0x2b2c63348518b3a) (w 0x34c621a85f498cf 0x33da4fcc20913f1 0x6cc25a4cf785de 0x11c40238462896b)))))) (q (q (q (q (q (w 0x65440a4d6b8812 0x22fc6694d6d927e 0x23ec32b863699a7 0x35c62a2853e9adf) (w 0x1f126b9c40d1341 0x11c43d24d7588e2 0xd6c1aa8cd09aef 0x35ee006884a9af3)) (q (w 0x25722d3c5a71a61 0xc241984d7d8812 0x3606095888a9aff 0x360e07082ed0669) (w 0xb8417681f919c1 0x1a7c46a4d7b9af6 0x198c489878a9b0b 0x69c3fd49138b8e))) (q (q (w 0x16f460d85e69b0f 0x362e2168cc09b13 0x25c26c6c46f1a45 0x222a6c7c95d0b8e) (w 0x61260ec0e1183a 0x1dcc2ea4d9181b6 0x1dce0f58c9e8bab 0x18324f7c05713dd)) (q (w 0x31ea64fc5f70062 0xb046c9c2090016 0x2c3c44d958576 0x33ac2e14d97929e) (w 0x318654b8c6099d7 0x348a6ccc40912b1 0x15d43314d9b88e2 0x367604e81408aeb)))) (q (q (q (w 0xfa6cfc2530539 0xeac668445b88b6 0x2741c64da1875a 0x80c12d8a929b47) (w 0x369606f83309527 0x1e526d3c2eb19c5 0x14fa6d4cd6f043e 0x159457e4dab92f6)) (q (w 0x35e62d18d789b5b 0x253c4a5864112a5 0x286c320875c929f 0x253e4a7800b0f12) (w 0x36be2d1800b03e1 0x7aa6d8c2df13f1 0x11cc3e04db38016 0x36de2e3865e9b6b))) (q (q (w 0x2a026dcc25719a9 0x36ee1f583e707e6 0x1ad26dec49d0c69 0x2d826dfc11b0232) (w 0x4d42a04dc1940e 0xe3c1d98db09b87 0x2741c94dc58726 0x297420e8af49b8f)) (q (w 0x34126e4c4e309d2 0x102426c4dcb940e 0x373e13d829c9b9b 0x9fe64f827f0bed) (w 0xcc26e8c42d0a85 0x8841974dd381ca 0x35c62438d709bab 0x31526ebc5c70b5d))))) (q (q (q (q (w 0x4f46674dd98582 0x23e204808e9bb7 0x20a46af8cdb0e95 0x20e42378677171e) (w 0x155c1df88310d42 0xebc3f8883b1056 0x20ca66dc6a5106a 0x19cc33a8837004e)) (q (w 0x377633988369abf 0x336e41d8d5f19b5 0x270a6efc2571bb1 0x270e1a484f9018a) (w 0x37861838cf91b5d 0x378e1ac83631b5d 0xf0a5d6cbad1639 0x2c3e64de5943e))) (q (q (w 0x2c3c74de78fc6 0x94462b4de99286 0x37b600581ec9bd7 0xd6c6f7cdaf1add) (w 0x2f742eb4df186be 0x34405f87da8baf 0x2c1e10a8b068fb7 0x1e8a5eec00b10b5)) (q (w 0x22da6f9c1ab034e 0x37d63e9881f0182 0x1f6c3e880c11135 0x85405f87e48fb7) (w 0x65c0cd87b89137 0x24ce4998bdc9bef 0x2a3a5eec00b0eb9 0x28442304df9842a)))) (q (q (q (w 0x8544ad4a11851e 0x372429f4dfb915a 0x25ca6fec49d15f2 0x25ca20fc41f084e) (w 0x356a6ffc41b0846 0x18c447a89730b6a 0x2b2c576841f0806 0x16d624e853f15f2)) (q (w 0x356e5b080531369 0x1024700c05308c9 0x381606883229c07 0x138a703c679127d) (w 0x19d449f4e0998ca 0x1df46a04e0b926e 0x19dc49f477d8562 0x18fc5894e0d9242))) (q (q (w 0x2bc432f89f10b5e 0x2cca589c9991426 0x1d3c25183930be6 0x19a458e4e0f827a) (w 0x9544ea4e119b4e 0x1d9e3b385ae9c27 0x2de270ac0531055 0x373c6f04b79885a)) (q (w 0x385e15883c69b9f 0x17e270cc0c51455 0x17cc31e4e1b8866 0x4f43a784a31036) (w 0x24dc42d89ed1c3b 0x19cc33a89211276 0x381c45d893f0cee 0x186c13f493791e2)))))))) (q (q (q (q (q (q (q (w 0x32941984e078bee 0x31946524e1f85da 0x388606c81ec994b 0x1942711c053151d) (w 0xdc2b34e258986 0x237a713c16902ca 0x20c24bbcae912ee 0xa72574c7e50332)) (q (w 0x2eea714c38b064e 0x38ae1f583e907ea 0x1cca716c2eb0c71 0x138a56bc34115ae) (w 0x38c60538e2f813e 0x246a60bc057182d 0x15443924e338ce6 0x2a461d18a909c6b))) (q (q (w 0x4b4690cd210309 0x267e4cf865e9c6f 0x247a71cc2ef1871 0x941274e3b8cf2) (w 0x38fe719891e9c7b 0x2ccc2ff89b713a1 0x15542a887269c83 0x39161258c9e9c87)) (q (w 0x38f61468e3d0521 0x2dc2720cda71c81 0x155471a44ff89fe 0x38d62ee8c3496e3) (w 0x391e09882e30719 0xcf61a3833d0d6d 0x22da1a3c0411b15 0x327463c4e3b9c76)))) (q (q (q (w 0x8846c48245193b 0x6f46904e4993fe 0x1a543094e4b825a 0x4ac52346958cbe) (w 0x393e05c8b149c9b 0x2a5c30a868f0af9 0x394638c8a070e2e 0x61a729c4a315b9)) (q (w 0x10b44bc4e5580ae 0x95c6ed8bc09caf 0x396e2c98cea9cb3 0x215272ec13d1035) (w 0x244447489ed1c3a 0x245c71d891f0cee 0x247c719891f0cea 0x4b40dd8d209223))) (q (q (w 0x17cc2a14e1d875e 0x398625186389cbf 0x386a091c1230d55 0xae465546078c0e) (w 0x18f447d84a49c37 0x2d8e36b8b629cc7 0x1aaa732c20b13e1 0x370438c4e67819a)) (q (w 0x11bc4d54e69878a 0x48609081229357 0x209a063c0c71ccd 0x276c14741238fb6) (w 0x39ae12985f89ccf 0x327223ec47d1a95 0xbb461c4c9d8442 0x352e1ab8d649873))))) (q (q (q (q (w 0x24a633a86771251 0x1fda656ccad11c9 0x19cc4964e6d8686 0x218e43182dc9cdf) (w 0x1e2c1e286970cc1 0xec41d98be68d2f 0x2b361578acc9ce3 0xef2739c9b50afd)) (q (w 0x39d61c6839304ea 0x4a273bcb6112d1 0xa4a367c0090d9e 0x20424edc17913b6) (w 0x1b4439f4e798ce6 0x24e049848f0252 0x4a61ee83e109b1 0x82c14582a10025))) (q (q (w 0x218a145c2a50082 0x2cba368c1e70122 0x182c2fc45298a52 0x218e33b8e6e8c17) (w 0x39be33a867312c1 0x1b3a73dc4091591 0x2d2273ec049009e 0x101e20384f108da)) (q (w 0x1f0a305c2550c15 0x29b6536857b09e6 0x35de4098d7710f5 0x155c4b88d7510f5) (w 0x1efa536ca6d1aee 0x25ba6bbc47108de 0x218e43189310cfa 0x94473fc2bd053d)))) (q (q (q (w 0x3a0e029881c9d03 0x2f965618be50fa1 0x2b0e5618aeb0fa9 0x13343ed80c50f91) (w 0x3a160608d6695d7 0x3a1e161821b0541 0x5026f6c2091bd9 0xb4c4fc4e898016)) (q (w 0x2a344a54e8b859e 0x2f764a58bdc9d1b 0x1eb2747c0470f81 0x259a748c7c30686) (w 0xac45ae4e938cf6 0x3a560f5832e96bb 0x2d8274bc46f11bd 0x2d823aacb5d0eaa))) (q (q (w 0x3a6623788839106 0x3a6e3e2854b0f6d 0x3a7640783a912d5 0x3a7e5b08a0913ad) (w 0x3a864fc8ded0725 0x27c25e4c7371791 0x15f2751c293130e 0x35646544bc99792)) (q (w 0x29a46b54d59842a 0xa4663824e9d4b 0x3a9e33c8930998f 0x16862d0859d0cb9) (w 0x82c754c3370665 0x16ea755c2910792 0x14a22ddc3eb07ca 0x1a2c51345298a5a)))))) (q (q (q (q (q (w 0x1d04361452d8d26 0x1b0e3ac874d0dc2 0x14a636185290af5 0x3a72361c01900ed) (w 0x2042756c3c513ae 0xe541434eaf8aae 0x3ace33c88c49d63 0xdc0b34eb592d6)) (q (w 0x3a9e3428ea69d6f 0x36924c4c9890525 0x43a75cc35705c2 0x281c61f4ebb815e) (w 0x2ae655c8324987f 0xd412a8609050d 0x3af621a85f8850f 0x1e9275fc0190215))) (q (q (w 0x1d2a760c1ad036a 0x2ac44f84ec381ae 0x29a43a0808e9563 0x219e10a8866811f) (w 0x3b164b5867512bd 0x24a4498868112c9 0xd0c27986629253 0x3b26172838c9d8f)) (q (w 0x3b2e4b586771255 0x337a766c6eb1635 0x59a767c3b30762 0x39b44094ed192f6) (w 0x3b4e05881149cdb 0x230276ac00b0efd 0xdbc66f4ed78812 0x2c3bb4ed986d2)))) (q (q (q (w 0xee414081669db7 0xfac1f3816c9dbb 0x3b8611c81129dbf 0x22c2771c1950ff5) (w 0x19e44584ee58cfe 0x9ce1398dec9dcf 0x232233dc67b12c9 0x3ba646088c51b6e)) (q (w 0x28562a68a1518b5 0x316e0ca819f0f49 0x230a775c9f91cc5 0x19d446548c38cf2) (w 0x35b441d4eed8d06 0x20cc33a883a9adb 0x316c62f87a69ddf 0x317e029881e98b7))) (q (q (w 0x2862778c67f106d 0x193440f4a199d4e 0x334c33c88708c9b 0x19fc33c896e9de7) (w 0x232c33988c69deb 0x19dc3db4ef79dea 0x3bee33b89269df3 0x2d8277ccef90f89)) (q (w 0x17f44e94efd8aae 0x64440249d38496 0x3c061f381f69dff 0x3c0e3f481b311bd) (w 0x3c1633e8685118d 0x3c1e0d0819b0fa9 0x3c1445c867f1259 0x6840d987c89e0b))))) (q (q (q (q (w 0x14a627a85289e13 0x36bc7754f0b8182 0xb346f34eeb8016 0x3c360cf819b0f46) (w 0x3c3e0cd81950f8d 0x3c3c3e481a70fe1 0x3b6e4a38eda9e23 0x3c4e742846f169d)) (q (w 0x29e478ac40912ad 0x232278bc0531e26 0x140c3d14f198a06 0x15ec2be84710f86) (w 0x1f1c0d887a49e37 0x9e45fe4df39be6 0x140c4b842798b16 0x3c643e94bfd8fde))) (q (q (w 0x1fbc742883a9e33 0x207c74287d29e3b 0x1d643708f1d0cf2 0x15ec2a58d749e3f) (w 0x155c4074f218afe 0x152c5fe4f2392d6 0x13d448f4f259e36 0x3c947904f278fde)) (q (w 0x3c7678e891e9e43 0x15ec2be846f131d 0x6c43e4498f8ae2 0x66c3d14f25833e) (w 0x1eda792cf250f4e 0xacc1484f29808e 0x3cae49587b71e52 0x2f72193c3271b11)))) (q (q (q (w 0x1a947594f2d8ce6 0x3c7a759c57f08de 0xf62759ceb301e2 0x3cbe0e88f1f859a) (w 0x230a798c3b517b9 0x66c5e948c39dda 0x1a944b54bd39d66 0x20ec759c19b1e26)) (q (w 0x35dc7394bd397a6 0x3c4c4b34f33889e 0x2f4a79ac4f50336 0x102453c4bd389ea) (w 0x13d40cd8f169e6f 0x3ce62c98e409e2f 0x3c5a79dc3ad1c25 0x3b1278bc6a51e72))) (q (q (w 0x13d40cd8f171e26 0x2f4e5e986a10d4a 0x3cda789c6731e69 0x1a947894f1780a6) (w 0x25ba759c4f51d66 0x3aca33dce6f0cf6 0x18cc4274bd397a6 0x2592759c5410a86)) (q (w 0x31ca4b2ceed1186 0x36245fd89f3065a 0x27ce24e8a8d0b26 0x15140ba89b3131d) (w 0x263e2a1853d022e 0x38ac4d9cdd31d29 0x3a5617681ee951b 0x2a363508e2b151a))))))) (q (q (q (q (q (q (w 0x2f664fb83f917b1 0x2f6431c832918dd 0x2cda5ecc49d1c56 0x2cde4fb83fd098e) (w 0x2a365e98a8d1221 0x27ce1af89f317b1 0x18e4176832914ad 0x38ec24e89f3166e)) (q (w 0x2f4c546835f0d4a 0x2a365e9891093e7 0x87c5d38c650665 0x3c044c74b3786b6) (w 0x2cdc63780b901ca 0x2a3424e86a11c56 0x66c07889f30d4a 0x2a362a58d5a93e7))) (q (q (w 0x3c8474d8d071a2d 0x27e46f84b379e36 0x27cc50c4bd986aa 0x345e1db8f2e93e7) (w 0x3ad271dc5b909d1 0x36a45d34e9b88de 0xd546f84ba783fe 0x39046e981f09b53)) (q (w 0x3cec6d489110d42 0x3940f84df185d6 0x13a42508d569c83 0x1e547208b150b72) (w 0x2a4c48886a11ade 0xa244f982eb1be2 0x2a343bb49f397a6 0x286a546ca1b10b2)))) (q (q (q (w 0x21c2780c8470cf2 0x11bc4b34f139e5a 0x3c8623887c09e37 0x2324796c67912e1) (w 0x25ac33989669e5f 0x3cde0298cb09e6b 0x21c279dc9f31ded 0x11bc7394f3d8ce6)) (q (w 0x3cfe48c8e7380a6 0xe347a0c2e91aad 0x39040f58d889e87 0x263a7a2c0e51b76) (w 0x26dc0f5814107ce 0x3c4c1d68d17071a 0x16645498d89065a 0x3ccc07282891e8a))) (q (q (w 0x39046c4432d8172 0x7aa196c32d0656 0x2974198833305d2 0x5dc08b8f42931f) (w 0x11bc2bf87590dc2 0x263c1e680531e6a 0x1a943508911065a 0x66c5e989f31e76)) (q (w 0x36ec0fc432d81e2 0x31945658a8c931f 0x11bc7624a8d8172 0x263c546811716d6) (w 0x2a3605c82df1e26 0x3c4c4c78e6f1435 0x3945468b9306aa 0x2f4c0cd80b91e7e))))) (q (q (q (q (w 0x1a9419689f31e76 0x894199498f8512 0x182c5404a8d8512 0x3cd479b842d0cf6) (w 0x263c54683551e26 0x27cc2cb8f3b0336 0xf62196c6a5065a 0x3cd24c7c3af03a2)) (q (w 0x3d041984a819ce6 0x2f4c1ad8a810172 0x66c79d832d0d4a 0x19cc4b6432d93e6) (w 0x3c43508bfd1503 0xcb6196850313e6 0x1492104c2091b65 0x27ce27184e9083a))) (q (q (w 0x23044628d090f5d 0x7440b44a8d9192 0xc9e1938ce29527 0x20d25e9c32d1aa1) (w 0x2740f64db388de 0x336c1c6838b0662 0x3774737c82505d6 0xcb441d857117a6)) (q (w 0x3cce339883a9e27 0x20ea737ce6f106e 0x3cee1968d5f9abe 0x3cfe70987951b4d) (w 0xeb479d8673106e 0xd541af835b19be 0x2f4c196883b1e26 0x1f4c33c87ee865b)))) (q (q (q (w 0x20fa789c32d17a7 0x3694271810f097e 0x19e43d74f3b81be 0x27243b94f418f8a) (w 0x3bdc78986a11c56 0x3c4c1ae8bd29e27 0xacc4434f13865a 0xcb435087ec9e87)) (q (w 0x3d1e35087889e8b 0x3d1a540ca8112e1 0x3d141ae8f13152a 0xe3409887cc9e8b) (w 0x19cc3f54f4785d6 0x3c4c1d78f471e93 0x19d43f34f47865a 0x3d1432c8f131e72))) (q (q (w 0x1fbc7a4832d0fde 0x1d5c2bd4f39865a 0x37c42c786190b5e 0x82c0ff8ba71ade) (w 0x15c417585ff00aa 0x3d1c3e385571e92 0x1f9435287e90b8e 0x196478982891e72)) (q (w 0x186619687ef1e8a 0xeb479c8f3f1e91 0x18641aa835b1bce 0x1fbc7a286591e26) (w 0x3d1c7874355865a 0xd5619687ef06aa 0x18662ff8e2b03d5 0x19ec3abcdbb0ee5)))))) (q (q (q (q (q (w 0xd7454a8756974f 0x19ec78983550d4a 0xd7432c8a950c32 0xd567898f4506aa) (w 0x3b5230cc9fd051d 0x3a943a647579012 0x37c6339891e93fb 0xf62752ce2b0ee5)) (q (w 0x3c7a76ac3af039a 0x2a540f54f0f875a 0x1b3a78fc5ff1c56 0x39ba79cc0290116) (w 0x3c4c19687c906ba 0x22da196c3550ae2 0x20021aac7d309ea 0x25aa400c7c709ea))) (q (q (w 0x3a92737c7c51e86 0xcb4752cb550d42 0x3d0e5aa87729e27 0x230423c8557171d) (w 0x1ebc3fc88c51192 0x363c7374f458cf2 0x3bda737cf4512d6 0x19cc50d4f139e26)) (q (w 0x338a7a3c75d1e8b 0x21627a5c1f10652 0x6140978f4d8cee 0x3c4c1af8a1b1e96) (w 0x3d2e19681bb1b02 0x1f4a193c593064d 0x4bc50c4a8d951a 0x15c46768e6e9e9f)))) (q (q (q (w 0xf547894df39be6 0xd7c19389649cdf 0xc9e3528f1306b6 0x37ca112c2250cd5) (w 0xc9c11286a51a2a 0xcb41448f4b1cde 0x3c4c1ad835f06ba 0x38ac0fc8bd8844b)) (q (w 0xc9e2cd835b06be 0xc9c2cdc1391115 0xcb41128a19038a 0x116a112cef71e26) (w 0xa244bb4285850a 0x6060c0874a88b7 0x16d24bbc0dd1909 0xec472345b58b4a))) (q (q (w 0x32160db8e4c97b3 0x368a575c31b15d5 0xb7c5d64da3813e 0x37ce1778e0e975b) (w 0x3c1a143c2cf050d 0xc3c6bf4e0f9e1a 0x17562ce85d49aff 0x18d22b9cacb0ae5)) (q (w 0x6ec5af4e478b26 0x60604e81809cdf 0xa1a652c00d1949 0x6b45c442878766) (w 0x28560ca8a149713 0xcc40be83d10719 0x2e9a786c3d505d6 0x3c341e8838d05d2))))) (q (q (q (q (w 0x2e9e19682250d4a 0x1652789c0e103d9 0x33f425384bb07fa 0x165609d8862894f) (w 0xcb41128f0d174e 0x3c4c6944ba787aa 0x4ec56581851116 0xcb41128ba710c6)) (q (w 0x3a961968ea51a53 0x34844ea813703d9 0xbac6d48e2b075a 0x2e9c752835f1a52) (w 0x24aa112c225065a 0x171c443435f9a7e 0x1ebc0d887d2974f 0x39c60e8a569a53))) (q (q (w 0x3a9633c88ba983b 0x24da786c1350ec5 0x19d43de4f4b844a 0x1a9c7a547bd8f8a) (w 0x1ebc34287b69e97 0x2d4e0608b529ea3 0x18d27a9ca0d1951 0x19cc49f4f5587d2)) (q (w 0xb9e17388b69eaf 0x3d661d683ab17b9 0xf62607c3af181d 0x11cc6544f5b876a) (w 0x4a609488e69ebb 0x1f9a7afc283193d 0x296a7b0c91709f2 0xba40f74f638436)))) (q (q (q (w 0x3d9e1108d889ecb 0x22de45b84f31175 0x36ee12b8dbb19a9 0x3da61d68257193d) (w 0x1fa441a8b53101d 0x8845418c9c9ed7 0x313e2798c4e9edb 0x316c3dc8eff1055)) (q (w 0x202c5a988309dff 0x245648a88c10fca 0x246648c8f6b1189 0x23244098b531071) (w 0x247a48ec91d0fda 0x25aa5a9c93f09e6 0x19cc4b84f6b8ce6 0x3dc60c788049edf))) (q (q (w 0x2ede1f283f5176d 0x1ba27b9c4051761 0x1f127baccd30cf2 0x2e027bbc83b008a) (w 0x3de624e8baf15fa 0x24fa7bdc49d0a79 0xd7c4974ea59d4a 0x23145d388c086bf)) (q (w 0x3a1c6694ba79192 0x3bc6778881e9efb 0x22ea7bfc46f1691 0x22dc4644d8d9b1a) (w 0x3d2e7a580129f03 0x3aa7c1c2d107b1 0x36ec33d4f859b46 0x1a941e883d71f0f)))))))))) (q (q (q (q (q (q (w 0x95c13f83d89f13 0x165c7c4867b1ed2 0x37b27b4c6a51e96 0xf347c34f8984a2) (w 0x3d2c3528f6907a6 0xe3404e87729ed3 0xeac1d68dee9f0f 0x27442ff821b1f0e)) (q (w 0x36a26f7ce2b05d6 0xbac6f783cd1e7e 0xfc41f48bb69bdf 0x3d2c6f78f68976f) (w 0x35e41288e289bdf 0x392464e83d3079a 0x1a946f782211506 0x37be77b8c9d9e96))) (q (q (w 0x2e9a714cc9d12c9 0x2e9e3d78f191a52 0xaec14482e11ee9 0x26440c34d298582) (w 0x25746be89bc9323 0x387c33c863f12d6 0x244427980eb174e 0x3cfc4e481ea9e7f)) (q (w 0xf5c1528a191322 0xa641988e2b058e 0xcbc14a8c9f0b1e 0x38a464e8def1a52) (w 0x3cbc7a582bb0d4a 0x363c4434295993a 0x19e44b587c517fa 0x34a46d28f25174e)))) (q (q (q (w 0xb1c6f78295183a 0x3d2c35282a507ae 0x38ac74a4295993a 0x363446048879bde) (w 0x2d224c8c9110172 0x19e43e284791afa 0x24440c684f31322 0xf6444383310172)) (q (w 0x3ad464e86a7052a 0x32747978c9d0d4a 0x37bc71588871366 0x24744d88918910f) (w 0x1d443708999122a 0x18fc6b1857b0eb2 0x3ac70f80a1013a 0x75c35386a519da))) (q (q (w 0x7440e28e950662 0x6346f78e2b110e 0x26cc64e829507b2 0xa566f78e2b1d2a) (w 0x1fba443c2ed1ba5 0x24763ee89158cee 0x128c2d48afb0661 0x28643b98e1f05da)) (q (w 0xa5464e8def1c56 0x3db464e86a71d4a 0x34243f742959e96 0x19e44b5895d0f8a) (w 0xa5419b835d151a 0x24624c8c6a5193a 0x1b845038f111a0a 0x131c3c9879110fa))))) (q (q (q (q (w 0x18e431f89f70cc2 0x264402b8a190946 0x36a43ca8253053e 0x37bc19382ed19c6) (w 0x3d2c35386a519da 0xd741e98337193a 0x7b464f4791852a 0x37bc19382949233)) (q (w 0x18e426189f29323 0x128439d82ed01ca 0x1e446f789911367 0x1e4614a835d0d4e) (w 0x32a24c8c0e514a9 0x1e4479749f388de 0x358c6734791993a 0x32940b2863f1e22))) (q (q (w 0x33b4050809d012a 0xbb44d9866b066a 0xd741ea83370d4e 0x94c2cc8277079a) (w 0xf4c110829d1af2 0xd6c7a587911ece 0x166419386a5052a 0x88414e8d7904a6)) (q (w 0x3d2c3c88f6707a6 0x3cbc352829506b6 0x1a9c64e8ea5193a 0x1f341a9899a812b) (w 0xa563ad884b0eee 0xc9e7838f091041 0x34421e9c1b10f61 0x1f321eac84b036a)))) (q (q (q (w 0x6cc3e9466b8366 0x2eb46b747919162 0x2c2c58a49b38f2a 0x19e445c4a5585d6) (w 0x6e44454a8d8cee 0xba40728b0c95f7 0x2eb66e58718974f 0x63406d83d50311)) (q (w 0x2a5451d8c2e983b 0x6fc5244a3b81ae 0x342606f8d56993b 0x212c688c1a10e95) (w 0x7c46d387729a53 0x15c5ac4d579c56 0x35e604a86a896b3 0x2c2c6174d8d8ae2))) (q (q (w 0x15c0ef4b0b85d2 0x238433e88d29b53 0x1fec098884a9b97 0x33a66748821032a) (w 0x374e12583951581 0x7b26f7c393071a 0x38a61c7838d05d2 0x17e274ac2eb1cc5)) (q (w 0x36c7614c6198c2 0x4dc096877e9d87 0x26364c683c69e7f 0x150424385451749) (w 0x1a144694ba58a86 0x19fc4704f679162 0xf4e1e987d49ed3 0x3dd6423868510b1)))))) (q (q (q (w 0x3e1e05581cb0215 0x1f343a58ec30309 0x13cc27189109f17 0x3b8c4104f8d89d6) (w 0x4e464d8a569dc7 0x326e5878f7494af 0x1f327c7c54d16c1 0x72c0b24d099a12)) (q (w 0x95c17483929f23 0x19f474a875c9f27 0xe4a74ac1f110b2 0x2b2c0f78f9583da) (w 0x3c41ba4e959d2a 0x34243b981f703f6 0x2cba5dbc4cd176e 0xfa424381eb1c9e))) (q (w 0x1fc2597c1f11666 0x342677181ad0342 0x393e46d81a11061 0x42a771c1b31f15) (w 0x55fc10f157e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(5,1026919682631073939),(7,9799073808),(9,1425454),(16,70427603630808318149271692),(19,1094503917570736158),(23,16616688715103144019930474951534026758),(24,129207784546474),(29,1094498417932353582),(30,111611974123661),(42,73450729886136926427529384),(71,68623707732133950399835851584589807650),(73,282277532887434866873424109578),(74,16644579511),(99,117570471175457090184601610),(119,963870386419884183),(144,117570471193471488694116358),(145,7896026205551489368087),(148,188030850195478),(159,878304192523108507),(165,212523165492200682788326650029407069528578917757329434),(182,1058470170803519662),(192,85222285762590),(228,12618009843415447429145),(238,120960977158219),(240,1196067),(245,13020487826),(246,13020520594),(247,13020586130),(248,1859730),(249,2535581006945450583438105581576206),(250,14905419600110310195234),(251,13020504210),(252,13020536978),(253,13020602514),(260,1026919682631073959),(268,10847144912192706764806),(273,1040455772025569454),(274,106115153797167),(275,126456052383911),(292,70124486732194071539032209),(295,10994736881380184383498),(300,102266259734699),(301,128654538801323),(302,1053944579131490446),(303,128655344124075),(310,819708462857895969),(313,1026919682966642856),(316,1094503917571096749),(319,1080993118353236138),(322,15906078861),(323,8892389092256384262289),(325,3288653839),(330,4868347815328519985966473950912544),(366,11289920815357093109778),(371,9150548933144977547322),(376,837769598330101906),(377,1089971177462849682),(378,1089973376620322962),(384,931043344219167655751412547668),(387,102816753819818),(403,864778000075071521),(406,869295344000442415),(414,123617129618052973334986786),(419,1504313885569458273),(426,7896044216647773003834),(431,911198831170274988814479605808),(452,36574286084320138514137113),(461,29319845686888028321480733),(463,7084252354570109820987),(480,8296213655892576140887563882962958),(485,12215115830),(489,7084234350619175419937),(490,58034896418080613427060769),(503,34156139337730741036646417),(515,436896997509955606),(518,14362935495),(519,15436677319),(527,1094502817254269129),(535,128651182694475),(536,12175328519691929477130),(538,14631403723),(539,15705145547),(547,819742553893199926),(551,86871082655759),(552,66498484158208914712928410),(557,1080969473349263407),(558,837771247530205330),(573,8412728724089973784721),(574,8892357580805304238225),(575,1116976280270217303),(581,12618090910408166268950),(583,12470512453668838203410),(594,981902380739747986),(595,8929278094399113478290),(596,133055739748507),(602,4464548965583463874585),(606,1008923974476701785),(639,1585333595798052896),(660,29319808824906934472876054),(662,37783396393906147640672288),(679,123159933321309),(692,123160135155868),(693,614091710584585833374241325254),(697,8412701696994047139994),(698,36573843403009611417452576),(705,68010157995616555272192150),(709,1094503917571096746),(712,194621209395299),(714,133053457621147),(715,16242229475),(716,16242262243),(717,986388934446801043),(720,206716307021912),(723,1058471821681836236),(724,136355885326525),(730,1094502817254269082),(733,15571148995),(735,8560329705973257412745),(743,13208413748962376736809),(744,13577348635934796931113),(745,13282160193960348811304),(746,297137347494716228791800496162),(747,2434166482744992868098160277864488),(748,1121528813870399654),(754,1117020816129196200),(755,1117024664621220008),(767,1094477526137757862),(768,109412682432649),(770,2515288693821595256373964144181282),(771,1085496717511073962),(773,1058458625931436205),(774,131957301805228),(780,14508844018487257410519054),(787,93696068076206599713513494),(792,1026942225639629000),(804,1819518576525467666),(806,119859250970654),(808,136355885498580),(809,136355885498548),(810,134706416484532),(811,136355885252788),(819,1288047087694594065),(821,684627414219235361),(829,1982698),(835,14352125398379102158906),(842,7627097172625338603273428251639856),(843,8357145076113027251948350610014240),(845,10551929453568162258958),(853,14351864145614343323654),(854,1008926723725811808),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,1508763056686546982),(861,3023169),(862,3514655),(863,3547439),(864,750248187656341085507639566350),(865,53198971783200660266270860),(866,3481873),(867,3514641),(868,3547409),(869,3449113),(870,3547417),(871,1825580289944514897476308764278790),(872,282270278373146871828672757766),(873,3416349),(874,3547421),(875,3383583),(879,9150593972441799458873),(880,3547423),(881,14499591230488700059682),(882,14647165183078376472610),(883,15053101673180065120314),(884,869293696008290350),(885,3187043),(886,1445681871819456526),(887,3186983),(888,3186987),(891,3350827),(892,10551974489564368805902),(894,3481903),(896,34155991687194967395319822),(897,14315123807345938333762),(899,2892087),(900,1400655222267117600),(903,3547447),(904,1196099),(909,3547457),(910,3252579),(911,53199119357155448965939336),(912,1008911880251637793),(913,3318099),(914,14942313105852063088706),(915,15052993570294320398402),(916,1026942225236975816),(919,183631797157902),(921,96718234826095207838384153),(922,2941263),(924,3187027),(925,1094493471136735379),(926,1196133),(928,3383639),(929,1544788004676763680),(931,3514711),(933,10604396574),(935,1094495119531794579),(938,34156139337732941200875552),(939,810742502202245148),(941,15436234854),(942,16241541234),(945,869297544366366874),(946,869297544366383261),(947,1400676665629884454),(953,106664977424530),(955,16107323504),(958,299615645646426766220542205984),(959,10470178844),(960,1080963972637270070),(963,1616854395612930118),(964,16644194424),(966,1589806406348177440),(967,15704670314),(968,7084387477404552478753),(970,15705358563),(971,4316799350066922192914),(972,3579060201952221806617),(973,1544791853705740358),(974,1117015867454570701),(975,1728691),(976,2951794321361710825489),(980,122408203798455938494070850),(981,8412710713539151020189),(990,15704653840),(998,10201743384),(1005,963870386016215063),(1017,11806208973589243494429),(1018,851282596369686674),(1024,7895909108658951888924),(1036,222109000089699),(1037,1094477525197996179),(1054,87421443301430),(1055,116560246309013),(1057,6715335506192098607158),(1059,12483444794),(1061,12886097984),(1063,1080993118353596618),(1064,2454431560583041301546289728946210),(1065,1035943925054292115),(1066,14362493014),(1068,14630928474),(1069,15033581664),(1070,1053945129088696474),(1071,1053958323832209555),(1072,34156139261156903793066016),(1073,1982682),(1075,13208337187767973240879),(1077,63475173277808086433841299),(1078,136355885252797),(1080,98967590600828),(1082,4169450606599229603872),(1085,12987052816778589241376),(1086,1094495670428213395),(1088,36574286156395326617550880),(1089,34155991763780352531103776),(1090,55497419007053436558229601451265015874),(1091,1094492919300546707),(1092,1094481374696923290),(1093,824246703410593939),(1095,58337349238422802915295372),(1096,11437373169657520111641),(1101,69518842685763405895426071),(1115,8265105217604838694970),(1121,15704998013),(1142,86322065391674),(1146,133605831188693),(1149,133605831123122),(1160,1753174),(1161,36574175471422336863240230),(1162,10201292824),(1164,8855495625550851309714),(1166,14630977560),(1172,1917146),(1177,1008905284121591904),(1179,1835104),(1191,9150675030637351862389),(1202,1917114),(1209,1094495120471548102),(1210,13429788191944845393964),(1211,118208171532312),(1212,1504264404458881094),(1213,1026942225639678146),(1214,16926990841650492131713038),(1215,11142049619144025038865),(1216,3383655),(1217,2629919),(1218,1445673074652561430),(1219,2548015),(1220,1616818107568144398),(1221,9150621011627119288416),(1222,19647258394225192691089440),(1223,7121285486749087408273),(1224,986407080079843475),(1225,2941215),(1226,1292568830941724704),(1227,837771247731761298),(1228,3449209),(1229,299615645461891771489036132384),(1230,1445722008624889912),(1231,36574286196933771651383344),(1232,1094503917638443206),(1233,8412692696941886718105),(1234,3383599),(1235,3088671),(1236,26599578134303431016497166),(1237,36574175471427282584993817),(1238,36574286124865180886564896),(1239,12986944725439260139551),(1240,13872496542763753201752),(1241,614091710363202362299313963162),(1242,1589788262728384526),(1243,14161338519),(1244,12322934004627232448586),(1245,36573843430029008950460454),(1246,36574286196931022469922886),(1247,11437445227251558137903),(1248,3481959),(1249,4464580488031405129753),(1250,74962256293719262832951494),(1251,3023183),(1252,1094475876802961555),(1253,73450766883216111613165715),(1254,1058448728514674830),(1255,11142297321521979711530),(1256,1094477526137757846),(1257,71635164107590728847581198),(1258,1094478076094898346),(1259,11806425149669892284448),(1260,8855419025868775497821),(1261,14206428078128464511811598),(1262,87971601735822),(1263,8670739917045080899614),(1264,101167352135703),(1265,108205613165563492789141574),(1266,15705260218),(1267,990912328638914707),(1268,1288055334031802390),(1269,1020099166546597742856454406176),(1270,133603683426483),(1271,1013406134097330321),(1272,11437526296992653131814),(1273,12322934004627232448526),(1274,136901411995702),(1275,136355885252793),(1276,1026919683100868776),(1277,36574175493949131160223792),(1278,13023865240132715405329),(1279,1044962122311065775),(1280,19647258394216945615552526),(1281,968361891486441614),(1282,12215009334),(1283,3514721),(1284,2892097),(1285,1445708812874547232),(1286,3481935),(1287,3514703),(1288,2951812344557387202574),(1289,3449143),(1290,3579078221848289452046),(1291,616555801939071663091001532552),(1292,1786042),(1293,1196156),(1294,2951812335760220307470),(1295,1445681871819423758),(1296,954875284611940498),(1297,14765744323),(1298,3383607),(1299,36574286084320138514333728),(1300,2629943),(1301,19647073926779507122053142),(1302,2810167),(1303,1292563883072208918),(1304,3449175),(1305,2810143),(1306,74962440756647601322213550),(1307,3088727),(1308,2547999),(1309,8486344547653704163475),(1310,1292563332980850710),(1311,2810191),(1312,1040432131183337622),(1313,9150593984536427307062),(1314,2892119),(1315,720663361889706131),(1316,842261101920067731),(1317,133606032556210),(1318,16309330098),(1319,1589797059895279630),(1320,1589806406616612896),(1321,986391133402873998),(1322,8966153550553756844182),(1323,8080642278820653785174),(1324,102815008776282),(1325,1058448728581857446),(1326,14430003350),(1327,1062978718233223343),(1328,133056142303399),(1329,1094504467595583658),(1330,19647258394225192422604814),(1331,986406526632845459),(1332,3383631),(1333,3579064711052293046286),(1334,106394622413788640529014816),(1335,1094503917571162290),(1336,2730433392477196206094),(1337,2744607),(1338,14564376775),(1339,1360181098931675150),(1340,26599578080260235488075790),(1341,8296213655892576140887563882840074),(1342,1040432130981970062),(1343,85766269542459),(1344,16644980856),(1345,15503745190),(1346,13208413754460270542886),(1347,19647110820264355939139598),(1348,73450914497707145518530719),(1349,118211795427475),(1350,14631256189),(1351,14508844000472858901004302),(1352,123617277192009961460531234),(1353,66498041368780108440174737),(1354,842274297670213779),(1355,3481969),(1356,1914091971019407408),(1357,29319845686869884500394006),(1358,129206173802669),(1359,11806208971939372072977),(1360,120410080493651),(1361,716158662750707862),(1362,968361341596418201),(1363,1116998273120780461),(1364,118761685803158),(1365,8486484158686758821927),(1366,564565645425489045818807885974),(1367,103366643761203),(1368,767579650770084912868771586086),(1369,1013428126947156118),(1370,1544801199621603384),(1371,102816753819802),(1372,16624574905800796888285198),(1373,2028404384168011861222355525255174),(1374,13872496542762679066649),(1375,55616786528941771532173456),(1376,19647258394225192691040270),(1377,1116998270905163831),(1378,1058452027854921882),(1379,990912328639144095),(1380,13208332681418425950255),(1381,14698438810),(1382,96718529974000387191210001),(1383,13872496541113814548536),(1384,7084261359569871495198),(1385,986406529451647123),(1386,950347492976967827),(1387,279794095952431733781381193750),(1388,19647258430258388293386262),(1389,68916704763853643288092819),(1390,990912328639144083),(1391,103915594293390),(1392,96218677321870),(1393,12507342888122402275394),(1394,8264825944947636494359),(1395,120407194820732),(1396,8486213926217247629345),(1397,711652309847171095),(1398,1094495120404332698),(1399,13577366650333239574576),(1400,3449191),(1401,68917073748282960992985282),(1402,8412710712439907877058),(1403,118211594494102),(1404,120410617782426),(1405,6752224489640446550161),(1406,8412728726839155589314),(1407,11806479223652350337056),(1408,8412728729038447247554),(1409,13872496542762007986201),(1410,1013431422864801934),(1411,31435871654542306642878486),(1412,1693488158186733624),(1413,8486344547653704138899),(1414,1035928531555958934),(1415,8486326528306452881555),(1416,87971601793039),(1417,8539496118570289373311757392994342),(1418,1094477526070509718),(1419,1094477526070542490),(1420,124806851977367),(1421,117269494144196338226946082),(1422,1099011914909311159),(1423,1094495120471548054),(1424,8412728729037172129949),(1425,1094498968963555482),(1426,1013412731167121555),(1427,122105197422654854925770786),(1428,1013430326775750810),(1429,12986944727638752886809),(1430,12214689846),(1431,4929088578575791738245400378990618),(1432,10551929440923711389721),(1433,1094498968359362743),(1434,1657386792527462417),(1435,106394622693016218626695200),(1436,16926990841650492131688462),(1437,11806479192865420607517),(1438,986391685037965471),(1439,8670992143371883397274),(1440,71032767710572707816292511),(1441,4169297444625050714129),(1442,34155733486842573278617614),(1443,62871485144761566481203340),(1444,29319698144468883111936022),(1445,8412728726838417309849),(1446,73450951463264434129682626),(1447,1292586425275514912),(1448,29319698112917294823981070),(1449,1008923972597653593),(1450,1094475876803010707),(1451,1013413832088191132),(1452,788217356233130129),(1453,12214755382),(1454,13577312604388260847663),(1455,986376289995956366),(1456,1585329197751697440),(1457,1292595221972615200),(1458,194069171617862),(1459,3579064711052293357600),(1460,986403780672577695),(1461,29319698112917294823981078),(1462,1657386792527921249),(1463,1085494518957400233),(1464,122408351372412926619615298),(1465,118211593429015),(1466,9664847919),(1467,8929215044004330766538),(1468,129204025581643),(1469,1089975025887764626),(1470,11437373169657520209951),(1471,8929282601297611768013),(1472,8486475169637500256450),(1473,1292568831210225696),(1474,12214558774),(1475,8560329705972183711912),(1476,4612122915974116999197),(1477,87421510336545),(1478,8929066404872709161106),(1479,309521583996816496009782427728),(1480,14631223350),(1481,8486331036855090659496),(1482,11437508310082001494038),(1483,10551929453568162258970),(1484,1657393389933232205),(1485,9187505488733838868674),(1486,2515308503280075497729613917339700),(1487,13208413754460270772294),(1488,8966198612941531087050),(1489,7121262966551994310710),(1490,542278793642921171429886263318),(1491,8486470650642897944723),(1492,950360688727310483),(1493,8560329705974331408578),(1494,1445717609303179296),(1495,1058469622188753101),(1496,118761685827607),(1497,1121529911972389045),(1498,29319845722928921377816598),(1499,9150593985086854979730),(1500,1058466873409683661),(1501,1117026313418997970),(1502,64987511112390551940628494),(1503,102266796220470),(1504,1094481374629675162),(1505,102816485294234),(1506,3579082725450802528270),(1507,29319845686892974311727121),(1508,130576975463107039395577870),(1509,1058448728716075162),(1510,73752592536779443454320793),(1511,1860048775021150278),(1512,69521536631065378811347138),(1513,12483493912),(1514,101167352135719),(1515,601709892008019875145216262338),(1516,102816485187731),(1517,36573843362462369485094944),(1518,1089970077414260850),(1519,9187505488733100589209),(1520,2271889873848535090615370251567138),(1521,990912328102273183),(1522,1116992773347090489),(1523,819754099772031030),(1524,1013428124329910414),(1525,120960976511003),(1526,120960976576587),(1527,34155991687204313848217632),(1528,931039717331005828323848421448),(1529,972895731106177177),(1530,11806353092076122865689),(1531,8966203116541158547657),(1532,2908499),(1533,74962366992199753001500882),(1534,1116976278793887833),(1535,183624683593798),(1536,827043987806001474250431717394),(1537,846853145309220565352855535686),(1538,15053020595190619529226),(1539,1085496717980950733),(1540,100957481266341228285886534),(1541,123707272855606),(1542,1445708812874612768),(1543,986394433816969373),(1544,11806479192865622130720),(1545,133605831155925),(1546,183632065593358),(1547,1085463728873529489),(1548,1058449279075868826),(1549,127008761258150),(1550,475424289898909977107539697697),(1551,299615645461932312131952443417),(1552,990912328638898323),(1553,1094503917571219669),(1554,8929070911221921120426),(1555,986375739837407374),(1556,120960977551507),(1557,19647110820264355939139601),(1558,1085463728604979342),(1559,842273746773524627),(1560,134706416558269),(1561,75263602025646816876478609),(1562,1044962122311000233),(1563,12214255646),(1564,1094498968963309715),(1565,1094478076094898330),(1566,1013412731167154318),(1567,1932165742687092768),(1568,66195588507921465962848403),(1569,1094478076094881962),(1570,1058470171877400746),(1571,1058470171877269679),(1572,1094478076094660755),(1573,7121294492848293650486),(1574,8117414157133615882380),(1575,127243907148985244444270679),(1576,8966135553747701907510),(1577,1121529913046163637),(1578,1040428282691272873),(1579,103366643761299),(1580,869296444452053046),(1581,711654512695975969),(1582,67707852753721205614714937),(1583,837756396002205711),(1584,128457039213589584102948912),(1585,571996609764109550677930729494),(1586,13020586135),(1587,8412701705241055789210),(1588,864795044317855900),(1589,864795044317896860),(1590,8966135548799832473746),(1591,126458267320470),(1592,1035948325248090259),(1593,1094498968963571890),(1594,73450582456316567458594962),(1595,16616688737389691836617105506075492358),(1596,1040432681274695830),(1597,106664373141646),(1598,981902926938300506),(1599,8043465016613079097377),(1600,73147133372170714242826386),(1601,968376734960574611),(1602,87421711753363),(1603,716155913769762840),(1604,69823878766432928203858114),(1605,11031603344631304355874),(1606,1445686270402904102),(1607,8855495625552529277082),(1608,8855495625550381531290),(1609,69823878784448976383066262),(1610,1040450275608436886),(1611,995413729444282515),(1612,986404327542382734),(1613,69521278246027462593216671),(1614,842260551761551505),(1615,1080993118353195178),(1616,1089992620221554834),(1617,8486511180284925698087),(1618,134156727279763),(1619,74051170959814380025741344),(1620,1504258906229702670),(1621,1657386792259026961),(1622,14631305280),(1623,1008885488952279121),(1624,4169401058205691543566),(1625,12617969311018801094687),(1626,1053962720066658451),(1627,1058469622188712090),(1628,842261101920100502),(1629,12987070831177165439005),(1630,1085496717980573866),(1631,26296202859679909463449614),(1632,1504264404458881038),(1633,34155991790804699544371238),(1634,864777994169081871),(1635,2150098843603310626698782281187334),(1636,8929021365024385925136),(1637,986391134678106271),(1638,986376289995923603),(1639,873795096478564498),(1640,8412526042313250930856),(1641,837768498281513018),(1642,7158183480145401471146),(1643,7158183480145401471149),(1644,465521978694990563564387024926),(1645,8265010643666361106462),(1646,1035914781552861214),(1647,810742502202261534),(1648,864790096045736000),(1649,1117026313418776754),(1650,842260551761551502),(1651,36574286124867380446691360),(1652,7084391982653447340065),(1653,127008761364646),(1654,1117015867252736089),(1655,1094503917571063974),(1656,1035945574924869696),(1657,1094503917638443174),(1658,119857237205085),(1659,1099011912359174291),(1660,101716571013289),(1661,995415378779332754),(1662,128657559011482),(1663,783713756672868496),(1664,842269349196808334),(1665,1008893738108059706),(1666,1585329197751664672),(1667,9150566928848098377817),(1668,864778000343506977),(1669,1504261105521393678),(1670,968361891486474387),(1671,1094501167717859475),(1672,711649011983458337),(1673,833262699832221838),(1674,118209782210706),(1675,869295894763380881),(1676,6936818038314403881103),(1677,986391685037899935),(1678,581900735537868003864680611994),(1679,7158142940600788533392),(1680,7158183480144327598234),(1681,31133418919791602235080726),(1682,1035927975692394550),(1683,53199082463666751791022216),(1684,864777999672418337),(1685,64684246684888853013266578),(1686,1058470170803527855),(1687,29319845718421472788291606),(1688,1062978719844090060),(1689,121510666248348),(1690,986399381686542483),(1691,65289927304997658451706002),(1692,792729752289034270),(1693,1085496717980590253),(1694,1013431425616298014),(1695,13577348635934797389872),(1696,111225640025577860217970735),(1697,65289410719586457463455889),(1698,3247018815225808371782),(1699,133055537987614),(1700,2810159),(1701,65288746582760457151651976),(1702,990912328639144093),(1703,1094503917571219657),(1704,12483543070),(1705,14631026718),(1706,14631477451),(1707,1117026310801514642),(1708,31133049948863736691679246),(1709,34155733486820580227538966),(1710,4464634531228745654297),(1711,15503441950),(1712,1058472916629209118),(1713,1008921775722152029),(1714,65288783476248604570755208),(1715,1288055334098952214),(1716,1288055334098952218),(1717,12322888965331752443921),(1718,1008893188419584033),(1719,1117026313418735794),(1720,120406858768467),(1721,8966176093294126874824),(1722,79173159493713),(1723,131951059804241),(1724,136355549806775),(1725,8965982411568625025088),(1726,126452159406151),(1727,103916131229846),(1728,824246703410618515),(1729,1094475325906346131),(1730,136902083346496),(1731,7084252339176946802713),(1732,9150666051479267508390),(1733,1504313883556061198),(1734,136355549470817),(1735,1117019159747502185),(1736,824246703410593945),(1737,8412526041763293757582),(1738,8412584591307564245134),(1739,1116991675178483832),(1740,1089997561311977543),(1741,31133418919791599013773329),(1742,981871590655615127),(1743,1058442681200779430),(1744,68915893012529460567990440),(1745,103366643605651),(1746,968375087236792473),(1747,9150679559526753444023),(1748,554655172496277458115187900559),(1749,68916852369334729629515930),(1750,68917073748281861346967709),(1751,124806650757288),(1752,8412557571359201657000),(1753,1080950778497736734),(1754,1089950282312196177),(1755,13872496542763753201720),(1756,8670843516337842946223),(1757,8855495604659660652719),(1758,1099011914909573335),(1759,123615100178952994481725446),(1760,1932106369059225632),(1761,990912328102273181),(1762,68915671624569631903293594),(1763,842270998262898835),(1764,8412710711340798935190),(1765,133055538266176),(1766,1540287703248683030),(1767,68613513974664914764382374),(1768,120410617364555),(1769,57128054056024804384047118),(1770,1040432681274720431),(1771,13208413754460270772262),(1772,1040437628540108969),(1773,66195846802871445708161179),(1774,133051511185438),(1775,8671010152272834715817),(1776,8375664084311025746090),(1777,1121521114201645228),(1778,19647258430254539801411598),(1779,810742502202212376),(1780,1053941280395296874),(1781,846779546028318867),(1782,1026919682631098536),(1783,463043377573595008880301309966),(1784,14362239062),(1785,8966176086144348250259),(1786,7896044219949998620695),(1787,1008885483583037465),(1788,255032272593907155633241767950),(1789,9150620988537844391975),(1790,8966144560948835467414),(1791,1094495120404390089),(1792,1504242962169978911),(1793,12322888959833321889823),(1794,11437373169657520111647),(1795,129207784317098),(1796,972895731106463923),(1797,15705309280),(1798,15034171488),(1799,54408192786748712834834463),(1800,1094498966815842487),(1801,8966176069101918019757),(1802,1008893184392421391),(1803,11806425149670160719904),(1804,26296534901072137126412313),(1805,1657386792259166225),(1806,873804443132616861),(1807,1099011912090706067),(1808,968380583989420183),(1809,1771099121151472033814),(1810,136355885498585),(1811,4543799557155107736773363735101585),(1812,873801694353744026),(1813,16644989123),(1814,1099011913835569335),(1815,972895731106341011),(1816,118761685672083),(1817,133055269281878),(1818,1085494518957334697),(1819,7158183480144327598237),(1820,1094498968963342483),(1821,8523418197380820164758),(1822,747805852612901954708832616486),(1823,16242098262),(1824,124808999657623),(1825,123315045737123898500644930),(1826,1080993118353195051),(1827,1099011915513651410),(1828,74962256293718161173700783),(1829,8301908634863651774621),(1830,720663362091032723),(1831,8486367051903113371681),(1832,97020909219052508233990176),(1833,1094495670428459155),(1834,788217906391629969),(1835,1504313883556061254),(1836,73450914497698349425492143),(1837,1094503917571195046),(1838,1094495118525022355),(1839,8670992152169519866010),(1840,1099011914439475347),(1841,8966135553199758000274),(1842,11437733493362508881970),(1843,1292559484488859662),(1844,34155733486830477711441952),(1845,1062978718233125037),(1846,9150404801458388541468),(1847,986394431937814670),(1848,6973711533059362496566),(1849,34155733468806181718056982),(1850,7084391996402779259034),(1851,106394622792077815088644128),(1852,133051376967708),(1853,13208332681419566800943),(1854,1825580289944514910987658006249487),(1855,788225053955334286),(1856,842269349196734606),(1857,819741997224288271),(1858,10551929449170115747865),(1859,824254950418817166),(1860,564566551012904980684949651611),(1861,8892357563211104788625),(1862,15369650290),(1863,1089950282311655439),(1864,9150404794861318774800),(1865,133057014005867),(1866,963873136876667026),(1867,1080969470195408960),(1868,4169432588352093552672),(1869,131953878376529),(1870,1080949679992610877),(1871,34155733486830477442932768),(1872,8412557569709464420506),(1873,299601136580997818180438376462),(1874,15033909344),(1875,1785915),(1876,100616455241785),(1877,6491118844266153468700924303376398),(1878,96722920708922994317451296),(1879,8928926761944420720733),(1880,8707655931444491026493),(1881,73451099037210425460940954),(1882,16107651184),(1883,66498483964537087903039633),(1884,1094492919233421465),(1885,65288783476248604570755222),(1886,1062978719307104426),(1887,55616823422429918951276689),(1888,702640713217089569),(1889,100615582834718),(1890,16108044400),(1891,113643491624268673533354039),(1892,1094478076094881946),(1893,16107913328),(1894,107295856132375647535620130),(1895,6973711525362110013470),(1896,4624926718783162843926515575586956),(1897,65289853400915678606860424),(1898,7121285486749087408281),(1899,1035930174715650106),(1900,9187311809207024689182),(1901,1080962878159519856),(1902,4462605538907061055616509398958228),(1903,129205704016046),(1904,65288783422209257534333078),(1905,453134417093488519358881996830),(1906,105565599457344),(1907,105565599539264),(1908,931005871798895159290219675704),(1909,73450656238788712510881960),(1910,1523819),(1911,15704768542),(1912,133053390503966),(1913,102266662387880),(1914,1982523),(1915,1982650),(1916,14630912016),(1917,126458467950694),(1918,12987070839973862440989),(1919,1008893188419747873),(1920,1523858),(1921,8855301930079440609313),(1922,16242131130),(1923,864774697848676383),(1924,711652310518341665),(1925,3579078225696647274521),(1926,986394433817034909),(1927,7121285486748886106257),(1928,711654513232846881),(1929,873798944500736151),(1930,1080990361923018823),(1931,31133086873872682381991961),(1932,9150422813660022513722),(1933,1090003058870198353),(1934,86446092020561846009716768),(1935,9150679538086075359385),(1936,1089950282312065105),(1937,1080949679992873053),(1938,711652313672720417),(1939,963853891463290969),(1940,981863889644150799),(1941,91282754799923772919242790),(1942,16643981371),(1943,16644522104),(1944,73147133381172415805235314),(1945,10604142622),(1946,16242311280),(1947,34155733468821026131673119),(1948,1825580289944846965891783660331014),(1949,65289927187904618030137497),(1950,98967590600819),(1951,102815008776220),(1952,12483428368),(1953,1094481374428455071),(1954,1196147),(1955,1982610),(1956,133051108532248),(1957,12953510062),(1958,14630928509),(1959,102265252978843),(1960,119859250855952),(1961,1914086472320417806),(1962,134156727894211),(1963,15033327712),(1964,8929093430319905046642),(1965,7121271974300937879709),(1966,12322934004626560786446),(1967,8855504637700055998634),(1968,8634040080387332194393),(1969,8670811988390934077609),(1970,106665178751155),(1971,119859653853248),(1972,133053792387131),(1973,16107069552),(1974,127005942538415),(1975,16643981427),(1976,8264843959342521901081),(1977,118761684787223),(1978,14631256210),(1979,86871083286543),(1980,4929207435027467398317500863676610),(1981,1094495670428688586),(1982,460569009612024922585177374778),(1983,34155733468828174500757526),(1984,9150593984536695742522),(1985,7121289990348245041297),(1986,7896053243092575387799),(1987,55616380669045303061651592),(1988,8412557569709665771688),(1990,945838393240854617),(1991,12987016787981838319645),(1992,56825306493165181198278796),(1993,8670811988390866796691),(1994,873801143993712786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576201,get4 s2576201 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576201 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x342467481311a21 0x212c60e866a9a23 0x30760d08f668cd7 0x3e2e46286851255) (w 0x86c188810706e9 0x221c39d83350152 0x3e5e07282ed0942 0x3e66497867712e1)) (q (w 0x3e6e4b1867512e1 0x7ba5d3cba7176d 0x95c1c985fb07ce 0x95c4d94f9d9f26) (w 0x31ba4d9c2eb0726 0x7bc6b74f9f90a6 0x286a7d0c1f103f6 0x3e5c5db4fa38cee))) (q (q (w 0xb1410d829c9f2f 0xd4c4e487dc9f4b 0x14a43f74fa7866e 0x3c4c51d891f1076) (w 0x25450d890f174e 0xbac1c986770ae2 0x28644d98a550172 0x341c653452990c6)) (q (w 0x216451d8fa7194a 0xe341ca89b314aa 0x234c4318a1905d6 0x103a294c0950a52) (w 0x37c3e64ca78842 0x24444c885031f1a 0x2ea24c8c4eb09e6 0x10840884ba9814e)))) (q (q (q (w 0x16a47164fa7883a 0xbac6ab838d0946 0x18e426389f69f53 0x3a525aac2ed16aa) (w 0x3bdc29f8ba710a6 0x19cc25a87ea90a7 0x35c26b8f1d19e2 0xef27d5c0b91e26)) (q (w 0x9d40548d7f02c2 0x3c727d6c2e90726 0x1b843a08fab1c66 0x3c4c2bd87590e9a) (w 0x3eb406b8ced01ae 0x3a541ca82e90726 0x3bdc5658e29174e 0x14a442985450026))) (q (q (w 0x3662719c0950ae2 0x1d0c2698d7d0ce6 0x121c5d38e3f09e6 0x25442985451c66) (w 0x3e742948ef70ae2 0x1d0e2cb8ef70cf6 0x214e6ab8fa91ca5 0xbb431c84c71469)) (q (w 0x1d0c565853f1f42 0x19e476b4a358a52 0x128c7d04d999afa 0x27dc4f04e339596) (w 0x1d0431c84d7098e 0x24443a682ed1b32 0x15142bd8f971f42 0x38cc29f8991146a))))) (q (q (q (q (w 0x2b2c2b8809510a6 0x1fea294c7430a52 0x3d1a3a1c8e50aae 0x3bdc2948863027a) (w 0x26465db885490a7 0x12924f0c4cd14ad 0x2ccc47d80a5176e 0x14a42b8809505d6)) (q (w 0x28d64f2879510a6 0x295e05180a50c79 0x26443a584f3165d 0x45c2b880950276) (w 0x25944298a350a52 0x14a4429879514ae 0x214c6ab8a189323 0x2745858a18946b))) (q (q (w 0x3af251ac529146a 0xff46d7860904a6 0x18e418989f70436 0x29452b8331066a) (w 0x38ac7d080a3013a 0x26446c68529146a 0x14c6a84a3590a6 0x2cbe2608b809617)) (q (w 0x26446ab8edf1f41 0x110c5714bb790a6 0x105c1f084af091e 0x1974269857b0afe) (w 0x2664518874d0b42 0x2c2c0bb86db0dae 0x4c2938d991aa2 0x3e3463789110c7e)))) (q (q (q (w 0x29409e81390c72 0x2edc04180a3013a 0x214c3108529022e 0x119c30f4443946a) (w 0x179415f8609135a 0x27dc10d83f91b5e 0x3e3431f83370626 0x295c31c8331066a)) (q (w 0x3e84051809d014a 0x214c4c884431c56 0x1e8a221cd8d0a52 0x372a257c1b50366) (w 0x212a294cd470342 0x6340b8888b1dc6 0x25422185290b43 0x214e33b88e48a53))) (q (q (w 0x264667481ad1e7d 0x28d61938a3b1a51 0x28d4326cc1d0c99 0x28ee22180950b42) (w 0x63404a89911935 0x1936688864c95c7 0x28ec57180950886 0x6b43bf4a3b8886)) (q (w 0x1684425812f15c7 0x22c25dbc18d0b36 0x6847784c1d9ed2 0x33a633c88e49937) (w 0x6846a84d479162 0x28ec5db8a351a8e 0x34a251ac0950886 0x23d42b34a3b8266)))))) (q (q (q (q (q (w 0x165c7ce867a9c67 0x114c2f2861e9c7f 0xa0c0b3856707ee 0xd5c71383b9006a) (w 0xcd4198849b0436 0x14a44d982ed0152 0xb2c69480d70156 0x168419387211a12)) (q (w 0x110c0c68571012a 0x1ec224dcd8d146a 0x14a676087fb0356 0x274095818900ae) (w 0x126c326818d0cd6 0x126e51a8443012a 0x168651a89b31c7d 0x25447080951dc9))) (q (q (w 0x126c5db85a11936 0x2a22d0c0950886 0x2ac2d084a305da 0x34241938d2901ae) (w 0x254221849b176e 0x126c5db8d091476 0x3e64221c0950886 0xa8c11e8f888937)) (q (w 0x1a541e145a18542 0x260438d87790f16 0x39463845e58ed6 0xfa41f284de8c9b) (w 0xcd406d83748cd7 0x7dc0f581ef0ee6 0xac450f437583f6 0x127c56e49b393ae)))) (q (q (q (w 0x28ee1588612946b 0x19aa091caeb0245 0x1ca44274aeb8a1a 0x3482394c8f51776) (w 0x6a43d14bb78276 0x6940d787a498e3 0x31c663887c69937 0x362248cc1f91231)) (q (w 0x279a6c6c1eb03ee 0x7c448c4e278946 0x1fc13e803e9233 0xae459a427d80f2) (w 0x25cc3358c88966b 0x38fe09b87769913 0x1eba74ac41b09bd 0x240c2014ebd8572))) (q (q (w 0x346364ed7928e 0x2d276fc3eb07d2 0x3b8e08681130622 0x2252638cc9b18e1) (w 0x37e444a4ac39586 0x326e4108cc511b6 0x37e60ce81930f49 0xae405f83411855)) (q (w 0x74c45887d30f5e 0x30ae0c681d5039e 0x20aa772c40f09cd 0x37de79287df1bee) (w 0x3bc641481a111a5 0x3c7641481931005 0x1fec3ea818f1041 0x3c960cc87c6831f))))) (q (q (q (q (w 0x3af263fcc7f11a5 0xd246314ebd8372 0x3d1e0cc88ce98c7 0x164c22c88f50ad9) (w 0x168c2d34f69969a 0xfdc1fc85668b4f 0x1f7c0d787b89f13 0x6cc42d44af895e)) (q (w 0x3ea677889209f2f 0x2d342c984591c65 0x81c2d18d6e969b 0x117604f845c9c67) (w 0x356a6d2c3651b49 0x3c927d5c19b017e 0x360468a4f258326 0x3eb6023800e9b03))) (q (q (w 0x168c10085a5170d 0x20140c9882a9f5f 0x5d2684cd0911aa 0x3640864fb1945e) (w 0xac41e14fb38156 0x12bc1e988d49f6b 0x164c205822287a7 0xbc44cb8d648817)) (q (w 0x3ede5f283c8895f 0x15ec2bc846f1e05 0x38ac57585669e07 0x1f32575c3f307ea) (w 0x1fc27dcc77f034a 0x3ee27ddc7c9034a 0x3c947dd4fb99906 0x161c2b4418f831e)))) (q (q (q (w 0x2f4625d8bd09e4b 0x3eee64181ed0bf1 0x14c7dec24b0c31 0x3eec69e85f9023e) (w 0x3b2c40a88e50562 0x297c01d86a30cee 0x15b422c844d1432 0x15a44948f6917a2)) (q (w 0x23927dfcf251a66 0x34f47e0c8150326 0x3c947df8fbb0cee 0x15b422c844d1432) (w 0x34cc4948f6917a2 0x29640c24d3d8ad2 0x69441487dd01ba 0xd4c3ee4a598326))) (q (q (w 0x1a243db865f03b2 0x266454b8d3f1c36 0x63470b87150e2e 0x1f723dbc2b10b8e) (w 0xd0c1a9889d1e76 0x197432f84eb066e 0x266454b8d3f0d12 0x296470b87150e2e)) (q (w 0x297c01d82b10f6e 0x15b42e38459089a 0x1a8c5e889271256 0x234c1d489291ed2) (w 0x24c445c892f1006 0x15a46998ea71a7a 0x22a201dc5690d4e 0x1eb22b6c7e90682))))))) (q (q (q (q (q (q (w 0xea3dbc7bb042a 0x27e201dc5690d3e 0x2f1a2b4c2e504a2 0x38bc69b4a5988e2) (w 0xe3c2b4838c978f 0x2f464f6885c8ad3 0x7b2699c03504b5 0x34f64ea8c3b0262)) (q (w 0x7c2552c12d1549 0x7b41c54d3f8262 0x222644489ed0262 0x3b5252cc19f14b1) (w 0x5547ca4e1b86d6 0x2cba717c2eb1a7a 0x4b45e04b2f8976 0xa941ca8cd49e4b))) (q (q (w 0x7408a4f3b878a 0x37847178633178e 0x324440d83931b5e 0x5541d881610766) (w 0x100c2c38f251112 0x159435185a715fa 0x24a412b803b0ac6 0x11642268a5e82ab)) (q (w 0x38be59785668b4f 0x5547c48b4d0b4e 0x1ca2792ca191252 0x3da62c98faf0816) (w 0x20ea589c3431625 0xa441ca80531c96 0x2c4c38a86fb0786 0x363c15882150686)))) (q (q (q (w 0x23944ae88af12e2 0x286400986771d96 0x24a479286a31ed2 0x355a725c6a70076) (w 0xbac7198dad0e76 0x355e50c803b1c96 0x38ce5c084a11f41 0xa4c75182d90d81)) (q (w 0x20ec02981a11c97 0xd0c7198525154a 0x24fc4578971042a 0x92c33b88e512ba) (w 0x159c22c844d0bf2 0x3e2450c803b165e 0x355c5a68f250026 0xebc4444e339252))) (q (q (w 0x222601d8a191c66 0x2e9e4948b4d174d 0x38ce25d84c71c59 0x355c4448f4b174d) (w 0x1a7c444ca191e4a 0x255c10a88a89aaf 0x2d840d0883a9e4b 0x6cc1a08e9e9e97)) (q (w 0x2a945038f4a9ed3 0x3da414687ef0dfe 0x24fc45782b1042a 0x19dc76588e512ba) (w 0x4c34e85f90496 0xec2a28a190b4e 0x159c22684591112 0x3e244948b4d165e))))) (q (q (q (q (w 0x3d2e44486a11aae 0x182c6f18e4113a1 0x116422685f51432 0x3e244448b2f0ace) (w 0x3d2c4948d57169a 0xf0c348835e8c17 0x171c58987150ef6 0x24ac49382150562)) (q (w 0x554351840b10fe 0x2494494803b1642 0xd0c4988ea71172 0x182c497889d11a6) (w 0x31f42928ee482ab 0x392a1afcb2f154a 0xd7c4148ef100a6 0x17e443f824b042a))) (q (q (w 0x159c22c844d0b4e 0x2d344908927165e 0x234c1a181551f12 0x3a9c45c89290076) (w 0x556305892f113a 0x85402989890b5d 0x169c2fc887f0496 0x163c2b38459089a)) (q (w 0x20a44938b2f0b8e 0x3e245a6892b0e52 0x55435386a51c3a 0x2494494803b125e) (w 0x182c44e8ea71172 0x29921afc69f02ab 0x3bc402987550d22 0x3da43ee8aa51052)))) (q (q (q (w 0x24aa205c8d30562 0x85420584598d3a 0x22e42a285a710fe 0x2d3449089271c5e) (w 0x24a401d835f1f12 0x182c44e8ea71262 0x1a840aa435f82aa 0x1cec42c415586be)) (q (w 0x38f21afc9251b5a 0x1b9435f820b0de6 0xd2c3ac86030bfe 0x2d843aa8337069e) (w 0x31fc22c82b11d3e 0x234c5d38da50fba 0x215c49185e90a8a 0x21fc49082eb1262))) (q (q (w 0xec1af85670b4e 0x3a9c45c81551c66 0x21fc112860b1252 0xd7c49085670b4e) (w 0x182c45c81551c66 0xee753803b1252 0x359a0aac0fb02c9 0xae45434225945e)) (q (w 0x374637435f808a 0x11cc02387008817 0x116646f87b108b6 0x14963f881a90f4d) (w 0x3a622b3cf3b0791 0x68441c45a78b8e 0x68440e460b927a 0x36a40c54729913e)))))) (q (q (q (q (q (w 0x260c70b4857830a 0xee575803a90ff 0x7b2292cdf90a49 0x4a444c33501ca) (w 0xfac7aa48b9853e 0x1f6c091881c9247 0x1e6e3cd84d28247 0x1362492c2151571)) (q (w 0x28cc26c4989890e 0x2bae10a8e22945f 0x5e2597ce891d41 0x3dcc2314b4d808a) (w 0x31fe5ac8012974f 0x1c9a6abcb6112cd 0x2d7a6d2c4fd0a02 0x94c2cc4da98372))) (q (q (w 0x36b615e829d19d6 0x15f26f1c98302ed 0x14c41b4df99e42 0x38ce02984629c5f) (w 0x390623485490af9 0x5da725ca731981 0x4d46e24e89823a 0x399e73381789d33)) (q (w 0x31da750c05313b5 0x22c01480170456 0x5e40bb8291051e 0x31de17e86e10d7e) (w 0x22c00b80290d69 0x359c0bb8291051e 0x3a9e02986d7134a 0x87c2ee83610491)))) (q (q (q (w 0x4b40dc81848493 0x3b9634e896c8bbb 0x25ba2eac2330ba9 0x31dc1e346998d32) (w 0x5d263bc71b0792 0x21e05d80f5010e 0x3aae38d86bf1d55 0x3bc60c2812b0eb9)) (q (w 0x204279dc06d0219 0x20dc0d68ef19de2 0x1d727a5c18d0342 0x1fac7a58f5581aa) (w 0x3d2e0d081b3106e 0x3bda7b9c6a112d9 0x3d2c47089071c3a 0x3e561c68ef69f13))) (q (q (w 0x1faa7d7c6a512cd 0x3e2440881a71eaa 0x345c1688bdc9f13 0x3e407d80af00ee) (w 0xdac1b38bdc9f77 0x3f0e04e875c9f7f 0x3f167df898f1ded 0x14c0f94fc7806a)) (q (w 0xbd46408d330bd2 0x25bc3288319013e 0x13ac26089a31236 0x285c6b2832d1526) (w 0x259c5ee80af076a 0xb54168806f111a 0x3efc7e382a5058e 0x241c4a58035006e))))) (q (q (q (q (w 0x1b0a17ac811106e 0xedc1da8bdd05a2 0x204417a8fbb02ca 0x59c4bd811485eb) (w 0x2f74057888e865b 0x19467e2806705a2 0xd41db81551a2d 0x20447e182f50ca2)) (q (w 0x67c0ca87eb0f82 0x6347c488370336 0x3e520aacf4b11c2 0x5941ae80ab05e6) (w 0x80c01a83b71a2e 0xb4470d8ef685eb 0xd7617a80af17ba 0x42c0b280191e61))) (q (q (w 0xd7617a8fbf06ba 0x574328cf8317b9 0x2f720aecfbf015e 0x42c00c806f1eb6) (w 0xbd47df835d02ba 0x67c0ca87c11022 0x23840c68185106e 0x42a0aec1551e96)) (q (w 0x54c0a683d900de 0xd763d5886285eb 0x6c5ee83b502de 0x241c4a5810b0032) (w 0x2bc32846c39f7e 0x3efc17a86c3029e 0x1946055875c85eb 0x1b0e086897b0101)))) (q (q (q (w 0x5bc361801b06b9 0xb3401a83b70ca2 0xbd6483894b05ea 0x20421aecebf17b9) (w 0x67c0ca87c105ea 0x5547a588e1031a 0x4e478242f582ba 0x20dc3ae8651826e)) (q (w 0x20da0aec15d05ea 0x1fac0cd81a71de2 0x5560c6815502ba 0x5ba0aec1630101) (w 0x353443142f580e6 0x1a9c49d488f9dee 0x218a640c155142f 0x61268bc8110aba))) (q (q (w 0x6347aa875d0ca2 0x20dc0c98d168ca3 0x23840aa893b0ca2 0x1a8c4b346519902) (w 0x19ec5bf88629a2f 0x35962878b4b1a67 0x19440c68ebf8b1a 0x55449d89071296)) (q (w 0x3c1633a89609de3 0x6240c280971e75 0x432798cf550eba 0xc3c3294f3b9f86) (w 0x274052810f0996 0x3cec038875d02de 0x14c53b4f3b8162 0x2845bd888d0726)))))))) (q (q (q (q (q (q (q (w 0xd8411b89cd134a 0x2f741dc87130996 0xcdc18783c30ca6 0x1a40388115021a) (w 0x5a40b383950502 0x258479d80b111c2 0x20dc0c986751022 0x3bc42c4847b1e62)) (q (w 0x1a7c64088e1031a 0x241c4a5865112de 0x2042265c1551276 0x3cc441b81931e76) (w 0x1a7c0c6858908f6 0x55449d8c8111c2 0x3afc483894b0ca2 0x241c4a58651031a))) (q (q (w 0x20253bc1551276 0xdc75fc167020a 0x344a778c58d1696 0x4541878bdd00d2) (w 0x59c0b48071006a 0x3bc42c4847b0162 0x395441b81931022 0xa94158801314ee)) (q (w 0x252c35189670996 0x55449d818d120e 0x132e3288c8111c2 0x20dc328cc850eb9) (w 0x1f040d48811033a 0x132e64088e10996 0x15746a680a10eb9 0x20dc77b88630bba)))) (q (q (q (w 0x20440d787c10332 0x238426587eb034a 0x5560aa893b1902 0x275a265c25715c1) (w 0x15044964a77975a 0x92c30c81170a66 0x5542f589610bf2 0x1b9a2f5c5fd085a)) (q (w 0x5dc2f685330702 0x1afc3708ea7051e 0x17ac30a87830ef2 0x11840aa8869120a) (w 0x17b61d48e168bd7 0x1c0a4b0c535109d 0x7040c246878d0e 0x1b6c5098e04975b))) (q (q (w 0x25fe159897e9903 0x32e264fc69d193d 0x36144714cb9837a 0x1682689c4f909ea) (w 0x234a6c2ce2d0626 0xba46e34ef18916 0x3cc622188e29b8f 0x170a79dc9c708c1)) (q (w 0x18246484f4b8442 0x38c4254f5b8bee 0x3e261ab83309f07 0x117a7caca2f02f5) (w 0xa040404fbb88ce 0x352426c4fc384f6 0x3f161838c249a93 0x48a5bdc09f16f5))))) (q (q (q (q (w 0x31444a4fc7830a 0x2f945614fc98faa 0x3f2e0cc8e849587 0x23a24ffc9ff0025) (w 0x29cc33348e98cd6 0x16ec5d54fcd88c2 0x13645f684649757 0x1b6c36e8a31141a)) (q (w 0x15f27e7c69b01a2 0x3bec4ae4fd18a8a 0x159e12b85669df7 0x181273fc2531cfd) (w 0xbf41d2822b0066 0xf1c14880630c2a 0x1b243bc85ed13ae 0x1cdc534871b0d7e))) (q (q (w 0x159475b40338352 0x181602480c68acb 0x3b42364c99502ed 0x14c63b406980d2) (w 0x3ade6a78d72932b 0x9441d682bb19a9 0x275c02986ec99ab 0x1cbc2e046ed8562)) (q (w 0x315415182410082 0xb646f7472f843a 0x2e41ca804115b2 0x3b460c28d21030e) (w 0xbca7e9c2270539 0x11e42be4fd5814e 0x1c645038f8e9faf 0x3f6617c86b09f1f)))) (q (q (q (w 0x3f5a302c60502ed 0x8c45f04fdb940e 0x2f8616c8e648463 0x1292732c25b0715) (w 0x3f7625d8537014a 0xa7c667813700b1 0xecc1d88cd09fbf 0x3f8e5cf88da9fc3)) (q (w 0x22927e6c0451f99 0x135a567c8ad159e 0x29142454fe58812 0x89a245c4f50afe) (w 0x33f2570c2a315c2 0x30046044fe78946 0x23c26983ed0912 0x1a143418a690e82))) (q (q (w 0xfb6204857f0e9a 0x4413583031575 0xf2404380f5045e 0xcc2008c17901ee) (w 0x251c6d88edb061e 0x10456f40878436 0x2cec38986d702ee 0x20d40c98331066e)) (q (w 0x25ac08b83851c7e 0xecc40783ad11be 0x2c5c79a40f7810e 0x21e043827501ee) (w 0x21e04389031c51 0x21c3bb813d1d95 0x33e413d8eda810f 0x25207bc30f053a)))))) (q (q (q (q (q (w 0xba43bb40958d42 0xd5c1b08eda845f 0x21c117833484d7 0x4600883c4810f) (w 0x8be04380e10eed 0x3e140bc83951705 0x168467c80411112 0xcdc05c89471206)) (q (w 0x1fa411788350332 0xcac194835b11be 0x8be1358edb010e 0xc1c4448f131f09) (w 0xcac481822f061e 0x8be13580870652 0xe2a135c9850789 0xca4117825101ee))) (q (q (w 0x1dda07bc0870656 0x2cca117c0871b8e 0x17fc11089b70f2a 0x3dc749830384ae) (w 0x8bc12b895f010e 0x3de78e88d2810f 0x22c2117cb4b0b19 0x1a6a194c8c90686)) (q (w 0xe16455883702aa 0xa32244cf0711a9 0xb1462a46838562 0x1364256848e9207) (w 0x1aec5ae44ad89ae 0x18641be8ac08d77 0x26166f183c6928f 0x14c4a3837b0702)))) (q (q (q (w 0x18524a3c2b10703 0x217c67e4abb9e76 0x1a7c4b6485f827a 0x1aee35d8e169707) (w 0x1d62508c24b1421 0x14c1588b6118ee 0x31dc39b85ea9803 0x2524482886900a6)) (q (w 0x281c2be45eb82aa 0x43c2148af49bc7 0x31456b4af58216 0xe2c08b8fbc9d27) (w 0x4c40b24edb9bde 0xe5443f81769e0f 0xac46f78edb022e 0x18943148d5c90ff))) (q (q (w 0x3b6e6d1818a9abb 0xbd278ec5c7160d 0xb4218407580ea 0x380423586ed0e5a) (w 0x359c00942f59d4e 0x1bb6029801288d7 0x1c4c53482f51c65 0x4a17ac2b10792)) (q (w 0xb7c1984f3584ae 0x28bc34d4f3b86ae 0x33343f74a2f81a2 0x20540c681a71ada) (w 0xafc4fc4f85927e 0xb7c7d2829d1f7b 0x1d74339890e85bf 0xba617481ef05d6))))) (q (q (q (q (w 0x20c449a819b0fc9 0x20ac0cc84889fd3 0x1fba193c3270fbe 0x3bc446844899e92) (w 0x3a741e34ef191c2 0xac44724feb91be 0x29cc7004fed92d6 0x14c4184a739ace)) (q (w 0x35dc65789389fdf 0x3fc612b85f69aef 0x232c40a8e891075 0x230433c895c9d13) (w 0x3fd634289209fe7 0x118a7fbcd9d1481 0x105c2ea4ff988e6 0x1143d644178c26))) (q (q (w 0x8dc55b8dec9ff7 0x3ffe06284d69ffb 0x28c0f6500189ea 0x387c7fe8334a007) (w 0x2c5c13a82eb194a 0x401671680a51876 0x401e6e382751b45 0x3ff4525cdaf1495)) (q (w 0x8dc1758b1704ea 0x5dc6a95009861e 0x32b2805c7130dae 0x2cca805d00b078a) (w 0x40360f681f107d2 0x30ea807c9d51b46 0xbac19883352012 0x26764ce89d6866b)))) (q (q (q (w 0x37e2804c3871bb5 0x26c26fcc719140e 0x14c43f49b189e6 0x404e09e875ca023) (w 0x217a646cc8d13ad 0x13cc2bd485f8512 0xcbe174832ea02b 0x6127e7c4091f9d)) (q (w 0x405e09d80dd037e 0xcc280cc0b91acd 0x40140f8501b8606 0x399480d8313163a) (w 0x80c4a1867b13aa 0x38b425181f09ccb 0x399418b8929163a 0x3d8426a4e658cf6))) (q (q (w 0xe1c42e4917922e 0x2c5c09e878ea00b 0x4016494867b200a 0x4c409b8ff70f29) (w 0x1e3c33d813d14ae 0x121c48b4ff7a00a 0x1c4c31f87411c5a 0x6647b083c5144e)) (q (w 0x222446e89630fce 0xd6c1b183611066 0x37a478983371ffa 0x2c5c05c82510606) (w 0xe548028ff7066a 0x399447f89430cf6 0x86c8078b1491ff 0x275473282511bd2))))))) (q (q (q (q (q (q (w 0x19ea48bc67b11fe 0x4d44944943a01e 0xa4c3608193101a 0x30ec04a88dd00a6) (w 0x2c5410583370496 0x245c00989d51286 0x24a2360c67b11fe 0x1b0441989178276)) (q (w 0x1b0633d88ff1876 0x23fc360900f0661 0x401c12d46c18cf6 0x1e540f882211b8e) (w 0xcc433d89b71666 0x9aa419c67b0bfe 0x23fe41488d301ee 0x19d44a1cdc71435))) (q (q (w 0x292c6f649638d82 0x128c24e80ea9497 0x3ac6c2885c81d7 0x1c4c36b81790082) (w 0x3c4c7778199078a 0x38ac49487ef11ca 0x8041b1836106b6 0xc3c1c382751496)) (q (w 0xcac4b1900f072a 0x1b0433a867b0172 0x7aa075c833066e 0x243c494832b827a) (w 0xcd458a86c10cea 0x1e52075c67b01d6 0xd6e639849d1c76 0x5ea075c0eb12c9)))) (q (q (q (w 0xf621c3c7490dc2 0x1ec2360c2d106d6 0x14943fd88210322 0x20ce33a8de88a4b) (w 0x1e3e3c786751435 0x1b024b1c2551979 0x4ac57d46c183ae 0x92616982489497)) (q (w 0x2e022b2c1d30ac9 0x6347dc4afb8cd6 0x8c62ce82309703 0x30026c2c19b1e15) (w 0x95c14f4c018342 0x110e32c84429b8f 0x3e7a1afc19d06bd 0x95c7ad4de981ca))) (q (q (w 0x10c15789849c77 0x259409e878e930b 0x1a9c49f4e659252 0x2cb659688a69e17) (w 0x1e3a7adc6a111c9 0x3994494867b1fce 0x3d8612285c09ccb 0x1922551c12f1545)) (q (w 0x339a324c0890e4a 0x392c0bc4f9f89e6 0x2b46568881c9c97 0xd347dcc2a70461) (w 0x282650490149fcf 0x3fde410882b078a 0x1b426e6c0d11b99 0x2df41d08023002a))))) (q (q (q (q (w 0xf1434d8b971c0a 0x5638d86e10e1e 0x339a1d0c28b1c09 0x10b47dd4b7d8692) (w 0x3ac17589e49f77 0x20c466e8a8481d7 0x27964138839106a 0x1ae620486b91951)) (q (w 0x16b27fec40914e5 0x22ea802c9811b32 0x3dc43ef47918f22 0x18346984f719e22) (w 0xa7e13f829ea037 0x40763ee80bf1139 0x232276ecedd02d1 0x7a80fc7d306a6))) (q (q (w 0x4086088810f03ae 0x30d661a824118a9 0x3f4a811ce810025 0xbbc31e502584a6) (w 0x10bc49850278942 0x40a617b86d0885f 0x20e2305c60b11c5 0xca44494ad195a2)) (q (w 0x20c46db88388653 0x40ae029897c9b6f 0x32ba816c4c30cad 0x3e1a657c4611982) (w 0x268c7d94f8781b2 0x1c643478fdaa05f 0x3f6e15c83c710c2 0x86c7b1823d0bfd)))) (q (q (q (w 0x40c605f82249ec7 0x26aa819c0531069 0xea446550358692 0x2aaa53fca7f0ff2) (w 0x40de77d8215170a 0x39827dec2c51f79 0x10242694e6185de 0x15046508542a073)) (q (w 0x3cc679888d49943 0x40ee23187351509 0x40f61928a2d09b1 0x20c281fc74d0af9) (w 0x241a820c8a501a2 0x34ba821c8b50cfe 0x2efc4574d2f818a 0x3fcc6cc879a977f))) (q (q (w 0x411606287e48f37 0x411e81c84d5114a 0x1ee2824c49d1b91 0x14a440288d50352) (w 0x14a64b086348353 0x18d605c81131f8d 0x4446bb81b90245 0x18d40c681590afa)) (q (w 0x18cc26c80b90662 0x4462a284870a6e 0x72c3f7867906a9 0x15f4595857b1aee) (w 0x22520acc911031a 0x14de8008b2b0366 0x2f4c08a8099095d 0x387c48c44af8a6e)))))) (q (q (q (q (q (w 0x44431c8159095e 0x40143b4874d0e8e 0x15bc294858f0b5a 0x1514350869f126e) (w 0xfe41fb83f10d3a 0x3fcc21584270b8a 0x107c48889651b32 0x4462ef8a191dee)) (q (w 0x22f20accaa109b1 0x44220fc9510cf2 0x6cc67441118cca 0x25ca213cbd30f22) (w 0x26846cc89110a22 0x259450c8ef7080a 0x2c2c5708012895f 0x321448c45298082))) (q (q (w 0x109c29bc1a11aa2 0x118c534874d0afa 0x25944b588e508de 0x14dc3c846359d4a) (w 0x118c534874d0afa 0x19e446288b108de 0x14de75289650c6a 0x6340d08b5f1aa1)) (q (w 0x1a4430a46359432 0x163c2d9828b078e 0x2a5c4bc842d109e 0x1d4c38d8a691302) (w 0x18d45b087590e9a 0x232c46288b108de 0x199602089650a8a 0xf246a8831d02e9)))) (q (q (q (w 0x150c1458117025e 0x213c2c7862d0b66 0x29a44c08979085a 0x1d643a6871b0dc2) (w 0x25ac472863516c2 0x28642a286650cf2 0x2caa316c04112ca 0x2f4c2139001148a)) (q (w 0x18f463280991f4e 0x2e8448885351232 0x3fcc4d08c890b26 0x3a942b785370c5a) (w 0x3bdc33886a10d3e 0x259450c869d0a8a 0xfec1fc83f707e2 0x34ba316c111095e))) (q (q (w 0x2f4c75289111d36 0x18b4290851b0a22 0x444257869d0a8a 0x10b402084648a37) (w 0x354409785430316 0x134c05c80c1090e 0x1d34534874109ae 0x14447818bd31222)) (q (w 0x25450c84eb0a42 0x18bc5ea85b28c5b 0x25e4216884f0b1e 0x15f43a68a691302) (w 0x25ac472846f0c6a 0x151477b86650cf2 0x10404a89650d3a 0x164c61c87728ccb))))) (q (q (q (q (w 0x19c429b86651fe6 0x3bdc752856f0c5a 0x259450c869d0a8a 0x12bc1fc83f707e2) (w 0x146c5df80950222 0x291426941118d3e 0x3fb41cd451b8af2 0xbfc357453791ca)) (q (w 0x13c0a480850d56 0x3a2408e81750092 0x21bc486841f1aa2 0x2462042c679102a) (w 0x3d0c5df4149984e 0x15c0a48bd30682 0x1b541e280850293 0x1d643e2871b0dc2))) (q (q (w 0x2d8415c82b7056a 0x6b453f839b0026 0x205435088e50a6e 0x19e448789530f56) (w 0x259450c85451dee 0x1a7475a846f0222 0x5243d740859d4a 0x22c42f68fdb0026)) (q (w 0x259450c8ef70d42 0x52646588b51d6a 0xbfe30182a90c29 0x1c6c3fc846f0291) (w 0x52675a8b610eb2 0x2cec1cdc6a11161 0x1fe446581490a6f 0x3ad45b087590e36)))) (q (q (q (w 0x52453f839a8293 0x1acc02781788293 0x46e08d8119018e 0x1abc08d86051535) (w 0x2d2208dc33903ea 0x24441aa8df51b32 0x3db448c88871392 0xad4009811b177e)) (q (w 0xf1c60083c5056e 0x354435088b114fe 0x1d6438d86e10292 0x107c4b28ef716c2) (w 0x22d47528eb508de 0x46e3fc88b3108a 0x1fe408d81ad0735 0x21445a88bf0f56))) (q (q (w 0x286434e85451d4a 0x19e445a40858222 0x29fc734411b921e 0x151435088e5035a) (w 0x1eac40a869d1d6a 0x2c0404283371d4a 0x5264a98a190236 0x52215ac36d17a5)) (q (w 0x3ec55141498cf2 0x3794020871e8737 0xe6c0b2839504f6 0x395400982b1042a) (w 0x2efc097801b006a 0xda46a887c510e2 0x6840da836f06ca 0x63435088e5084e))))))))) (q (q (q (q (q (q (q (q (w 0x3a9419b8eb51432 0x15c0bb8d508c07 0xd945e946058082 0x31c3598bbf0176) (w 0x5dc54d8049009e 0x2ec6d48d508177 0x7d435787c50c0a 0xe5c1cc82b9056e)) (q (w 0xf141e4801306fa 0x243420f8a191d3e 0x11bc19b867910de 0x2d843ac86e10e36) (w 0x19e475a86031eb6 0xc7c5df40bb9d4a 0x1cdc61c82d90e1e 0x82c4bc81eb0c7a))) (q (q (w 0x12bc679842d0a6a 0x3fcc2ef85931742 0x3bdc752856f0176 0x3ad44b28a190a8a) (w 0xfe41fb811b0d3a 0x2ee0a48111066e 0x10146cc89731221 0x1a7c05d41119432)) (q (w 0x244428881108177 0x1d345348ca908c6 0x3bdc020846f16c2 0x2d7a0a4c5ab1d6a) (w 0x1d6438d83c91d7a 0x7d673788b116c2 0x1d34257842d179d 0x3fcc5b085df1742)))) (q (q (q (w 0x15843d581f50292 0x259450c85451dee 0x22fc08d869d1d6a 0x21419b8ea50176) (w 0x1d6438d85368293 0x1fe446581f596c2 0x1a7475a85450292 0x21419b8ea50176)) (q (w 0xad615a88b08293 0x211a1cbc1ad034e 0x6c1cd810d01aa 0x109c0da85210f5e) (w 0x1fe43d586a11162 0x28640a4818d072e 0x3a9405d88bf0236 0x66c15a4149810a))) (q (q (w 0x26d459542b58342 0x392a1cbc9111bea 0x127429388ed1ba2 0x372405c8ef71432) (w 0x151477b8397093a 0x354415a869d1d6a 0x158475280850292 0x2f4c50c80bb117e)) (q (w 0x20c3678a9a872f 0x2e42378049009e 0x3bdc24e8dc9108e 0x1a7475a85270a8a) (w 0x354415a88b3108a 0x51475280850292 0x286405d88bf0ac2 0x2cc401180108733))))) (q (q (q (q (w 0x1d6438d86e10d9a 0x24446fa83551656 0x107c5e983970732 0xad419b88b3108a) (w 0x1a844588ea51aa2 0x2ec2a280850292 0xadc04886b086ab 0xf141e483210746)) (q (w 0x1b840ba871b0e1e 0x24440688b610eb2 0x107c77b86210732 0xad419b88cb108a) (w 0x1a844588ea51aa2 0x151434e8eb50292 0x9841b28bbf0176 0xd541b4836f1de6))) (q (q (w 0x2e48244397810a 0x2d8c34d81791222 0xd541b28bbf072e 0x28642a28ef70ac2) (w 0xad445f869d1d6a 0x3a9404281491aa2 0x7d43fc43558176 0x5246a882b506aa)) (q (w 0x15147528085066e 0x2ec465869d1d6a 0x11bc46240858d3e 0x8041028ef28177) (w 0x18d440a4149840e 0x22142a9855111ca 0x1c742c8879b0b92 0x30241ef80410e56)))) (q (q (q (w 0x26e4682851b1952 0x1a8434e8eb508de 0x1d143a08a0d0e9a 0x18847f98d992072) (w 0x10e4293841f1dda 0x10cc29e84871dee 0x7d650c808512ca 0x14840fa866d1ae5)) (q (w 0x244477b851f1d4a 0x46c5ef84eb0a2a 0x40e20fac9650292 0x3fca15ac9b917da) (w 0x29a43a082b51d6e 0x21477b8d050e9a 0x133427589651432 0x109c34e8eb50cda))) (q (q (w 0x7d434f86a11d4a 0xad60cd8f1683eb 0x24447bd84331735 0x28640428ef703ea) (w 0x5260a4811b12ca 0x319404e81f10c79 0x7d624e84e30a7e 0x46c0f881ef0c79)) (q (w 0x1a7c75243559dee 0x7d44888bd30f32 0x4e46a881170236 0xd5452b85930222) (w 0x28644b280850a7e 0x2722088cef70292 0x3bdc1aa811106ca 0x3a946848e4a8223)))))) (q (q (q (q (q (w 0x1a8434f85291d6a 0x2efc068842d0d3a 0x5240fa89111aa2 0x3bdc0428a190236) (w 0x295c2c985f30222 0x14fc1aa887d0272 0x28644b28ef7010a 0x128c34e89188223)) (q (w 0x259408d8ef70222 0x19e440a41119432 0x22121aac7f90293 0xe5e22f843d07be) (w 0x44450c8c291e01 0x1d1c7f24085810a 0xe666ac89568223 0x135426984092081))) (q (q (w 0x109e0db8b5e8737 0x15ec2bf846d1c85 0xf1c75387128873 0x1f241a98838895f) (w 0x52e20a814a8a37 0x105615e82c319bd 0x206a28fc0a71795 0x277c41b8d391bb6)) (q (w 0x20ec6a98eef0ce6 0xddc20a88250512 0x29431c8ddc8a43 0x3bbc4ef8bcb199e) (w 0x20ec1bb88250512 0x14862908309062e 0x14a64128db91ddd 0x14a229bc6a31069)))) (q (q (q (w 0xb946ee45218a42 0x20ec77789df0716 0x14a620a83770512 0x20dc31c80a50e95) (w 0x3bbc5e5883b0ce6 0x10542948309062e 0x2ac78344158a42 0x10240688b068a43)) (q (w 0x1eb46ac87ba8a53 0x11c1598d588aa3 0x44c188810c8aa7 0x1ffc0c988ce8623) (w 0x22540ce87ac8bbf 0x11543088ed68c07 0x17fa22ac5fd08ce 0x203a302c21f1ec2))) (q (q (w 0x2b42308c8350326 0x5ea316ce6d0326 0x1b8451884d90a62 0x1852298c7370e62) (w 0x13e43e446358562 0x9dc4ea46659072 0x39441e442778502 0xfac1f385fa8503)) (q (w 0x159c367c2570cdb 0x3f5c0a380628dab 0x51e23c86c7140e 0x1b1e176809d1481) (w 0x138a38ec59314ad 0x382238fc4930a12 0x124c1fa88fb1826 0x1f7c0d687d48ee7))))) (q (q (q (q (w 0x69440247998f8e 0x1147a986dc8f37 0x212a443cb4d08e2 0x3540f648bf81b2) (w 0x25865ac8c1712a7 0x23844dac67311c9 0x237433a88e493bf 0x2a264f68a889537)) (q (w 0x233c42584a31a8e 0x14ce2998f949543 0x1d340bc84cf0af5 0x119439b8a690dc2) (w 0x150c29f842d0a8a 0x27b45e544cf890e 0x233c02e8ee715c3 0x351a550caa111ca))) (q (q (w 0x2a86550884b027a 0x310a595c3ab1d91 0x274c2fd4bcf8756 0x180c40e49d38bea) (w 0x308c6a784028c07 0x12643d58c2097ab 0x2b560958ad497db 0x31da609c12d1e9d)) (q (w 0x20dc3e08c218086 0xabc6104c23920a 0x310e25c810c9843 0x32164ae83a91015) (w 0x134a337c66f065d 0x3ac4314c8989e6 0x1fb40cc883881d7 0x34e623c8fda9a5f)))) (q (q (q (w 0x3ac21dccfc30771 0x353e1e483c5054a 0x22ea621c4bf1885 0x28419a4da99fea) (w 0xbac5998e63014a 0xe2625e83889667 0x236441781931011 0x212c0c9877e897b)) (q (w 0xcdc78f862c905f 0x18b6684869f031e 0x29fc00982a519ad 0xf1475683c9072a) (w 0x20541758e7899af 0xef45d98e789ba3 0x1dfc4db90071b46 0x1a841978dd10662))) (q (q (w 0x1e625d9c355102a 0x37460c681b31492 0x30361e28d631819 0x6141ca88010142) (w 0x3cfc3ff8d211906 0x1a8440287fb1ba2 0xe546064ddd8d3e 0xa02606cda30142)) (q (w 0x215c00982b108de 0x1a744078801181a 0x20146e88f3f102a 0x2ecc3fb87c70682) (w 0x2006350869f0ff6 0x11bc6f780a71779 0x215c02080130562 0x203c40080e30316))))))) (q (q (q (q (q (q (w 0x1fec6e88f3f0d3a 0x200634f86a1100a 0x215e1c683951a71 0x215c5d9c9ed1cf1) (w 0x37444008c9d0f4a 0x1a7c40287ff1e7e 0x1fec40a869d101e 0x20060a487f90d42)) (q (w 0x151467a8e531cf1 0x215e34f8815100a 0x19d40098bcb1019 0x203c1c683951c2e) (w 0x1a843fd88150d3a 0x15f43ac871b1766 0x205440287ff10ae 0x2004350869f1a12))) (q (q (w 0x3062400c1490ff2 0x200242bcbcb18d2 0x203c34f880508de 0x19dc40a48018d3a) (w 0x200409e8bb39006 0x20320a4c1490ff2 0x5243bf48018cea 0xa9415888b88293)) (q (w 0x1dfc0ef8ddc901b 0xdbc11b85a100ae 0x1a8434f88090eae 0x39921b7c149066e) (w 0xc1e0a4830704ae 0x20546f58a9d1001 0x34d44314a9d8efe 0x1dfc54e83bd19ee)))) (q (q (q (w 0x52433486a1060e 0x1a7c74f88048cd3 0x1a843fd8149066e 0x1a7440786690026) (w 0x19a46e88d088cd3 0x1a843fd869f100a 0x1dfa334c3550efe 0x1a7c4028cf51852)) (q (w 0x1d5a334c6690a8a 0xc1c74085a1046e 0x1e9402080530026 0x203c4048b43143a) (w 0x1fc421681490d3a 0x1a7c402846f0cd2 0x1fda183c69d101e 0x62c05c82e90642))) (q (q (w 0x4ec73a82d9068e 0x289453486771006 0x203c34f88050e26 0xcdc35088150d3a) (w 0x4a174c6690292 0xba47568cd706de 0x1a843fd869d0ffe 0xba61838149066e)) (q (w 0x2adc09d86771005 0x52440a830705d2 0x34246e8877e85d3 0x1a843fd869f100a) (w 0x20541778e78860f 0xba408b8ab71cea 0x1dfc3508149060e 0x18242fc414986aa))))) (q (q (q (q (w 0xc1e339881485d3 0x2eea1a3c61d0b79 0xdbe52b84a31646 0x16860c681851a11) (w 0x5260a4836f1765 0x2fba2fcc2a514b5 0x9146c4461d8572 0x5243bf45bd8b7a)) (q (w 0x10ac12385e68293 0x8e42218226848f 0xf241d0869a8857 0xe8638d86e10e1e) (w 0x200c1aa874f0efd 0x39743bf46698cee 0x19dc40186690be6 0x2054400814906aa))) (q (q (w 0x12844e584e88293 0x1fc63a48cb28cd3 0x1d6438d868d0789 0x20062bd8ce70fff) (w 0x1d243a0871b0d2d 0x52418388108d2f 0x39d455b810e8293 0x39d2183c0a50136)) (q (w 0x2b618380a9015a 0x31b22fbcf5f0bed 0x2eb2404c22309ba 0x36bc2ec49cb81ba) (w 0x124c57d45d98412 0x2bea283c3f90a0e 0xedc0054a5b9d2a 0x70c6c84a9d876a)))) (q (q (q (w 0x6ee0dd8d0c95f7 0x277602b81c513b9 0x365414f8bcf0b2d 0xa7e12b8dc70592) (w 0x24f24e3c9c71955 0x2d0e44f87df1386 0x95c2fb827f1b75 0xe3c809886284ff)) (q (w 0x10b46304bb384ae 0x36d43338fcd0dba 0x4d441b88110322 0xe3c08b88631a36) (w 0xa941638cc904ae 0xefc6ef8f591b76 0x64613f859712ce 0x2546908b7b0309))) (q (q (w 0x347a5bdc8630276 0x2dec0e288630276 0x7140c24b7b920e 0xbc3628062977b) (w 0xd1419d86dd0426 0x2fc4be8d67151e 0x7540ed88110fd6 0x22ac4a4890510d2)) (q (w 0xbe0c68043012a 0x356c2a28add10c5 0x15142168a5883ab 0x2854496853f0a86) (w 0x2fc3f581cd1022 0x10c04a88ab03aa 0x36d4017893b031a 0x20dc16c888d0566)))))) (q (q (q (q (q (w 0x1f0405380a30106 0x3dca017cfaf16f6 0x22ac4be81d58692 0x319c43141db812a) (w 0x252c085810f0852 0x3efc562867a8427 0x76c3f582130853 0x1f04021802f02aa)) (q (w 0x2dec41b82d9111a 0x264053809f0146 0x10a4787835c805f 0x3eac4b341d783ae) (w 0x1a9c3528d631276 0x3c3c5ee82d1131e 0x76e3f580951156 0x1af405f81551acd))) (q (q (w 0x76c19b83210e1a 0x25445587eb017e 0x6340ea902a83b7 0xbc0eb87eb03b6) (w 0x27c17180a70132 0x254455888d0146 0xbe5bd883705b2 0x1bfa0eac4f31975)) (q (w 0xacc4bf8619028e 0xbc3ae41478086 0x259c77e896e805f 0x1a9c35281551276) (w 0x218a0ebc6d70e9a 0xbc1d7838d026a 0x76c0eb881083b7 0x22340aa8d6883af)))) (q (q (q (w 0x127c05a41d783ae 0x42c4d1850915f2 0x5e448d80b90226 0x5c4483894b070a) (w 0x349c0208b6302aa 0x47c3e0892d0032 0xf3c1258557028e 0x3d641d583d1079a)) (q (w 0x24ec4b38811075a 0x5543b1838d0726 0x45c4b786a70d4a 0xbc04a888d03ae) (w 0x75e524875c828f 0x218c09d8f551759 0x3f5a0a3c147106e 0x19220edc2b3149e))) (q (q (w 0x3d425b847708ea 0x140c55e857b0afe 0xd244be8a170692 0x1b2c3a686a112da) (w 0x5e436d86d71332 0x22ac4a48905017e 0x1e5a109c7eb012a 0x3d419082a90112)) (q (w 0x1afc366870f051e 0x32ec2ab875919ce 0x3d644b7824b0452 0x4ec59e88110726) (w 0x24ec28188630eca 0x22ac4b683490d4e 0x1fac0178377012a 0x22340a38213106e))))) (q (q (q (q (w 0x612017c9670d42 0x1a244b740898b2a 0xacc23c83ef135a 0x140c04481c50f82) (w 0x24ec350896d0692 0x20dc01780b90d4e 0x1fac04a88ab0426 0x5544468967028e)) (q (w 0x61c0e28e8e805f 0x223402088630276 0x22340178e2f005e 0x33343ae402f8d4a) (w 0xbe0178ef68113 0x25ba07ac52d12dd 0x339c25a81478d1a 0x6cc1a9850301ea))) (q (q (w 0x3d601788e10fd6 0x1b9a109c0bf1acd 0x1a4413882298d6e 0x385c1a7834b0eaa) (w 0x22344a4886913ae 0x17a401788e10366 0x1a744b342718cf6 0xddc38d827106bb)) (q (w 0x8541124271810a 0x1d6434e8d5687a3 0x23843f581b304e2 0x3d44b68527005e) (w 0xfbe07a8ee484e3 0x8a2214c69312dd 0x263435d868f04d2 0xd2c197820b0852)))) (q (q (q (w 0x25244348337069e 0x19ec2f485270366 0x2384158808506ee 0x25ba114c88d005e) (w 0xbc47082b10502 0x6cc114846f111a 0x8a61ae802f11c2 0x112427e85010d0d)) (q (w 0x11bc5ae8d050502 0x17a40d98949120a 0xbc47082b10cf6 0x1c6454b8a07111a) (w 0xfbc4b387330e2e 0xddc11488ab0682 0x3d44b68271010a 0x1fac0d9888d0a4e))) (q (q (w 0x3d6431802f11c2 0x1cb437b8ef5049d 0xb422082670862 0x149c147846100c6) (w 0x218c4d28a690d8a 0x17a454f87130e2e 0x223401788e1055e 0x18c1a98b8280c7)) (q (w 0x223407a893b1d1e 0x23843f587c1035e 0x36d468b4063805e 0x18e07a893b00c6) (w 0x3d4114c6a31275 0x45c68e8bb084cf 0xbd40bb891b080a 0x21a40298fcb1ace)))))))) (q (q (q (q (q (q (w 0x17a4483894b120a 0x1c4c36b88630a4e 0x2234133896713ae 0x1fac07a893b02aa) (w 0x3bda138c02f11c2 0x4e42cd88ab1da2 0x223443182b1120e 0x1d7401788e102aa)) (q (w 0x18c1388837038e 0x3d449d826712ce 0x3d434f893a80c7 0x1fac031835312da) (w 0x18e33d802f11c2 0x238444682b11a2d 0x22c66340f5805e 0x26145608a65002e))) (q (q (w 0xbfc31a86911402 0x308c3c18db50086 0x252448288690f82 0x17a401788e1111a) (w 0x259c77a896f02aa 0x5c433d80f50d46 0x1a44257872684cf 0x18d430b8413087e)) (q (w 0x1cdc3c18e3308c2 0x11ec2558053132a 0x99c0ec858d08ce 0x22344a4890510d2) (w 0x35940aa802f11c2 0x25bc4a5890700c6 0x3d607a86a312ce 0x70c09d8f550309)))) (q (q (q (w 0x218c03180f5106e 0x75c03140f59dee 0x75e07a85871dee 0x7660eb8267106d) (w 0x359c41f80b90219 0x20dc0ec801b2022 0x17b438986d703ae 0x2c042ac855d1022)) (q (w 0x3bdc4b380f50b0e 0x5546b286a312de 0x2234483894b10c6 0x3d6031802f11c2) (w 0x30042a285570bd5 0x2524482886908de 0x238415880f51276 0x33020ebc88d005e))) (q (q (w 0x300439b854503ba 0x3bdc09a8053132a 0x21a443181d71022 0x55449d8949120a) (w 0xbc47082b101ea 0x57c08a41d7911a 0x72e0e58ebe83b3 0x85448d80d113b5)) (q (w 0x110c2a188ab093e 0x55449d888d027a 0x92c4ac886301ea 0x1d7433d85970bf6) (w 0x77677b888d00a6 0x10142048aad1235 0x252c08b853b14e2 0x14c0318155120e))))) (q (q (q (q (w 0x165c6038959111a 0x75c4b388630cf6 0x28fc81c4267885a 0x102427984cf1c06) (w 0x21442d6427180a6 0x15f42c884fb08d2 0x1adc5b886eb0872 0xaac5938b1b09fe)) (q (w 0x26543a68aff054e 0x119439b8a690e36 0x24ec4a4890510d2 0xbc47080f502aa) (w 0x2234029867b0bd2 0xbd624f875c8503 0x101423287350501 0x246c4d182f509c2))) (q (q (w 0x774216826704e2 0x24ec483894b12de 0x14c03180f502aa 0x165c6038959111a) (w 0x75c4b388630cf6 0x102427984d683bb 0x246c06c875c84cf 0x359c36d8a3104ce)) (q (w 0x18c4ac81dd0172 0x223407a81551276 0xa9c118865e83bb 0xf141e4814705f2) (w 0x75c43483431672 0x26640ee85ab00a6 0x1d3427f87130db6 0x24ec4468d670dae)))) (q (q (q (w 0xbc47080f502aa 0x22ac06b875c828f 0x9c603180b9028e 0x20442db8ea91675) (w 0xb3c14389630c3e 0x3bdc79d8bdd0c12 0x22ac389824912de 0x22346b381470dae)) (q (w 0x18c01788e102aa 0x7740eb89670cf6 0x30bc3ae414784e2 0xb3c4b1861f0b6e) (w 0x3bdc79d8bdd0c12 0xa0633d80630492 0xbe61a1852d1001 0xbe427582f509c5))) (q (q (w 0x3d40aa893b12de 0x246c01788e110c6 0x9c414088ab01a2 0x7740a381d712ce) (w 0x29a460a8ca0828f 0x15fc5a8874d022e 0x124424c891b09e6 0x218c07a81551276)) (q (w 0x241c4a5847d08ce 0x75c4b3814700a6 0x15145e241dd911a 0x9c62a1853f085a) (w 0x204436b8557207d 0x9c408b813502ee 0x14c4b78ef703ba 0x24ec446814708ce)))))) (q (q (q (q (q (w 0x51e43180f502aa 0x10b43a68fd10a79 0x45c0bb8a1d0dae 0x51c77241dd84e2) (w 0x3ce20a3c1d712ce 0x28044c28ac1002e 0x15f42ab869314ca 0x10c1578c210eb2)) (q (w 0x149c434896f1dea 0x24ec0aa81470f82 0x223401788e101ea 0x24ec79089051292) (w 0x5e431814701ea 0x20dc03181bf0111 0x6dc71b4043802e 0xe741d488c71022))) (q (q (w 0xbc4708907072a 0x22600b883700c6 0x5c41b865100c5 0xabc6fc83c6802f) (w 0x55444680430f82 0x155c044802f11c2 0x3d449d80171022 0x175a00bc96f10c6)) (q (w 0xbe11984190cb6 0x10e3bc86990c29 0x2f2a031c3c711c1 0x19ec3ae8c65013a) (w 0xc8a044c017120e 0x3bd446340f58692 0x18a0ebc089028f 0x3ffa031c2a50592)))) (q (q (q (w 0x18c00b423389f2 0xa061b2833080c7 0x15f217ac4d108c5 0x1c4c3a683c70086) (w 0xbe61658f1a8087 0x5c15e82c317b9 0x159c60888c685ff 0xd0c0aa8017120e)) (q (w 0xd761108c2e869f 0x5a1cec2210885 0x1a9433d8ef70322 0x9c4053875c87df) (w 0x376c0208bcb08de 0x241c77b8dc704ae 0x5c33d886302aa 0x27c41a187088827))) (q (q (w 0xe7416c88ab0833 0xe5414e8bcb0416 0x241c6dc82571bb6 0x5c33d886302aa) (w 0x259c34e896d1dee 0xe761f788e10826 0xbe600b82f91e41 0x25bc38c868f1bc5)) (q (w 0x33244b383c710c2 0x55400b805f0596 0xfbe1ca839d054a 0x9ec0ff83ab05ad) (w 0x29a46c58a5e8827 0x10443080430bfa 0x2f7416084cb11c2 0x55400b860f0826))))) (q (q (q (w 0x9ec1ca82a50cf6 0x10e1ce82f907de 0xec44b78eaf0af9 0xb1438c8bdd140e) (w 0xbe4021896700c6 0x9ec1ca8155002e 0x404c60c4043873a 0x218c33d80170086)) (q (w 0x10450040439dee 0x8a6021822880c7 0xb1612082350b81 0x25bc00b81911e09) (w 0xbfc8098bc285f3 0xb5a17fc01704ae 0x29a417f8db50e5e 0x9ec1e388630e26))) (q (q (w 0x19ec12b8bb3072a 0x259c1528155002e 0x8a40a382f911c2 0x95c530829c828f) (w 0x75c77b84e704fe 0x5c021893b0b02 0x19ec11481471236 0x3bdc51a875c828f)) (q (w 0x51e48d814710c6 0x1fac59a86891605 0x1d744f78b250f82 0x24ec00b8041070a) (w 0x22ac1a180890086 0x2ab 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(5,1026919682631073939),(7,9799073808),(8,239478555724302879372056982676053456799775627191435274),(9,1425454),(10,589388002770738417019819339684221330645021),(11,16241770610),(16,70427603630808318149271692),(19,1094503917570736158),(23,277330306792439746886575341625),(24,129207784546474),(25,3735528645998027023593271840337698645522653198),(29,133605495619799),(30,111611974123661),(33,16241279073),(42,73450729886136926427529384),(49,43221496398194943306489878),(52,37887399680271670017446015595208384655),(58,66498631664601462463430801),(66,2039994),(67,1080966727188471920),(68,133053457555570),(71,68623707732133950399835851584589807650),(73,282277532887434866873424109578),(74,1581239),(86,35893050571880007484490012111953641619),(93,1080966171660525626),(99,117570471175457090184601610),(117,15705260215),(119,963870386419884183),(122,11437526291493953937430),(123,8043645194137707954209),(136,1932100870897066006),(141,1597626),(144,117570471193471488694116358),(145,963870386419859479),(148,188030850195478),(159,878304192523108507),(163,133056410042454),(164,1277980),(165,25942769225122153660669548427196984680334556897306),(170,34349392203715988910131981329123239263802143465537),(172,103371238160766872184209430),(174,547232368480420023590592848008),(182,1058470170803519662),(192,85222285762590),(199,864778000343957537),(200,73148867582292473509437554),(212,1008911880117420065),(221,968380033428332691),(228,12618009843415447429145),(229,4462667441651053929332178511077516),(234,106390084357094681826557981),(236,547234786147519752868272906376),(237,279803768724034196522601160718),(238,66196436693305051794628622),(240,1196067),(245,13020487826),(246,13020520594),(247,13020586130),(248,1859730),(249,2535581006945450583438105581576206),(250,8966108532151884112066),(251,13020504210),(252,13020536978),(253,13020602514),(260,1026919682631073959),(265,10551785333982039891993),(268,10847144912192706764806),(273,1040455772025569454),(274,16926990828142991851642902),(275,126456052383911),(279,564568668108990981562980106393),(280,277330306866150144393750085666),(281,12618117929805699014681),(291,136355549880457),(292,8892371075658583056529),(295,10994736881380184383498),(300,102266259734699),(301,128654538801323),(302,1053944579131490446),(303,128655344124075),(307,12618117938603604238358),(309,19647258430245742634549270),(310,819708462857895969),(312,66196436950019579624816654),(313,1026919682966642856),(315,1094477526070567053),(316,1094503917571096749),(318,62871669612204502599975048),(319,1080993118353318063),(320,1121496924475826326),(322,15906078861),(323,8892389092256384262289),(325,3288653839),(330,4868347815328519985966473950912544),(335,71032878431560200871075982),(346,31133418919791600020480025),(354,127006882013353),(366,11289920815357093109778),(367,596756014607177867081553363110),(371,9150548933144977547322),(372,1085496716369961130),(376,837769598330101906),(377,1089971177462849682),(378,12322825909438941159438),(384,931043344219167655751412547668),(385,73449143452635238231269527),(387,35893435950044598006276804925927374995),(392,7969808679346279465096),(403,1008911880251703329),(404,9150449853955188408377),(405,986394983572758683),(406,310372248648528833011484091986929035346056),(407,102816686727334),(410,1094477526070411414),(414,123617129618052973334986786),(419,1085494518957351078),(423,792354773825262792125524222007),(426,12483526684),(429,73450877604221746274427030),(430,8523238035801190350995),(431,4169256925422543880209),(439,1117026313419055251),(442,9150458864453045969042),(448,2398342468351690014751),(451,1544751716363321358),(452,4543789635498434097596882393235481),(459,6774587281134563412350251209130054),(460,4868347791147605219670446240555022),(461,103371643899066700337438802),(463,7084252354570109820987),(464,130869429999517199419834399),(476,515041091755766724918108102792),(480,8296213655892576140887563882962958),(485,12215115830),(488,31131906138136776894832662),(489,1008911879848984609),(490,58034896418080613427060769),(502,155185875094005305429377068496044394020887),(515,436896997509955606),(517,1035946125889364121),(518,14362935495),(519,15436677319),(522,842269348190101534),(523,500915584819737903047902408737638804979746),(524,36572404390318332344320032),(527,1523813),(531,986375740105891982),(533,1035919732711039073),(535,128657491198027),(536,12175328519691929477130),(538,14631403723),(539,15705145547),(540,1010265462141132823407404531744),(545,126456119107681),(547,819742553893199926),(551,86871082655759),(552,66498484158208914712928410),(554,111230030909170938604486760),(556,72542633375177580191539238),(557,1080969473349263407),(558,102266997989527),(565,1288125153087315990),(573,8412728724089973784721),(574,8892357580805304238225),(575,1116976280270217303),(580,16241590296),(581,284755528844462396549617623062),(583,12470512453668838203410),(589,1117019166056308833),(594,981902380739747986),(595,8929278094399113478290),(596,133055739748507),(598,846853145309220564801958363154),(602,4464548965583463874585),(606,1031429878388588577),(613,1058448728514699406),(639,1585333595798052896),(643,1121529913314828501),(653,9150296712868308394014),(655,8670920076980946944147),(656,56826413324833400894414988),(658,864778000343892001),(660,31435871731103500308176927),(662,37783396393906147640672288),(664,101250895091998261088796686),(665,225331384312119664761597247502),(667,123705662242846),(679,123159933321309),(680,4665404862538723675837768451358734),(681,34155954825249610090799121),(690,8301958157414907936913),(691,792352656692724705340707766304),(692,73450656103665879947215002),(693,614091710584585833374241325254),(694,8855256894083166642233),(697,8412701696994047139994),(698,36573843403009611417452576),(705,68010157995616555272192150),(709,1094503917571096746),(712,194621209395299),(715,16242229475),(716,16242262243),(720,8265006121922577219617),(723,36574175471427285001044000),(724,136355885326525),(730,1094502817254269082),(733,15571148995),(734,9150666051479267647654),(735,8560329705973257412745),(743,13208413748962376736809),(744,13577348635934796931113),(745,13282160193960348811304),(746,297137347494716231541116469282),(748,75264524642111064458494120),(750,842260552030011537),(751,878307490922766367),(754,888878731603387024313852297264),(755,1117024664621220008),(758,96718677764131256539545629),(763,1080993118353334442),(764,1058448728514674737),(767,1094477526137757862),(768,109412682432649),(769,7084369466307731963937),(770,8966158060200966676649),(771,1085496717511073962),(773,9150593972440189042721),(774,131957301805228),(776,8855148809891133005857),(782,34155991687204313848086545),(787,93696068076206599713513494),(790,601696894431830253876126621729),(792,1026942225639629000),(806,1035948325248360595),(809,136355885498548),(810,134706416484532),(811,136355885252788),(818,9150296712869919252510),(819,1288047087694594065),(820,8966158069546546806931),(821,14497276099),(822,15772180650),(823,1121524412870746278),(829,1982698),(833,11142342363015744405542),(842,7627097172625338603273428251639856),(843,849264650346164774728439889952),(845,10551929453568162258958),(853,14351864145614343323654),(854,1008926723725811808),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3837386685927330725902),(861,34156139337718097458356256),(862,3514655),(863,3547439),(864,869298093518168209),(865,310374242490502703344517289643383903584392),(867,8966158051953823932563),(868,19647110820264355939172366),(870,3547417),(871,129205704024239),(872,282270278373146871828672757766),(873,3416349),(874,96722736381154319414001696),(875,3383583),(879,9150593972441799458873),(880,3547423),(881,14499591230488700059682),(882,14647165183078376472610),(884,869293696008290350),(886,11677196303),(887,3186983),(888,3186987),(891,3350827),(892,10551974489564368805902),(894,3481903),(896,34155991687194967395319822),(897,14315123807345938333762),(899,2892087),(903,3547447),(904,1196099),(909,3547457),(910,1094503917570711699),(911,1094492921246458006),(912,1008911880251637793),(913,3318099),(914,14942313105852063088706),(915,15052993570294320398402),(916,8264961087019841667105),(921,96718234826095207838384153),(924,3187027),(925,1094493471136735379),(926,1196133),(928,3383639),(929,864776896872423488),(931,3514711),(933,10604396574),(935,1094495119531794579),(938,34156139337732941200875552),(939,810742502202245148),(941,15436234854),(945,869297544366366874),(947,1400676665629884454),(953,133605831139541),(955,16107323504),(958,299615645646426766220542205984),(959,10470178844),(960,1080963972637270070),(963,1616854395612930118),(964,16644194424),(966,1589806406348177440),(967,1917074),(968,8265006138415116664865),(970,15705358563),(972,8265006121922442043416),(973,8264843959344669401113),(974,1117015867454570701),(975,1728691),(976,2951794321361710825489),(980,122408203798455938494070850),(981,8412710713539151020189),(987,8486322008206566809616),(990,15704653840),(998,10201743384),(1005,963870386016215063),(1016,15938383244286520385567),(1017,11806208973589243494429),(1018,851282596369686674),(1023,13023964330318157512736),(1028,4929197530297747504654026863206546),(1030,765690009562390577),(1036,222109000089699),(1037,1094477525197996179),(1047,864776900160266271),(1049,1053941280395296893),(1054,87421443301430),(1057,6715335506192098607158),(1059,12483444794),(1061,12886097984),(1063,1080993118353596618),(1065,12885647424),(1066,14362493014),(1067,71031476294353117611524250),(1068,14630928474),(1069,15033581664),(1070,1053945129088696474),(1071,1053962721878499375),(1073,1982682),(1075,13208337187767973240879),(1077,63475173277808086433841299),(1078,136355885252797),(1080,98967590600828),(1082,4169450606599229603872),(1085,12987052816778589241376),(1086,1094495670428213395),(1087,463043376060961994285355622414),(1088,36574286156395326617550880),(1089,34155991763780352531103776),(1090,55497419007053436558229601451265015874),(1091,31133418915257762749530129),(1092,7932973750640077791398),(1093,824246703410593939),(1095,133055672631453),(1096,11437373169657520111641),(1101,69518842685763405895426071),(1115,8265105217604838694970),(1116,96768432914478),(1119,968379483269816384),(1121,15704998013),(1140,14497112150),(1142,86322065391674),(1146,133605831188693),(1149,133605831123122),(1151,4422040710329475402731867395538966),(1153,1085494515534741673),(1160,1753174),(1161,36574175471422336863240230),(1162,10201292824),(1163,128655411110043),(1164,131957167505554),(1166,14630977560),(1169,16376553667),(1170,31131869222130632009891854),(1172,1917146),(1177,1008905284121591904),(1179,1835104),(1185,842273747041968252),(1187,4169256927072885145631),(1191,9150675030637351862389),(1193,873792346625613975),(1200,8892204438073652748433),(1201,1085496717980688557),(1202,1917114),(1209,1094495120471548102),(1210,13429788191944845393964),(1211,118208171532312),(1212,1504264404458881094),(1213,1026942225639678146),(1216,3383655),(1217,2629919),(1219,2548015),(1220,1540347076876484630),(1221,9150621011627119288416),(1222,19647258394225192691089440),(1223,7121285486749087408273),(1224,7084391984856363180065),(1225,2941215),(1226,8782530966338704686193726175051807),(1227,837771247731761298),(1228,3449209),(1229,299615645461891771489036132384),(1230,299616552525263421529146122272),(1231,36574286196933771651383344),(1232,1094503917638443206),(1233,8412692696941886718105),(1234,3383599),(1235,3088671),(1236,26599578134303431016497166),(1237,36574175471427282584993817),(1239,12986944725439260139551),(1240,113643491678320666228826199),(1241,34154552733070276633559054),(1242,12885844032),(1243,14161338519),(1244,12322934004627232448586),(1245,36573843430029008950460454),(1246,36574286196931022469922886),(1247,11437445227251558137903),(1248,3481959),(1249,4464580488031405129753),(1250,74962256293719262832951494),(1251,1508768004555800593),(1252,1094475876802961555),(1253,968380033428308121),(1254,1058448728514674830),(1255,11142297321521979711530),(1256,1094477526137757846),(1257,581900130225930512271197724686),(1258,1094478076094898346),(1259,11806425149669892284448),(1260,8855419025868775497821),(1261,14206428078128464511811598),(1262,869290946021449873),(1263,16241918016),(1264,986406528176349339),(1265,108205613165563492789141574),(1266,886440030384621484789832400926),(1267,990912328638914707),(1268,1288055334031802390),(1269,1020099166546597742856454406176),(1270,133603683426483),(1271,1013406134097330321),(1272,11437526296992653131814),(1273,12322934004627232448526),(1274,136901411995702),(1275,136355885252793),(1276,1026919683100868776),(1277,36574175493949131160223792),(1278,13023865240132715405329),(1279,1044962122311065646),(1280,19647258394216945615552526),(1281,968361891486441614),(1282,12215009334),(1283,3514721),(1284,11843354684208932642848),(1285,1445708812874547232),(1286,3481935),(1287,3514703),(1288,6309146801864008130574),(1289,3449143),(1292,1786042),(1293,1196156),(1294,2951812335760220307470),(1295,1445681871819423758),(1296,954875284611940498),(1297,14765744323),(1298,3383607),(1299,36574286084320138514333728),(1300,2629943),(1301,19647073926779507122053142),(1302,2810167),(1303,26297162157928485549760526),(1304,3449175),(1305,2810143),(1306,990912328974688403),(1307,3088727),(1308,2547999),(1309,13577312604388730609711),(1310,1292563332980850710),(1311,2810191),(1312,1040432131183337622),(1313,9150593984536427307062),(1314,2892119),(1315,720663361889706131),(1316,842261101920067731),(1317,824246153520504977),(1318,16309330098),(1320,1589806406616612896),(1321,986391133402873998),(1322,8966153550553756844182),(1323,133605830647955),(1325,1035946675981140177),(1326,14430003350),(1329,1094504467595583658),(1330,19647258394225192422604814),(1331,986406526632845459),(1332,3383631),(1333,3579064711052293046286),(1334,106394622413788640529014816),(1335,1094503917571162290),(1336,2730433392477196206094),(1337,2730433400723600564246),(1338,14564376775),(1339,34155733468816078933450784),(1340,26599578080260235488075790),(1341,8296213655892576140887563882840074),(1342,1040432130981970062),(1343,102265050898493),(1344,16644980856),(1345,15503745190),(1346,13208413754460270542886),(1347,19647110820264355939139598),(1348,73450914497707145988366495),(1349,118211795427475),(1350,14631256189),(1351,14508844000472858901004302),(1352,123617277192009961460531234),(1353,66498041368780108440174737),(1354,842274297670213779),(1355,3481969),(1356,1914091971019407408),(1357,15705047104),(1358,8412584596254762442899),(1359,11806208971939372072977),(1360,8966176086144683466816),(1361,986375740105891990),(1362,968376734893449369),(1363,1116998273120780461),(1364,118761685803158),(1365,8486484158686758821927),(1367,103366643761203),(1368,767579650770084912868771586086),(1369,1013428126947156118),(1370,1544801199621603384),(1371,102816753819802),(1372,16624574905800796888285198),(1373,4169450593403546238990),(1374,13872496542762679066649),(1375,55616786528941771532173456),(1376,19647258394225192691040270),(1377,1116998272919207993),(1378,1058452027854921882),(1379,990912328639144095),(1380,13208332681418425950255),(1381,14698438810),(1382,96718529974000387191210001),(1383,931005871429744064899861381174),(1384,9150449851754554531870),(1385,986406529451647123),(1386,950347492976992403),(1387,279794095952431733781381193750),(1388,19647258430258388293386262),(1389,68916704763853643288092819),(1390,990912328639144083),(1391,103915594293390),(1392,8966176072400452837530),(1393,702641812728717345),(1394,8264825944947636494359),(1395,120407194820732),(1396,8486213926217247629345),(1397,31131869213123432084135958),(1398,1094495120404332698),(1399,13577366650333239574576),(1400,3449191),(1401,68917073748282960992985282),(1402,4624936620792319960538468557439124),(1403,118211594494102),(1404,120410617782426),(1405,1013410532143874201),(1406,8412728726839155589314),(1407,11806479223652350337056),(1408,8412728729038447247554),(1410,1013431422864801934),(1411,31435871654542306642878486),(1412,1693488158186733624),(1413,102265184968719),(1414,1035928531555958934),(1415,8486326528306452881555),(1416,87971601793039),(1417,1042418959786412277015595376678),(1418,1094477526070509718),(1419,1094477526070542490),(1420,124806851977367),(1421,117269494144196338226946082),(1422,1099011914909311159),(1423,1094495120471548054),(1424,8412728729037172129949),(1425,1094498968963555482),(1426,1013412731167121555),(1427,122105197422654854925770786),(1428,1013430326775750810),(1429,1094480824873951386),(1430,15704965174),(1431,564566551271195428713596698780),(1432,10551929440923711389721),(1433,8966135553199758074039),(1435,106394622693016218626695200),(1437,11806479192865420607517),(1438,986391685037965471),(1439,8670992143371883397274),(1440,71032767710572707816292511),(1441,614085966046746482738434072614),(1442,34155733486842573278617614),(1443,62871485144761566481203340),(1444,29319698144468883111936022),(1445,8412728726838417309849),(1446,1288047087694561297),(1447,1292586425275514912),(1448,29319698112917294823981070),(1449,1008923972597653593),(1450,74962366929137810325889171),(1451,1013413832088191132),(1452,788217356233130129),(1453,12214755382),(1455,986376289995956366),(1456,1585329197751697440),(1458,194069171617862),(1459,3579064711052293357600),(1460,986403780672577695),(1461,29319698112917294823981078),(1462,1657386792527921249),(1463,1085494518957400233),(1464,122408351372412926619615298),(1465,118211593429015),(1466,9664847919),(1467,8929215044004330766538),(1468,129204025581643),(1470,299616551934913580619228512281),(1471,8929282601297611768013),(1472,64986662602727998372716577),(1474,12214558774),(1475,8560329705972183711912),(1476,4612122915974116999197),(1477,87421510336545),(1478,8929066404872709161106),(1479,309521583996816496009782427728),(1480,14631223350),(1481,8486331036855090659496),(1482,11437508310082001494038),(1483,10551929453568162258970),(1484,1657393389933232205),(1485,9187505488733838868674),(1486,2515308503280075497729613917339700),(1487,13208413754460270772294),(1488,8966198612941531087050),(1489,7121262966551994310710),(1490,542278793642921171429886263318),(1491,12323397936960361390094),(1492,116010826260627),(1493,1044962122311319752),(1495,1058469622188753101),(1497,8929282580954498850930),(1498,29319845722928921377816598),(1499,8080547705979137163423),(1500,1058466873409683661),(1501,1117026313418997970),(1502,869282149592907921),(1503,12483739702),(1504,1094481374629675162),(1505,102816485294234),(1507,65289927304997659861041304),(1508,130576975463107039395577870),(1509,1058448728716075162),(1510,73752592536779443454320793),(1511,1094480824873951402),(1512,8966171568800825458842),(1513,12483493912),(1514,73450914551760238665105602),(1515,601709892008019875145216262338),(1516,102816485187731),(1517,36573843362462369485094944),(1519,9187505488733100589209),(1520,11437787561850562945079),(1521,990912328102273183),(1522,1116992773347090489),(1523,819754099772031030),(1524,1013428124329910414),(1525,120960976511003),(1526,68916852351314832554958995),(1527,34155991687204313848217632),(1528,931039717331005828323848421448),(1529,972895731106177177),(1530,11806353092076122865689),(1531,8966203116541158547657),(1532,2908499),(1533,74962366992199753001500882),(1534,1116976278793887833),(1535,183624683593798),(1537,846853145309220565352855535686),(1538,15053020595190619529226),(1539,1085496717980950733),(1540,100957481266341228285886534),(1541,123707272855606),(1543,986394433816969373),(1545,10671595675),(1547,1085463728873529489),(1548,1058449279075868826),(1549,127008761258150),(1550,133053793386560),(1551,299615645461932312131952443417),(1552,8782530966338704681682979587874833),(1554,8929070911221921120426),(1555,986375739837407374),(1557,557129238669591922963502260255),(1558,1085463728604979342),(1559,842273746773524627),(1560,134706416558269),(1561,75263602025646816876478609),(1562,1040455770481967273),(1563,12214255646),(1564,1094498968963309715),(1565,1094478076094898330),(1566,1013412731167154318),(1567,1932165742687092768),(1568,66195588507921465962848403),(1569,7859263322892843270280),(1570,1058470171877400746),(1571,1058470171877269679),(1572,1094478076094660755),(1573,7121294492848293650486),(1574,8117414157133615882380),(1575,127243907148985244444270679),(1576,8966135553747701907510),(1577,1121529913046163637),(1578,1040428282691272873),(1579,103366643761299),(1580,869296444452053046),(1581,711654512695975969),(1582,67707852753721205614714937),(1583,837756396002205711),(1585,571996609764109550677863374870),(1586,13020586135),(1589,864795044317896860),(1590,8966135548799832473746),(1591,126458267320470),(1592,702645114417717281),(1593,1094498968963571890),(1594,73450582456316567458594962),(1595,71946493676246668789299004826024402958),(1596,1040432681274695830),(1597,106664373141646),(1598,981902926938300506),(1599,716156463458951214),(1600,10588822942266880737311),(1601,968376734960574611),(1602,1035913683047817277),(1603,716155913769762840),(1604,12618117935304398225478),(1605,11031603344631304355874),(1606,279794095989347741577211330592),(1607,8855495625552529277082),(1608,8855495625550381531290),(1609,69823878784448976383066262),(1610,1040450275608436886),(1611,995413729444282515),(1612,986404327542382734),(1613,4665429632826924035383116312084502),(1614,842260551761551505),(1615,1121525514999529642),(1617,8486511180284925698087),(1618,134156727279763),(1619,15436669065),(1620,1504258906229702670),(1622,14631305280),(1623,12323433926726932578318),(1624,4169401058205691543566),(1626,1053962720066658451),(1627,1058469622188712090),(1628,1013412731167154326),(1629,12987070831177165439005),(1630,1085496717980573866),(1631,26296202859679909463449614),(1632,1504264404458881038),(1633,34155991790804699544371238),(1634,864777994169081871),(1637,986391134678106271),(1638,986376289995923603),(1639,873795096478564498),(1640,8412526042313250930856),(1641,837768498281513018),(1642,873804443132747949),(1644,465521978694990563564387024926),(1645,8265010643666361106462),(1646,1035914781552861214),(1647,810742502202261534),(1648,864790096045736000),(1649,1117026313418776754),(1650,842260551761551502),(1651,36574286124867380446691360),(1652,12885426235),(1653,127008761364646),(1654,1117015867252736089),(1655,1094503917571063974),(1656,1035945574924869696),(1657,1094503917638443174),(1658,119857237205085),(1660,101716571013289),(1661,995415378779332754),(1662,128657559011482),(1663,783713756672868496),(1664,842269349196808334),(1665,1008893738108059706),(1666,1585329197751664672),(1667,9150566928848098377817),(1668,1008911880251736097),(1669,1504261105521393678),(1670,968361891486474387),(1671,1094501167717859475),(1672,7084391984306607366177),(1673,864740062561566745),(1674,118209782210706),(1676,6936818038314403881103),(1677,986391685037899935),(1680,7158183480144327598234),(1681,31133418919791602235080726),(1682,1035927975692394550),(1684,864777999672418337),(1685,64684246684888853013266578),(1686,1058470170803527855),(1687,9150296712871999447073),(1688,1062978719844090060),(1689,133056008208589),(1691,65289927304997658451706002),(1692,37783101264002722077868049),(1693,1085496717980590253),(1694,8965991421517195829405),(1695,124807120396443),(1696,111225640025577860217970735),(1697,65289410719586457463455889),(1698,3247018815225808371782),(1699,12886425664),(1700,1364638521352568854),(1701,65288746582760457151651976),(1702,990912328639144093),(1703,792352958149339777467081490464),(1704,12483543070),(1705,14631026718),(1706,14631477451),(1708,31133049948863736691679246),(1709,34155733486820580227538966),(1710,4464630027627306311705),(1711,15503441950),(1712,1058472916629209118),(1713,1008921775722152029),(1714,8929251076100085792921),(1715,1288055334098952214),(1717,12322888965331752443921),(1718,1008893188419584033),(1719,1117026313418735794),(1720,120406858768467),(1721,8966176093294126874824),(1722,79173159493713),(1723,131956428898385),(1724,136355549806775),(1725,8965982411568625025088),(1726,126452159406151),(1727,103916131229846),(1728,968374535937319069),(1729,1094475325906346131),(1730,436899197472727065),(1731,7084252339176946802713),(1732,9150666051479267508390),(1734,9150666051479267721362),(1735,1117019159747502185),(1736,824246703410593945),(1737,8412526041763293757582),(1738,8412584591307564245134),(1739,1116991675178483832),(1740,126456320155719),(1741,31133418919791599013773329),(1742,981871590655615127),(1743,1058442681200779430),(1744,68915893012529460567990440),(1745,103366643605651),(1746,123314123386405014953541657),(1747,9150679559526753444023),(1748,123159933567072),(1749,68916852369334729629515930),(1750,73148535446313658018480273),(1751,124806650757288),(1752,8412557571359201657000),(1753,1080950778497736734),(1755,931005871429635980159749652510),(1756,8670843516337842946223),(1758,1099011914909573335),(1759,123615100178952994481725446),(1760,1932106369059225632),(1761,990912328102273181),(1762,68915671624569631903293594),(1763,1058448728581857422),(1764,8412710711340798935190),(1765,133055538266176),(1766,12618036865013211652127),(1767,68613513974664914764382374),(1769,57128054056024804384047118),(1770,1040432681274720431),(1771,13208413754460270772262),(1772,1040437628540108969),(1773,66195846802871445708161179),(1775,8671010152272834715817),(1776,8375664084311025746090),(1779,810742502202212376),(1780,1035946124077547667),(1782,1026919682631098536),(1783,463043377573595008880301309966),(1784,14362239062),(1785,8966176086144348250259),(1786,7896044219949998620695),(1787,1008893188151312417),(1789,9150620988537844391975),(1790,8966144560948835467414),(1791,1094495120404390089),(1792,1504242962169978911),(1793,12322888959833321889823),(1794,11437373169657520111647),(1795,129207784317098),(1797,15705309280),(1798,15034171488),(1799,54408192786748712834834463),(1800,1094498966815842487),(1801,8966176069101918019757),(1802,1008893184392421391),(1803,11806425149670160719904),(1804,26296534901072137126412313),(1805,7121285482350571135129),(1806,873804443132616861),(1808,968380583989420183),(1809,1771099121151472033814),(1810,136355885498585),(1811,1094495670428229779),(1812,873801694353744026),(1813,16644989123),(1814,1099011913835569335),(1816,118761685672083),(1818,1085494518957334697),(1819,7158183480144327598237),(1820,1094498968963342483),(1821,8670987630975357657242),(1822,747805852612901954708832616486),(1823,1080966725577695344),(1824,1585320401255899168),(1826,1080993118353195051),(1827,1099011915513651410),(1828,74962256293718161173700783),(1829,34155733405747540530479118),(1830,720663362091032723),(1831,8486367051903113371681),(1833,1094495670428459155),(1834,788217906391629969),(1835,1504313883556061254),(1836,73450914497698349425492143),(1837,1094503917571195046),(1839,8670992152169519866010),(1840,1099011914439549075),(1842,234),(1843,14508844018487257410486286),(1845,1062978718233125037),(1847,986394431937814670),(1848,6973711533059362496566),(1849,34155733468806181718056982),(1850,7084391996402779259034),(1851,106394622792077815088644128),(1853,13208332681419566800943),(1854,1825580289944514910987658006249487),(1855,1058442131310518414),(1857,819741997224288271),(1858,10551929449170115747865),(1859,824254950418817166),(1861,8892357563211104788625),(1862,15369650290),(1864,9150404794861318774800),(1865,279800745413397015364444094489),(1867,1080969470195408960),(1868,68916852234211894783967389),(1870,1080949679992610877),(1872,1734183115005916078102),(1873,299601136580997818180438376462),(1874,15033909344),(1876,100616455241785),(1877,1072111387911702669827462397966),(1878,96722920708922994317451296),(1881,73451099037210425460940954),(1882,16107651184),(1884,1094492919233421465),(1885,65288783476248604570755222),(1888,702640713217089569),(1889,100615582834718),(1890,16108044400),(1891,113643491624268673533354039),(1893,16107913328),(1894,107295856132375647535620130),(1895,6973711525362110013470),(1897,65289853400915678606860424),(1898,7121285486749087408281),(1900,9187311809207024689182),(1901,6936818032266620067982),(1902,544751652587908354480348020884),(1903,133603750527158),(1904,65288783422209257534333078),(1905,534854175943384603354314457224),(1908,931005871798895159290219675704),(1909,73450656238788712510881960),(1911,15704768542),(1912,846824134927031085112714854422),(1913,102266662387880),(1915,1982650),(1916,14630912016),(1917,15436824678),(1919,1008893188419747873),(1920,1523858),(1924,711652310518341665),(1925,12953026656),(1926,986394433817034909),(1928,711654513232846881),(1929,873798944500736151),(1930,1080990361923018823),(1931,31133086873872682381991961),(1932,9150422813660022513722),(1934,299615645461810701747874029590),(1937,1080949679992873053),(1938,8855473083357954695207),(1939,963853891463290969),(1940,981863889644150799),(1941,91282754799923772919242790),(1942,16643981371),(1943,16644522104),(1944,9150621011632421527616),(1945,10604142622),(1946,129205167022126),(1947,34155733468821026131673119),(1949,842273747780182166),(1950,98967590600819),(1952,12483428368),(1954,1196147),(1955,878307482668359705),(1956,133051108532248),(1957,1040455772025577647),(1958,14630928509),(1960,119859250855952),(1963,15033327712),(1965,16711123008),(1966,12322934004626560786446),(1969,8966176068551893704873),(1970,106665178751155),(1971,119859653853248),(1972,34155733486830477375823897),(1973,16107069552),(1974,127005942538415),(1975,16643981427),(1976,8264852999535111446559),(1978,14631256210),(1979,86871083286543),(1980,4929207435027467398317500863676610),(1981,1094495670428688586),(1982,460569009612024922585177374778),(1983,34155733468828174500757526),(1984,9150593984536695742522),(1985,968379483672469568),(1986,8265127719112046247969),(1987,64986551913254707258335368),(1988,824258249557745814),(1989,131956026589296),(1990,945838393240854617),(1991,11843318655411846119453),(1992,56825306493165181198278796),(1993,8670811988390866796691),(1995,1008886585242165273),(1996,16644784248),(1997,16644915320),(1998,8670987630975894544538),(1999,36574286124867380379582496),(2000,136355750887570),(2001,1196123),(2002,1085468127255675049),(2004,8265123235304366096417),(2005,34155733486824979280683033),(2006,80274012889103),(2008,16926990787607296603275286),(2009,65289927079803932852248712),(2010,11806425149670160793647),(2011,96723215973969593341706272),(2012,2271889873847502041422045460684834),(2013,183632469254214),(2014,8892357563211104788655),(2016,864776898683871263),(2018,8929070911222122463402),(2020,7084369463005371957271),(2023,544759809774612344493396189198),(2025,8486322025807343861928),(2026,1089987120515678387),(2027,12987016787981905428497),(2028,2312442301262406305528384630046738),(2030,121510397894811),(2031,58639802126322835439968400),(2032,68915745429563624255717533),(2033,886434588447054839993682411584),(2035,20106845326120700079711506580979965986),(2036,8486511167094544711713),(2037,96722920871102612439957536),(2038,1080969472007086127),(2039,1035914782559297551),(2040,1062978719843836079),(2041,15436562534),(2043,37222278495847171376844260680000602142),(2044,1504264402646474766),(2045,819734300642762767),(2046,31133049921837739807072278),(2048,12618009843414642122777),(2049,106664641781915),(2052,66195846811884692344004763),(2053,539799891397208676114737872910),(2054,1094477526070550674),(2055,1094478076094898327),(2056,56523849616816649693036575),(2058,12987052816778924843040),(2059,8080642281019677024401),(2060,1288112509710237727),(2061,8855495625552462184620),(2062,8043600154838469697559),(2063,9150422813657874776121),(2064,534850550383536977367725686932),(2065,842268247806033966),(2066,71032878224385271357874344),(2067,1094498968694907027),(2068,282270278373169389826809610246),(2070,136355885293748),(2071,4624921765511848427887129443590280),(2072,16926990828142991851642905),(2073,1080950779504091151),(2074,36574175471427282517884953),(2075,1035947773276839975),(2076,1540287703315832914),(2077,36574175471417937675730958),(2078,26297162157928486757777430),(2081,16241942714),(2082,8486186877130685997079),(2083,103371643899063401802555474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576201 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c70289ef106d 0x27342658adf0416 0x266454b81551b8e 0x1c5438b86d7144a) (w 0x25b41a783430e26 0x10c49d88ab0d3e 0x25bc0448967028e 0x3bdc00b819111c2)) (q (w 0x55613d8de0828f 0x51c1108dcf18f1 0x3bdc13f82570112 0x5c77b8bb3002e) (w 0x19ec021893b0d46 0x3bdc351827e8113 0x10c49d80170cf6 0xe2a00bc0890b2e))) (q (q (w 0x88414e8dd502aa 0x25417589de8087 0x2f2c04e884a8113 0x22604a80891482) (w 0x1620a3c0951095 0x49c1c34155857a 0x3072093c8d31de2 0x55467083130c72)) (q (w 0x33e40a380e10142 0x2241108a7d053a 0x51e5208dd5012a 0x8844448e5f19d5) (w 0x233c425809d0142 0x55604a8a41028e 0x64604a8d1311a1 0x5540c88a6f024d)))) (q (q (q (w 0x222405c80891162 0x3c4c41080a10442 0x212c06b87d5119e 0x10404a8a41028e) (w 0x391c0aa8dca824f 0xa8411e8ded0626 0x94c42580a1024e 0x25411088d9028e)) (q (w 0x35ea093cdd51482 0x33cc04a8f6d048a 0x22460e81270442 0x3fe2044c09510ee) (w 0x2247324127938e 0x254072884a8113 0x12247bc891c828f 0x5563f187d90a16))) (q (q (w 0x3d242b584db17f5 0x1414285850d0fc6 0x5563f786a302aa 0x6463f386750fdd) (w 0x12ec31c415582aa 0x2f2c3f341d7898e 0x1f3405381370cea 0x5543f7897709c6)) (q (w 0x3fe434080328453 0x1f2c2028473008e 0x139c3ea82b10fc2 0x5543ee86a30fd2) (w 0x1f1c09d82290f9e 0x17c67f8977025a 0x1f32019c22912ee 0xcc3d181c71906))))) (q (q (q (q (w 0xa9472c403397a6 0x385c1e387e70026 0x5d436b87130cea 0x2c7c2ae80b9031e) (w 0x1a8c3f481550fb2 0x2f4c01987c90faa 0x8a624487ef0076 0x1f32122c55d0075)) (q (w 0x2f1c62042538e76 0x29cc00982531a6e 0x2bb420280b9085a 0x1f744b9849d163e) (w 0x1f243e3818f023e 0x55408b8bd30066 0xce1148489048a 0xea43e3855d1239))) (q (q (w 0xce3ea87ef0066 0x1f6424481f51239 0x1a9c019c1550066 0x5566778016823f) (w 0x8a62a385490e05 0x1f32122cb650af1 0x15dc26b42539a1a 0x5c5448bd285f3)) (q (w 0x32d43f787d90ce6 0x4bc0c287cd0142 0x1e640c689150fba 0xbfe3ef8f09077e) (w 0x7d21a7cc73002d 0xdcc1ec438597aa 0xdce04a818d1c1e 0xc361868f0d17a5)))) (q (q (q (w 0x127443e84c31a6d 0x1a8418686530cae 0x1f540c68253012a 0xc3432b438785fe) (w 0x1f541c3855f0d42 0xb945e9430d85fe 0xc34244849d0c72 0x21f46a68996870f)) (q (w 0x372465280e8873b 0x127431c839d0ac2 0xb441ec84890fc6 0x2541c386a106e6) (w 0x1f540c682530f92 0x94e18687df05fe 0x1f5412983af17a5 0x299c3e6425385fe))) (q (q (w 0x6341298df7061b 0x94c1868f1084a7 0x154a129c7df031a 0x1ee449c89351aee) (w 0x171c5a1430d913e 0x24f465189351272 0xe1e7398f1486e7 0xe763f480c51151)) (q (w 0x1c321f7cae5113d 0x8b414841118222 0x1b6c509820d1c0a 0xe62116c6dd0dfa) (w 0xe6645487bf008e 0x104e09180bf023d 0x3522214c63d002d 0x178c30f443f890e)))))) (q (q (q (q (q (w 0x163c31584288883 0x1147ae4463890e 0x11de13f883288eb 0x3992257c4730aa5) (w 0x2f02267c86314de 0x134612b8a811216 0x13443c4813d1f31 0x206c00b44db9f36)) (q (w 0x13f6687801689c3 0x18dc47d886d1891 0x3422280c2ef14ae 0x6c13e45058d3e) (w 0x9f62c2855b1602 0x2a8413e8e53105d 0x19d433b88dd01ee 0x64c7e08ce91162))) (q (q (w 0x63c29284bd031a 0x14146848e2b0292 0x36dc3448d4081ef 0x1c5438b8999152e) (w 0x18b400982b10786 0x9c4188d51082a 0x20e441a85251dde 0x20ec41083a90a0a)) (q (w 0x3424351814901ee 0x3de33a8954804f 0x1f5213ec4091afa 0x67446d44bd85fe) (w 0x6643d145098f76 0x6743e4450b8f4e 0x2ae2285c50b035e 0x79e0f281e703c6)))) (q (q (q (w 0xecc0b4813103f1 0x14ee7f188de8a1b 0x154e4628b9f1181 0x391a2adc3b11b5d) (w 0x367a2b5cbfb0c9e 0x298c00b4577857e 0x160602988248af3 0x5a24ec49d002d)) (q (w 0xb9400b42e185c2 0x165631b801685cb 0x5a2cdc639002d 0x164c00b45c18c76) (w 0x175e31086548b27 0x16622f1c9ed002d 0x18bc00b45998c42 0x186631980168bd7))) (q (q (w 0x5a179c62105e5 0x125c00b44938926 0x128e2518016892f 0x5a250c4a1002d) (w 0x188432942eb85d6 0x18b632580168c57 0x5a177c2ef002d 0x2bb400b42ed85da)) (q (w 0x165e31085968c5f 0x5a319cb23002d 0x2c5400b46359776 0x18e65fd80168c6f) (w 0x5a31dcbf7002d 0x23d400b463d9342 0x192e47d80168c93 0x2dda327c973002d))))) (q (q (q (q (w 0x15400b46518c42 0x194e3a7801680ab 0x5a32ac62116fd 0x31d400b465b90fa) (w 0x1a1e5d080168d03 0x5a34ccc53002d 0x188461846c598a2 0x1b9e5eb80168d97)) (q (w 0x5a254c6210951 0x338c00b46eb9892 0x1cbe6d380168e13 0x5a39acd6f002d) (w 0x36f400b473b9ae6 0x1d76310894e8e9f 0x5a3b2cb1d002d 0x17fc00b478393aa))) (q (q (w 0x1e5e71580168bff 0x5a3ccce2d002d 0x274400b47a798da 0x1f0670980168f7f) (w 0x5a3e5cb1f002d 0x37fc00b45b58b6a 0x1f3e6fe80168f9b 0x5a3eece11002d)) (q (w 0x38e400b47e19be6 0x1fae65280168fcf 0x5a2c5c58b002d 0x272400b48019ca6) (w 0x206e75c80169023 0x5a13cc279002d 0x188477b482f9c8e 0x20fe7bc8016906f)))) (q (q (q (w 0x5a428ceb3002d 0x295400b486196aa 0x21de61c801690d3 0x5a43ecfa1002d) (w 0xec00b488d94ae 0x22ae7bd80168077 0x5a463cd3d002d 0x2c4c00b45698ad2)) (q (w 0x237676f801691b3 0x5a470cbd1002d 0x188444748f59c4e 0x23ee3108d32911f) (w 0x129a482cb17002d 0x3bac00b44a78c42 0x24563108fc4920f 0x5a48dc6211849))) (q (q (w 0x18846d649239246 0x24ee5378016925b 0x5a181c303002d 0x30ec00b494999e6) (w 0x253e3108e249297 0x5a4aad00d002d 0x403c00b4335866a 0x259e3108b8c92b3)) (q (w 0x218a1adc35b002d 0x188433d48638c42 0x122631084888cf7 0x5a4b6ca4d002d) (w 0x7d400b46058c0a 0x25be813801683eb 0x5a4b9ce61002d 0x1884821427784ee))))))) (q (q (q (q (q (q (w 0x25fe7b1801692fb 0x5a4c2cb2b002d 0x1c7400b49a1979e 0x19a633480168e3b) (w 0x5a4d6cbd5002d 0x202400b49c79542 0x27263108d649013 0x5a4e8cae1002d)) (q (w 0x1c7c00b47738ee6 0x1b1e36380168e3f 0x5a310c6211fa9 0x2ccc00b45078a0e) (w 0xdbe1b7801693ab 0x5a4efcd83002d 0x75c00b49ed9cb6 0xe161c2801683af))) (q (q (w 0x5a280c501002d 0x15ac00b4027804e 0x15ae74887b0802f 0x333c0f882c904fd) (w 0x28563678257026e 0x36bc6ef859713a1 0x28545e186cf19aa 0x2ff449f4a1784ae)) (q (w 0x4ec62389169483 0x33f248bc13703e2 0x259c4e84a4d893a 0x15ba527c2570d9e) (w 0x56c57c8583192e 0xc5405b4583946a 0x2a408084c502ae 0xbbc37584a109c6)))) (q (q (q (w 0x2812054c0e31906 0x3e4c1e540b79a2a 0x2de48b80b71cca 0x306443180a70b05) (w 0x320c73289d11796 0x40648b800d01c6 0x293c494867b1499 0x245c05b831b0202)) (q (w 0x4e424f8c92816f 0x2484279892e8203 0x31340a1816a82af 0x5ae51e817a8287) (w 0x2d9a18ac4170c29 0x1a9c44a441788de 0x160e0d089f4898b 0x2d3a48bc19b186d))) (q (q (w 0x30da4face8509ea 0x60a51ec89f033e 0x65440e4a4f907a 0x1fdc35383cb113e) (w 0xff42648af494ab 0x22540c98c368993 0x163252ac7f714aa 0x7ca0eccb4b03b2)) (q (w 0x21cc74181f38cea 0x225416a82c71152 0x268c41e89110e52 0x228c08a810b09d6) (w 0xa94457818d1132 0x1ca444a42d5913e 0x2bc0a68ba3149e 0x1fc01b81d905aa))))) (q (q (q (q (w 0x63444c88a300f2 0x2ac502407994aa 0x36aa0ecca55029b 0x225444e83d902a6) (w 0x100c39486770972 0x4540858423107a 0x63444c88a303b2 0x1cc52a8457115e)) (q (w 0x2d2c769847a80e7 0x2264451845700e6 0x3b4a039ca55031a 0x2e8a0a9c47b0b12) (w 0x20f439442d5876a 0x1d416a88950847 0x228c08a810b12f6 0x1d652a818d1132))) (q (q (w 0x225439484471715 0x54c03a80af1746 0x228c03c807300ee 0x1d652a818d1132) (w 0x281203bc6771139 0xcb40858079813a 0x2264451807303b2 0x2d2a039ca55031a)) (q (w 0xb547c841538aca 0x76652a818d0102 0x764033898f177d 0x2740a98729112a) (w 0x2264451883d140a 0x42c08a807314aa 0x29540a68075031a 0x312c361816e80cf)))) (q (q (q (w 0x228c1b3836b1746 0x3fc52a818d1132 0xc3c1dc4073820e 0x4ac0c18f9100d2) (w 0x1a608380ff0bba 0x29403ac0a30b35 0x15945ad89f701ff 0x228c03487290d3e)) (q (w 0x41c52a818d1132 0x41e1fe889500ce 0x54e11e830f17cd 0x2812083c1071409) (w 0x41c5a5872900d2 0x29540c688991146 0x227a034c89500ce 0x1a401b8b4b04da))) (q (q (w 0x295444c88a3112a 0x316401a807280d3 0x1a60338a5500d2 0x20f4039c14d0219) (w 0x41e52a8069031a 0x57c0c1c47b0b19 0x157403b415f8162 0x2954457847b0b1a)) (q (w 0x7660c688a31132 0x22644518bed00ed 0x28141fc8a55115e 0x2254083872903b2) (w 0x19c52a803518b2 0x1e40b3410780d2 0x108c52a818d0ac6 0x76603380fb020e)))))) (q (q (q (q (q (w 0xdac625807902c9 0xb5607d8a55031a 0x3e4455381530101 0x1ca404e869f08f6) (w 0x2264451883d140a 0x76407d8a55031a 0x19c08382d5112a 0x2954034818d00e6)) (q (w 0x6340a6816480cf 0x9b444a406994aa 0x227c52a80691896 0x166c263865680d3) (w 0x5bc44e83670cfa 0x4cc0518c4b07b2 0x281444a80ab014a 0x63403484470e52))) (q (q (w 0x194035801914aa 0x111c523406980ce 0x1a8444a8729140a 0x1a652a818d00d2) (w 0x5bc43680ff1409 0x4145ad81cb0a2e 0x1a434f8b210b1a 0x228c036806b00ca)) (q (w 0x6c52a818d1132 0xc3c1b8406580ce 0x162403c810e80d3 0x2812036c18d00fa) (w 0xc5c184859b014a 0x1b413d8be716b6 0x19400c814f00d2 0x295435380670d3e)))) (q (q (q (w 0x2c4082818280db 0x8ba039c01b1642 0x6c590803700e2 0x5bc036816681f7) (w 0x228c590807301f6 0x6c52a818d1132 0x111c0c3406d80ce 0x63462588950e52)) (q (w 0x194033801914aa 0x111c527407380da 0x3fe0328a55031a 0x594077867d0075) (w 0x3f407c83d900de 0x1b407f8729112a 0x1eac44e8073031a 0x19c00d88a314aa))) (q (q (w 0x28c4cb40ef9132 0x131c324859b1a7e 0xb3403e84530806 0x63444c88a318b2) (w 0x132429140f994aa 0x228c7ee80f92042 0x63452a81651132 0x19400c8b5b0076)) (q (w 0x1cc44f881d0b06 0x1b407f8729112a 0x6c4518a550f56 0x196077889900ce) (w 0xdc01a8c5915e9 0x63444c88a300ca 0x3fc394889514aa 0xf62032c0ef00da))))) (q (q (q (q (w 0x63405781031746 0x31641ec40ef94aa 0x1940b7803500de 0x3fc394889501de) (w 0x634033806d00e6 0x1a9c51e406594aa 0x180a033c0650f5a 0x19603280670796)) (q (w 0xdc5a5815f0219 0x20740cc84c480cf 0x1b603287d10796 0x1f440368917113d) (w 0x2b0c008406580ca 0x2fac2304011912a 0x1943d68ffb0cce 0x1af42ae83cb103a))) (q (q (w 0x157401d406d941e 0x3be2ae8b9080e7 0x1c6455d8691078d 0x22746e1806d085a) (w 0x17c5df8065170a 0xae4239881d008a 0x22bc1e586a7112a 0x370a022c6a31152)) (q (w 0x3bc022406d8866 0x3e62c9827e808b 0x2b0c8238a37159d 0x1634275851d0dce) (w 0x125c488847b0806 0x35342198487093a 0x19dc596889d1b86 0x1143d681d301de)))) (q (q (q (w 0x1a8c34f88af1152 0x228c5ad8bbf0d4e 0x83c38040459132 0x3562077c2ad0b96) (w 0x6d47a840fd855e 0x3f4a07fcf671b52 0x40ba081c1fd04a2 0x67c0074105801a)) (q (w 0x3434425410790b6 0x53e0d9879a829b 0x12f40a78d8711a9 0x54e788882a829f) (w 0x57e40181951241 0x60e2c7863f0e9d 0x11bc04784b12071 0x27c3e7408f8e82))) (q (q (w 0x72e340834f111a 0x21ca0e9c8a30d8a 0x29c40208e8304ba 0x130c201843306b6) (w 0x1f2c2cd8405083a 0x274051881d09d2 0x45c50288010272 0x194455853f085a)) (q (w 0x76624e88a31132 0x2efc107c65303e1 0x228c0ec81d30c62 0x26b45c788a4845f) (w 0x15144578675114e 0x2264579889f08de 0x228c0ec83f709d6 0x22a41178511115a)))))))) (q (q (q (q (q (q (q (w 0x8c3528010845f 0x2e43e8817502f2 0x11343e78b9b1346 0x225c42088a10a72) (w 0x1d6436686e10e36 0x228c579889f0af6 0x151427580651132 0x8bc1e5881d03b2)) (q (w 0x460e98bbf041e 0x1e600880790f95 0x29cc43989d1177d 0x10b40f880e3103a) (w 0x226403280790c5e 0x2e4327840503a6 0x4659680110f96 0xbca03cc77117e1))) (q (q (w 0xe340b4830b0132 0x7661ea885a83a7 0x83e1fd85a51755 0x15f2117c7072029) (w 0x24fc3e28d750356 0x976571884a8357 0x83a136c1f119d5 0xa6c76d42ad8b46)) (q (w 0xf1216ac13718ae 0x285433d43098686 0x19ea185c3d7030e 0x33aa185c30b1b8e) (w 0x377c10e832d8b32 0x33446d7820e86b7 0x11da107c3ab06b6 0x83c16086e91b5e)))) (q (q (q (w 0x1662107c6a50756 0x24541ec435b942e 0xa6468c83b9812a 0x83c1ad8ceb0536) (w 0x95c196420f8616 0xfe42eb86708617 0x6f453a840d0d52 0x3ef40c28241058a)) (q (w 0x2f0c42b8c651b5e 0x7c409b8de11796 0xab46758a830b32 0xb16185820f053a) (w 0x19ec185c6cf1b71 0x3f7c42b435b8532 0xd6c7f0867b0d9e 0x87414d8299055a))) (q (q (w 0x8761078057058a 0x19ec431813b10ad 0x31ec367867a8533 0xec414c42c5826e) (w 0x364c1c487e28533 0xd6e670875d1b2e 0x6dc1ad84cb0cf5 0x63414c83bd187a)) (q (w 0xa661ca82c5030e 0x1b3c4e682d503d5 0x83c10e82990cf6 0x8241628bc283d7) (w 0x19ec12b89cd0996 0x83e009821d055a 0x239209cc139108d 0x4a10eca7f073e))))) (q (q (q (q (w 0x28241844299816e 0xb16134824e855b 0x353216ac50f17e5 0x854489435b8aba) (w 0x3a340538a208713 0x10041ff83fb12da 0x8041038f3d11ee 0x2e44f74201840a)) (q (w 0x4fc2ae8a22840b 0x81e694885a827f 0x25c21cfc1a111bd 0x29fc45843d596a6) (w 0x7340b3421d843a 0xf5e083874a839b 0x33ea1fdc6a31231 0x136448843ff8a6a))) (q (q (w 0x121c05c840509ba 0x10761d78a188803 0xf52211c8630075 0x111e32f86630c82) (w 0x11361fe84330ca1 0x268a201c2010805 0x80456d44538402 0x11861008afc88af)) (q (w 0x2d2a23bc2011389 0x80431c44b98402 0x2e100800a8987 0x2f7a262c2010f55) (w 0x8044fc44c98402 0x14461008c9289bb 0x365223dc20108f5 0x8046d845178402)))) (q (q (q (w 0x148e1008dc48a3b 0x372229cc2011b41 0x8043e745838402 0x168e1008dec8b13) (w 0x15ca2d2c201107d 0x8042b445738402 0x175e1008e8a8ad3 0x11f2301c2011641)) (q (w 0x804361447d8402 0x18e61008d928c63 0x2cba320c201120d 0x80474c46498402) (w 0x194e1008fe08ca3 0x2bd2139c20104e5 0x804104467d8402 0xb7e10082de8413))) (q (q (w 0x26b2340c2011f79 0x8042ec46c38402 0x1b161008a9c8bb3 0xa7a366c2011391) (w 0x8041c2429f8402 0x5e1008016870b 0x3ea080c2010201 0x80403340fb8402)) (q (w 0x416100810480cf 0x2bca0e5c2010395 0x31407a42018402 0x1b9e33a890c81eb) (w 0x1ba647380d10251 0x166a380c69d1211 0x4cc0b445a98b52 0x131c1c24707898a)))))) (q (q (q (q (q (w 0x18ec603874f0806 0x19dc48643858b26 0x18ee1c284c791d6 0x1652394c6731219) (w 0x171431f894917c2 0x1c3c3c58ec70cc2 0x13cc26987490e82 0x233448488ef0686)) (q (w 0xf74352869d0d46 0x1b9c47e859307c2 0x23f41ed863b11ce 0x22ca31dc7290dce) (w 0x364388474f8cf2 0x1f5c33b88eb0f96 0x1a7448484eb0a06 0x1d7648686a311de))) (q (q (w 0x9142eb84710f65 0x17bc1c98bc30c3e 0x18bc3e686350be6 0x1514262855f0b6a) (w 0xf7c1ee8d4d026a 0x23ac3a7849d07b6 0x24345c487fd0cee 0x1a94466869d0eba)) (q (w 0x72a122c6a311de 0x23ac2dac34f0bc6 0xf6c12287950cee 0x17e443c4245921a) (w 0x82c10a88b30786 0xf742d986790d1a 0x198433a88fd07c6 0x1d0438d89c10f16)))) (q (q (q (w 0x13cc26987490e8a 0xd0c339824511ce 0x233448488ef121a 0xf74352869d0d46) (w 0x18ec47c831b07c2 0x22cc33c890c848b 0x82c02089cd0baf 0x28344e084650b66)) (q (w 0xf8c1ef83dd0e8a 0x17e604289088bdf 0x2b22317c5c51611 0x27c231dc3e307ba) (w 0x1a7c477474f955e 0x1d7646688230342 0x283c34f897911dd 0xf7c1ee863b0ed2))) (q (q (w 0x1dc6122890110f2 0x19dc47587e70e21 0x1dc447c8593121a 0x1dc637388fd0e52) (w 0x3ed44e783951561 0x1dac38d86bf0e1e 0xf8c1ee8215173e 0xd0c12289010562)) (q (w 0x1714182899e8f37 0x82c10689490d5e 0x914480884d11e6 0x8d411c807e841b) (w 0x17143d98949170e 0x1854309846700c2 0xa443858041152e 0x2404158831b0e9e))))) (q (q (q (q (w 0x17f40c68593048a 0x21e43cd88f90af2 0xc7c2e88fd88c2b 0x1bec4d28a130ef2) (w 0x17f4378820d0c2a 0x92c1328579049e 0x1c002884d11e6 0x91448082b106ee)) (q (w 0x23f43cd88f90686 0x3b82002c39510f2 0x25245c387d7046e 0x19842e284eb01e6) (w 0xb642ca863f0cbe 0xc6c191831f0172 0x284c4cc818d0b26 0x171434a890c800f))) (q (q (w 0x1de4003820b1292 0x240437d89a51332 0x3cc3eb420d848a 0x100416c81130642) (w 0x18fc275882f0b2a 0x284c518865f0cc6 0x3ce0c685931332 0x119c030807f0f65)) (q (w 0x904079877b0c2e 0x36242de85c5048e 0x82c02081551292 0x14106828d051e) (w 0xd0c12289010562 0x24243cd88f90b26 0x160c688fd10f2 0x16f42e2824701e5)))) (q (q (q (w 0x1c10581551292 0xac400283c30e2a 0x164c1a182451202 0x21e4484879b11f2) (w 0x1a24486400591fa 0x914480865f0c26 0x391434140079212 0x25245c3820b03fa)) (q (w 0x266454b80070b8a 0x1c4c38a8717134a 0x23e42c980050792 0x1dc448483430f36) (w 0x240446682b10636 0x21e437388fd048a 0x1a8448440058e52 0xf742378d4509e6))) (q (q (w 0x23ba003c3e107be 0x240447380070d4e 0x130a003c005048a 0x23f447c85930ee6) (w 0x1cc457886750c76 0x127435388ef12f2 0x131c350890d0ce6 0x91448083df07ba)) (q (w 0x175c43c8005000e 0xf841ee8c88800b 0x4a41028822800f 0x159a030c0050dd2) (w 0x12741ad871b004e 0xd0c5cf88eb0ed6 0x243446689090cee 0xf6c1ee86a70d3e))))))) (q (q (q (q (q (q (w 0x2dc122890107c6 0x1b9c47e40f3800a 0x3ce47c80f3040b 0x3cc2cb827f0cf5) (w 0x159a079c005048a 0x23343ae8e4b063a 0xf6c4e686a10082 0x1cdc38d8823000a)) (q (w 0x91448083df12f2 0x2424102820b07ba 0x1cc45788b9f0b66 0x2dc07988ef12f2) (w 0x141f183df07ba 0x175c122890111f2 0x11cc03087b281e7 0x1d1c4bc845f11de))) (q (q (w 0x24041ef83dd141e 0x2742030c0f3048a 0x1ba44118711026e 0x10423287311462) (w 0x141ed83df139a 0x16cc10580f30bae 0xf741f180610ed2 0x19d433988fd11f2)) (q (w 0x3e42eb4061921a 0x1ca41028005048a 0x3e40e5400580c2 0x21dc38840618b26) (w 0x81400288970b26 0x836351890081e7 0xf1a120c69f1211 0x332c1ca82a5004e)))) (q (q (q (w 0x1f843c18ccf0ca2 0x22cc12b82eb12fe 0x2e7c3b5871b0cf2 0x81434f8909121a) (w 0xf6c1ee86a31202 0x225c04a88cd07c6 0x81607988f9000a 0x208c0e38b0f0e21)) (q (w 0x185c2398e010f66 0x1da44c08a0f0ef2 0xf7c1ee8b9f0b8e 0x233415888f907c6) (w 0x21e40028897012a 0x83407982050482 0x242405c8280840b 0x13d427981290fae))) (q (q (w 0x11bc3988d451462 0xf841ef83dd12f2 0xbac4738005112e 0x8144778005112e) (w 0x351427985f88253 0xf841ef83dd08de 0x239c094820511de 0x193438841299202)) (q (w 0x3cc0948005112e 0x394334864c81e7 0x4a600288970e22 0xf6c34e88f506e9) (w 0x3cc0028897012a 0x1f5c06d8aa2841b 0x23340d681b30ffa 0x9060028897012a))))) (q (q (q (q (w 0x9160038a452029 0x8342a282410e02 0x239c079820511de 0x1a74079420d8252) (w 0x9063048e6a81e7 0x9042fd8fa51b5d 0x233434b890c8483 0x13cc0028897012a)) (q (w 0x23e2122c007048a 0xcdc7b68e650bde 0x239c00381a1048a 0x23bc10688230252) (w 0x225c04a88cd040a 0x380443c4005800a 0x1c3a28a0d000a 0x4a447383df07ba))) (q (q (w 0x814477820d1046 0x140798908800b 0x1e6f0872e800b 0x2d7a002c005098d) (w 0x6e472a40f38082 0x1639480048253 0x816367832b1f39 0x179c1fb84350d0d)) (q (w 0x18f411d86a30d3e 0x31142c5415582aa 0x7ea122c593041b 0x1e7c20687350942) (w 0x34c41fb869f0986 0xc760aa83e50b26 0x164c18e83fd1a61 0xcae3518686863b)))) (q (q (q (w 0x91418e85f107fa 0x103425081ec87b7 0x5541f2869f0986 0xcaa0aac3db048a) (w 0x91418e85f107ee 0x4940bb415582aa 0x156c2b440498092 0xddc7d188ec824b)) (q (w 0x190c11842458262 0x197a18ec6630cc2 0xcae4cc8a13172a 0x24fa1edc55d0b19) (w 0x286a1eec6a70336 0x20dc43183df827a 0x39428843e18ce6 0x218c50d8de9093e))) (q (q (w 0x39614483e10ce6 0x286a1f1c47b0b19 0xf8407280131f26 0x39633988370cf6) (w 0x27c31085831469 0x20dc1c98bc312ce 0x19ec431843301ca 0xff635388e487c3)) (q (w 0x218c41b83df07c1 0x2b4c7a243df8ce6 0xf7e431883707be 0x243c4318ad303d9) (w 0xf861ef88370ce6 0x2572200cf0b11c9 0x10d610582150b86 0x10d2239c19907f9)))))) (q (q (q (q (q (w 0x14c4ed8a73080a 0x66c239893e886b 0x10d605f8435098f 0x10d43f78e210b05) (w 0x243c50d8a35093e 0x4c12580e5115e 0x10cc216883704ae 0x218c1f083df0be6)) (q (w 0x31ba072c6730cf6 0x218c50d849f0202 0x40633980e51076 0x4041efc0e31435) (w 0x39633980e51076 0x1043a58c7b0dd9 0x273426582268203 0x34045e18638844f))) (q (q (w 0x36021f0c2570996 0x7f481244358372 0x381401190288997 0x1c3c5cb869b064a) (w 0x20822adc0050dc2 0x142c3ea87b1032e 0x20947a387d8832f 0x233c0da87b48a17)) (q (w 0x1a6c44c456791e2 0x361449f458b904a 0x22ba2d9c677123a 0x19dc48e90371122) (w 0x6d43c68fd68ba3 0x15242a38b9c8baf 0x292c67f4547800a 0x1cd2095c0e10256)))) (q (q (q (w 0x14bc29945498b26 0x14c6029853108ca 0x20542b88cf50355 0x69c0d284008357) (w 0xf7c0c24401902a 0x14ce50c818d025a 0x14cc263c4c71075 0xf0c47244018802)) (q (w 0xa741ca86a5054a 0x363c12b838b12d6 0x198c10582d90026 0x1e2c07a83210ba2) (w 0x1d243a0871b0e1e 0x35f427c8233018a 0x28644948401123e 0xd24078831b1262))) (q (q (w 0x2b5450d43c392e2 0x20ec2ae812f0a7e 0x6cc0cc8815127e 0x8ca299c18d034a) (w 0x10b46be8465147e 0x319405085431276 0x25940c2897101da 0x4bc0208085106e)) (q (w 0xc6c4878e6f1c3a 0x20ea076c91f01e2 0x23940c680ed07ba 0x69c78540ed8a66) (w 0x14cc47280ed102a 0x20540978b2881db 0x127435388e5034a 0x6ec50d43dd898e))))) (q (q (q (q (w 0x69c0d9881511ca 0x39426383dd127e 0x1a7c1e140ed81da 0x24a443181bb82aa) (w 0x387447243c381da 0x24fc0d381b3102a 0x3b450c890f0786 0x20ec0dd85b28787)) (q (w 0x24a4200891f0786 0x3c4076893110c6 0x7d45d7846081db 0x18bc2ca40f1893a) (w 0x82c73285931292 0x2664190832305b2 0x1b0c64a41bb9426 0x138a1e1ca5d0806))) (q (q (w 0x297436183c30926 0x1624801834e8787 0x25bc0f643dd94ba 0xf0c01883dd1432) (w 0x26221e1ca5d0b26 0x18fc2ca43dd8172 0x13d42bf449385b2 0x12406382288a67)) (q (w 0x10408b83e08453 0x5d22d9c69b172e 0x237a2e8c3211472 0x8c22f7c9390d4e) (w 0xc161538231860a 0x73c7d98243021d 0x246a0e7c0ab0a1e 0x3ad22fcc3b304aa)))) (q (q (q (w 0x6542f74613827a 0x17be40788350c22 0x10a2308c5931cc9 0x3ad400685e3167e) (w 0x33f430984a30a86 0x15f2309c4a30c26 0x3dac30946159aee 0x18be06c85828c27)) (q (w 0x100a033c0fb00cd 0x131429f844d0932 0x276430a444d801a 0x32740c681b71272) (w 0x12663098a49164a 0x126624c86131f15 0x231230acd0b12bd 0x35dc30a89d10d0a))) (q (q (w 0x6140c581c30082 0x184c495800d16b2 0x339230aca6901aa 0x184c7c58c9d00b6) (w 0x1264431874d0c2a 0x38fc7c544998c26 0x277a24cc6130932 0x38c1e146158442)) (q (w 0x184e3098eca8c77 0x1a6a07ac21501e9 0x572321c3091306 0x1084559415d8b0a) (w 0x3647d981cf003e 0x73e18384e2803f 0x8a627f80050451 0x1ea2183c0d909c5))))))))) (q (q (q (q (q (q (q (q (w 0x140044585800a 0x19a600286b28013 0x29ea343c0050d69 0x143924695800a) (w 0x1ace00287028d2f 0x1aaa35ac0050e4d 0x1444246ab800a 0x1ba60028dbe8dcf)) (q (w 0x31a380c00516e1 0x1409040c7800a 0x1b4600286d08243 0x39f21e0c0050781) (w 0x1463b4703800a 0x1c5e0028da48e23 0x521f6c00507d9 0x144ca4015800a))) (q (q (w 0x52e002814a8e4b 0xba21cc0050871 0x14610402f800a 0x16002808e8e4f) (w 0x1dda047c2451209 0x5c47b847298c26 0x1674017415382a6 0x1d3e4c88d10805f)) (q (w 0x27d2209c1710825 0x80c2fc475d8336 0xdd604a83748bf3 0x7aa15ac4f50569) (w 0x3fdc41c41eb816e 0x127429f477195a2 0x143c0998d6c8ee7 0x1fbc2c487cb1436)))) (q (q (q (w 0x21b403a478d898e 0xec055816f039a 0x6843e288e5006e 0x145449f8d6d033e) (w 0x2bdc27184030a1e 0x6344878a1b0942 0x131c3f7871f1076 0xff23c6c0e50f1a)) (q (w 0x26c252479b833a 0x6c7e083db021a 0x1e6c3e286a708f6 0x243c25c818d0806) (w 0x286c0528166894b 0x3f040ce87c500e2 0x12fc353858d11ca 0x63425284bb1886))) (q (q (w 0x243c25c878d1076 0x196c2868a1880e3 0x90c31588711436 0x2f34087810d0626) (w 0x3f0434f80b10ac6 0x1a9c41d818d121e 0x1c6038890f0972 0x2c641d879b0f89)) (q (w 0x9cc1b885231431 0x19c0a88081047a 0x163408683110226 0x6c7e083db0d3e) (w 0x100c05886a708f6 0x243c25c883b031a 0x11cc3f7406780e2 0x29aa033c83b00ce))))) (q (q (q (q (w 0x45c3644071808e 0x16ac22140b19bde 0x544308895c82a3 0x2c47f6869d12e2) (w 0x239417583370fba 0x2c64658053012a 0x82c4ed824b1285 0x2c43df85ff0172)) (q (w 0x25aa058c8cb00a6 0x2c449f86a310fe 0x14c04a88e505d6 0x2a540f640b19196) (w 0x231a0a8c08f121e 0xd5c1b0887104ea 0x9c3f7808f02a2 0x23940b8890f0332))) (q (q (w 0x2c40094151812a 0x1046e386ec82cf 0x4dc50d431382ee 0x2b7c020900a88e7) (w 0xe5413d9009022e 0x95c1c58bcb000e 0x243c0b880b10026 0xcdc46582eb012a)) (q (w 0x11cc19a40079cca 0x1c41d8b190163 0x2412003c8cb0e5e 0xc4c41d425788e6) (w 0xf1438986d704ae 0x24141ca827b022e 0x25447282550f82 0xc4e1258ea084af)))) (q (q (q (w 0xcc20b3c37702cd 0x250a252c2eb12b2 0x59c17583310606 0x21c412b8e6482cf) (w 0xcdc003835906c6 0x20ea003c37702ce 0x286a058c0070162 0x1c41d80b101c2)) (q (w 0xe4c7898334800f 0x54441d82eb121e 0x54441d8473000e 0x3c9c6cd4007800e) (w 0x1fbc06280b1923e 0x292450d4151923e 0x3f20b3c95d02a2 0x2141ea40fd808e))) (q (q (w 0x15c4534874d0afe 0x62406a8a1a84af 0x59c12b8ca90082 0x54448f85ab08e2) (w 0x10bc1138a1882cf 0x3f4009831b0b56 0x62623881c111ca 0x117c0c48c271435)) (q (w 0x11c40a881670812 0xf745634189923e 0x15f40d5854514a6 0x29a412b8a310e9a) (w 0x11c402f81890e62 0x59c0db891f0812 0x147c6b1418982a2 0x95c3a6857d1cca)))))) (q (q (q (q (q (w 0x5fc6548a1b14d2 0x3f400981890082 0x59c0e081b711ca 0x54448f84710ae2) (w 0x20ec068888681fb 0xf5207ec91f01fa 0x4c4d7827f0d3a 0x1c9c3a685970cf6)) (q (w 0x1cdc5348257066a 0x1e8465480b9022e 0x254441d8f77110e 0x11c402f857110de) (w 0x239448f84090b56 0x17e07e88af012a 0xd941408a9503dd 0x14cc2bf87ef07aa))) (q (q (w 0x247c4878a690e9a 0x34b421741518ae2 0x4c020842d14a6 0x5446b58ca908be) (w 0x16ac23880070b2e 0x3f4457891f0812 0x2b9c0c5415180be 0x95c65480411432)) (q (w 0x247c23880b902a2 0x544042416780be 0x2c46cd80db07aa 0x3f4457805f02ce) (w 0x198202fc571123e 0xb9a058c3430c4e 0x15644de89f71022 0x45c08e853f1192)))) (q (q (q (w 0x18fc1b7858f0946 0xbb42c789e281fb 0x35c42bd415190ee 0x1c643a08a0709aa) (w 0xf9423b41678e26 0x164c3d3417f87e2 0x6ae1cf88348313 0x89e45881a1103d)) (q (w 0x95e41d81a111c9 0x7b2173c8dd03d9 0x5b412f42ed92fa 0x97c13c825882db) (w 0x7c417682e71e96 0x9660f683e707ca 0x97e12c8f4512a9 0x170c128823b0411))) (q (q (w 0x8ee1f282230b76 0x14c13cc46f03b9 0x1a7c35185e685cf 0xfc411d85bb03fe) (w 0x2b2c51181350ade 0x97c1f983f503e2 0x286c7a681ed04b2 0x19ac28780e88477)) (q (w 0x13d453c425994ba 0x123426c42ed8812 0x2da433488590196 0x7842c0804b00a2) (w 0x40e20f0c3e707d2 0x2164485852f0b0a 0xfa439e8b690d3e 0x244256430387ce))))) (q (q (q (q (w 0x344298892502f6 0x119421d83030e96 0x1af439181e11952 0x2462048747141e) (w 0x120c22a85c70eed 0xa1434f807d1216 0x16047d68c3d038e 0x273c14982a50082)) (q (w 0x1dac4c086bf0ef2 0x1f610a83f507e2 0x2da442c8677121d 0x20620bdc3e707d2) (w 0x96442a8e7b0122 0x17d403e85e902f6 0x5b44aa8a051cca 0x4c7a281f107ce))) (q (q (w 0x92c0f6823b0eb6 0xa4c0bd858080fb 0x854125807d0dfe 0x8ec3ad8955140a) (w 0x7c47a2816d0026 0xbe203ec1ed07ce 0x1024654858b01a2 0x2e416c89248123)) (q (w 0x24442a8a5d0852 0x1bfc51886bd141e 0x1d2c2c082930df6 0x281410a83e903e2) (w 0x2162048c85b0026 0x1f40488b691f46 0x5b44aa83e90496 0x3d140f881ed07ce)))) (q (q (q (w 0x2b2a03ec23b0eb6 0x46c0f64091827e 0x4fc367878e827f 0x8ca03ec07d03da) (w 0x1f209fc7e91e2a 0x5ee444816d801a 0x254435e8a070451 0x1f4a0f0c54b10de)) (q (w 0x8a64648f1916fa 0x2c9c11dcf6d0025 0xc0e27d86b285f3 0x131a1cfc0d910b5) (w 0x178c78643dd8ce6 0x20947888d511aa6 0x72a1eec19b07ba 0x299c04a8e1d03e2))) (q (q (w 0x63453387970efe 0x19dc70e880287cb 0xf942008a190f2e 0x1a8407283dd034e) (w 0xf74129891c87bb 0x47c3ef42538ae2 0xf96686885a87bb 0x31921f3cc8310b5)) (q (w 0xebc18543f19596 0x94c35389368617 0xfce4c3832284a7 0x23a428a80e50f2d) (w 0x3e1c0fb43f5899a 0x94c1fa801906d6 0xed41db88708803 0x36bc41b81ca885f))))))) (q (q (q (q (q (q (w 0x19cc0e54455812a 0xed41db842f1b5e 0x1152217c401012a 0x10bc1ec83670802) (w 0xfd40fc8253031a 0x144c6a1445f84a6 0x117c06c80ab0e0e 0x63412983f5085e)) (q (w 0x29408484e2885f 0xd40a18f910c62 0x3dd406c80ab0016 0x94c1fa83d906ce) (w 0x4262178401031a 0x36bc33f86a10e69 0xedc36287f519a6 0x100404a8109076a))) (q (q (w 0x13741dc87088213 0x7e20a1cdaf0b46 0xd9c0a180350a42 0x42476a86a1075e) (w 0x10040c6825307ea 0x9cc26e838a806b 0x10041fa81fb059a 0x2a084c253006a)) (q (w 0xb34200810917b2 0x253c01d4109806a 0x31340b280a30632 0x6c03785150e0e) (w 0x2bc06c8f87021e 0x3dd2037c36703f6 0x424037800b08aa 0x10040c6825307ea)))) (q (q (q (w 0x3bca037c035059a 0xb3403783af076a 0x24ca01ac401006a 0x1be3ab8cdf032a) (w 0x24da051c67702bd 0x50e3538109832a 0x50e0a180350291 0x354a0afccd91aa1)) (q (w 0x1e2c2d78db70306 0xc7c3858a251382 0x207c12a838b05b2 0x20c410a85c70cf2) (w 0x39477788391ac2 0x20d46b6815f0026 0x25403283370d4a 0x50c16683d906da))) (q (q (w 0x94c360806f031a 0x35420a1c6a7006a 0xeea0afc143075a 0x50c01a86a719b6) (w 0x19cc6b6415f82be 0x60e353803502cb 0x3a92166c1950291 0x57c01a82cd0d4e)) (q (w 0x162409e80b4859b 0x28c1cf871f0216 0xdac0a481950032 0x35b4037818d04a6) (w 0x1a9c01a82cd075a 0x1be0c1815f0286 0xd5475281951aa1 0x1f2051c6a7006a))))) (q (q (q (q (w 0x354c4c289a1027a 0x42403780a301ca 0xd635380350292 0x1be00681071049) (w 0x7fc55f80d903f5 0x63405783670147 0xd40378eff04a6 0x3641eb40af8d4e)) (q (w 0x2d6353803504a6 0xdac085823f07b1 0x4143008456820f 0x294083800b0072) (w 0x5a40b780b507ae 0xd477f8253031a 0x3bfc20e80af0d4e 0xf5a01cc6a7006a))) (q (q (w 0x15ca057ceff0266 0x7405781cd007a 0x2d41e68abf0216 0x3bfc129818d076e) (w 0x7601c86a7006a 0xe400e80af02d1 0x1a9c01a8eff031a 0x43421084e6803b)) (q (w 0x6342628513016a 0xd40378eff04a6 0x74211801d0d4e 0x7405583d6803b) (w 0xd43538eff04a6 0xd62508074803b 0xe60f881ef0e69 0xe201ecaab1e55)))) (q (q (q (w 0x272c3508657006a 0x7406e8a5d0e3e 0x1ac1ec403984a6 0xd408580a3062e) (w 0xd9c52e81fb012e 0x272c0c68a030072 0x394129801d01ba 0x1eec0da8934803b)) (q (w 0xf0c732403591b6 0x1ae25481848073 0x31c43d881a30ff5 0x1d6727893480df) (w 0x9ca04bc2271175 0x28e15082a3047a 0x7419380d90f19 0x2be12b893e8157))) (q (q (w 0x2ca40a481a51f05 0x6340c280dd023e 0x19fc0e540b5803a 0x2d44f0813903e2) (w 0x4e205ac18d14ce 0x41e05a849d0cfe 0x1dfc0d289770309 0x74425818d14ce)) (q (w 0x3b72084c18d14ce 0x2a8a099c55d0166 0x4240fd813301ba 0x2d41f48491020e) (w 0x2d60c68a67003a 0x41e097825d0d59 0x297416a81af190d 0x13341f488cf0f6a)))))) (q (q (q (q (q (w 0x7ec1b84109803a 0x125408780191a2a 0x11ec5f984bf1886 0x2aa40c6869f003a) (w 0xb5200cc0dd0a1e 0x642c6803b00d6 0x660c680dd0a1e 0x212a01dcc170025)) (q (w 0x1ae3a5800f033a 0x522087c1ab1271 0x34bc47141338326 0x50e06c84fc8273) (w 0x3c20afc2cb0025 0x20dc50c89650aba 0x74193850b031e 0x2d605a8a1882d3))) (q (q (w 0x3b4032416f82d2 0x53c3c884350cf2 0x5a40b784bd07a6 0x41c2c44169803a) (w 0x41e00e818d14ce 0xe408381431ee9 0x2d441b816901ba 0x28642ae81f48073)) (q (w 0x74266802711d2 0x2d60b4850f0072 0x25c33c80ab040d 0x7401c8837016a) (w 0x2be431782068073 0xc9c09a849d0ee6 0x2ae01c801d1a12 0x2d67d48677015d)))) (q (q (q (w 0x2ae072801d0156 0x3ee287866b01f5 0x4146a5825903f5 0x143c0c6803701f6) (w 0x19ac0fd40378156 0x6341d880370a42 0xde055850f0072 0x73a07dc5df1049)) (q (w 0x3ec0fd80d905c6 0xe400e818d006e 0x180a01bc0ab0a1e 0x163408680ad0036) (w 0x11ec05280a70136 0x63406c8a8b09c6 0x13344748039003a 0xfec41940ad8a1e))) (q (q (w 0x23a405681f91436 0xdc055850f099a 0x23a405681f6806f 0x2ac28784cd006e) (w 0x149400f806a806f 0x740c6850f006e 0x19cc250401f8156 0xa5c02e403789c6)) (q (w 0x58c2108b4702ba 0x137c1c9858d0c06 0x38c41c680370142 0x47c26380390262) (w 0x65c055850b031a 0x1ae00e801f031e 0xd6c03584cf14b5 0xe471880370142))))) (q (q (q (q (w 0x47c00e818f098e 0x212a01bc0ab003e 0x166a035c74b0332 0x2f64816809b01ca) (w 0xdc23085650132 0x47c03580390262 0x2ac0c7850b0d3e 0x7e00e801f032e)) (q (w 0x7e40d78be91bcd 0x3c02d81fb03ee 0x320c42580b70212 0x740c68039003e) (w 0xe480b8018801f 0x1cc3b94019803e 0xf7c33b80e518fa 0x645c08cb9025a))) (q (q (w 0x320c00e884b001e 0x3e01c801f031a 0x3741f3874f0309 0x7c00e818d029e) (w 0x53200cc00f0072 0x2a9425e83e50366 0xe400f800f0032 0x3d32007c18d003a)) (q (w 0xfc466540199906 0xf7c0968019003b 0x17740dc8c8300fa 0x20dc0e58f748033) (w 0x6e4686801f83e2 0x10c200cc019086a 0x4a004c0090e56 0x33540094037857e)))) (q (q (q (w 0x16e12880128073 0x118a035cd010025 0x85473d832505b2 0x26e1f68b4880e7) (w 0x14b425a868d1f3d 0x6ec3a840ab86a6 0x2de2d98012815b 0x15a206cc3e10025)) (q (w 0x11aa07dc1250766 0x2c426a41058b66 0x2c64cc8a131462 0x4a07cc0f90025) (w 0x121c4d441078daa 0x300c39c86b28213 0x4960d98852821b 0x4b604a82bb0995))) (q (q (w 0x1b520a6c3691d75 0x40a0aec5b31306 0x78c1494103857e 0x1d4480a416983ca) (w 0x60e15e84ca82df 0x1a6a0cec0d1177d 0x1a1c3b041a39902 0x117438441af8b22)) (q (w 0x306c20685930786 0x164c1108f6d1e96 0x3441e18910836b 0x164c72441cd8172) (w 0x89e11987d4839f 0x8f623485550af9 0x1adc128c7170871 0x1e2129c23d0696)))))))) (q (q (q (q (q (q (w 0x13fc80a868b0e02 0xa4a03cc7590f26 0x1bbc35582190052 0xaac58d80cf0192) (w 0x1c9457f8d6702ee 0x1e438d86bf0dc2 0xc6c0da801318be 0x211445e85ab02e2)) (q (w 0x1e6465860f1192 0x67429681bb02dd 0x232c03c88930652 0x28641c289111f02) (w 0x22ec46488b5106e 0x10b439b8cc080f3 0x317c15889d30e22 0x11bc42288bd02e2))) (q (q (w 0x734056887a82df 0x18444983291222 0x11bc0b78013039e 0x232445d8079118a) (w 0x20dc2c98a19116a 0x33c08484c280c3 0x164c08b81210c66 0x2fc425b901480f3)) (q (w 0x11a44cc874d0d2e 0x2d4436d86d708da 0x1b8c3b7807902ee 0xcdc1a682f91636) (w 0xaac27980530b56 0x174c1804109854e 0x1c5432384111332 0x1db43c286af0806)))) (q (q (q (w 0x1e431983c5144e 0x164c2d5811706fa 0x1e633c886f0f2e 0x198433182310789) (w 0x1b5c23689990e26 0x1e40bb8b510db6 0x21bc15582a70212 0x13cc20f86790702)) (q (w 0x3cb40da801300a6 0x301c30780610b56 0x1e5c1c289110b26 0x2e5a03cc8371432) (w 0x1c5436d830906fa 0x2efc084c3430376 0x244403c819d1e5a 0x20dc50c8797070a))) (q (q (w 0x18675286a900c2 0x351a03cc0d10161 0x2c6351806180c2 0x156442783ff0985) (w 0x21dc48c41218b26 0x244058816f8b26 0x20dc0b88a1900c2 0x125c38e81888163)) (q (w 0x1c520c4c5930c66 0x1fc20dac3090376 0x30ac2c683a109d6 0x1ebc23d81b5043a) (w 0x2314449832906be 0xd0c0da41cd9192 0x6d6796821d177e 0x3cb40da81090089))))) (q (q (q (q (w 0x121c2518121039a 0x6740c486a30986 0x2c42c981cb1222 0x5c450c8091106e) (w 0x2ba030cd4700c2 0x1840b880970cf2 0x157432d83fa812f 0x64c04b80910292)) (q (w 0x20dc50c817100c2 0x405473b40619a8e 0x16742cf8b6c812f 0x1ad427d84388163) (w 0x1c42084c23d09fe 0x7c41a741218562 0x3340bc419d83de 0x6d62c48910819b))) (q (q (w 0x7360f1868310c9 0x175a0e7c06112c9 0x17c3e242318572 0x110c351893e84af) (w 0x286a12ec97104b3 0x2054354855d0cb6 0x286441b81cf04ba 0x6d208ec8cb023a)) (q (w 0xd0c56c80b901a2 0x26e20dac971177e 0x4740da4273941a 0x2864465837f06fa) (w 0x187208ec837022e 0xb847c441b588f2 0x9ac1bc85d0852f 0xae632683fa8543)))) (q (q (q (w 0x163c2fd887700f9 0x10245388b9f085a 0x1b6c57882b91222 0x286a15dc96502ee) (w 0xafe5cf858f10ee 0x2cc405c82970fdd 0xafc3b586e102ea 0xae477989110812)) (q (w 0x1047bb8e7f1d0e 0x251c00986a90576 0x25c44b2825912d6 0x5c43cb88cb12ba) (w 0x286408e8837039e 0xae6068826684b3 0x2d84275854503e9 0x34144ab41f59a0a))) (q (q (w 0x1fca15dc4f304ce 0x15ec1aa87590e36 0x10cc45585450ac2 0x13ac2878453127e) (w 0x2fc48887ef0f96 0xd0c15080b901a2 0x232c4b8890f115e 0x47450c82591cca)) (q (w 0x966546811d906e 0x211a150c49d18dd 0x110c75242bf8c9a 0x161440c42cb9192) (w 0x2a5c26b85531732 0x1b6c36e8a3115e2 0xb3646085c7117a 0x128c38180fd0b35)))))) (q (q (q (q (q (w 0x3bcc17081010106 0x1047a08e871cfe 0x3ad41668179169a 0x5c43cb85270d46) (w 0x19d446088c9108a 0x230c15f89111b32 0x10b4518815881fb 0x4c6b38ffd0db6)) (q (w 0x24446cc88c101fa 0x211a07ec117057e 0x3012080c8c102a2 0x283c232802b0d2a) (w 0x1dac3b487870dc2 0x1a8c75a85c70202 0x366446088450a4e 0x220a8c2bf1222))) (q (q (w 0x32a4232843b0056 0x2e40b981508013 0x19d446482cb01fa 0x3f622188c88057) (w 0x37c10e901f04d5 0x2ebc2c1855d0172 0x127407e8ea501e2 0x96401588c30f2e)) (q (w 0x3f60e78837023a 0x5d435182cd1d69 0x4020a8cd990cea 0x3df2080c6db15e2) (w 0x3d0400982971cfe 0x5dc33380411616 0x54405c8df50202 0x3f44888d990596)))) (q (q (q (w 0x73c46488c30056 0x5c412c8837023a 0x2606780088057 0xae08e86790055) (w 0x12d200fc143003d 0x7c5e982290d1a 0x151444988c91176 0x2604351855281fb)) (q (w 0x193c18484050e26 0x3f42ae8201043a 0x73c0e587730b1e 0x22d441b8259023a) (w 0x45c01588931192 0x339c34682ac81fb 0x22ec7c081018a5a 0x1d220a8c9111192))) (q (q (w 0x121c6cc84d90742 0x566068855d0a7e 0x85c25686e90e7d 0x1d245128e051b32) (w 0xc2408c80150e26 0x5440ac821d0ff2 0x45c07e891101a2 0x20dc12c8527023a)) (q (w 0x73c46088c9108a 0x5601583291126 0x844358808310f9 0x3ec42e883a3074e) (w 0x22f445a811d04d6 0xca444988c1108a 0x73c0158837002a 0x22ac2b087f88107))))) (q (q (q (q (w 0x114c45d84331712 0x1f2c3e984eb0a1e 0x1e5404180b9017e 0x47441b81cf0396) (w 0xca444988b504b2 0x1a8c77440838056 0x9ac36d868d1332 0x24440a880d1172e)) (q (w 0x224c19480150106 0x19e40e7802b023a 0x86c26e4015823a 0xae198833305c2) (w 0x2daa00ac0151a8d 0x1692041c4f307da 0x14f207ec49d15ee 0x13ac24383db1f76))) (q (q (w 0x4662ae84d709b2 0x47600a81a1126d 0x157432d83fb12c9 0x4740488837004e) (w 0x5600a81711432 0x1de43bd8005189d 0x546a3409189e6 0xcfc15b83c8802b)) (q (w 0x13e02780cc823b 0x1d643708ba702f1 0x52066c74d14d2 0xdbc48c4151810a) (w 0x1a944b281598b26 0x1a8450c88370f2e 0x5ce3ce86c282e3 0x100a0bfc3eb02fd)))) (q (q (q (w 0x73e2c98189180e 0x2f4a100c26712d1 0x3ad47979035003e 0x2140b880951fe6) (w 0x10b46be8416803f 0x244404283d5174a 0x3444b5811702e2 0x19fc50c801f1222)) (q (w 0x25449b8bbf0cf2 0x2ee461f8768803f 0x2f4c20284530b5a 0x2fc3e584e91f1a) (w 0x214797849d0172 0x85e3a681f48423 0x363c10881750dae 0xfac2c78ff31d6a))) (q (q (w 0x2140b880950396 0x2ffc25986e68453 0x11bc20484071a0a 0x5c44ad894d012e) (w 0x21415d89110bd2 0x255a12cc1711222 0x28343a682590402 0x1b6c36e86d71462)) (w 0x8a448880d1172e 0x24dc50c808502e2 0x403 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,68623768606604394096035635098511138850),(3,102816619135090),(4,3724368744993824620562818228358145883599159310),(5,98967590600851),(7,1761313),(8,986406528108871734),(9,1425454),(10,136352328269855),(11,9150643533480057020530),(12,118208171581585),(14,8080516170884261822615),(15,594278925824161865605681766427),(16,70427603630808318149271692),(19,864778000343646241),(21,6789226074075735179378),(23,4132543599405718667321),(24,129207784546474),(25,1013428126544494616),(26,8486511185785705512993),(27,132503030833198),(28,873804443132731438),(29,1085460979356147758),(30,747788327764030722479936454703),(33,69823841746828046554751146),(34,123707273224246),(36,1288079523354763275),(39,1288059732145463303),(42,69520134538887693346340978),(45,102815948431406),(47,7895764966532840685585),(48,9150643533478849101855),(49,43221496398194943306489878),(50,12214255649),(51,8301953654364767748129),(52,9150449855604658192552),(53,842268248410013742),(54,8670960626971792859293),(55,7084252369418885275673),(56,29319698112940385641955345),(57,886458763679773548573985464342),(58,8486511185786645037089),(59,119858982264886),(60,1042382087327481035551121268767),(62,1400978),(65,164715609178002527208293928088532060200986),(66,2039994),(67,1080966727188471920),(68,127005874454574),(71,842273747042017394),(72,7484508759695528735564745124012066),(73,282277532887434866873424109578),(74,1581239),(75,106394622792065170369339424),(77,18943588268311194510422007630669299744),(81,833264898855452814),(84,7932942212246935855218),(85,309521583406453126157295681561),(86,106696226521751309313826838),(87,1008911880251473953),(88,202317723639905),(90,1008926176184614945),(91,708172733762614003680923615263),(93,1080966171660525626),(99,14351814606019314769930),(102,106695673542748769691623438),(108,1058448727105191982),(114,1761395),(117,15705260215),(118,68173412179993),(119,4169428075403597389838),(120,71032693928104962286960754),(121,986376289995956239),(122,93696215596118192817561625),(123,128658296512614),(124,8855495628299160141870),(125,68613440133636077340803186),(126,581901340000777810078346690674),(127,8265123235306245586977),(128,2535600811265664009480567834206240),(129,8892366574258851537069),(130,708172733762614003679984082966),(131,96722736381093845670412320),(132,123323420671536547930841120),(134,56826809262115181792102282274938617926),(135,8855446067260836151329),(136,1400676114867347478),(140,6937411096405271666903026296733718),(141,1597626),(142,11806425149669825126432),(143,123709487775768),(144,8782563163055595568294474950107150),(145,963870386419859479),(146,864744460876259353),(147,4169432573505733533710),(148,788217356501598353),(149,824254399992012947),(150,1058472369222705325),(153,85766269313055),(156,9150449838560012861473),(159,846823530906563873359207784503),(161,1035946122064060530),(163,118209782145088),(164,1277980),(165,3166841946426044148029137236295895989476368410),(166,75263602079690012673384598),(167,1008911880117485601),(168,12886425631),(169,1008893188419813409),(170,1058472921126355058),(171,9150593986729276547159),(172,74962256311735310140063858),(174,4766829299326549916224033975959583),(175,132503030603822),(178,1008893188419510305),(179,794823699591872109683300106262),(180,166029410197518),(181,16624574865262352122691598),(182,1597611),(183,72544220187044317438074994),(184,15503728826),(185,614089292400855663495697940594),(189,968374537145376934),(191,136355549864131),(192,85222285762590),(193,8671005642625088069777),(196,71032915284526946693070962),(199,864778000343957537),(200,15704719384),(203,864778000075456545),(206,986406528914440306),(209,26296202859673312393682958),(212,1008911880117420065),(213,8855301933377975492641),(215,34458297014635613919461382),(218,34155991763765507513384977),(221,127247965455200005283831830),(228,12618009843415447429145),(229,8338914727845095194738),(230,11142914320168420458531),(231,4888642616122063358376200356937842),(233,544750443698991235197847158899),(234,106390084357094681826557981),(235,121510330515570),(236,67706930236360894014677025),(237,279803768724034196522601160718),(238,66196436693305051794628622),(240,8701453330775956303810168661205015),(243,247723820377620494),(245,614088081851501869255638278190),(246,13020520594),(247,13020586130),(248,1859730),(249,309519165554813896897805541390),(250,871575984278505327178862567456),(251,13020504210),(252,13020536978),(253,13020602514),(256,2676409326470879306722266499379727528032985114),(258,71032730817071915745009831),(259,1008911880251654177),(260,98967590600871),(262,8671010170416856907890),(263,69823362131476081516896302),(264,175867883704909404717596262188080232708635126248235031),(265,10551785333982039891993),(267,1020128788992750960166757474336),(268,10847144912192706764806),(270,105565599793213),(273,1040455772025569454),(274,16926990828142991851642902),(275,846809020918896792027456340023),(278,86743637538542289527496718),(279,11474419802734741610528),(280,4169401060404111015953),(281,12618117929805699014681),(285,127005942538286),(286,1585335794821341216),(288,72846451511323793389117610),(290,12550643867),(291,136355549880457),(292,8892371075658583056529),(295,10994736881380184383498),(296,1010265462141132823406598946841),(297,479138343840596636246881671159805177495577),(299,7895855050070663372832),(301,128654538801323),(302,1117025214175567996),(303,127005875331218),(307,12618117938603604238358),(310,127007955665042),(312,66196436950019579624816654),(313,15680241426042370842698),(315,842273747243212914),(316,66196436765371991681392654),(318,128658296201287),(319,1080993118353318063),(320,1121496924475826326),(322,15906078861),(323,8892389092256384262289),(325,3288653839),(330,4868347815328519985966473950912544),(331,824258247879999602),(332,118210050646062),(335,8671005648673207345294),(336,1035948325248090226),(342,299610809352780439751368302624),(346,3800466176179932749849),(348,103367622153040725920899103),(354,10994750418568285085706),(366,11289920815357093109778),(367,72844680538322124993282214),(370,102816485367922),(371,66196436765371992688033823),(372,1085496716369961130),(373,102816619585650),(374,31133418915257762749554702),(375,102816350888050),(376,837769598330101906),(377,819754100241612915),(378,12322825909438941159438),(383,1008889883777048600),(385,117270269065098162682298440),(386,19442231328228242143259605249863049250),(387,972895731106128019),(388,11806461178467179749408),(389,8670839012187721556125),(390,594280740356571452454466150447),(392,7969808679346279465096),(393,6308998163284021731350),(394,61146921975065661993044060364001869858),(398,511804786755282129721090455014657052999714),(403,1008911880251703329),(405,127243907144476693860114454),(406,1053969320760361075),(407,102816686727334),(410,842273745968218226),(414,123617129618052973334986786),(419,1085494518957351078),(423,1017933926738837618),(426,12483526684),(429,1013430326775996573),(430,8523238035801190350995),(439,1117016967099867250),(441,5030631862445970836595770831593519),(442,1116999372498002066),(451,39881505067943283270760265088156033046),(452,299615645461891783583664103471),(459,6774587281134563412350251209130054),(460,4868347812305910135883642096189487),(461,103371643899066700337438802),(462,8855256894083166822423),(480,1012721393541430119660534341646),(481,1058472920454709362),(485,12215115830),(488,31131906138136776894832662),(489,1008911879848984609),(490,1117015867252506713),(493,8302021240248908120221),(494,118207701319704),(495,118208171532412),(497,68010194893609404044935313),(503,8264961083723387428887),(505,1364621477110136854),(509,129207717347474),(510,15100510272),(513,116561924391106),(515,436896997509955606),(517,1035946125889364121),(518,14362935495),(519,15436677319),(521,8301854571868054609943),(522,842269348190101534),(524,36572404390318332344320032),(527,1523813),(531,986375740105891982),(532,124258908258418),(533,1035919732711039073),(539,15705145547),(543,1364706691409035286),(544,8892393607402762928297),(545,126456119107681),(547,931005871208527255603281461304),(550,581898015048859899945064489075),(551,86871082655759),(552,66498484158208914712928410),(556,72542633375177580191539238),(557,1080969473349263407),(570,12322934004626560901137),(573,1013426478418247825),(574,1085484072456175761),(575,1116976280270217303),(580,10201489432),(581,284755528844462396549617623062),(583,12470512453668838203410),(585,124252666609715),(587,120410819158130),(588,1080951332012187760),(589,1117019166056308833),(590,120410953375858),(593,120410684416114),(594,846779546632380530),(595,8634062632472544428147),(599,4169428079252425007121),(602,4464548965583463874585),(604,1013429226861772953),(606,1008911879848075288),(609,9150643533480191475826),(612,1121515617918664857),(613,8671005642625155195053),(616,9150643509288452178040),(621,136351992635512),(622,98968060395688),(624,842266599142613106),(638,1035946121862733938),(639,1585333595798052896),(640,1117016964952383602),(642,1121501870935998497),(643,1121522765482598514),(644,8486367044206531452959),(648,8523382168583801094294),(651,869293696008708238),(653,9150296712868308394014),(654,842273747646120104),(657,6899906535768945041562),(660,31435871731103500308176927),(662,37783396393906147640672288),(665,12986944724889504055321),(667,123705662242846),(668,7121294495597609738408),(669,886437612163876186140134916160),(675,2515308503280075556285756197109812),(676,9150643533478043730034),(679,123159933321309),(680,4665404862538723675837768451358734),(685,71946777681972486200700469567958466566),(691,1008913531800780833),(693,9150449851753615007760),(694,8855256894083166642233),(698,36573843403009611417452576),(699,1085496714558021798),(700,1062978720179241074),(708,986406526230118514),(712,194621209395299),(713,129208120270962),(714,134155586650226),(715,15436898419),(716,15705333875),(720,8265006121922577219617),(721,98967590625448),(723,36574175471427285001044000),(724,9150580471538992431218),(730,8338914727845632065650),(734,9150666051479267647654),(735,8560329705973257412745),(736,1099002567986659442),(743,13208413748962376736809),(746,297137347494716231541116469282),(748,9187564043223227007144),(753,106665178718322),(754,888878731603387024313852297264),(757,134705409581170),(758,96718677764131256539545629),(759,1080950782457413665),(763,1080993118353334442),(764,8670811987840976789619),(767,842274297670320242),(770,8523287577596651708530),(771,1085496717511073962),(773,9150593972440189042721),(774,131957301805228),(776,15504007282),(777,16107331696),(778,8523220017003560591474),(780,124808731189362),(782,34155991687204313848086545),(784,950359589014364275),(790,136905641074802),(793,1017933926604423282),(794,1117016966630621298),(795,842273746773524594),(796,810744151738220686),(797,8671010164365583343730),(798,1058473471284658290),(800,8043744285425212391538),(801,299607786041985620508739362830),(804,65893357062023359596052636),(805,124259109585010),(808,8080516178031825715357),(809,6973711529761297465501),(810,8670983144970533838963),(818,9150296712869919252510),(820,1823976541990764550),(822,15772180650),(823,1121524412870746278),(829,1917043),(830,547231159739103878495264227476),(832,1085466478256726191),(833,11142342363015744405542),(835,1841990940500246534),(844,1121520564580032626),(845,10551929453568162258958),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(858,1837523629186318408),(859,15089887040847405711394),(860,3837386685927330725902),(861,34156139337718097458356256),(862,3514655),(863,3547439),(864,869298093518168209),(865,8671010165468115255410),(867,8523220017003292156018),(868,19647110820264355939172366),(869,134705007009907),(870,1013429226190348403),(872,34456525915544701768908806),(873,3416349),(875,3383583),(879,9150593972441799458873),(880,3547423),(882,14647165183078376472610),(885,846779544618819698),(887,3186983),(888,3186987),(891,3350827),(892,10551974489564368805902),(894,3481903),(896,14942425704640249831496),(903,3547447),(904,8782530966035846037480816169443342),(907,15052993577442018426905),(909,3547457),(910,1058472916428152946),(912,1008911880251637793),(914,1072086299564922611997169942559),(916,1966192),(919,9150602976892477169778),(921,96718234826095207838384153),(922,1117016964482875506),(925,8671014676764995158130),(928,3383639),(929,864776896872423488),(931,3514711),(933,10604396574),(935,864793943195000865),(938,34156139337732941200875552),(941,15436234854),(942,3579060207450853728281),(945,869297544366366874),(946,1099002566443196530),(947,1400676665629884454),(952,41210611604507597074156980532410581022),(953,990912328974418034),(955,16107323504),(958,299615645646426766220542205984),(960,1080963972637270070),(961,846779546565165170),(964,16644194424),(967,1917074),(970,15705358563),(971,16644595826),(972,1098993770350174322),(987,8486322008206566809616),(990,15704653840),(992,8670816494190054449266),(997,986407080079573106),(1005,963870386016215063),(1006,1017916332539568242),(1008,8670956105778502721650),(1011,1017933924859535474),(1013,134150553231474),(1023,13023964330318157512736),(1024,990912327095312498),(1028,4685796232327918672648607372558450),(1030,765690009562390577),(1037,968374537346556018),(1051,1523827),(1057,6715335506192098607158),(1059,12483444794),(1061,12886097984),(1064,72544220132991775053922418),(1067,71031476294353117611524250),(1068,14630928474),(1069,15033581664),(1070,1053945129088696474),(1071,1053962721878499375),(1072,74961555222844126186856562),(1073,1785971),(1075,13208337187767973240879),(1076,8486344547653704138866),(1077,63475173277808086433841299),(1078,136355885252797),(1080,98967590600828),(1082,4169450606599229603872),(1083,1017933924591100018),(1085,12987052816778589241376),(1086,136352462159986),(1088,36574286156395326617550880),(1089,34155991763780352531103776),(1093,824246703410593939),(1095,120960373203059),(1101,69518842685763405895426071),(1115,8265105217604838694970),(1116,96768432914478),(1119,968379483269816384),(1132,1042382087290659613793833115686),(1134,107214867447922),(1136,8633950027639795433586),(1146,990912325216264306),(1149,123709421101171),(1151,4422040710329475402731867395538966),(1153,1085494515534741673),(1154,842273747041992818),(1160,1753174),(1164,131957167505554),(1165,6936818044912748806259),(1166,14630977560),(1169,16376160370),(1172,1917146),(1174,69823362077433436214272115),(1179,1835104),(1181,1058472920119394418),(1188,1058473471284396146),(1189,846779546565034098),(1193,873792346625613975),(1194,842273747109036146),(1196,846779546565009522),(1200,8892204438073652748433),(1201,1085496717980688557),(1202,1917114),(1203,6899902032168378056819),(1207,1017931725836279922),(1209,1098998718152204402),(1210,13429788191944845393964),(1215,8670811988390866919538),(1216,3383655),(1218,869297544567668850),(1221,9150621011627119288416),(1222,19647258394225192691089440),(1223,7121285486749087408273),(1225,2941215),(1228,3449209),(1229,299615645461891771489036132384),(1230,299616552525263421529146122272),(1232,869297544567799922),(1234,3383599),(1235,3088671),(1236,26599578134303431016497166),(1237,36574175471427282584993817),(1240,113643491678320666228826199),(1241,34154552733070276633559054),(1242,12885844032),(1243,14161338519),(1244,12322934004627232448586),(1245,36573843430029008950460454),(1247,11437445227251558137903),(1248,3481959),(1249,4464580488031405129753),(1251,8670956108524597166144),(1254,1058448728514674830),(1255,11142297321521979711530),(1256,8670843515787281645682),(1258,8338910223695779127410),(1259,11806425149669892284448),(1261,14206428078128464511811598),(1262,869290946021449873),(1266,886440030384621484789832400926),(1267,990912328638914707),(1268,1288055334031802390),(1269,1020099166546597742856454406176),(1270,1058472920387731570),(1272,11437526296992653131814),(1273,12322934004627232448526),(1275,136355885252793),(1277,36574175493949131160223792),(1278,13023865240132715405329),(1279,1044962122311065646),(1280,19647258394216945615552526),(1282,12215009334),(1283,3514721),(1285,1445708812874547232),(1286,3481935),(1287,3514703),(1288,6309146801864008130574),(1289,3449143),(1292,1786042),(1293,1196156),(1294,2951812335760220307470),(1295,1445681871819423758),(1298,3383607),(1299,36574286084320138514333728),(1300,2629943),(1301,19647073926779507122053142),(1302,2810167),(1303,26297162157928485549760526),(1304,3449175),(1305,2810143),(1307,3088727),(1309,13577312604388730609711),(1312,1117015863091757145),(1313,9150593984536427307062),(1316,842261101920067731),(1318,1053962723757604978),(1320,1589806406616612896),(1321,986391133402873998),(1330,19647258394225192422604814),(1331,986406526632845459),(1332,3383631),(1333,3579064711052293046286),(1334,106394622413788640529014816),(1339,34155733468816078933450784),(1340,26599578080260235488075790),(1346,13208413754460270542886),(1347,19647110820264355939139598),(1351,14508844000472858901004302),(1352,123617277192009961460531234),(1353,66498041368780108440174737),(1355,3481969),(1356,1914091971019407408),(1357,15705047104),(1359,11806208971939372072977),(1362,968376734893449369),(1363,1116998273120780461),(1370,1544801199621603384),(1371,102816753819802),(1374,13872496542762679066649),(1376,19647258394225192691040270),(1377,1116998272919207993),(1378,1058452027854921882),(1379,990912328639144095),(1380,13208332681418425950255),(1382,96718529974000387191210001),(1384,9150449851754554531870),(1386,950347492976992403),(1387,279794095952431733781381193750),(1390,990912328639144083),(1396,8486213926217247629345),(1397,31131869213123432084135958),(1399,13577366650333239574576),(1400,3449191),(1404,120410617782426),(1405,1013410532143874201),(1410,1013431422864801934),(1411,31435871654542306642878486),(1414,1035928531555958934),(1416,87971601793039),(1420,124806851977367),(1426,1013412731167121555),(1430,15704965174),(1435,106394622693016218626695200),(1437,11806479192865420607517),(1438,986391685037965471),(1440,71032767710572707816292511),(1442,34155733486842573278617614),(1444,29319698144468883111936022),(1449,1008923972597653593),(1451,1013413832088191132),(1453,12214755382),(1456,1585329197751697440),(1460,986403780672577695),(1462,1657386792527921249),(1463,1085494518957400233),(1465,118211593429015),(1466,9664847919),(1468,129204025581643),(1474,12214558774),(1475,8560329705972183711912),(1476,4612122915974116999197),(1479,309521583996816496009782427728),(1480,14631223350),(1481,8486331036855090659496),(1483,10551929453568162258970),(1487,13208413754460270772294),(1490,542278793642921171429886263318),(1492,116010826260627),(1498,29319845722928921377816598),(1499,8080547705979137163423),(1502,869282149592907921),(1503,12483739702),(1505,102816485294234),(1508,130576975463107039395577870),(1509,1058448728716075162),(1510,73752592536779443454320793),(1513,12483493912),(1516,102816485187731),(1517,36573843362462369485094944),(1521,990912328102273183),(1522,1116992773347090489),(1527,34155991687204313848217632),(1530,11806353092076122865689),(1532,2908499),(1540,100957481266341228285886534),(1541,123707272855606),(1543,986394433816969373),(1545,10671595675),(1548,1058449279075868826),(1551,299615645461932312131952443417),(1558,1085463728604979342),(1559,842273746773524627),(1561,75263602025646816876478609),(1562,1040455770481967273),(1571,1058470171877269679),(1578,1040428282691272873),(1581,711654512695975969),(1582,67707852753721205614714937),(1585,571996609764109550677863374870),(1586,13020586135),(1589,864795044317896860),(1591,126458267320470),(1592,702645114417717281),(1597,106664373141646),(1599,716156463458951214),(1601,968376734960574611),(1602,1035913683047817277),(1605,11031603344631304355874),(1606,279794095989347741577211330592),(1607,8855495625552529277082),(1608,8855495625550381531290),(1612,986404327542382734),(1613,4665429632826924035383116312084502),(1614,842260551761551505),(1615,1121525514999529642),(1617,8486511180284925698087),(1619,15436669065),(1622,14631305280),(1623,12323433926726932578318),(1624,4169401058205691543566),(1627,1058469622188712090),(1629,12987070831177165439005),(1630,1085496717980573866),(1631,26296202859679909463449614),(1632,1504264404458881038),(1633,34155991790804699544371238),(1634,864777994169081871),(1637,986391134678106271),(1638,986376289995923603),(1639,873795096478564498),(1645,8265010643666361106462),(1646,1035914781552861214),(1647,810742502202261534),(1648,864790096045736000),(1650,842260551761551502),(1651,36574286124867380446691360),(1653,127008761364646),(1654,1117015867252736089),(1656,1035945574924869696),(1658,119857237205085),(1660,101716571013289),(1662,128657559011482),(1665,1008893738108059706),(1666,1585329197751664672),(1667,9150566928848098377817),(1668,1008911880251736097),(1677,986391685037899935),(1680,7158183480144327598234),(1681,31133418919791602235080726),(1682,1035927975692394550),(1685,64684246684888853013266578),(1692,37783101264002722077868049),(1693,1085496717980590253),(1695,124807120396443),(1699,12886425664),(1702,990912328639144093),(1703,792352958149339777467081490464),(1704,12483543070),(1705,14631026718),(1706,14631477451),(1708,31133049948863736691679246),(1709,34155733486820580227538966),(1710,4464630027627306311705),(1711,15503441950),(1712,1058472916629209118),(1713,1008921775722152029),(1715,1288055334098952214),(1717,12322888965331752443921),(1718,1008893188419584033),(1722,79173159493713),(1723,131956428898385),(1724,136355549806775),(1726,126452159406151),(1727,103916131229846),(1734,9150666051479267721362),(1735,1117019159747502185),(1736,824246703410593945),(1740,126456320155719),(1742,981871590655615127),(1745,103366643605651),(1751,124806650757288),(1753,1080950778497736734),(1756,8670843516337842946223),(1760,1932106369059225632),(1761,990912328102273181),(1766,12618036865013211652127),(1769,57128054056024804384047118),(1770,1040432681274720431),(1771,13208413754460270772262),(1772,1040437628540108969),(1773,66195846802871445708161179),(1776,8375664084311025746090),(1780,1035946124077547667),(1784,14362239062),(1787,1008893188151312417),(1789,9150620988537844391975),(1793,12322888959833321889823),(1794,11437373169657520111647),(1795,129207784317098),(1797,15705309280),(1798,15034171488),(1802,1008893184392421391),(1803,11806425149670160719904),(1804,26296534901072137126412313),(1805,7121285482350571135129),(1806,873804443132616861),(1809,1771099121151472033814),(1812,873801694353744026),(1818,1085494518957334697),(1819,7158183480144327598237),(1821,8670987630975357657242),(1822,747805852612901954708832616486),(1824,1585320401255899168),(1829,34155733405747540530479118),(1830,720663362091032723),(1834,788217906391629969),(1835,1504313883556061254),(1842,234),(1843,14508844018487257410486286),(1848,6973711533059362496566),(1849,34155733468806181718056982),(1850,7084391996402779259034),(1853,13208332681419566800943),(1857,819741997224288271),(1858,10551929449170115747865),(1865,279800745413397015364444094489),(1867,1080969470195408960),(1870,1080949679992610877),(1873,299601136580997818180438376462),(1874,15033909344),(1876,100616455241785),(1877,1072111387911702669827462397966),(1878,96722920708922994317451296),(1882,16107651184),(1888,702640713217089569),(1889,100615582834718),(1890,16108044400),(1891,113643491624268673533354039),(1893,16107913328),(1894,107295856132375647535620130),(1895,6973711525362110013470),(1900,9187311809207024689182),(1905,534854175943384603354314457224),(1911,15704768542),(1916,14630912016),(1917,15436824678),(1920,1523858),(1926,986394433817034909),(1929,873798944500736151),(1930,1080990361923018823),(1931,31133086873872682381991961),(1934,299615645461810701747874029590),(1937,1080949679992873053),(1938,8855473083357954695207),(1939,963853891463290969),(1940,981863889644150799),(1943,16644522104),(1944,9150621011632421527616),(1945,10604142622),(1946,129205167022126),(1947,34155733468821026131673119),(1949,842273747780182166),(1950,98967590600819),(1952,12483428368),(1963,15033327712),(1965,16711123008),(1970,106665178751155),(1972,34155733486830477375823897),(1973,16107069552),(1975,16643981427),(1983,34155733468828174500757526),(1984,9150593984536695742522),(1985,968379483672469568),(1986,8265127719112046247969),(1990,945838393240854617),(1991,11843318655411846119453),(1995,1008886585242165273),(1996,16644784248),(1997,16644915320),(1999,36574286124867380379582496),(2002,1085468127255675049),(2004,8265123235304366096417),(2005,34155733486824979280683033),(2010,11806425149670160793647),(2011,96723215973969593341706272),(2012,2271889873847502041422045460684834),(2020,7084369463005371957271),(2023,544759809774612344493396189198),(2025,8486322025807343861928),(2027,12987016787981905428497),(2028,2312442301262406305528384630046738),(2035,20106845326120700079711506580979965986),(2036,8486511167094544711713),(2037,96722920871102612439957536),(2038,1080969472007086127),(2039,1035914782559297551),(2040,1062978719843836079),(2041,15436562534),(2048,12618009843414642122777),(2052,66195846811884692344004763),(2056,56523849616816649693036575),(2058,12987052816778924843040),(2060,1288112509710237727),(2061,8855495625552462184620),(2062,8043600154838469697559),(2065,842268247806033966),(2072,16926990828142991851642905),(2073,1080950779504091151),(2074,36574175471427282517884953),(2075,1035947773276839975),(2077,36574175471417937675730958),(2078,26297162157928486757777430),(2082,8486186877130685997079),(2083,103371643899063401802555474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576201 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b448887810105 0x210444f889d0022 0x19e400f8201114a 0x25433f80850d0a) (w 0x6ba00fce6502e2 0x214797408383d2 0x198c19e872c835f 0x28343c5826f1812)) (q (w 0x1d0430b8bb50892 0x2442378b6d0e8a 0x3fcc2798d9909ae 0x3ad44378d8f083e) (w 0x244406885e9035e 0x21404a8065001e 0x19e4048c93702e2 0x7c732867f0d0a))) (q (q (w 0xbdc368401f8d4a 0x85402683250646 0x163c10840238046 0x244441b8a190396) (w 0x25444988b501a2 0x230446285c71176 0x7c04288c902e2 0x16bc1458616809b)) (q (w 0x163c13c8981152e 0x72c24e874d0ea6 0x25445a8a1903ea 0x5c446085c71176) (w 0x6be00f80851192 0x6bc4888f811a45 0x22ec05d804d106e 0x2140b888c1118a)))) (q (q (q (w 0x5e2026c965003e 0x1b8438781750046 0x1a2429580908047 0x1e2c5b689b91362) (w 0x1d045da8a97141a 0x2ec13384090e8a 0x5c446088c50b8e 0x3440428f811192)) (q (w 0x254449800f1222 0x7c45d804d106e 0x7e35386a512ca 0x249c4978dd71255) (w 0x10240588396809b 0x13c4276846f16c2 0x2c653389188123 0x211a05dc49f060d))) (q (q (w 0x7c6a8417194ce 0x1d2438780f4835f 0x80624e840a83d3 0x1d34344886f0009) (w 0x13cc43d88751102 0x40d45e982011222 0x3fcc293846f0b8e 0x20dc50c8f2f1d6a)) (q (w 0x163508937035e 0x61463289b71275 0x363431d871d13da 0x14100c5930d42) (w 0x8ca002c1af106e 0x12108c0f5145a 0x2545df89650d4a 0x8a604a8bbe800b))))) (q (q (q (q (w 0x966006807d0cd9 0xa42002ce65000a 0x202c02382b3042a 0x1ada135c80f0f4a) (w 0x102404d426f8676 0x3cbc60f8bd28137 0x11e47a0428b9fe6 0x7040e28eb50516)) (q (w 0x2b2145c005035e 0x11c4488857f018a 0x3d040e585030692 0x71450c8f2f17a6) (w 0xa2c6b085930382 0x7c41b8005012a 0x1a944b28ea50d42 0x7e2e389c2800b))) (q (q (w 0x1fa2056cccd1231 0x4a145c0f50b8e 0x7c46c642b3858e 0x86e10d8012856f) (w 0x4a14ec29d0025 0xa2412d42bb8592 0xa8e151801284b7 0x4a110c2210025)) (q (w 0x15c00942bf8582 0xa6e14d801280af 0x4a02ec28900b9 0xaf400942c18586) (w 0xb0e1448b86857b 0x4a02ac28900a9 0xa2411142c798f6 0xb2662a80128447)))) (q (q (q (w 0x4a165cccf0025 0x311c00942cd99f2 0xb8669d801285ab 0x4a17bc9cd0025) (w 0x14e400942f98a2e 0xc1e1448b928603 0x4a18ccde10025 0x376c00943299c6a)) (q (w 0xcfe1448868867b 0x21721a5cfa50025 0xa24470435f8512 0xda672a801286cf) (w 0x37a21b5c2891619 0x18e4009436d8512 0xdf660c801286e3 0x4a1bfcbcb0025))) (q (q (w 0x24b400943819c76 0xe5e3298012870b 0x4a043c0870025 0x36e4009439f9fe2) (w 0xe8e7e980128743 0x4a1d3c9030025 0x375400943ada012 0xb7e16f8012876b)) (q (w 0x4a1dbc4150025 0x30d400943b98d02 0xf364bf80128777 0x4a1ebc2891011) (w 0x258400943d993ba 0xf96616801287c3 0x4a1f3c9d10025 0x9fc00943e98d8e)))))) (q (q (q (q (q (w 0xa7e14f801284ff 0x4a1f5c8570025 0x1344009435d86ba 0x10e021801287db) (w 0x4a1f8c4db0025 0x40c00943f58aee 0x7ae0f580128207 0x4a0ecc1d90025)) (q (w 0x81400942418482 0x3ee07d8012840b 0x4aa1ffc4cb0025 0x1854009412b8512) (w 0x4a609480128513 0x4a051c0a30025 0x4b400944019bb2 0xc2e1858012825b))) (q (q (w 0x4a0aec15d0025 0x60c009402b8056 0x60e00789108027 0xf661ec82591231) (w 0x102e0c68ccd1e01 0x3cbc75a801f17a5 0x2f4c0d88f40803f 0x63412c80ad1d4a)) (q (w 0xf6410a801e8363 0x6bc00281830816 0x3fcc0d780050362 0x399435086a51432) (w 0x3c0c68d2a800b 0x5fc41b8158803f 0x144b286a50d42 0x1635382291432)))) (q (q (q (w 0x5600280151aa1 0x1ee20d7c8d90e29 0xb1a0d8cd770c3a 0x31fc07f422983b2) (w 0xbfc11480d5199a 0x3560c680050366 0x255c1458a2d027d 0x13cc1a1838881ff)) (q (w 0x3b047268228827f 0x6340d982ff07c2 0xa2e0028d468453 0x2f4c7a081bf0159) (w 0x28642e389ab036a 0x3a9475a811b1fe6 0x6d600a828b0686 0x46c7f9813f01a9))) (q (q (w 0x60c1458ea51d6a 0x3567978015036a 0x4fe48888b70201 0x9642c480e310f9) (w 0x3e345c48354836b 0x12740da817d025e 0x232c50c883702e2 0x4fe1a1813e82e3)) (q (w 0x26041918b731591 0x4fa0bec215144a 0xd0c00a88cb02e2 0xf7c150413f8516) (w 0x187a0b8ca19106e 0x1ec2e281b9050a 0x82c21589bb00fe 0x119c0af805707ca))))) (q (q (q (q (w 0x17c6be809b1e82 0x20dc0b8891107aa 0x1ee33c886f1fe6 0x2a7c10e80191e81) (w 0x163c0be87130612 0xc6c00281cb093a 0x5c650c88370686 0x1c4c25b87410219)) (q (w 0xd0c18482ad144e 0x6e40798ea2821b 0x43410e837906f6 0x26c7a0846908da) (w 0x24441ea805f1afa 0x21bc03d821502e2 0x2864293813f0cf2 0x1441b841f1fe6))) (q (q (w 0xa2c1a180d5002a 0xec2b3405f9d4a 0x21aa01dc22902da 0x2e450d807b8946) (w 0xd0c4f8832305b2 0x2fe4247409b825e 0x19842c880cb0962 0x1e2c73d84d709a6)) (q (w 0x1c3451289c10e8e 0x1ec42340f38e16 0x26c16c80b90cf2 0x366407989f10646) (w 0xd5410a8527025e 0xec41b8ff31432 0xd0c0d681b305fe 0x142f484f30516)))) (q (q (q (w 0x17c0c180d5002a 0x17e72681a88077 0x15f201dc03b1d49 0xec797407b8296) (w 0x26e0e180ac8077 0x2ad2056ccf1044d 0x356204823309f2 0x2444058858701e1)) (q (w 0x26c2e38bd301aa 0x286408d88371d6a 0x3fcc351828b0686 0x5679780150076) (w 0xee0a68c3319bd 0xba00ac0850029 0x75c5e6402f89da 0x26e31684970a32))) (q (q (w 0x4bc29f8ad507f5 0xf5a058c1bd0aba 0x3c62c983c30c76 0x135c086c4050445) (w 0xa6c106412f8172 0x5c67589b70316 0x18ec38e836f0016 0x164c170832910fa)) (q (w 0xadc1b78154802f 0x5e2c980170d52 0x24442798a771d69 0x3c414583431d4a) (w 0x358418d88dd002e 0x1400a8061106e 0xbc42a440f19e5e 0x176c25182c303fe))))))) (q (q (q (q (q (q (w 0x164c0c481cf0986 0x1846b088dd002e 0x3c409fca19000a 0x3c618d8015106e) (w 0x62426184a310f9 0x2374078814b82aa 0x3c641b831b002a 0x266418f84930cc1)) (q (w 0x5363ac87510e1e 0x5b610585c51291 0x91c4a482390585 0x8dc10441718b26) (w 0x44c1888aa70313 0x4bc5168322835b 0xc6c10581ad0172 0x3b1c51b812e835b))) (q (q (w 0x25242de85c50226 0x6cc27984bd035a 0x5c40c1818d0b26 0x5cc75283430636) (w 0x5c14580f1001e 0x140308d6111ba 0x3cbc18d8015106e 0xc6c00a8837027e)) (q (w 0xc6c41b88dd0296 0xc5200ac085002a 0x128c21440618bfa 0x44e28a80ba81e3) (w 0xf4a04bc0971221 0x15c0c681d900be 0x5600a896480bf 0x4be251886111e9)))) (q (q (q (w 0x248c0f881ef0b29 0x1404286a8827f 0x52e50381f4810b 0xf2a0a8c1511aa1) (w 0x140a84015802a 0x4be097887c800b 0x21dc1ba415184b2 0x20dc00a81510f2a)) (q (w 0x1a7c41b8797000a 0x540024151810a 0x5460a88a18802b 0x544042816f02a9) (w 0x5fc00a883712ca 0x216042869f02a2 0x5460d5869f1271 0x1be638806f0fa9))) (q (q (w 0x12f20b7c23d04a1 0x75447241719f2e 0x4ba0b9c8e311aa 0x286400a8005106e) (w 0x5612b895c800b 0x46c042869d0009 0x9fa042c377000b 0x1208dc0050b2e)) (q (w 0x4f448c412f87ce 0x46e002811b025e 0x5fe62d8195076d 0x120d6cc0f0009) (w 0x188467e417f82fe 0x6d60028bc30726 0x120dec2e30009 0xeac00241c385ca))))) (q (q (q (q (w 0x73e1d880048397 0x120ebc2550009 0x178c00241d99e6a 0x4f609e8004843b) (w 0x1209ac1350009 0x4dc002413b8276 0x89e1d78004826f 0x12098c1310009)) (q (w 0xe3c00242298716 0x8de1c880048467 0x1211ec38d0009 0x21412742478726) (w 0x94604282dc849f 0x1212ac2eb0009 0xbbc002405b80b6 0xa161c1800484af))) (q (q (w 0x12145c3b30009 0x21442142a19492 0xb0e5928004855b 0x1216ecb410009) (w 0x15400242e38c6e 0xb96562800480ab 0x12175cadd0009 0x324400242ef89c2)) (q (w 0xbfe34c800485e3 0x12184cd1b0009 0x34840024311985e 0xd560428d028653) (w 0x121bbcce50009 0xb5400243798dd6 0xbde17b800485ab 0x12035c06b0009)))) (q (q (q (w 0x320c002437b9a9a 0xe2655b80048707 0x121c5c72f0009 0x148c002438d8a3a) (w 0xe463b28004871f 0x121c9c7830009 0xc0400243ab8bfe 0xebe0428e3c8603)) (q (w 0x121d8c7990009 0x1f0400243b399b6 0xf5e3ee800487a7 0x1218cc3190009) (w 0x1f8400243d997b2 0xf863f3800487bf 0x1219ec33d0009 0x21404943e59002))) (q (q (w 0xf9e81180048127 0x12143c2870009 0x263c002440b9d9e 0xcfe19f80048823) (w 0x1220acc9d0009 0x34fc00244179c52 0x107e73a8004883b 0x12210ce370009)) (q (w 0x2a9400244239c36 0x10be70e80048857 0x121afc35f0009 0x370c002436786ce) (w 0x10ce48280048863 0x1221ac6490009 0xdf400244399236 0xdfe1bf800486fb)))))) (q (q (q (q (q (w 0x1221dcac70009 0x194400243818702 0x114e5f180048893 0x1222acbb70009) (w 0x1d8c0024397872e 0x1176738800488af 0x12043c0870009 0xe84002439f873e)) (q (w 0x117e4a580048743 0x12230c85f0009 0xe400244639b46 0x11ae7b280048073) (w 0x12238cb690009 0xcbc00243ad875a 0xb7e16f8004865f 0x12239c9550009))) (q (q (w 0x25640024335866a 0x120e4b3800488ef 0x12246c0850d61 0x3cec002448f92c6) (w 0x124e59e80048923 0x1224ad0110009 0x181400243b7876e 0x41e0838004893f)) (q (w 0x12250c96f0009 0x9dc00244a992e6 0xf361e6800484ef 0x12256c9850009) (w 0x9fc00244b19342 0xa7e14f800484ff 0x12259cf0d0009 0x19bc00243eb87d6)))) (q (q (q (w 0x12ee4ea8004896f 0x121aec35d0009 0x140400243ed87da 0x10e0218004897f) (w 0x12261cbc30009 0x332c00243f187e2 0x131e3a78004898b 0xb120e9c1d30009)) (q (w 0x40c00242c5810a 0xd6e1ad80048207 0x12054c0a90009 0x7ac00242998532) (w 0x83e107800483d7 0x12036c06d0009 0x81400240f981f2 0x3ee07d8004840b))) (q (q (w 0x12122c2450009 0x294c002408f811e 0x36606c80048997 0x12267c0850ab5) (w 0x17e400240b7816e 0x1e003800489a3 0x12252c4a50009 0x740024105820a)) (q (w 0xc2e1858004803b 0x3f62002c15d0009 0x214011415d810a 0x7b410e80f08047) (w 0x3c608d8e64810b 0xcba0bfc14502fd 0x256a10dc3630436 0x290c27988391b9a))))) (q (q (q (q (w 0x39921b1c9110736 0x76433d44d383b2 0xeb226dc21d09ab 0xe7c11482470c36) (w 0x56c04044df8b2e 0x58e35283bd02c6 0x11f42af86a507d5 0xbac14e823902c6)) (q (w 0x16405383b90016 0x3641be84830986 0x58c30d833c82c7 0x40c2cb839f09be) (w 0x20820b1c4d301e2 0x1b841e38895172e 0x7ec1de447d8e36 0x4f41d682bb09bf))) (q (q (w 0xaee1148247026a 0x70c12b83b90595 0x3c408181630576 0x24fa081ce6509a6) (w 0x165c1024015802a 0x7641bf843305be 0xe3426f822882c7 0x58c09e833d006e)) (q (w 0x2540ec834b0892 0x40c07881639cca 0x522081c86301e3 0x24a2102c2bf0846) (w 0x24a215dc0f103b2 0xbbc078834b9232 0x25a15dc1030576 0x27427e8cf50e9a)))) (q (q (q (w 0x5dc165830b0dae 0xa7c6d78041057e 0x76408b84b1025a 0x3c46a986a905aa) (w 0x3c449481030576 0x1d142958272812f 0xedc0688267176a 0x1c84279846f0812)) (q (w 0x182c03a8fa90356 0x8146d7409d8306 0x4b40cd84b1123a 0x24a46a981d905aa) (w 0x1940bf809d10c6 0x3c470680f1012e 0x27620e8d9c812f 0x274096c4fd1231))) (q (q (w 0xbbc48c417f84fe 0x3c4431817f03b2 0x2460488d0482ff 0x2445b0852b1371) (w 0x28343a68ecb1df6 0x2dc36e86d7152e 0x3c45c8817f1222 0x10406c417f8bd2)) (q (w 0x5d60ba8179022e 0x3c46a9817f1251 0x3c435080b482ff 0x3c4706817f012e) (w 0x2d62cb82d4812f 0x78406383030af5 0x5d402484ff1c82 0x1c4c38c86d7140e)))))))) (q (q (q (q (q (q (q (w 0x25c44728343020e 0x22bc437893112a2 0x2e427e88588093 0x1c4c48886d702ea) (w 0x234c1a18107000a 0x12433b889d125e 0x25c35280b51aa6 0x3c434e8e0d01e2)) (q (w 0x10740974005812e 0x1a940028d0905aa 0x1604b80f1016a 0x238c44a82b911b5) (w 0x1407889288093 0x25e07880b4800b 0xc3c4fb8d550481 0x367405283310762))) (q (q (w 0xe4c04786a910fa 0x76404b82550866 0x3ac002809501e2 0xcba04bc00501e2) (w 0x16c14d85a306b2 0x10440640a58436 0x234c063c177078e 0x1c6c37086771052)) (q (w 0xe542a78b610eb2 0xe4c0478007022e 0x95404a81d906fe 0x3c4494869d010e) (w 0x41e00280970206 0x41c4908677000d 0x41e002810301e2 0x342425d841d01f5)))) (q (q (q (w 0x86c0818107001e 0x3c40028095012e 0x1a940ad83ea800b 0x27c30689e7030a) (w 0xdf424184c30c42 0xe041bf8031073e 0x165c33d813b03b2 0x3992018c863000a)) (q (w 0x3c609d8097825e 0xb5207dc0050062 0x40e097813703e2 0x24a407d8031000a) (w 0x131c1aa403181f6 0xc40b18d7881f7 0x58e235837e820f 0x41c24d80eb06aa))) (q (q (w 0x327a018c031000a 0x76409785970702 0x3994002813b0062 0x24a405a812e81d7) (w 0x1a741a5410781d6 0x140188107026e 0x3c4c0c5400581d6 0x2d5c310835a8063)) (q (w 0x130c21c82470702 0x165c00284d5036a 0x156424b853e81d7 0xa8c11a8370820f) (w 0x1ae261806b1172 0x21412382ef03dd 0x216075812f0f2a 0x29e2075c86d0b29))))) (q (q (q (q (w 0x1a9c002417589f2 0x6ae042886282ff 0x13e068804f099d 0x4ba075c28501d5) (w 0x21604289290356 0x6ae2cb8e070679 0x218c04284d50cf6 0x8fc11c829c836b)) (q (w 0x4c16084dc83c3 0x238c678853a8027 0x244423e876b078e 0x7c62e385e483df) (w 0x816042813d1231 0x764165809d09f9 0x13f40a0423585aa 0x21416a841d013a))) (q (q (w 0xef204ec205036a 0xb2c1d1813103fe 0x5060ec83ff0742 0x70c00984751df1) (w 0x3bec0f783950452 0x1b7436b8a0d0e26 0x1ca448881d9016e 0x5045c88d53054a)) (q (w 0xb542c7809d02fe 0x6d40428117040a 0x21673280050d46 0x6ac1be86a30bed) (w 0x2760ec80050b2e 0xacc258805905f1 0x4bc09a833d004e 0x2de0ec8085013a)))) (q (q (q (w 0x1d9c19240b5816a 0x3be42048126825f 0x82c14e82a50026 0x3bec76585c7025e) (w 0xb640ec80650306 0x4c0688d528027 0x10416a858f0d46 0xfb406c837f0986)) (q (w 0x2140328183000a 0x9a009c0b703b2 0x4c16a86a7083a 0x21400280b7016a) (w 0x10da05ac67b0027 0x119205bc0eb08a2 0xe6c3a28a0d04fa 0x104225858d09d6))) (q (q (w 0x10b405b806b086e 0x15741ad8431090e 0x60c0c68005020e 0x4c0bf80270f2a) (w 0x4c4948085016a 0x9c09a8928816f 0x4c05a80b702fe 0x4e002869f010a)) (q (w 0x216431809d0cf5 0x27604280f10025 0x27404281030025 0x4c04e89288027) (w 0x7ec0fb86408027 0x2b4471408583f2 0x2b61bf8e64813b 0x10d205ac1630025)))))) (q (q (q (q (q (w 0x107411a881b04f6 0x165c1e681d90726 0x2de00980b505aa 0x1dac38d86e1018d) (w 0x1024469892f173e 0x24446a98efb0cee 0x1c1c98395012a 0x24bc1a988fe818f)) (q (w 0xac05c867711a6 0x2dc13d811f0632 0xe5400380c7046a 0x10741c9869f004e) (w 0x46c16a858f0b2e 0x4c0028095010e 0x1a8c05a811703b2 0xa2c16b402b800a))) (q (q (w 0xaf41c64087872e 0xac73240b58582 0x2de09e875a8057 0x7b40c5829b0621) (w 0x91c01580131e26 0x218a063c01308d6 0x4dc1ba40f18276 0xac00980c70207)) (q (w 0x822002c0050d3e 0x2b2009c28b039e 0x42c0cb402b89b6 0x120c01c800a818f) (w 0x42e00284010986 0x68c41d411b8056 0x19f45618673115e 0x244465b853f0b0e)))) (q (q (q (w 0x16e427486a910c6 0x2c13d829d0416 0xdf406c804100d2 0x27c04c84c30c42) (w 0xac08d827f0906 0xb22034c005015a 0x164034811f8582 0x19ec015800501b2)) (q (w 0x5240c989b480d3 0x1646d783b709a2 0x49e06c827f0986 0x2a6c1458133076d) (w 0x1ac241800b00b2 0xac09382330986 0x31a093c0690236 0xbcc1608099013e))) (q (q (w 0x7fc16482cd03c2 0x46c034818d024e 0x1a601580ad000a 0x8cc13d82ef0595) (w 0x4fa04cc0690056 0x26426e83bb0bd6 0x1a405681c305de 0xc02015c0050056)) (q (w 0x1dc2034c401079e 0x2d6c48889b50c86 0x16e42748d091ac6 0x13441fa82e10d46) (w 0x29c04f839509ba 0x130c241810b0082 0xfb406c837f06fa 0x1354002802b074e))))) (q (q (q (q (w 0xa8c0318ce08057 0x102c0e780d1054a 0x117414583970026 0xac33d4063872a) (w 0x2661a181a28057 0x29e25185a907c9 0x2462015c02b012d 0xadc00240978262)) (q (w 0x2b6431802b027a 0xcf40af8059058d 0x134c056802b027a 0x137411440ad90c6) (w 0x1004258803900d2 0x381c1654039800a 0x3994002871d0b26 0xae01584d3015a))) (q (q (w 0x1a611085bd0475 0xa7402180b500b1 0x8842cc81d905ee 0x2b6002802b00d2) (w 0x97c1fc886d0fd5 0xe242d1849f081a 0x16c1d582e308be 0x2d6110825502f6)) (q (w 0xac03480ad0c21 0x5ec6754069800a 0x16c2cc8b6f071a 0xac034822103b2) (w 0xc641a340ad800a 0xa7416f8037076a 0xac0348221015a 0xfa412f4069800a)))) (q (q (q (w 0x8ec1c58043016a 0x14015806904aa 0x22bc65f883a8057 0x130433883370ce6) (w 0x18c1c2856f0b6e 0x16413f811f09ba 0x1444365891119fa 0x1884020853f15f2)) (q (w 0x1ac34f809f05b2 0x130c24182470466 0x1354002802b0216 0x1a841de404390c6) (w 0x4d409e843903f2 0x16409e81fa80b3 0x1354021805990c6 0x47c26e40438056))) (q (q (w 0x1a7c2d0872109a2 0x1a841bf8483013e 0x4e009823280c7 0x4c34f86a11a11) (w 0x18c2cc83bb19d6 0xac26a8043001e 0x25c2824013800a 0x10e01580430d42)) (q (w 0xac26a80590025 0x135402184c28027 0x3992009c67b0026 0x14009804381f2) (w 0x31aa009c02b0d3a 0x2541bf837d071e 0x166425b89fe80b3 0x10cc10d829d00b2))))))) (q (q (q (q (q (q (w 0xcbc1ac80a3014a 0x4c002802b0442 0x1d2a031c24500b3 0x63c364818106ba) (w 0x25402c811700c6 0x1041b283370112 0x28c052829d054a 0x884015832f06b2)) (q (w 0xe2009c0050026 0x8ca015c4d30216 0xe60fe8129010e 0x82c02cc4191369) (w 0xe5413d82d9053a 0xfb421c837f0796 0xac2698299041e 0x18e33d80050026))) (q (q (w 0xdfc1618c711535 0x6140d48c6503f2 0xe4031818d06d2 0x134c0158299041e) (w 0xada015c013000a 0x14269802b05de 0x80c0f580428057 0xae00980050056)) (q (w 0xe6009813703f1 0x140158137056d 0x18e350802b8026 0x218c3398271127d) (w 0x188402080571aee 0x80c1bf80d90d3e 0xf9a034c299041e 0x1a433d405780ae)))) (q (q (q (w 0xa6410780390056 0x1ba015c0050026 0x7e402f828b0586 0xac0c681870466) (w 0x16c01c806300ae 0x4c14c8005041e 0x1a94015c0050086 0xe5416c80588087)) (q (w 0x80c21c837f0796 0x16c01b829d0416 0xfc433d8299041e 0xa2c63889b4806f) (w 0xdc0c682a10466 0x15c34e81f90086 0x14107805b0072 0xde01580130532))) (q (q (w 0x1a7435280171cc9 0x4c002802b006e 0xe40b1832c802f 0x8840098299041e) (w 0x9b2015c005002e 0x5c110802b0512 0x1600280130532 0x3dac49f84f31e6d)) (q (w 0x3947b78df10ce6 0x323c4314013885a 0x165c1d981650026 0x4e0eb800516ae) (w 0x22bc4ae84af0f89 0x3946f886731ed6 0x8f422b8012802f 0x35f2015c67b05e6))))) (q (q (q (q (w 0x48c1b98bb50ce6 0x31bc233891119da 0x1884353854500fe 0x115c23181d30486) (w 0x89c0e884230822 0x75c00582d100ba 0xac0098037802e 0xad44ae4013800a)) (q (w 0xdcc33984891076 0xfe420784e51222 0xbac57c856f0982 0x2c360803710c6) (w 0x1884231801703ae 0x1400986a7047a 0x4e350867b0056 0x19ec009859705e1))) (q (q (w 0x22bc4df895c8027 0x363c1a18528802f 0x22bc41d895d11ca 0x3dbc6f886731ed6) (w 0x273c7f7402b81ca 0x40ea01bc2b1051e 0xa450e403988de 0xac0024029805a)) (q (w 0x322c1d740438026 0x322c162405784ca 0x344575405984d2 0x22bc7f6883b12ba) (w 0x140728df10ce6 0x92c123405b8026 0x17e34f80ae80bb 0x4c021805b0ce6)))) (q (q (q (w 0x239404c8f6e8027 0x14c33980e51be2 0x854352869d000a 0x20ec339895d000a) (w 0x10e009867316b6 0x16e33986a3015d 0x4c02180638d4a 0x130c06883128027)) (q (w 0x257410a80e51be2 0x20ec00280130ce6 0x4e33988af0ce6 0x854661404380c6) (w 0x323c4ae8d8f085a 0x218c3398f6b126e 0x18e2cb86a10d4e 0x18c339805f0055))) (q (q (w 0x10c00980650306 0x5aa009c67b000a 0x3440298a2f0c52 0xae4578d7d042a) (w 0x20ea021c07309b1 0x3946f8895d0056 0x4c08b80050ce6 0x1a0c02b8e168027)) (q (w 0x242015c2b1023a 0x15e5078a070ef2 0x17e0f281cd1091 0x198432f84f71f71) (w 0x275c31282db12d2 0x26640688cbf150e 0x1a6c36b87130db6 0x392c21e871680c7)))))) (q (q (q (q (q (w 0x93a034cfab1ce6 0x1bbc37882190002 0x8ac1a682650d5e 0x388c5438a011cce) (w 0x1ae3398f5a8003 0x1644ba84450051 0x99437283150eea 0x275c70b828f0672)) (q (w 0x1bf438989511fda 0x8b43398f6b152e 0x1a6c0f386dd0dae 0x2442014c3bf01a2) (w 0x1ac014805981ca 0x142f485ab0cb2 0x3d5c1ea8d048053 0x3dac3a688e50d4e))) (q (q (w 0x244434d86d70ce6 0x1ae009802901ca 0x21bc48f834300c5 0x1ac33980e51ede) (w 0x4c2d580050052 0x26d2014c0131abe 0x3ee2031c0290d4a 0x2a1c19584f705b6)) (q (w 0x3dbc1a18079197e 0x34434d81e70db6 0x16ac00280e51222 0x4c031869d0c1e) (w 0x14c0098d5f0052 0x19ec0098d5f000a 0xa60b987fa8027 0x10b42a284310fed)))) (q (q (q (w 0x1cdc6608b610aae 0x4c5ad40638eb2 0x239423584948027 0x4c04a80050ce6) (w 0x2544da406b9ed6 0x1ce02989b280df 0x3aaa035c06b1e65 0x1aa03cc6e12032)) (q (w 0x2a441e2407f8d3a 0x5bc15382ab04a6 0x226389874d010f 0x266432e8fe70cc1) (w 0x5e44d486db0c46 0xf02048c053080e 0xcdc35a8447134e 0x16dc20183330956))) (q (q (w 0x11a430f85c50bb6 0x10b4535846708da 0xa1c1748607102a 0x21c40eb848f0c12) (w 0x30424482490922 0xabc3e280910172 0x1bc02985ab054a 0x21bc43189110c1e)) (q (w 0x19cc5a9893f12a2 0x2467b7800501ca 0x17142db8ea9088d 0x123c30482cf0c3e) (w 0x35d4124849110e2 0x30443d848908ce 0x43ac87930172 0x254449f809100f2))))) (q (q (q (q (w 0xc6c3398f6f10de 0x1bc2f480530b56 0x19ec00280e51222 0x1a8c009806b00fe) (w 0x28cc133400180d6 0x97400940799ace 0x6000807f00d6 0x2604584090011)) (q (w 0x679986730001 0x16742cf8a3b1289 0x1ae04a8f308027 0x134479e81bd03f5) (w 0x1fbc25982270d82 0x67c47281490f8a 0x449f819b032a 0x218c33983fd0ce6))) (q (q (w 0x119c508848280ff 0x19c21683db0142 0x157421886cd00a6 0x12247f6865506b6) (w 0x6340028673015e 0x52409a8001001e 0x1fc0cc8193077e 0x1fe33d88630002)) (q (w 0x1fc352805b0001 0x2ba037c06f00b7 0x286a03fc0950ce6 0x122447d806701ae) (w 0x66403f800f0ce6 0x602d800100de 0x16e0eb828b046d 0x3cca033c2d30c3d)))) (q (q (q (w 0x7b424140018002 0x1fe5ba818680df 0x145ba8c650315 0x24627a8b488117) (w 0x33c43ea8fc91d2e 0x328a04bc4cd11aa 0x8f204cc7191b82 0x2632051c4c51ba6)) (q (w 0x2661588e170132 0x1ccc0b3848b1261 0x1fbc793846f018a 0x13344da8673127e) (w 0x140378613082a 0x16602c80010796 0x2dd403780e30315 0x223a052c001000a))) (q (q (w 0x62c0ef80a102b6 0x2dd4037823d06ee 0x4002807f0116 0x3147bf405980b2) (w 0x24fc6be88af1e4e 0x3dac48886730912 0x407880588117 0x1fa42f687c680b3)) (q (w 0x2b675683410fde 0x10b42a28b45126d 0x28425e84710876 0x1bc03f8613082a) (w 0x61c0208183000a 0x218c000818d030a 0x10545ba8376816b 0x131402080308183))))))))) (q (q (q (q (q (q (q (q (w 0x4002846b0146 0x16400286731fda 0xc22018c863136a 0x385c14783950496) (w 0xc202cc71b0d7e 0x2d2018c00101e2 0x2d6000803101e2 0x222c6c881711095)) (q (w 0x407880b5031a 0x2d634e80318062 0x2894153878b0639 0x101c0b383211f6e) (w 0x22bc43780c51aba 0x19cc7b7848911ca 0x244430780c79586 0x2d401880e519da))) (q (q (w 0x14000806f0182 0x84206cc8630b56 0x3dbc24480c71afa 0x183c43183cb0ce6) (w 0x394676891101b2 0x1bc06080b50062 0x2d67ab80050002 0xf543e28d7500e1)) (q (w 0x4ac6bf841e80e3 0xdd4235841701c2 0xc4000869d000a 0x10a05ac0b5018f) (w 0x3c405a40d98812 0x19c2d140b58002 0x11341ec84810bb6 0x53c23881d70be2)))) (q (q (q (w 0x319406080a1098a 0x14063806f00fe 0x6340c2800f0062 0x19e4318001016a) (w 0x11342f884810881 0x168c43182d308e2 0x304050814f07b2 0x1fc632824703da)) (q (w 0x140338597091e 0x6340c2800f0062 0x129a018c001016a 0x3c018886308c2) (w 0x40788005016a 0x2940e283828063 0x19e04a806f0002 0x121401085bf0101))) (q (q (w 0x15bc16883f9081a 0x10ec16e800b007e 0x28404f81cb15f2 0xb940e281850652) (w 0x2e00280c1085e 0x10b43398071127d 0x2c5ba8c9908e2 0x254037806710c6)) (q (w 0xc435080050002 0x22a005c0310d4a 0x2c3528031012a 0x1403780c100ce) (w 0x19ec01880950002 0x3e12005c00101e2 0x1bc21788630ce6 0x2c0188001012a))))) (q (q (q (q (w 0x612005c00101e2 0x284010cb75038e 0xac405140319932 0x1043518613136a) (w 0x71c0c2818718ca 0x4002800b00de 0xfc5ba8b04807f 0x1403780310876)) (q (w 0x62a018c0010016 0x11ac1238f130042 0x2c00080050062 0x7b4123402190c6) (w 0x2bec161806e8063 0x2a01fc0010016 0x69424440678d4e 0x2c05889b50292))) (q (q (w 0x19c01f80010042 0x14632835f10c6 0x19c010818d030a 0x600080f10002) (w 0x236c3d884af11bd 0x3a2005c911112a 0x862c983c30942 0x1b840278e8302f1)) (q (w 0x82c20284d70e92 0x164c6b089ed0446 0xfe4888001000a 0x225446d80bf07a1) (w 0xa543c4404f9042 0x13c3ea406788fe 0x1be0298a86809f 0x45c19a40718562)))) (q (q (q (w 0x146b381770172 0x20600280530002 0x238c662817511a1 0x22e41087d519e2) (w 0x23543ea8e970eb9 0x2960918070813f 0x1a6c54386d70111 0x2514432896b1152)) (q (w 0x29481989390fd2 0x15e2052c1231222 0x99417e8a9700c2 0x280436e81e30496) (w 0x14c6b38e231cce 0x1415885ab0002 0x27c052856d00c3 0x48c4888d61000a))) (q (q (w 0x1a7419380010042 0x6ec36d409f8cb2 0x358444a88e3020a 0x33b401f40a58002) (w 0x840918327013e 0x6ec454409f8002 0x2a1c36d82b112d2 0x400280531ace)) (q (w 0x2960008d61014a 0x1b431986c307c5 0x9c0cb81350aba 0x40aa8593031a) (w 0x2c435180a48163 0x48c04f869f1586 0x27e00080211222 0x40dc6518063115d)))))) (q (q (q (q (q (w 0x1c6c02989b31136 0x354a058c07113ae 0x281c058882b03ea 0x27c02789d70e32) (w 0x43948327000a 0x32b409a87728163 0x1f547d585450e86 0x1441088d5112a)) (q (w 0x328a05ac0010e52 0x388c36b9037042e 0x30600080051ace 0x12743e5827918b9) (w 0x40741a08b84818f 0x30405c80c7123a 0x1402982b10002 0xd0440e40c78e52))) (q (q (w 0x2d406380e18f92 0x2c6193809f0162 0x1d3413186b702dd 0x85436b8c9b13b6) (w 0x1be41a2833b017e 0x239466288db009e 0x235c46a88950faa 0x2d619388211092)) (q (w 0x1f944a0808712b9 0x2a1c1128ca3042a 0x1b5c3a6871300a6 0x21c45740c79ace) (w 0x31c450889f0fa2 0x1bf4389874d02d2 0x2a1c6b386dd0dae 0x2e243e3408780a6)))) (q (q (q (w 0x1f2c2c484eb026a 0x2fc3ef87ef123a 0x4072063c0b90002 0x31c45780110cee) (w 0x31e00280870002 0x28ac1918a250111 0x5f42c7834e81c7 0x354c18f849d05b2)) (q (w 0x205c0008089144a 0x1410a883b105a 0x5bc025868681cb 0x1c644d28a070522) (w 0x30c07283c90e26 0x20ec10a80e3017a 0x1f24415881d1062 0x140638817105a))) (q (q (w 0x31c34e8be4818f 0x27c05a83270162 0x21c00240b1800a 0x20ec10a80e2810f) (w 0x1f24415881d1062 0x140438817105a 0xd0406c87e4810f 0x2bc45188a13000a)) (q (w 0x1f4415a88a4818f 0x359c36d80c7113e 0x48c04380e1000a 0xc9c05a80b11222) (w 0x93a043c09f000a 0xc94379848d0006 0x276c1318a130dca 0x84c10a8c9b0db6))))) (q (q (q (q (w 0x13c1a284130676 0x22543ea8cc511b6 0x4410884911ae 0x2cec3fb4003800a) (w 0x3c92027c8af008a 0x1c4c02782250d46 0x13e6b380710dae 0x46457801100ed)) (q (w 0x1402784130fb6 0x27c04380030002 0xac429b404f8bd2 0x354a038c0051456) (w 0x1c405c812301fa 0x1f2440e8831042a 0xc0028001009e 0x13e2f4809f010e))) (q (q (w 0xc027869f17c9 0xe04385e9013e 0x1f5446d81e90139 0x3c7435180fe809f) (w 0x13c5748409160e 0x48c34f8ac30272 0xc007818300ca 0xe002809f010e)) (q (w 0x21b42fb8cbd0bb1 0x12940f6821f062e 0xf5c3258ba90756 0x9542c9893b0722) (w 0xdb442540718002 0x236c00282ed11a2 0x208446a87d5198a 0xc9c0018071000a)))) (q (q (q (w 0x1f1c403808880ef 0xe5422f8245100a 0x1c4c59d83c50792 0x1b7437e81690dae) (w 0x1400080530102 0xa4c125808e810f 0x7fc0fe820b077a 0x402a83ab094a)) (q (w 0xcdc0434089800a 0x20436e86fd0112 0x14000800700a6 0x52c38c408780e2) (w 0x400289d71aa6 0x1a742218838813b 0x20ac038809d106a 0x20d434e8838813b))) (q (q (w 0x1427a8a770156 0x27c04e8826813f 0x20ac3e48001000e 0x23c125898c813b) (w 0xe5441a83bd0562 0x1a740ff81fd0416 0x146c02a83ab094a 0x1dc043809d066e)) (q (w 0x1c40028001064e 0x51c07e40558006 0x1a7c04540778002 0x1c33b88d300ee) (w 0x1c4002800100aa 0x275c39440778006 0x1bf43898089066e 0x14c04086dd0dae))))))) (q (q (q (q (q (q (w 0xdb43a54087800a 0x19944cd408b800a 0x22c413869f1072 0x20d40388831000a) (w 0x1a7c28d408b8d46 0x1c403b80870116 0x1de00180550d46 0x41c2a085f301d5)) (q (w 0x32b4122855d08be 0x9c34f8003011e 0x21e03b80550002 0x283c19a80b90231) (w 0x1bfc122891d1462 0x1fa4158828f0df6 0x63400280530332 0x4047824b0306))) (q (q (w 0x1a4438d8fb48117 0x171c33189fb0f26 0x20d428d86650562 0x21c57484090116) (w 0x60c013869f0272 0x1c402a86a300ee 0x40028003000e 0x18ec48c40039cca)) (q (w 0x162202ac0010d3a 0x32b403bc13b1f06 0xa045c001010f 0x432043c001010e) (w 0x1404b8b490b26 0x21c48884f51f92 0x434e8e970faa 0x271c469409791aa)))) (q (q (q (w 0x53c6098187024a 0xc0008097031a 0xd9a04bc7d511aa 0x4002814f1826) (w 0x25e04b8a9a813b 0x1e2c191816d0cc5 0x40043a487410e1e 0x13d42c98c63080a)) (q (w 0x238c0278a9b013f 0x24447e480971586 0x1400088d5010e 0x1a7c043c8950faa) (w 0x71c1c1884a812f 0x236c10a85c708b2 0x4002807702aa 0xdbc1fd407791be))) (q (q (w 0x244402781550b26 0xc000800500ee 0x25c4718087112a 0x13e54d80870d46) (w 0x4ec2628f130669 0x32b403bc00104aa 0x114a027c04f0006 0x1f400e40878a8a)) (q (w 0x7609d80a90b12 0x40dc48e8a2b1721 0xac400780b9012f 0x91c0208dd28153) (w 0x2c6002818b047a 0x24747068f691721 0x4b205acc130a9e 0x2a4000800300aa))))) (q (q (q (q (w 0x154394804f000a 0x1560008003003a 0x164c17883e100f9 0x1a3c793407d8002) (w 0x26470b86bb02ce 0x12f204cc911000a 0x13c04c80a98366 0xe54262824b0276)) (q (w 0x1a0a04cc0030926 0x227c651834107e6 0x131412580990fbe 0x2660278003000a) (w 0x13d456b8d251691 0x1c5405640e188de 0x1e8c64681b9018e 0x1f443f284af042a))) (q (q (w 0x2b6488800501c2 0x2e4000821d0131 0x31e1a080e28133 0x2194792896b003e) (w 0x22a449c87e9128a 0x1405c80990c26 0x266001813b009e 0x11bc05682f51a09)) (q (w 0x1643ac87371222 0x2b6002818d0562 0x2b43ef8e93113d 0x1415880b105b2) (w 0x63426580411222 0x25aa056c13b030a 0x21941ce8f25018e 0x22a449c87e9128a)))) (q (q (q (w 0x2640c2818d015a 0x4ec488804f000a 0x15409d807d0006 0x178439d40998006) (w 0x75c80d85a307ee 0x164c106859305fe 0x141588096815b 0x25e706804f0152)) (q (w 0x11bc5c88d592089 0x2e40c5804107de 0xc00282b1012e 0x3b2a04bcecb009e) (w 0x2640568097016a 0xc00080551222 0x1563548005009e 0x25e494813b1499))) (q (q (w 0x26600080550006 0x2a5c4538aef115d 0x14cc53b87530682 0x64423782b109ea) (w 0xc04e8ec51c16 0x2444002804f00aa 0x21f202ac69d0132 0x153a04cc0010c76)) (q (w 0x3be42bd80198032 0x28ac38682af140e 0x151a04ec00f0646 0x12d45ed82fb0b9a) (w 0x8f205aca270832 0x572063cc6f0c32 0x1c3c4c080170b9e 0x15ec1d287590e9a)))))) (q (q (q (q (q (w 0x31c6098cf50292 0x3c00080050b1e 0xe5443789510796 0x15ec00c8b36802f) (w 0x2f405a8017029a 0x24c4520809d0172 0x4007897112a2 0x1481b8efb0796)) (q (w 0x1a346734017923a 0x24bc683852d096a 0x3c48e80170cee 0x3834000801d0132) (w 0x404b8001003a 0x154561804f0006 0x6625f887c802f 0x1fb204bc0010b26))) (q (q (w 0x411a04cc7ef0202 0x18d438684870e8e 0x17cc16c86330642 0x2fd41ca83090926) (w 0x2640628167174a 0x102407940998276 0x1f7c49e893501ea 0x26204ec001000a)) (q (w 0x13c000809d0152 0x17a467689111586 0xc02a8017012e 0x2ac45740998a4e) (w 0x1943e8889f115a 0x33b4488804f0132 0xc8a04cc055002e 0x3bec48e80c50222)))) (q (q (q (w 0x24445618005206e 0x15400b809719da 0x399400183cb0132 0x1edc02380a2802f) (w 0x14190832305b2 0x12bc3d140558276 0x2661ce80c50fca 0x3862051c69f002d)) (q (w 0x3b2c81b891d0562 0x2ae25f82b68153 0x2647db8a2900a9 0xc561804f08b6) (w 0x21b42544055800a 0x71c22a80670133 0x4ec083800500aa 0x25c000801d1222))) (q (q (w 0x1a8c00180170146 0x19dc6c74055802e 0x94041804d0b5e 0xa344d980bd0186) (w 0x260481b8efb1456 0xac44eb8713134a 0x140aa85e90e52 0x13c01986a30002)) (q (w 0x1540518ac3002e 0x1a8c0548004804b 0x1540aa80251222 0x9600b804f0002) (w 0x11540838099003d 0xce0c680010276 0x19dc49785c701a9 0x60c0768ecb1df6))))) (q (q (q (q (w 0x5a026cac3123a 0xcc0aa804d0d46 0x5c0018001004a 0x399400183cb0146) (w 0x14073833e802f 0x2c641b540258002 0x1c403b80250976 0x3994000800504aa)) (q (w 0x96a001c0170006 0x5e262849304ea 0x4ec00b8257003d 0xb9c49a4017800a) (w 0x24f2012c0051062 0x1fa2019c9691ce6 0x29e2026c7df1ce6 0xd24202809f1c2a))) (q (q (w 0x164c6b0800518c6 0x39cc44f404f8002 0xcc026804f1152 0x1a9c488812319da) (w 0x1a846b086a50042 0xc04a8001000a 0xce17383dc8043 0x9ba026c6a10005)) (q (w 0x1a40f380ef0552 0x11bc02980c12062 0x16744c580bf000a 0x2fc011876b0b5e) (w 0xcc00282150002 0x127401285b50b1e 0x1ca40028021012a 0x13400080030d4a)))) (q (q (q (w 0x3e641a48224804b 0x247400280bf206e 0x254010804d004a 0x40d441540258006) (w 0x943e488311072 0xc35287290042 0x2540008011009a 0xe1c80040118006)) (q (w 0x3a1436d8a3109ea 0x9406c8934804b 0x1b6c5098a3115e2 0x2444012c0051d0a) (w 0x356c2a28fce8067 0x1fa43f287df00a6 0xce48880050066 0x244401980251239))) (q (q (w 0x20ac6d98090804b 0x227a019c7c919ba 0x3a0c3e888a505da 0x1a740198025009f) (w 0x440918911000a 0x960108003012a 0x1d3480a868b1579 0x257449a895b1332)) (q (w 0x3a1478b86db0dae 0x1e43ef4033800a 0x1401987ed0fca 0x20ac0f490008067) (w 0x1f2466e88311072 0x2072019c0050066 0x946768033009e 0x1400889110246)))))))) (q (q (q (q (q (q (w 0x1a9c0108003012a 0x1a9c00140118006 0x9607b895c8043 0x76a008c0111cc9) (w 0x164c0554033808e 0x13e00180010d4a 0x171c1a485030ae9 0x3e6448e854f1c1a)) (q (w 0x743528ecb1df6 0x13c0018001085e 0x1eea02ac011009a 0x1040238187038a) (w 0x722033c9571962 0xb642438325145a 0x31431987350c6a 0x17cc10e84c480d3))) (q (q (w 0x409d84ad00d2 0xc0028067042a 0x4ec0628ba5085a 0x244402786a50022) (w 0x13402a8ced0006 0x1e8c05c8bbc80cf 0x29a43a08d6b09ae 0x1f1c20481d50e9a)) (q (w 0x19c3f787ed0fca 0x2444027842f000a 0x13402a8ced0006 0x272033c0110276) (w 0x19c3ef893d0692 0x33b4488804f0bd2 0x19e293804d00aa 0x153c706822f01e9)))) (q (q (q (w 0x19c77d8f99123a 0x1402780551222 0x1340018011085e 0x13600186a71cca) (w 0xc04a83cb0021 0x14d45494011809a 0x17cc31980b30c6a 0x4d40e1825710a2)) (q (w 0x89c35284b3035a 0x354c15a891c809b 0x25c7f48373009a 0x2540c18001000a) (w 0x54c6fb86a10d4a 0x642026c0030022 0x1347778e0b0336 0x13600186a70022))) (q (q (w 0x95c05082dd0851 0x63409d801f030a 0x43528200803f 0x1340018011031a) (w 0xdcc0d3891c809f 0x1435086a50292 0x13400f842f0306 0x400180950022)) (q (w 0x5a00fc021009e 0x4400180950002 0x7c494801f009a 0x24e41588a8e8007) (w 0x20ac46a8ca31c2a 0x5e3a18d5a8023 0x255c34d89931591 0x7e41a90331e2a))))) (q (q (q (q (w 0x2a3c2c883391d99 0x2a6436e40218346 0x15a026c10508de 0x82027c7691302) (w 0x3c944a2801f01a2 0x20d446f903310ca 0x1b200fc0050002 0x48403140218ac2)) (q (w 0x227c45788a91d06 0x15642088a1112a 0x400181130339 0x1dac509804280af) (w 0x1a6c01186db0e92 0x1466288db19e2 0x388a011c0d10002 0xac403783431bf6))) (q (q (w 0x238c03c88da80c7 0x1bc182866080cf 0xd0c27986431d8e 0x14c0f3840712b6) (w 0x3446b386db1332 0x89401784d680d3 0x1a410a840910ce 0xd8c24381dd08d2)) (q (w 0x359c36d8a3115e2 0x2444068800500a6 0x1ffc7cf402f80ce 0x5da033c52d0af6) (w 0x1b8453480098012 0x2b02034c7590e9a 0x5c46f406d849a 0x3a7403d8cba802f)))) (q (q (q (w 0x1844b58feb1e46 0x1400b8ead0026 0x24e42f6893e8027 0x1d3402f801311aa) (w 0x1b4c54b86fd0e26 0x2e5c36c86dd0dae 0x1540a4800501a2 0x358403e8117026a)) (q (w 0x244432c80050002 0x9942ea401380ae 0x79c5008e671ab2 0x14c2378407009a) (w 0x1bc19c82b101a2 0x7c01180110562 0x196400285e901a2 0x1402a80119222))) (q (q (w 0x263200bc01300ae 0x1bdc5488755058a 0x1d7c3b0804b0e02 0x16446ac85c90b96) (w 0x13c73d82b110ce 0x20d46d9883b042a 0x208440e882b1062 0x4c00b8817105a)) (q (w 0x17a400080571222 0x4e35480050a4e 0x5e2ab8a0b0bd9 0x19a011c4f3007d) (w 0xf8443e403f89e6 0x1a740008593009b 0x50c43e40558026 0xc030c00100af)))))) (q (q (q (q (w 0x24da037c69d00cf 0x244400280d1005e 0x1adc153806c805f 0xd441a68a910d0e) (w 0x33c034803f0212 0x3a0c45780790192 0x225444f88ad114a 0x244401788411142)) (q (w 0x183c29385e900de 0x4c34e8055000a 0xfc02b8910805f 0x2b4441588391076) (w 0x402a802f1042 0x4e009869d0006 0xf7c48c869d10f9 0x2f22009c0010026))) (q (q (w 0x14c2378725019a 0xac44a8886f1262 0x2d843498a64805f 0x14c23780cd206e) (w 0x1454002802f0562 0x38343948cad0006 0x445c8402f9aa6 0x164c25089188023)) (q (w 0x405680558002 0x4c01740578026 0x4c008402f80ae 0x4c6a9802f00ae) (w 0x356c2958e4a8023 0x400283c30172 0x3442798e72805f 0x14662802f1222)))) (q (q (q (w 0x234c44a80011ac2 0x4c46a88df11c6 0xd0c7cc402f8022 0x15448880d1014a) (w 0x440008d61005e 0xbe0098b910026 0x40dc77d85c7035d 0x147cc834313ae)) (q (w 0x1ca45c88cad0002 0x460098011005e 0x7fc0fe808f0779 0x35c23b830703da) (w 0xc002828106ca 0xbe038800104aa 0x1a74008c0110d52 0x164c250887c80ab))) (q (q (w 0x8c7cc40578002 0x244402a80131c1a 0x15402b891101a2 0x21f2011c0131722) (w 0x1e477d40578002 0x24440688e0d1f32 0x145c8806700d3 0x354c02a80230026)) (q (w 0x353c03540238026 0x36bc13b81d70c12 0xcdc1b0835707ae 0x1b5c37e87130112) (w 0x1404080530dba 0x4038869d0006 0x4c6a980230022 0x9c69f0023))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589363),(1,1589400),(2,1589294),(3,12281938034),(4,454664764257413558768735467844248698806286),(5,594280739987681627870490787887),(7,1761313),(8,8670978627625534341152),(9,9187537001285302861856),(10,8486511197880333598752),(11,309519165554777856006091440157),(12,136354610036850),(14,120410952949874),(15,326709291484242628351649723913166444224544),(16,129207314784413),(18,15705358438),(19,864778000343646241),(20,871584749322729942455895457824),(21,3568530311641635819797157393001582385713922080),(23,1121525512852209847),(24,106664574533778),(25,34155733486820580630200337),(26,8486511185785705512993),(27,747785302792677597004547088426),(28,36574175471427283524567054),(29,41376602795179631681776243646213005342),(30,747788327764030722479936454703),(31,37783396411919996394340384),(33,7261949482789720653145746348302358),(34,123707273224246),(36,6937198172228675830880256253231135),(38,1117016967100252274),(39,888875104272480818372155203616),(43,16644587666),(44,8782825624177350876732100889018382),(45,1058443780578058394),(46,11946639403),(47,1360219041746509859),(48,1117019165855072409),(49,41210733274185560796822513476371210262),(50,12214255649),(51,136354878644418),(52,5030607101831575182701303045554207),(56,129208120000695),(57,34154552733070276633559071),(58,8486511185786645037089),(60,299612622925977292534741983254),(62,8855495628301308280986),(63,720663361889632303),(64,1288136158337040415),(65,4206335084793312657414),(66,981902379531255922),(67,120410080534621),(68,91282385756982302259732494),(69,968380585398755392),(71,100616723734642),(73,34457706651298199509360650),(74,1581239),(75,136355214319810),(77,75263712904279538611200114),(83,9150571452794127147122),(86,75264487766638967366795378),(87,1008911880251473953),(88,480374538308458649909121646624),(91,126458535305318),(93,986407080079597715),(121,3467930593980750763121010901399480620403843119),(125,1008911880318836769),(129,1116999372498002075),(131,1013430326977052786),(135,8855446067260836151329),(154,14698127515),(157,14698143899),(158,14698111123),(164,1277980),(168,9187559518181646008353),(170,1058472921126355058),(171,9150593986729276547159),(172,74962256311735310140063858),(193,704545),(196,101716906573991),(212,1008911880117420065),(216,4868332945539499690824945931583520),(235,15772000427),(248,888878731603387023764096483376),(249,309519165554813896897805541390),(259,1008911880251654177),(270,13020586098),(280,4169401060404111015953),(286,12617924762),(291,11946770586),(296,1378164161628233746),(298,12282388594),(299,12013690994),(300,1925315),(309,747788327763751478406345515036),(315,100616924930162),(318,128658296201287),(320,1121496924475826326),(331,824258247879999602),(336,87971601784979),(342,819743103783215158),(353,123705729687699),(369,100616455241842),(390,594280740356571452454466150447),(410,100615649935474),(444,103364428980338),(445,120960977617053),(453,1117016964818460786),(460,4868347812305910135883642096189487),(461,103371643899066700337438802),(471,91284894117780385517895718),(485,12215115830),(489,1058449278807416946),(493,8302021240248908120221),(513,116561924391106),(522,87421443268753),(528,873801692541608093),(531,986375740105891982),(533,118208171581593),(543,1364706691409035286),(551,86871082655759),(556,72542633375177580191539238),(557,1080969473349263407),(569,100616790753394),(573,1013426478418247825),(588,1080951332012187760),(604,1013429226861772953),(607,136354609651826),(612,1121515617918664857),(643,1121522765482598514),(644,8486367044206531452959),(669,886437612163876186140134916160),(679,123159933321309),(680,4665404862538723675837768451358734),(693,9150449851753615007760),(713,129208120270962),(723,36574175471427285001044000),(730,8338914727845632065650),(736,1099002567986659442),(754,888878731603387024313852297264),(758,96718677764131256539545629),(759,1080950782457413665),(773,9150593972440189042721),(798,1058473471284658290),(820,1823976541990764550),(845,10551929453568162258958),(860,3837386685927330725902),(862,3514655),(863,3547439),(875,3383583),(879,9150593972441799458873),(894,3481903),(903,3547447),(904,8782530966035846037480816169443342),(909,3547457),(912,1008911880251637793),(916,1966192),(931,3514711),(941,15436234854),(955,16107323504),(958,299615645646426766220542205984),(964,16644194424),(967,1917074),(970,15705358563),(990,15704653840),(997,986407080079573106),(1061,12886097984),(1069,15033581664),(1075,13208337187767973240879),(1086,136352462159986),(1089,34155991763780352531103776),(1119,968379483269816384),(1160,1753174),(1164,131957167505554),(1172,1917146),(1179,1835104),(1188,1058473471284396146),(1193,873792346625613975),(1216,3383655),(1221,9150621011627119288416),(1225,2941215),(1228,3449209),(1230,299616552525263421529146122272),(1234,3383599),(1248,3481959),(1259,11806425149669892284448),(1266,886440030384621484789832400926),(1268,1288055334031802390),(1269,1020099166546597742856454406176),(1272,11437526296992653131814),(1273,12322934004627232448526),(1278,13023865240132715405329),(1280,19647258394216945615552526),(1282,12215009334),(1286,3481935),(1289,3449143),(1293,1196156),(1295,1445681871819423758),(1304,3449175),(1320,1589806406616612896),(1334,106394622413788640529014816),(1346,13208413754460270542886),(1357,15705047104),(1382,96718529974000387191210001),(1384,9150449851754554531870),(1400,3449191),(1416,87971601793039),(1430,15704965174),(1468,129204025581643),(1479,309521583996816496009782427728),(1480,14631223350),(1527,34155991687204313848217632),(1541,123707272855606),(1545,10671595675),(1602,1035913683047817277),(1617,8486511180284925698087),(1619,15436669065),(1622,14631305280),(1623,12323433926726932578318),(1634,864777994169081871),(1646,1035914781552861214),(1656,1035945574924869696),(1692,37783101264002722077868049),(1703,792352958149339777467081490464),(1705,14631026718),(1708,31133049948863736691679246),(1712,1058472916629209118),(1718,1008893188419584033),(1723,131956428898385),(1751,124806650757288),(1753,1080950778497736734),(1789,9150620988537844391975),(1793,12322888959833321889823),(1794,11437373169657520111647),(1797,15705309280),(1798,15034171488),(1802,1008893184392421391),(1835,1504313883556061254),(1842,234),(1853,13208332681419566800943),(1857,819741997224288271),(1878,96722920708922994317451296),(1889,100615582834718),(1890,16108044400),(1893,16107913328),(1900,9187311809207024689182),(1905,534854175943384603354314457224),(1911,15704768542),(1916,14630912016),(1917,15436824678),(1934,299615645461810701747874029590),(1940,981863889644150799),(1991,11843318655411846119453),(1996,16644784248),(1997,16644915320),(2027,12987016787981905428497),(2075,1035947773276839975),(2078,26297162157928486757777430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576201 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3440028063003d 0x4c00081588047 0x1f2a02ac0110d46 0xc000850f117e) (w 0x1a6c4c9886680c7 0x237c2e380631222 0x1a8c002889511b6 0x4c4718011198a)) (q (w 0x21f2031c00500aa 0xc000850f0176 0x8e351802280d7 0x1c4c39b86d70011) (w 0xac42f68a010e22 0x3a0c3fb8c0b0752 0x22844578045114a 0x149c00280231082))) (q (q (w 0x154031806b1222 0x2600980110bd2 0x8e46f85c708b1 0x1ca022c0091959) (w 0x1ca481b8f990686 0x240aa80050d46 0x11400980110002 0x7c2004c0091722)) (q (w 0x7c009c9e50562 0x20e403589110d46 0x17a441d869f15a2 0x20c410a88210022) (w 0x2440e80011ac2 0x260048d53000a 0x32b428780df0f95 0x353c471853b19e2)))) (q (q (q (w 0x9dc0eb83d30506 0xd5c1c58daf0b1e 0x1c4c044833706c2 0x1b7436b8af10dfa) (w 0xc04080530db6 0x1c400280010d46 0x1794542401f805e 0xcc466e820b066e)) (q (w 0x1ac761882705c6 0xac400382550006 0x20d441c85c7000a 0x1c441880010d46) (w 0xbc00f88211aa6 0x1f2003c0110012 0x9c6568009826a 0x4634e80070002))) (q (q (w 0x1c2c984bf040d 0x46008801f8002 0xbe5188af10085 0x27cc39b87310e1e) (w 0x3c0028cc519e2 0x34403a88d50306 0x1c03280110306 0x11634e810e8087)) (q (w 0x2de2021c0070086 0xa4c7018e7b0496 0x1d1435f8a0d1382 0x60c0248cc50e92) (w 0x140038065042a 0x235400880750086 0x40564011800e 0x1c013800f0012))))) (q (q (q (q (w 0x2600f869d0002 0xa4437d8a13005d 0x140c18e150812 0x1940c180d10562) (w 0x1d400881a11946 0x11400280070012 0x13bc049401f800e 0xa4c26b84d9005a)) (q (w 0x38542048e0313d2 0x283435e87470cee 0x3814385870d0dfa 0x328c00f860b0dbe) (w 0x440d0800900ea 0x9c0a2800501a2 0x2bc0c180650002 0x10fc01b4009800e))) (q (q (w 0x91c0b0824b06f6 0x100c00d8115047a 0x132409a80050136 0x358466e80030042) (w 0x395c2a140118002 0x40f43858487141a 0x3b64008401b864a 0xc00d82d900b6)) (q (w 0x4d40028831042a 0x460008d6119ba 0x1bd43b586bf075d 0x20c33482611cf6) (w 0x4405c80cb0076 0xac46ac804b00a2 0x6342f481511b66 0x85441088170306)))) (q (q (q (w 0x140328d611062 0x1c01380210992 0x1c8434e80030002 0x354c004882b000e) (w 0x17414940118012 0x6e16c8005042a 0x18fc243858f0b81 0x2bc4330839b1cf6)) (q (w 0x400289991462 0x1e2c3228660803f 0x39ec382898104a2 0x400280830cd2) (w 0xb4025801a805b 0x234069801f0df6 0x3cc4f8832305b2 0x17a4293813519ba))) (q (q (w 0x208440b80af004e 0x46b08831042a 0x13cc568800500ca 0x1c0c180110c16) (w 0x246a980091056 0x406b84728013 0xa5c0c440118006 0x75c00882e30662)) (q (w 0xc0008255011e 0x4434f80088023 0x6e0008007004e 0x113c22d8d590a11) (w 0x106c233847b0c7a 0x12e420183db084a 0x1409a8021020e 0x1a8c0328183031a)))))) (q (q (q (q (q (w 0x9c00180110012 0x3bea00fc001000e 0x44004801f02aa 0x860038001004e) (w 0x3e6476583431e39 0x840c180d10812 0x6c00f8005195a 0x4403280090d46)) (q (w 0x7e0038001004e 0x20d441c82150025 0x3584418883b15a2 0x1a8c00d801f1042) (w 0x9c00880650012 0x40028007001e 0x4ec03e40079cca 0xa8448c40098d3a))) (q (q (w 0x82c01540118006 0x171438d86bf1292 0x1d6419c895110de 0x3f5c11880171106) (w 0x17a400081490a9e 0x6dc23c80050562 0x3b2c00881bf1df2 0xf2c0048e0d195a)) (q (w 0x2600380030d3a 0x32bc2be842d010d 0xac402c87370eb2 0x1ef4009c479008e) (w 0x399200dc9291c16 0x25c73240098012 0x1dda004c009003f 0x4473240218932)))) (q (q (q (w 0x1a740038009031a 0x11bc6ac4009803e 0x61c3ad82ad0082 0xc20a81bf000a) (w 0x4ec04240119222 0x4442d401f8002 0x238c10a80228023 0x6c2011c89511b6)) (q (w 0xca013c6df1316 0x204c49787c30a9a 0x3e3c135402d9bf6 0x27ac4d2834313ae) (w 0x22942a685a6805f 0x269401e802f0fee 0x1ca4013802d13d6 0xc000842b003a))) (q (q (w 0x8c6bb845b000e 0x91a013c0050012 0x87400180b112a6 0x84001402d8002) (w 0xbe09d802c8043 0x141c2738ca71dc5 0x406e842b0a2a 0xce0018415037e)) (q (w 0x1054019801f0059 0x212c01082b10006 0x140038003082a 0x14045800a805b) (w 0x2e004802d000e 0xbf41e582150055 0x3ab41e3805f190a 0x1d642ce871b0d7e))))) (q (q (q (q (w 0x10ac002857d1106 0x153c7068003000e 0x1c001842b003a 0xb422d80010bd2) (w 0xae00580050012 0x1542009c0130f49 0x109c1ca80411a72 0xc00981b70842)) (q (w 0x3562009c005002e 0x4c5c889271e52 0x244400a830d0cee 0x1422d80070056) (w 0x240168d770016 0xd0c5f7400b8e52 0x3e645c8846f0b8e 0xac40178e0d1df6))) (q (q (w 0xc20a80211096 0x5e0048005000e 0x4c0ab8f2903e5 0x5418683990cee) (w 0x35dc01180271222 0x5c22d8009000e 0x24a2005c0050016 0x8442582b1005e)) (q (w 0x140038003082a 0x6c76240138016 0x1400580131536 0x3ec008400b800e) (w 0x14010884b0562 0x634150800f0012 0x4600380030016 0x35dc6ac8c131621)))) (q (q (q (w 0x4401a845b0352 0x2c0c6818300ca 0x2e0048007000a 0x1a74001841510f9) (w 0x87401840118002 0x440054013803e 0x11c50f4011800e 0xabc7cc9037159a)) (q (w 0x5e1e58cad1df2 0x434e8005003a 0x240058011000e 0x1ec44fe80288037) (w 0xfa00ec8d511b6 0x7e3dc87c30ad6 0x24dc1d48a5114d9 0x7400f82af0292))) (q (q (w 0x54488869d000a 0x2c00880090036 0x1409d807f036e 0x5c00880070006) (w 0x4400580070d3a 0x1fa004c009000a 0x240d4818d1826 0x2600380050022)) (q (w 0x25a005c2c31095 0x1a7c00440118d3e 0x1df43448a1a802b 0x3e642e38343133a) (w 0xac40178b911df6 0x4416180050042 0xc00380090016 0x399400486a3002a))))))) (q (q (q (q (w 0xb0c00080128017 0x24005800f0006 0xa040814009800e 0x2412a80db066a) (w 0x1e0018001000e 0x1c2c986a10099 0x1a8400340098002 0x260048e648017)) (q (w 0x3e005800300c2 0x412b80a706f1 0x34403c401180ae 0x281442d87890027) (w 0x2544888005016e 0x3c008813d000e 0x16c200ac0090016 0x337410a85c7009e))) (q (q (w 0x20ac4188839106a 0x240028527103a 0x17a400a8007012a 0x1a9400789110016) (w 0x13cc5c74015800e 0x36cc2ab88311072 0x17bc0a48937032a 0x2c00881351ada)) (q (w 0x5400789110012 0x3e6a007c0070d4a 0x947058b2d0026 0x1c04a80051dde) (w 0x1e5400585b51222 0x25400780010012 0x14c01c4011800e 0x3b147cd827d042a)))) (q (q (q (w 0x19477780251c16 0x16d448880050022 0x400487950016 0x1a940038095001e) (w 0x2c0334009800e 0x164c3508018801f 0x3c008c0070002 0x146a98b9100d2)) (q (w 0x25400880090016 0x171c35c400f800e 0x1477d90371f32 0x38342378007012a) (w 0x60c00280531d96 0x24005800f1aa6 0x24a400386a50022 0x1a8443e40058012))) (w 0xc0e082a10002 0x1c3538005000e 0x2001c00d0003 0x1878f04b2))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h39 h55 h59 h61 h67 h69 h95 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576201 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3950,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z909 82),(R u98 Z1742 98),Z2767⟩,⟨⟨Z405,Z4025,Z405,Z405⟩,(R u82 Z1119 82),Z2056,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z604,Z4095,Z604,Z604⟩,(R u18 Z1303 18),Z2241,Z3543⟩,⟨Z761,(R u61 Z1467 61),(R u128 Z2473 128),Z3831⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3966,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z961,(R u98 Z1829 98),Z2912⟩,⟨⟨(R u65 Z447 65),Z4042,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1180 u95 95) u119 119),Z2106,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z630,Z4124,Z630,Z630⟩,(R (R Z1364 u31 31) u59 59),Z2269,Z3635⟩,⟨Z787,Z1512,(R u34 (R u18 Z2561 18) 34),Z3881⟩⟩,⟨⟨⟨Z300,Z3983,Z300,Z300⟩,(R u82 Z1009 82),(R u34 Z1912 34),Z2966⟩,⟨⟨Z519,Z4059,Z519,Z519⟩,Z1213,(R u98 Z2154 98),Z3341⟩,⟨⟨(R Z666 u69 69),Z4141,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1400,(R (R Z2326 u111 111) u125 125),Z3716⟩,⟨Z809,Z1617,(R (R Z2645 u119 119) u123 123),Z3915⟩⟩,⟨⟨⟨Z362,Z4006,Z362,Z362⟩,Z1076,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z550,Z4076,Z550,Z550⟩,Z1265,(R Z2218 u111 111),Z3467⟩,⟨⟨Z716,Z4159,Z716,Z716⟩,Z1428,Z2364,Z3774⟩,⟨Z830,(R u34 (R u1 Z1668 1) 34),Z2682,Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3954,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R Z916 u66 66) 82),(R u39 Z1763 39),Z2783⟩,⟨⟨(R u1 Z414 1),Z4029,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1129,Z2068,(R u61 Z3182 61)⟩,⟨⟨Z611,Z4099,Z611,Z611⟩,(R u82 Z1319 82),Z2253,Z3575⟩,⟨(R (R Z775 u95 95) u111 111),Z1490,(R u128 Z2478 128),Z3854⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3971,(R u1 Z211 1),(R u1 Z211 1)⟩,Z970,(R u98 Z1840 98),(R u61 Z2931 61)⟩,⟨⟨Z455,Z4046,Z455,Z455⟩,Z1186,Z2115,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨Z643,Z4128,Z643,Z643⟩,Z1370,(R u61 Z2282 61),Z3661⟩,⟨Z791,Z1516,(R u98 (R u82 Z2587 82) 98),Z3899⟩⟩,⟨⟨⟨(R u39 Z315 39),Z3987,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1021,(R u34 Z1922 34),Z2990⟩,⟨⟨Z525,Z4063,Z525,Z525⟩,Z1217,(R u98 Z2161 98),Z3399⟩,⟨⟨Z694,Z4147,Z694,Z694⟩,Z1404,Z2331,Z3724⟩,⟨Z813,(R (R Z1631 u31 31) u64 64),Z2653,Z3919⟩⟩,⟨⟨⟨Z383,Z4011,Z383,Z383⟩,(R u18 Z1083 18),(R u39 Z2013 39),(R u128 Z3110 128)⟩,⟨⟨(R Z559 u67 67),Z4082,(R Z559 u67 67),(R Z559 u67 67)⟩,Z1273,(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨⟨Z720,Z4163,Z720,Z720⟩,Z1436,(R Z2378 u126 126),Z3791⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1694 65) 98),Z2700,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3958,(R u1 Z89 1),(R u1 Z89 1)⟩,Z926,Z1799,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),(R Z4033 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1154 u31 31) u55 55),Z2091,(R u61 Z3186 61)⟩,⟨⟨Z615,Z4114,Z615,Z615⟩,(R u82 Z1328 82),Z2257,Z3613⟩,⟨Z779,(R Z1498 u125 125),Z2513,Z3863⟩⟩,⟨⟨⟨Z261,Z3975,Z261,Z261⟩,(R u18 Z983 18),Z1877,Z2948⟩,⟨⟨Z498,Z4050,Z498,Z498⟩,Z1191,(R u34 Z2125 34),Z3324⟩,⟨⟨Z650,(R Z4132 u126 126),Z650,Z650⟩,(R (R Z1390 u95 95) u123 123),(R u61 Z2295 61),Z3683⟩,⟨Z795,Z1532,(R (R Z2619 u55 55) u59 59),Z3903⟩⟩,⟨⟨⟨(R u39 Z319 39),Z3991,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1051,(R u98 Z1938 98),(R Z3012 u126 126)⟩,⟨⟨Z531,Z4068,Z531,Z531⟩,Z1225,Z2179,Z3449⟩,⟨⟨Z704,(R Z4151 u126 126),Z704,Z704⟩,Z1412,Z2341,Z3760⟩,⟨Z817,(R u128 Z1648 128),Z2665,Z3923⟩⟩,⟨⟨⟨Z392,(R Z4016 u126 126),Z392,Z392⟩,(R u18 Z1094 18),(R u39 Z2020 39),(R Z3121 u123 123)⟩,⟨⟨Z565,Z4086,Z565,Z565⟩,Z1282,Z2228,Z3517⟩,⟨⟨Z724,(R Z4167 u126 126),Z724,Z724⟩,Z1442,Z2435,Z3799⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1730 98),Z2736,Z3940⟩⟩⟩,⟨⟨⟨⟨Z184,Z3962,Z184,Z184⟩,Z941,(R u34 Z1813 34),(R u128 Z2896 128)⟩,⟨⟨(R u65 Z440 65),Z4037,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1161,Z2097,Z3197⟩,⟨⟨Z619,Z4120,Z619,Z619⟩,Z1337,Z2265,Z3618⟩,⟨Z783,Z1502,Z2539,Z3868⟩⟩,⟨⟨⟨Z293,Z3979,Z293,Z293⟩,(R u82 Z999 82),Z1905,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,Z1202,(R u98 Z2145 98),Z3333⟩,⟨⟨Z657,Z4137,Z657,Z657⟩,Z1395,Z2311,Z3697⟩,⟨Z805,(R Z1548 u126 126),Z2636,Z3909⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z3998,(R (R (R Z348 u67 67) u69 69) u103 103),(R (R (R Z348 u67 67) u69 69) u103 103)⟩,(R Z1070 u69 69),(R u98 Z1948 98),Z3071⟩,⟨⟨Z542,Z4072,Z542,Z542⟩,Z1235,(R (R Z2196 u47 47) u59 59),Z3462⟩,⟨⟨Z710,Z4155,Z710,Z710⟩,Z1424,Z2356,Z3764⟩,⟨Z821,(R Z1653 u95 95),Z2678,Z3927⟩⟩,⟨⟨⟨Z401,Z4020,Z401,Z401⟩,(R u82 Z1109 82),Z2031,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z593,Z4091,Z593,Z593⟩,(R u18 Z1293 18),Z2233,Z3536⟩,⟨(R (R Z749 u31 31) u47 47),(R u61 Z1454 61),(R (R Z2456 u47 47) u64 64),Z3826⟩,⟨(R u82 Z902 82),(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3951,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z910 82),(R u98 (R Z1745 u66 66) 98),Z2768⟩,⟨⟨Z406,Z4026,Z406,Z406⟩,(R u82 Z1120 82),Z2057,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z605,Z4096,Z605,Z605⟩,(R u18 Z1305 18),Z2242,Z3559⟩,⟨(R Z772 u111 111),Z1478,Z2474,Z3832⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3967,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z964 u67 67),(R u98 Z1836 98),(R u61 Z2918 61)⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1181 u95 95) u119 119),Z2109,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z632,Z4125,Z632,Z632⟩,(R (R Z1366 u31 31) u59 59),Z2270,Z3637⟩,⟨Z788,Z1513,(R u98 (R u82 Z2577 82) 98),Z3895⟩⟩,⟨⟨⟨Z308,Z3984,Z308,Z308⟩,(R u82 Z1010 82),(R u34 Z1916 34),Z2969⟩,⟨⟨Z520,Z4060,Z520,Z520⟩,Z1214,(R u98 Z2157 98),Z3388⟩,⟨⟨(R Z670 u69 69),Z4144,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1401,(R (R Z2328 u111 111) u125 125),Z3719⟩,⟨Z810,(R (R Z1628 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3916⟩⟩,⟨⟨⟨Z377,Z4008,Z377,Z377⟩,(R u18 Z1077 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z551,Z4077,Z551,Z551⟩,Z1267,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨⟨Z717,Z4160,Z717,Z717⟩,Z1429,Z2368,Z3784⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2692,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,Z1780,Z2789⟩,⟨⟨(R u1 Z417 1),Z4030,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1135,Z2076,(R u61 Z3183 61)⟩,⟨⟨Z612,Z4100,Z612,Z612⟩,(R u82 Z1322 82),Z2254,Z3577⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1495 u95 95) u125 125),(R u128 Z2480 128),Z3858⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3972,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z972 18),(R u98 Z1841 98),Z2932⟩,⟨⟨Z486,Z4047,Z486,Z486⟩,Z1187,Z2117,Z3317⟩,⟨⟨Z645,Z4129,Z645,Z645⟩,Z1375,(R u61 Z2284 61),Z3665⟩,⟨Z792,Z1527,Z2594,Z3900⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3988,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1023,(R u98 Z1932 98),Z2994⟩,⟨⟨Z528,(R Z4064 u126 126),Z528,Z528⟩,Z1218,Z2166,Z3434⟩,⟨⟨Z695,Z4148,Z695,Z695⟩,Z1406,Z2332,Z3756⟩,⟨Z814,(R Z1632 u64 64),Z2654,Z3920⟩⟩,⟨⟨⟨Z385,Z4012,Z385,Z385⟩,(R u18 Z1087 18),(R u39 Z2014 39),Z3112⟩,⟨⟨(R Z560 u67 67),Z4083,(R Z560 u67 67),(R Z560 u67 67)⟩,Z1274,Z2223,Z3495⟩,⟨⟨Z721,(R Z4164 u126 126),Z721,Z721⟩,Z1437,(R Z2379 u126 126),Z3792⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1695 65) 98),(R u61 Z2708 61),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3959,(R u1 Z99 1),(R u1 Z99 1)⟩,Z934,(R u34 Z1802 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4034,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1155 u31 31) u55 55),Z2093,(R u61 Z3187 61)⟩,⟨⟨Z616,Z4115,Z616,Z616⟩,(R u82 Z1329 82),Z2258,Z3614⟩,⟨Z780,(R (R Z1499 u95 95) u125 125),Z2525,Z3864⟩⟩,⟨⟨⟨Z262,Z3976,Z262,Z262⟩,(R u18 Z985 18),Z1886,Z2958⟩,⟨⟨(R Z509 u66 66),Z4051,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1192,(R u34 Z2128 34),Z3325⟩,⟨⟨Z651,Z4134,Z651,Z651⟩,(R (R Z1392 u95 95) u123 123),(R u61 Z2296 61),Z3684⟩,⟨Z796,Z1534,(R (R Z2620 u55 55) u59 59),Z3904⟩⟩,⟨⟨⟨(R u39 Z320 39),Z3992,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1053,(R u98 Z1942 98),(R Z3013 u126 126)⟩,⟨⟨Z532,Z4069,Z532,Z532⟩,Z1227,(R (R Z2191 u47 47) u59 59),Z3452⟩,⟨⟨Z705,(R Z4152 u126 126),Z705,Z705⟩,Z1413,Z2342,Z3761⟩,⟨Z818,(R u128 Z1650 128),Z2670,Z3924⟩⟩,⟨⟨⟨Z395,Z4017,Z395,Z395⟩,(R u82 Z1103 82),(R u39 Z2021 39),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z572,Z4087,Z572,Z572⟩,Z1285,Z2229,Z3521⟩,⟨Z735,Z1444,Z2446,Z3800⟩,⟨(R u18 Z896 18),(R u98 Z1731 98),Z2745,Z3942⟩⟩⟩,⟨⟨⟨⟨Z185,Z3963,Z185,Z185⟩,Z948,(R u98 Z1826 98),(R u128 Z2900 128)⟩,⟨⟨(R u65 Z441 65),Z4039,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1167,Z2100,(R Z3203 u64 64)⟩,⟨⟨Z620,Z4121,Z620,Z620⟩,Z1341,Z2266,Z3619⟩,⟨Z784,Z1503,(R u34 (R u18 Z2551 18) 34),Z3872⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z3980 u126 126),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u82 Z1000 82),(R u34 Z1906 34),(R Z2963 u125 125)⟩,⟨⟨Z513,Z4056,Z513,Z513⟩,Z1210,(R u98 Z2148 98),Z3335⟩,⟨⟨Z660,Z4138,Z660,Z660⟩,Z1397,Z2320,Z3703⟩,⟨Z806,(R Z1551 u126 126),(R (R Z2641 u119 119) u123 123),Z3912⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z4000,(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,(R Z1072 u69 69),(R u98 Z1950 98),Z3091⟩,⟨⟨Z544,Z4073,Z544,Z544⟩,Z1239,Z2198,Z3463⟩,⟨⟨Z713,Z4156,Z713,Z713⟩,Z1425,Z2357,Z3765⟩,⟨Z822,Z1659,Z2679,Z3929⟩⟩,⟨⟨⟨Z402,Z4021,Z402,Z402⟩,(R u82 Z1113 82),Z2052,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z594,Z4092,Z594,Z594⟩,(R u18 Z1297 18),Z2235,Z3539⟩,⟨(R (R Z750 u31 31) u47 47),(R u61 Z1456 61),(R (R Z2458 u47 47) u64 64),Z3828⟩,⟨(R u82 Z903 82),(R u98 Z1737 98),(R (R Z2752 u119 119) u125 125),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3952,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z912 82),Z1746,Z2778⟩,⟨⟨(R u1 Z408 1),Z4027,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1121 82),(R Z2058 u103 103),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z606,Z4097,Z606,Z606⟩,(R u18 Z1306 18),Z2250,Z3560⟩,⟨(R (R Z773 u95 95) u111 111),Z1479,(R u128 Z2475 128),Z3842⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3968,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z966 u67 67),(R u98 Z1837 98),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,Z2112,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z633,Z4126,Z633,Z633⟩,(R (R Z1367 u31 31) u59 59),Z2275,Z3639⟩,⟨Z789,Z1514,(R u98 (R u82 Z2583 82) 98),Z3896⟩⟩,⟨⟨⟨(R u39 Z309 39),Z3985,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1011 82),(R u34 Z1917 34),Z2978⟩,⟨⟨Z522,Z4061,Z522,Z522⟩,Z1215,(R u98 Z2158 98),Z3395⟩,⟨⟨Z671,Z4145,Z671,Z671⟩,Z1402,Z2329,Z3721⟩,⟨Z811,(R (R Z1629 u31 31) u64 64),Z2647,(R Z3917 u126 126)⟩⟩,⟨⟨⟨Z380,Z4009,Z380,Z380⟩,(R u18 Z1081 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u128 Z3108 128)⟩,⟨⟨Z554,(R Z4078 u126 126),Z554,Z554⟩,Z1268,(R Z2220 u123 123),Z3489⟩,⟨⟨Z718,(R Z4161 u126 126),Z718,Z718⟩,Z1430,Z2370,Z3787⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1689 65) 98),Z2697,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3956,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,(R (R Z1794 u67 67) u103 103),(R Z2805 u126 126)⟩,⟨⟨(R u1 Z420 1),Z4031,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1151 u31 31) u55 55),Z2077,(R u61 Z3184 61)⟩,⟨⟨Z613,(R Z4101 u126 126),Z613,Z613⟩,(R u82 Z1323 82),Z2255,Z3578⟩,⟨Z777,(R (R Z1496 u95 95) u125 125),(R Z2483 u111 111),Z3860⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3973,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z981 18),Z1852,Z2946⟩,⟨⟨Z488,Z4048,Z488,Z488⟩,Z1189,(R u34 Z2119 34),Z3318⟩,⟨⟨Z647,Z4130,Z647,Z647⟩,Z1381,(R u61 Z2286 61),Z3670⟩,⟨Z793,Z1528,(R (R Z2615 u55 55) u59 59),Z3901⟩⟩,⟨⟨⟨Z317,Z3989,Z317,Z317⟩,Z1026,(R u98 Z1936 98),Z2995⟩,⟨⟨Z529,Z4065,Z529,Z529⟩,Z1222,Z2170,Z3439⟩,⟨⟨Z702,Z4149,Z702,Z702⟩,Z1407,Z2333,Z3758⟩,⟨Z815,(R u128 Z1645 128),Z2655,Z3921⟩⟩,⟨⟨⟨Z386,Z4014,Z386,Z386⟩,(R u18 Z1088 18),(R u39 Z2016 39),(R u128 Z3114 128)⟩,⟨⟨(R Z562 u67 67),Z4084,(R Z562 u67 67),(R Z562 u67 67)⟩,Z1277,Z2224,Z3496⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,Z1439,(R Z2380 u126 126),Z3793⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1723 34),(R u61 Z2720 61),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3960 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,Z935,(R u34 Z1810 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4035,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1156,Z2094,Z3195⟩,⟨⟨Z617,Z4118,Z617,Z617⟩,(R u82 Z1331 82),Z2259,Z3616⟩,⟨Z781,Z1500,Z2537,Z3865⟩⟩,⟨⟨⟨Z287,Z3977,Z287,Z287⟩,(R u82 Z997 82),(R (R Z1900 u69 69) u103 103),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z510 u66 66),Z4052,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1197,(R u34 Z2132 34),Z3327⟩,⟨⟨Z654,Z4135,Z654,Z654⟩,(R (R Z1393 u95 95) u123 123),Z2307,Z3686⟩,⟨Z797,Z1538,Z2623,Z3905⟩⟩,⟨⟨⟨Z321,Z3996,Z321,Z321⟩,Z1058,(R u98 Z1943 98),(R Z3016 u126 126)⟩,⟨⟨Z539,Z4070,Z539,Z539⟩,Z1228,(R (R Z2193 u47 47) u59 59),Z3458⟩,⟨⟨Z707,Z4153,Z707,Z707⟩,Z1421,Z2343,Z3762⟩,⟨Z819,(R u128 Z1651 128),Z2671,Z3925⟩⟩,⟨⟨⟨Z399,Z4018,Z399,Z399⟩,(R u82 Z1107 82),Z2025,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z588,Z4089,Z588,Z588⟩,Z1287,Z2230,Z3524⟩,⟨(R (R Z747 u31 31) u47 47),Z1446,Z2448,Z3813⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1732 98),(R (R Z2747 u119 119) u125 125),Z3943⟩⟩⟩,⟨⟨⟨⟨Z187,Z3964,Z187,Z187⟩,Z950,(R u98 Z1827 98),(R u128 Z2903 128)⟩,⟨⟨(R u65 Z443 65),Z4040,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1177 u95 95) u119 119),Z2102,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z621,Z4122,Z621,Z621⟩,Z1349,Z2267,Z3620⟩,⟨Z785,Z1504,(R u34 (R u18 Z2557 18) 34),Z3874⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3981,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1007 82),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z515,Z4057,Z515,Z515⟩,Z1211,(R u98 Z2151 98),Z3337⟩,⟨⟨Z663,Z4139,Z663,Z663⟩,Z1398,(R (R Z2323 u111 111) u125 125),Z3704⟩,⟨Z807,(R Z1552 u126 126),(R (R Z2642 u119 119) u123 123),Z3913⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z4003,(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,(R Z1074 u69 69),Z1955,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z545,Z4074,Z545,Z545⟩,Z1260,Z2211,Z3464⟩,⟨⟨Z714,(R Z4157 u126 126),Z714,Z714⟩,Z1426,Z2359,Z3769⟩,⟨Z823,(R u34 (R u1 Z1663 1) 34),Z2680,Z3930⟩⟩,⟨⟨⟨Z403,Z4023,Z403,Z403⟩,(R u82 Z1114 82),Z2053,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z599,Z4093,Z599,Z599⟩,(R u18 Z1299 18),Z2236,Z3540⟩,⟨Z751,(R u61 Z1457 61),(R (R Z2459 u47 47) u64 64),Z3829⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),Z2753,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3953,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z914 82),(R u39 Z1751 39),Z2782⟩,⟨⟨(R u1 Z411 1),Z4028,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1126,Z2064,(R u61 Z3149 61)⟩,⟨⟨Z607,Z4098,Z607,Z607⟩,(R u82 Z1316 82),Z2252,Z3572⟩,⟨(R (R Z774 u95 95) u111 111),Z1481,(R u128 Z2477 128),Z3848⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3970,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z967 u67 67),(R u98 Z1839 98),Z2922⟩,⟨⟨(R u65 Z452 65),Z4045,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1184,Z2114,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z634,Z4127,Z634,Z634⟩,Z1369,Z2276,Z3641⟩,⟨Z790,Z1515,(R u98 (R u82 Z2586 82) 98),Z3897⟩⟩,⟨⟨⟨(R u39 Z310 39),Z3986,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z1012 82),(R u34 Z1918 34),Z2981⟩,⟨⟨Z524,Z4062,Z524,Z524⟩,Z1216,(R u98 Z2160 98),Z3397⟩,⟨⟨Z680,Z4146,Z680,Z680⟩,Z1403,Z2330,Z3722⟩,⟨Z812,(R (R Z1630 u31 31) u64 64),Z2652,Z3918⟩⟩,⟨⟨⟨Z382,Z4010,Z382,Z382⟩,(R u18 Z1082 18),Z2011,(R u128 Z3109 128)⟩,⟨⟨Z557,Z4081,Z557,Z557⟩,Z1271,(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨⟨Z719,Z4162,Z719,Z719⟩,Z1432,(R Z2376 u126 126),Z3789⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1692 65) 98),Z2699,Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3957,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z924,(R (R Z1795 u67 67) u103 103),Z2859⟩,⟨⟨(R u1 Z421 1),Z4032,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1153 u31 31) u55 55),Z2089,(R u61 Z3185 61)⟩,⟨⟨Z614,(R Z4102 u126 126),Z614,Z614⟩,(R u82 Z1325 82),Z2256,Z3579⟩,⟨Z778,(R (R Z1497 u95 95) u125 125),Z2488,Z3861⟩⟩,⟨⟨⟨Z249,Z3974,Z249,Z249⟩,(R u18 Z982 18),(R u39 Z1866 39),Z2947⟩,⟨⟨Z497,(R Z4049 u126 126),Z497,Z497⟩,Z1190,(R u34 Z2122 34),Z3321⟩,⟨⟨Z648,Z4131,Z648,Z648⟩,(R (R Z1389 u95 95) u123 123),(R u61 Z2293 61),Z3680⟩,⟨Z794,Z1529,(R (R Z2616 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨(R u39 Z318 39),Z3990,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1048,(R u98 Z1937 98),Z3001⟩,⟨⟨Z530,Z4066,Z530,Z530⟩,Z1224,Z2174,Z3445⟩,⟨⟨Z703,Z4150,Z703,Z703⟩,Z1411,Z2339,Z3759⟩,⟨Z816,(R u128 Z1647 128),Z2656,Z3922⟩⟩,⟨⟨⟨Z391,(R Z4015 u126 126),Z391,Z391⟩,(R u18 Z1089 18),(R u39 Z2019 39),(R u128 Z3115 128)⟩,⟨⟨(R Z564 u67 67),Z4085,(R Z564 u67 67),(R Z564 u67 67)⟩,Z1280,Z2226,Z3498⟩,⟨⟨Z723,(R Z4166 u126 126),Z723,Z723⟩,Z1440,(R Z2381 u126 126),Z3794⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),Z2732,(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3961,(R u1 Z102 1),(R u1 Z102 1)⟩,Z937,(R u34 Z1811 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4036,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1158,Z2096,Z3196⟩,⟨⟨Z618,Z4119,Z618,Z618⟩,(R u82 Z1332 82),Z2262,Z3617⟩,⟨Z782,Z1501,Z2538,Z3866⟩⟩,⟨⟨⟨Z288,Z3978,Z288,Z288⟩,(R u82 Z998 82),(R (R Z1901 u69 69) u103 103),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z511 u66 66),Z4054,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1200,(R u34 Z2134 34),Z3328⟩,⟨⟨Z656,Z4136,Z656,Z656⟩,Z1394,Z2309,Z3688⟩,⟨Z804,Z1540,Z2624,Z3908⟩⟩,⟨⟨⟨Z334,Z3997,Z334,Z334⟩,Z1064,(R u98 Z1944 98),(R Z3017 u126 126)⟩,⟨⟨Z541,Z4071,Z541,Z541⟩,Z1234,(R (R Z2195 u47 47) u59 59),Z3460⟩,⟨⟨Z709,Z4154,Z709,Z709⟩,Z1423,Z2345,Z3763⟩,⟨Z820,(R u128 Z1652 128),Z2673,Z3926⟩⟩,⟨⟨⟨Z400,Z4019,Z400,Z400⟩,(R u82 Z1108 82),Z2028,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z590,Z4090,Z590,Z590⟩,(R u18 Z1290 18),Z2231,Z3525⟩,⟨(R (R Z748 u31 31) u47 47),Z1447,Z2453,Z3823⟩,⟨(R u82 Z901 82),(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3965,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z952,(R u98 Z1828 98),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z446 65),Z4041,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1179 u95 95) u119 119),Z2103,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z622,(R Z4123 u126 126),Z622,Z622⟩,(R (R Z1363 u31 31) u59 59),Z2268,Z3632⟩,⟨Z786,Z1510,(R u34 (R u18 Z2560 18) 34),Z3875⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3982,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1008 82),(R u34 Z1911 34),Z2965⟩,⟨⟨Z518,Z4058,Z518,Z518⟩,Z1212,(R u98 Z2152 98),Z3339⟩,⟨⟨(R Z665 u69 69),(R Z4140 u126 126),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1399,(R (R Z2325 u111 111) u125 125),Z3706⟩,⟨Z808,Z1606,(R Z2643 u119 119),Z3914⟩⟩,⟨⟨⟨Z353,Z4004,Z353,Z353⟩,(R Z1075 u69 69),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z548,Z4075,Z548,Z548⟩,Z1262,(R (R Z2217 u111 111) u123 123),Z3465⟩,⟨⟨Z715,Z4158,Z715,Z715⟩,Z1427,Z2362,Z3773⟩,⟨Z829,(R u34 (R u1 Z1666 1) 34),Z2681,Z3931⟩⟩,⟨⟨⟨Z404,Z4024,Z404,Z404⟩,(R u82 Z1115 82),Z2055,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z601,Z4094,Z601,Z601⟩,(R u18 Z1302 18),Z2240,Z3542⟩,⟨Z752,(R u61 Z1466 61),(R (R Z2460 u47 47) u64 64),Z3830⟩,⟨(R u82 Z907 82),(R u98 Z1740 98),Z2755,Z3948⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
