import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10939990040) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876149) (lf 14564270217) (lf 64329148555347)) (node (node (lf 43433863536651) (lf 16241680498) (lf 43433863536651) (lf 43433863536651)) (lf 1450157) (lf 101553901283135817486237712) (lf 3293443)) (node (node (lf 86871620378770) (lf 136354072559706) (lf 86871620378770) (lf 86871620378770)) (lf 63225610002451) (lf 5973286937) (lf 3522875)) (node (lf 18144022454287) (lf 12953542837) (lf 196819561496646) (lf 3309929))) (node (node (node (lf 79187223900077411688054791) (lf 10940022812) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 2751782921) (lf 120410416439435) (lf 66528306159669)) (node (node (lf 936836693155217544) (lf 12885426230) (lf 936836693155217544) (lf 936836693155217544)) (lf 96768768688294) (lf 6107586579) (lf 3244315)) (node (lf 17044376608787) (lf 7852171285) (lf 121510733373595) (lf 3244363)) (node (lf 18144022470673) (lf 35737953509409) (lf 1117020815994978472) (lf 3506545))) (node (node (node (lf 900803498022609030) (lf 10603642910) (lf 900803498022609030) (lf 900803498022609030)) (lf 32438747504683) (lf 15906480331) (lf 70926621024313)) (node (node (lf 10403111059) (lf 128655343566906) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 5973385237) (lf 3326245)) (node (lf 87421711769739) (lf 35737953558581) (lf 14832853197) (lf 3473751)) (node (lf 87045020344130017658339344) (lf 1679561) (lf 62129722712109) (lf 3539321))) (node (node (node (lf 15944059559947) (lf 12482723875) (lf 15944059559947) (lf 15944059559947)) (lf 129205167055019) (lf 114363102478534) (lf 2007261)) (node (node (lf 1237015) (lf 15704342595) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 5570617367) (lf 3277107)) (node (lf 8043618172539944263826) (lf 136901614280857) (lf 1859683) (lf 3473761)) (node (lf 352291) (lf 1646665) (lf 62129722499121) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (lf 3154452519) (lf 58829979623499) (lf 1666395641519816786)) (node (node (lf 43433863667727) (lf 102266258800686) (lf 43433863667727) (lf 43433863667727)) (lf 1941677) (lf 114912858284177) (lf 3449251)) (node (node (lf 1253401) (lf 16108003440) (lf 1253401) (lf 1253401)) (lf 92487031319405306755432466) (lf 136354006204616) (lf 3473729)) (node (lf 1288047087694594062) (lf 12550774941) (lf 1908841) (lf 3457387))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (lf 7046897705) (lf 1053955576194228362) (lf 16712114419)) (node (node (lf 7674638256168252833928) (lf 827446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 133605361361107) (lf 3359007)) (node (lf 32437539397651) (lf 1482901) (lf 120960977551514) (lf 3440975)) (node (lf 2214846489) (lf 11806492703664302850080) (lf 1630362445917274154) (lf 3473779))) (node (node (node (lf 2885787659) (lf 113260301500446) (lf 2885787659) (lf 2885787659)) (lf 58827831894059) (lf 14027432077) (lf 13872528070710125199416)) (node (node (lf 14161240211) (lf 12885450816) (lf 14161240211) (lf 14161240211)) (lf 91882494649641645356941328) (lf 16443416787) (lf 3244331)) (node (lf 120407060603027) (lf 35737953558553) (lf 14832738461) (lf 3391835)) (node (lf 88521357598865) (lf 1876173) (lf 16175177963) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 1335363) (lf 95118293082253) (lf 95118293082253)) (lf 8633913991695816810658) (lf 13893189830) (lf 8658034801)) (node (node (lf 2080579607) (lf 119860592590926) (lf 2080579607) (lf 2080579607)) (lf 132504104607889) (lf 188021991850006) (lf 3408183)) (node (lf 51129237069837) (lf 136901614182553) (lf 133056209641634) (lf 3162467)) (node (lf 1400995) (lf 5973352521) (lf 13577380161132188794928) (lf 9664225296)))) (node (node (node (node (lf 1105927) (lf 10201374744) (lf 1105927) (lf 1105927)) (lf 3154436103) (lf 58829979607051) (lf 16443662563)) (node (node (lf 26940249612303) (lf 119858445107246) (lf 26940249612303) (lf 26940249612303)) (lf 26941189349391) (lf 941365585509941392) (lf 3383707)) (node (node (lf 101715631349911) (lf 16644874360) (lf 101715631349911) (lf 101715631349911)) (lf 837768498751226002) (lf 51133398278171) (lf 3178821)) (node (lf 87971601793174) (lf 1581237) (lf 8121032777) (lf 3244397))) (node (node (node (lf 9740205152083657170950) (lf 15369207836) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749927) (lf 6241755211) (lf 9150688575524852891828)) (node (node (lf 5570224147) (lf 16241279030) (lf 5570224147) (lf 5570224147)) (lf 35737416622121) (lf 133055135768722) (lf 3490079)) (node (lf 50029859659795) (lf 31339772796951) (lf 6241869909) (lf 3178833)) (node (lf 2214830105) (lf 106115221553312) (lf 129207851638955) (lf 3309941))) (node (node (node (lf 2885902347) (lf 128653464518686) (lf 2885902347) (lf 2885902347)) (lf 90068884478223274941366282) (lf 44535523139655) (lf 16712114393)) (node (node (lf 46732801122323) (lf 15369502784) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 14564368533) (lf 3408175)) (node (lf 120407194820755) (lf 66524279136281) (lf 6241787937) (lf 3244381)) (node (lf 106113677893785) (lf 5302198343) (lf 15906726061) (lf 3473791))) (node (node (node (lf 25839664226315) (lf 14631067738) (lf 25839664226315) (lf 25839664226315)) (lf 3288703019) (lf 5436465225) (lf 8657969217)) (node (node (lf 3691175955) (lf 131955220676686) (lf 3691175955) (lf 3691175955)) (lf 1466419) (lf 729161) (lf 3522871)) (node (lf 121506572230805) (lf 172627285393450) (lf 958565) (lf 3408231)) (node (lf 1384611) (lf 14027399367) (lf 132507057660081) (lf 15369109520)))) (node (node (node (node (lf 4764852231) (lf 133051108442136) (lf 4764852231) (lf 4764852231)) (lf 92370185240710) (lf 120410416455883) (lf 16309313715)) (node (node (lf 82208726765350394861289480) (lf 131953073193006) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1360113478899384334) (lf 7718215763) (lf 3244303)) (node (node (lf 7969822186296669536392) (lf 133057014022256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825639475) (lf 1558296054712647706) (lf 3293509)) (node (lf 10738720918) (lf 1482909) (lf 136905372803273) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 136349911810076) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 5436448781) (lf 70926621122617)) (node (node (lf 10134659219) (lf 113262180548666) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 6241820755) (lf 3195173)) (node (lf 50031738707987) (lf 1396146674501828630) (lf 6241755165) (lf 3342675)) (node (lf 35736342700049) (lf 811075) (lf 1062978719843958954) (lf 3424633))) (node (node (node (lf 13624254603) (lf 11677319203) (lf 13624254603) (lf 13624254603)) (lf 129204361732267) (lf 1504246261309063238) (lf 136905641238745)) (node (node (lf 99516339658901) (lf 136352327729216) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607919) (lf 9003002018649834406036) (lf 3522863)) (node (lf 120409073868947) (lf 66524816023577) (lf 1585317652275527712) (lf 3318163)) (node (lf 864779649745649808) (lf 5302181895) (lf 8855504637150434525356) (lf 85771570872336))) (node (node (node (lf 43432789811215) (lf 15704809578) (lf 43432789811215) (lf 43432789811215)) (lf 7315267629) (lf 7583965261) (lf 3195139)) (node (node (lf 3691175943) (lf 15369715802) (lf 3691175943) (lf 3691175943)) (lf 63225878454323) (lf 8120901657) (lf 3391803)) (node (lf 14832378013) (lf 12550824107) (lf 2007269) (lf 3539303)) (node (lf 1482921) (lf 14564335817) (lf 132506990543024) (lf 136349106503696))))) (node (node (node (node (node (lf 1138823) (lf 95667712540696) (lf 1138823) (lf 1138823)) (lf 1026919682631073954) (lf 8560262142083443769480) (lf 64329148555315)) (node (node (lf 25840603750407) (lf 16643981347) (lf 25840603750407) (lf 25840603750407)) (lf 11879686285) (lf 132505178595533) (lf 3326211)) (node (node (lf 83573018345606) (lf 15704342629) (lf 83573018345606) (lf 83573018345606)) (lf 63225878437907) (lf 8120901657) (lf 3350935)) (node (lf 18144022421519) (lf 12953542829) (lf 196819561496614) (lf 3342697))) (node (node (node (lf 10134560903) (lf 95667980976156) (lf 10134560903) (lf 10134560903)) (lf 7046766631) (lf 129206509461643) (lf 66528305913909)) (node (node (lf 936845489248239752) (lf 548918) (lf 936845489248239752) (lf 936845489248239752)) (lf 11812593834) (lf 7718199315) (lf 3391773)) (node (lf 17044376608779) (lf 11363716797751741530132) (lf 120410684874907) (lf 3342667)) (node (lf 35736342749213) (lf 1441222253865271344) (lf 1925227) (lf 3539313))) (node (node (node (lf 900812294115631238) (lf 102265185058846) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827026571307) (lf 13758980237) (lf 70926620893241)) (node (node (lf 12013723795) (lf 131953878499386) (lf 12013723795) (lf 12013723795)) (lf 62126769446953) (lf 7852499029) (lf 3211559)) (node (lf 102815008792731) (lf 31339772813337) (lf 121510733389981) (lf 3490135)) (node (lf 88521357631641) (lf 1745097) (lf 62129722466349) (lf 3187075))) (node (node (node (lf 24740957921293) (lf 12483584058) (lf 24740957921293) (lf 24740957921293)) (lf 129204361715851) (lf 114363102478534) (lf 1941725)) (node (node (lf 17044108140563) (lf 16107044931) (lf 17044108140563) (lf 17044108140563)) (lf 106114751733905) (lf 188022394601542) (lf 3309875)) (node (lf 8043618172539944263818) (lf 106115288604825) (lf 7718396003) (lf 3490145)) (node (lf 417827) (lf 5436416071) (lf 62129454063665) (lf 9664118800)))) (node (node (node (node (lf 1335435) (lf 10201096216) (lf 1335435) (lf 1335435)) (lf 3691323431) (lf 58829979639883) (lf 1666395641519816754)) (node (node (lf 81605370651179753903570950) (lf 105564793733166) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15906218125) (lf 132505178595473) (lf 3482023)) (node (node (lf 31338296188951) (lf 16241279077) (lf 31338296188951) (lf 31338296188951)) (lf 102816485367955) (lf 119311240331416) (lf 3506497)) (node (lf 1288047087694561294) (lf 1532077) (lf 8121098345) (lf 3506539))) (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 1053962173263995018) (lf 16443662549)) (node (node (lf 1204243) (lf 1876022) (lf 1204243) (lf 1204243)) (lf 35737416622125) (lf 120410819158163) (lf 3408159)) (node (lf 32437539397643) (lf 2007221) (lf 990912328639266970) (lf 3457359)) (node (lf 2214846481) (lf 12953526449) (lf 1630361895557480490) (lf 3539315))) (node (node (node (lf 1812062219) (lf 119857371365406) (lf 1812062219) (lf 1812062219)) (lf 58827026554891) (lf 15906611405) (lf 13872528070710125068344)) (node (node (lf 14161436819) (lf 113262583201856) (lf 14161436819) (lf 14161436819)) (lf 106114751783085) (lf 14295916693) (lf 3309867)) (node (lf 102814874558603) (lf 66524816023607) (lf 995415378645057692) (lf 3440987)) (node (lf 106113677910169) (lf 1876181) (lf 132507057873101) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 13825064995) (lf 112710479126669) (lf 112710479126669)) (lf 8633859947400709554314) (lf 1712209) (lf 1056889)) (node (node (lf 3691192343) (lf 13825253454) (lf 3691192343) (lf 3691192343)) (lf 7084346957107568115856) (lf 1777753) (lf 3424567)) (node (lf 10478164982626875818004) (lf 1116994424494424216) (lf 827491) (lf 3309923)) (node (lf 1466531) (lf 7047094345) (lf 13577380161131920359472) (lf 113259361976336)))) (node (node (node (node (lf 1006706695) (lf 15369175064) (lf 1006706695) (lf 1006706695)) (lf 3691307015) (lf 99739700883462732043010058) (lf 16443662547)) (node (node (lf 44532435656719) (lf 11677769774) (lf 44532435656719) (lf 44532435656719)) (lf 26941189316623) (lf 1080978823225868432) (lf 3522823)) (node (node (lf 119307817394327) (lf 131957099724906) (lf 119307817394327) (lf 119307817394327)) (lf 1089973376486105250) (lf 51133398212635) (lf 3195205)) (node (lf 87971601793174) (lf 12953428125) (lf 8121032745) (lf 3309933))) (node (node (node (lf 84122371432583) (lf 128653330300956) (lf 84122371432583) (lf 84122371432583)) (lf 12416589993) (lf 7315497035) (lf 2040051)) (node (node (lf 3422773267) (lf 16643981366) (lf 3422773267) (lf 3422773267)) (lf 26941189333009) (lf 133055538421906) (lf 3522847)) (node (lf 32437673615371) (lf 31339772698647) (lf 6241869901) (lf 3211601)) (node (lf 35736342732817) (lf 581699) (lf 129758144512202) (lf 3342709))) (node (node (node (lf 5033385995) (lf 131951999451166) (lf 5033385995) (lf 5033385995)) (lf 90068884532266470469812234) (lf 44535523139599) (lf 16712114361)) (node (node (lf 29139004497941) (lf 128655746220096) (lf 29139004497941) (lf 29139004497941)) (lf 97318524493969) (lf 16443482325) (lf 3440943)) (node (lf 102815008776331) (lf 35737953542169) (lf 8657772625) (lf 3277149)) (node (lf 106113677893777) (lf 598087) (lf 16175177933) (lf 3506559))) (node (node (node (lf 17043571204103) (lf 1876003) (lf 17043571204103) (lf 17043571204103)) (lf 3020251149) (lf 7583965263) (lf 1056833)) (node (node (lf 30238650327047) (lf 133054732320846) (lf 30238650327047) (lf 30238650327047)) (lf 32439284441139) (lf 991321) (lf 3178809)) (node (lf 10537361549) (lf 172627285393434) (lf 1876195) (lf 3424615)) (node (lf 1417379) (lf 14564270279) (lf 132506789224625) (lf 128652524994576)))) (node (node (node (node (lf 2617434119) (lf 136349643374616) (lf 2617434119) (lf 2617434119)) (lf 95668720124038) (lf 129206509478091) (lf 1099011914909499570)) (node (node (lf 82209907429036952849072140) (lf 133052584837166) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1360112928808026126) (lf 63228026200147) (lf 3490065)) (node (node (lf 7969822190145161576584) (lf 136355548954736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7852171315) (lf 1558296054712582170) (lf 3342661)) (node (lf 10671571094) (lf 1417373) (lf 136905372803241) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 10603487262) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 7315628109) (lf 66528306077785)) (node (node (lf 10403094675) (lf 119859250413626) (lf 10403094675) (lf 10403094675)) (lf 62125695688721) (lf 7852433491) (lf 3227941)) (node (lf 50031738707979) (lf 1396146674501730326) (lf 12839352759550854397980) (lf 3359063)) (node (lf 2214797329) (lf 630857) (lf 129207784521898) (lf 3449251))) (node (node (node (lf 11476885643) (lf 11678277678) (lf 11476885643) (lf 11476885643)) (lf 102815948431499) (lf 1504246261309063182) (lf 1121530463204868280)) (node (node (lf 117108525703317) (lf 13825065027) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849681) (lf 5973368903) (lf 3211569)) (node (lf 120409073868939) (lf 94300641436780481642561560) (lf 1585337443753328672) (lf 3375457)) (node (lf 864779649745617040) (lf 581639) (lf 1974385) (lf 86871082516496))) (node (node (node (lf 43433863553039) (lf 16107044899) (lf 43433863553039) (lf 43433863553039)) (lf 11879686315) (lf 7583965257) (lf 3227907)) (node (node (lf 84022336846697872777953286) (lf 128657491050586) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 63225475784723) (lf 8120901717) (lf 3440955)) (node (lf 14832345237) (lf 12550824091) (lf 7047241799) (lf 3178857)) (node (lf 1876137) (lf 15638077641) (lf 132506722107568) (lf 85772107743256))))) (node (node (node (node (node (lf 1204359) (lf 10200989720) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 1663051) (lf 64329148424243)) (node (node (lf 43432789794823) (lf 16644333688) (lf 43432789794823) (lf 43432789794823)) (lf 15906250925) (lf 114912858316945) (lf 3350935)) (node (node (lf 86871620378758) (lf 15705350250) (lf 86871620378758) (lf 86871620378758)) (lf 92484965266054652776169490) (lf 136903762026649) (lf 3375425)) (node (lf 17044242358287) (lf 1581243) (lf 196819561267238) (lf 3391851))) (node (node (node (lf 11208302727) (lf 10469425180) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 129207314768011) (lf 13724904574675183108148)) (node (node (lf 936845490254913676) (lf 13825065014) (lf 936845490254913676) (lf 936845490254913676)) (lf 11812593830) (lf 63228026183699) (lf 3490077)) (node (lf 32437673631771) (lf 1482931) (lf 120960977617098) (lf 3359055)) (node (lf 2214846493) (lf 1441222253865271328) (lf 1630362445917470794) (lf 3391859))) (node (node (node (lf 900812294652502150) (lf 105563719991326) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831877675) (lf 14832771277) (lf 66527500640313)) (node (node (lf 14161207443) (lf 133053390143546) (lf 14161207443) (lf 14161207443)) (lf 62126769446929) (lf 14564368595) (lf 3260711)) (node (lf 120407194837147) (lf 66524279136309) (lf 14832853149) (lf 3539287)) (node (lf 88521357631633) (lf 1876169) (lf 13429720636300764741676) (lf 3219847))) (node (node (node (lf 42333143965709) (lf 12885426211) (lf 42333143965709) (lf 42333143965709)) (lf 129205167022219) (lf 13960339658) (lf 16376496348)) (node (node (lf 17044108140551) (lf 16241279043) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607913) (lf 188022394601494) (lf 3391797)) (node (lf 8043618171440365453450) (lf 136902151184553) (lf 106994141370980030466244642) (lf 3514795)) (node (lf 811043) (lf 5973286983) (lf 13577380161132188991568) (lf 102264245534736)))) (node (node (node (node (lf 1335443) (lf 113259898847256) (lf 1335443) (lf 1335443)) (lf 30239724199943) (lf 50033081278475) (lf 1666395641519685682)) (node (node (lf 81605370723237347941498886) (lf 11677491246) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1433647) (lf 132505178579089) (lf 3514795)) (node (node (lf 48932092911641) (lf 16242221170) (lf 48932092911641) (lf 48932092911641)) (lf 133603213615283) (lf 1794139) (lf 3522881)) (node (lf 1288046537603203086) (lf 1532061) (lf 7584161865) (lf 3539307))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 1679437) (lf 16712114389)) (node (node (lf 1812127763) (lf 15704342582) (lf 1812127763) (lf 1812127763)) (lf 26941189365777) (lf 133605361344659) (lf 3440927)) (node (lf 50031738724379) (lf 16443154581) (lf 120410617757850) (lf 3490127)) (node (lf 4362346527) (lf 12953526433) (lf 130307900334283) (lf 3178869))) (node (node (node (lf 2885804043) (lf 10604027934) (lf 2885804043) (lf 2885804043)) (lf 58827831861259) (lf 15906480269) (lf 13872528070709319761976)) (node (node (lf 7748434236364146507923) (lf 119859653066816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524526737) (lf 14832836821) (lf 3326251)) (node (lf 120409073885339) (lf 31339772715033) (lf 6241853521) (lf 3490139)) (node (lf 106113677910161) (lf 125358554317000) (lf 132507057873069) (lf 3408255))) (node (node (node (lf 918828892453707914) (lf 13825761358) (lf 918828892453707914) (lf 918828892453707914)) (lf 8633913990596238000266) (lf 5436465229) (lf 8658034753)) (node (node (lf 30238650327059) (lf 15369617486) (lf 30238650327059) (lf 30238650327059)) (lf 8855301943827497320616) (lf 729173) (lf 3473719)) (node (lf 10478164982626875817996) (lf 1531963) (lf 860261) (lf 3342691)) (node (lf 1859747) (lf 7047159881) (lf 132507057856721) (lf 119856431841296)))) (node (node (node (node (lf 1543626759) (lf 128653061865496) (lf 1543626759) (lf 1543626759)) (lf 88858040197222780681601030) (lf 99740291179273090748661770) (lf 134706483716307)) (node (node (lf 44533509398543) (lf 15369355310) (lf 44533509398543) (lf 44533509398543)) (lf 1360113478899417126) (lf 1728595) (lf 3326217)) (node (node (lf 6789122479188201341064) (lf 133056611369066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1089970077883973778) (lf 50033349713947) (lf 3227973)) (node (lf 87971601793174) (lf 1581229) (lf 66528037642281) (lf 3342701))) (node (node (node (lf 92919001325703) (lf 131951865233436) (lf 92919001325703) (lf 92919001325703)) (lf 11879653513) (lf 6241787981) (lf 2031858)) (node (node (lf 5570256915) (lf 105565599039546) (lf 5570256915) (lf 5570256915)) (lf 62125695688745) (lf 1744981) (lf 3178785)) (node (lf 50029859659787) (lf 30239992635415) (lf 6241869853) (lf 3162451)) (node (lf 2214830097) (lf 614467) (lf 129758144512170) (lf 3252619))) (node (node (node (lf 5033517067) (lf 133051511095326) (lf 5033517067) (lf 5033517067)) (lf 102816082665643) (lf 44535523106831) (lf 16712016089)) (node (node (lf 86321931657363) (lf 131954281152576) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 14832803989) (lf 3457327)) (node (lf 120407194820747) (lf 66524816023605) (lf 5973352481) (lf 3293533)) (node (lf 106113677861009) (lf 647239) (lf 16175177901) (lf 3539327))) (node (node (node (lf 25839664226311) (lf 1876131) (lf 25839664226311) (lf 25839664226311)) (lf 7315234859) (lf 5436465169) (lf 3162371)) (node (node (lf 2080563207) (lf 136353267253326) (lf 2080563207) (lf 2080563207)) (lf 63225610018867) (lf 729113) (lf 3309881)) (node (lf 14832345243) (lf 172627285327898) (lf 1908965) (lf 3457383)) (node (lf 1482915) (lf 15638012103) (lf 132506990739664) (lf 131951059927056)))) (node (node (node (node (lf 4764917767) (lf 86871887822876) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 129207314784459) (lf 2007157)) (node (node (lf 114910844690577) (lf 136351119769646) (lf 114910844690577) (lf 114910844690577)) (lf 96768768688294) (lf 63227623530515) (lf 3162391)) (node (node (lf 7969822190145161560200) (lf 136355683172466) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639445) (lf 1558295504352788506) (lf 3424585)) (node (lf 1318945) (lf 864793395117523100) (lf 132506789159081) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 10940039198) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 14027432139) (lf 66528306077753)) (node (node (lf 12013707411) (lf 12483076154) (lf 12013707411) (lf 12013707411)) (lf 35737416605713) (lf 6241853525) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 1396146124410372118) (lf 14832853205) (lf 3408215)) (node (lf 4362346521) (lf 696397) (lf 1941613) (lf 3473785))) (node (node (node (lf 13624369291) (lf 442403) (lf 13624369291) (lf 13624369291)) (lf 129205167038635) (lf 1504246261309030414) (lf 16443613405)) (node (node (lf 810733705035423890) (lf 14630469699) (lf 810733705035423890) (lf 810733705035423890)) (lf 106114751766673) (lf 5973368855) (lf 3244337)) (node (lf 6862900449933387776138) (lf 106115288703129) (lf 1585337443753263136) (lf 3408225)) (node (lf 864779649611399312) (lf 113812943986823) (lf 62129722695761) (lf 9663963152))) (node (node (node (lf 25840603750411) (lf 16107462768) (lf 25840603750411) (lf 25840603750411)) (lf 1417387) (lf 5436416017) (lf 3260675)) (node (node (lf 87421443301523) (lf 131956025983066) (lf 87421443301523) (lf 87421443301523)) (lf 32439284424723) (lf 5973385241) (lf 3473723)) (node (lf 1302559) (lf 12550758555) (lf 7047241767) (lf 3211625)) (node (lf 1482925) (lf 14027399305) (lf 1085497268139327664) (lf 86871619387416))))) (node (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 50033081294923) (lf 63228563054643)) (node (node (lf 43433863536647) (lf 11677384750) (lf 43433863536647) (lf 43433863536647)) (lf 1417357) (lf 132505178595529) (lf 3416479)) (node (node (lf 86871553228934) (lf 16107044965) (lf 86871553228934) (lf 86871553228934)) (lf 92487031301390908245950482) (lf 136903761928345) (lf 3440961)) (node (lf 1288047087694594070) (lf 1532085) (lf 196819158614054) (lf 3441003))) (node (node (node (lf 13355786375) (lf 102265050841116) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 981897982156300426) (lf 13724918087123332661300)) (node (node (lf 936845490254913672) (lf 14630469686) (lf 936845490254913672) (lf 936845490254913672)) (lf 11745444006) (lf 102158438020455122562727954) (lf 3522845)) (node (lf 50029859676187) (lf 1515701) (lf 120960977617050) (lf 3408207)) (node (lf 35736342749209) (lf 1441222253865205792) (lf 1630362445917470762) (lf 3424627))) (node (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (lf 32438747488267) (lf 15906513101) (lf 13872528070710125199448)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (lf 91882494582086001678942224) (lf 14832804051) (lf 3162411)) (node (lf 102814874558611) (lf 35737953558569) (lf 14832803997) (lf 3359067)) (node (lf 106113677910173) (lf 1745101) (lf 13429734148748914294828) (lf 3416479))) (node (node (node (lf 86321394720907) (lf 12886237248) (lf 86321394720907) (lf 86321394720907)) (lf 6862972516324592599178) (lf 13960339654) (lf 3129472)) (node (node (lf 30238650343447) (lf 16643981379) (lf 30238650343447) (lf 30238650343447)) (lf 132503030800529) (lf 188022394503190) (lf 3359031)) (node (lf 1286173) (lf 136902151184537) (lf 128658163130530) (lf 3539297)) (node (lf 1368227) (lf 7047028807) (lf 13577380161132188991536) (lf 105562780467216)))) (node (node (node (node (lf 89070240874630) (lf 119856968712216) (lf 89070240874630) (lf 89070240874630)) (lf 3691372583) (lf 58829174300683) (lf 1666395090623021106)) (node (node (lf 1187857) (lf 113261375242286) (lf 1187857) (lf 1187857)) (lf 26941189349415) (lf 132505178546321) (lf 3547567)) (node (node (lf 84628054252200188107210772) (lf 16643981413) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 133603213598867) (lf 51133398278219) (lf 3547567)) (node (lf 88521357615255) (lf 12953493661) (lf 7584161833) (lf 3178861))) (node (node (node (lf 891803995751907463) (lf 10469810204) (lf 891803995751907463) (lf 891803995751907463)) (lf 11342766217) (lf 5436448843) (lf 16712114357)) (node (node (lf 3422740499) (lf 16107044918) (lf 3422740499) (lf 3422740499)) (lf 62125695688749) (lf 119860996235410) (lf 3473695)) (node (lf 32437673615379) (lf 31339772796967) (lf 1810525) (lf 3539279)) (node (lf 35736342732825) (lf 12953460897) (lf 130307900137643) (lf 3277173))) (node (node (node (lf 5033287691) (lf 15369224222) (lf 5033287691) (lf 5033287691)) (lf 90067113590792198824411146) (lf 1695823) (lf 16712114409)) (node (node (lf 15944596496403) (lf 12885729344) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849709) (lf 16443449557) (lf 3359023)) (node (lf 102815008776339) (lf 66524279136297) (lf 6241853473) (lf 3539291)) (node (lf 88521223381137) (lf 1630279) (lf 15906726093) (lf 3441023))) (node (node (node (lf 17043571204107) (lf 14630469667) (lf 17043571204107) (lf 17043571204107)) (lf 1417261) (lf 62127843434573) (lf 1056881)) (node (node (lf 2080563219) (lf 128656685744206) (lf 2080563219) (lf 2080563219)) (lf 8855301943827363070096) (lf 8120901717) (lf 3506487)) (node (lf 10805813403) (lf 32439015923739) (lf 893029) (lf 3359079)) (node (lf 10773348927599370633250) (lf 99135754527527676485877768) (lf 132507057856689) (lf 9664503824)))) (node (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (lf 96218610196615) (lf 99740291233316286277107722) (lf 16309313747)) (node (node (lf 44533509398537) (lf 128654538260526) (lf 44533509398537) (lf 44533509398537)) (lf 1360113478899417102) (lf 6107603027) (lf 3211535)) (node (node (lf 7969822190145161576596) (lf 136355146301546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 1558296054712647754) (lf 3260741)) (node (lf 10738720922) (lf 1581213) (lf 108807751488355205353373736) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 133051376877596) (lf 110511187370119) (lf 110511187370119)) (lf 15637815465) (lf 7315529805) (lf 2039929)) (node (node (lf 5570453523) (lf 12482797626) (lf 5570453523) (lf 5570453523)) (lf 35737416622097) (lf 5973385299) (lf 3178789)) (node (lf 50031738740763) (lf 1396146674501828646) (lf 6241820701) (lf 3277139)) (node (lf 4362346525) (lf 680003) (lf 129758144315562) (lf 3375481))) (node (node (node (lf 10403029131) (lf 136350046027806) (lf 10403029131) (lf 10403029131)) (lf 96218878664843) (lf 43435743043599) (lf 16712016057)) (node (node (lf 117108257235091) (lf 133053792796736) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783057) (lf 16443416725) (lf 3506479)) (node (lf 120409073901723) (lf 66524816023593) (lf 1585337443753328720) (lf 3342685)) (node (lf 725166411895472272) (lf 5302181895) (lf 132507057627309) (lf 83572547584016))) (node (node (node (lf 25840603766799) (lf 15704342563) (lf 25840603766799) (lf 25840603766799)) (lf 3288702989) (lf 62127843434513) (lf 3187075)) (node (node (lf 3691241495) (lf 14630559834) (lf 3691241495) (lf 3691241495)) (lf 32439150206995) (lf 8120901705) (lf 3359035)) (node (lf 10805813397) (lf 1414162721943142426) (lf 1941733) (lf 3506535)) (node (lf 1417385) (lf 13490512009) (lf 132506990739632) (lf 133050571571216)))) (node (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (lf 3825541159) (lf 129207314800843) (lf 66528306159701)) (node (node (lf 792721505079361672) (lf 12482723894) (lf 792721505079361672) (lf 792721505079361672)) (lf 96768768688294) (lf 7718264915) (lf 3490073)) (node (lf 1269787) (lf 7852204085) (lf 121510733439179) (lf 3162443)) (node (lf 18144022470681) (lf 1581121) (lf 136904835670185) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 95668115193886) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 14832738507) (lf 66528305946681)) (node (node (lf 14161191059) (lf 15369453626) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 7852466261) (lf 3309861)) (node (lf 87421711769747) (lf 1515577) (lf 121510733455517) (lf 3424599)) (node (lf 4362346513) (lf 11953940565911115726914) (lf 62129722712141) (lf 3506553))) (node (node (node (lf 13624500363) (lf 1335350) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 1504245711217672206) (lf 2007277)) (node (node (lf 954862087519248530) (lf 1876035) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607917) (lf 5973270551) (lf 3162419)) (node (lf 8043492070650799079562) (lf 136902151184565) (lf 1585337443484827680) (lf 3440993)) (node (lf 319523) (lf 13423403142) (lf 62129722695729) (lf 10939924496))) (node (node (node (lf 43432789794827) (lf 16241279011) (lf 43432789794827) (lf 43432789794827)) (lf 15906218155) (lf 7583965201) (lf 3285391)) (node (node (lf 87421443301511) (lf 133055537627226) (lf 87421443301511) (lf 87421443301511)) (lf 63225878470707) (lf 8120901705) (lf 3506491)) (node (lf 18144022454295) (lf 102816283967642) (lf 7047012391) (lf 3260777)) (node (lf 1876141) (lf 15638143177) (lf 1990771) (lf 10200834072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x222a48fc56f0b89 0x1f9a490c2bb058a 0x248649087e10572 0x160a491c47308b1) (w 0xf32492c1df03ca 0xfc4232492787f2 0x1dc14b492988d2 0x1dbe3e5876e9257)) (q (w 0x1c14354c7cb0d51 0x24be3e58704925b 0x24c648d8503102d 0x6b4499c137030d) (w 0x24d64808857118e 0x1c3249bc48508c9 0x1eec356470d8d1e 0x1a3438549398ee6))) (q (q (w 0x1ee249dc6b10752 0x24fe383893d8f76 0x157c3dc87bb0ebd 0x250e0d6855e9283) (w 0x1d6a4a2c58b0c8d 0x1f2433349478d52 0x1f2c3db49498d22 0x25363e5875a9297)) (q (w 0x1d6c4a7c7cb0f91 0x254e2af89518cce 0x1bda4aac76f0f6d 0x25663ad89578f96) (w 0x256e429847f0fb5 0x7bc38c87590d7d 0x1dd24afc3bf12bb 0x258e2c389618d16)))) (q (q (q (w 0x199c4a7c94f0f6d 0x1b3a4b3c94512cb 0x252c37346cf925e 0x25a620f85249297) (w 0x119c4b5c43d124d 0x25be3e5879892db 0x12241e649718f92 0xff40174973890a)) (q (w 0xff634786b2805f 0x171438a87b50f21 0x1d9434d45c5877e 0x25d613082a68d37) (w 0x20d24bbc20f0529 0x199a4bcc8fd0a6a 0x1a3c3ea497b8fa6 0x25fe359897d8cce))) (q (q (w 0x260636a879f0d5d 0x119a4c1c3cf08d1 0x3fc0cc4985879e 0x11fc0dd855e930f) (w 0x262e09b81889313 0x25b4234498d835a 0x263e124829692db 0x231c4c8c4f312a5)) (q (w 0x674279855e9327 0x265e32285ea932b 0x1d6c3cc83a90abe 0xc3c00749998e0a) (w 0x1f0c36f499b83d6 0xc1e0f783070d6e 0x168236fc34b066d 0x26040c4499d87ea))))) (q (q (q (q (w 0x6a4073818a933f 0x255e4ab87049343 0x16ca4d1c5c90be9 0xd7410149a58b92) (w 0xe5c1c688b4934f 0x26ae1cb88449353 0x1c2c4d6c7650ec5 0x1caa4d8c55d135f)) (q (w 0x19cc422472b8f3e 0x26d633988089367 0x1b5c396c7650e59 0x1bae34486ea936f) (w 0x1d6c3a3c7cb0e8d 0x26ee34686fe9373 0x1aac4dec7c70df1 0x26ee4dd874c937f))) (q (q (w 0x23324e0c6731169 0x21c400749c38ce6 0x26c64d883a690e3 0x3a433c867001d) (w 0x4fc0a0886390c6 0x1f3e3e78666938b 0x269a4bec97d0de1 0x106429449a786c6)) (q (w 0x26bc1d349c78a82 0x272e34586d49393 0x5860b1800902c1 0x1b9a0b1c875001d) (w 0xcec373c7050f96 0xcec34686ee90eb 0x15e433249cd8d62 0x1eec39f49cf8aee)))) (q (q (q (w 0x139c4e8c6ad0e7f 0x27563e5873a93a7 0x1e8a4ebc6eb0d59 0x3a3d1c5eb0d1e) (w 0x1e7c3e8485f90be 0x1b5633386d513b3 0x1a3c36c49db8532 0x1ca24efc29913bb)) (q (w 0x95c15149e18e7e 0x27962a083cc93c7 0x1d6a4f3c4f31165 0x1a3435849e993aa) (w 0x1ac60a981968d1b 0x1af4184867f0dc1 0x27ae38883be8cff 0x1a160f786850d81))) (q (q (w 0xc761df831d12b9 0x652360c0c50a4d 0x27b60a7895d81fa 0x21c24f7c1570335) (w 0x27c60ab8153029e 0xdcc4f9c9bd0dd1 0x1c924fbc33d13eb 0x27ee3ad89f98f96)) (q (w 0x1cf44fec7c70e91 0x28063b9858493ff 0x2802501c72b0d5d 0x19ac42b46898d12) (w 0x19cc33588d89403 0x281e33588b2940b 0xca426a817b01bd 0x1eec394417b8172)))))) (q (q (q (q (q (w 0x282e21085249413 0x199c1d3892f0f91 0x233424f88d6925f 0x283e2c58584941b) (w 0x24ec0c54a1190a6 0x284e42d800e9277 0x2ec26a817101bd 0x21b6436800e82e3)) (q (w 0x215450ac56310a1 0x286612f82a2942f 0x286e14c89810315 0x17e42fb83fb0b41) (w 0x1f4e3b287d2943b 0x246a50fc97f0315 0x17ea510c66f0cd6 0x1e72511c3f907fe))) (q (q (w 0x13cc44e4a258d16 0x9f414485b6944f 0x28ae12483749453 0x1e9a516c2b70751) (w 0x28c637d8a2f8f76 0x652519c5bd0bed 0x10fc2144a358386 0xbaa51bc5270a5a)) (q (w 0x83c4534a398466 0x28f60df87da9477 0x9aa51fc46b08cd 0x1f0c33a4a4184fa) (w 0x7bc00086b71487 0x291e121824b148b 0x1e92524c61f0c95 0x92414d4a4b8f8e)))) (q (q (q (w 0x1e943e38770949b 0x293e26880de8f4b 0x294648b834b11a5 0x19d633b86750001) (w 0x40a33bc3f107bd 0x65a529c0030012 0x1dc252ac145038e 0x294c0cd4a57937a)) (q (w 0x296e015846694b3 0x1b060a886c10335 0xbfc1b889f30679 0xcec4a5864c93e7) (w 0x11a433b846494bb 0xa9413d826c8cef 0x7a41534a5f854e 0x297e52f8a6183ce))) (q (q (w 0x298e1a4834b1035 0x2272532c95706e9 0x222a533c8c70492 0x149a534c8870696) (w 0xa9c41f4a6b82ae 0xf32536c205041e 0x1a3c3804a6f890e 0x1c06070819a8d1f)) (q (w 0x15a2538c20f0b0d 0x16ea539c1ed0ae6 0x11a253ac05b00ba 0xfec2484a77883e) (w 0xea253cc5f70bf2 0x1bdc1b84a7b8696 0x17242da46918d22 0x25be4b787248def))))) (q (q (q (q (w 0x1992345c68b0e11 0xb415247098c3a 0x1a2e345879c94fb 0x19923cec9f5066d) (w 0xd2c42249f58b92 0x2a0617f860e94ff 0x15a2541c05b032d 0x18ec30445698c66)) (q (w 0x279629e89e48c77 0x3140ca4a858a4a 0x18242de8708950f 0x2a260ac85268e13) (w 0x1bf43c4c79f0f11 0x2a2e19586648f3f 0x2a3613e82810545 0x862547c22b0545))) (q (q (w 0xa8c153822b0052 0x297c02d82a69523 0x2a5617f83729527 0x2a5e0078a611425) (w 0xdd254cc2490b51 0x2a6e12485a90f3e 0x1ba43c2c7c70f09 0xc461928310953b)) (q (w 0x119a54fc4c90961 0x17c42ec4aa1890e 0x2a962b185aa9547 0x1a1e34386f906e9) (w 0x16943d387bb0f0d 0x1a3c1b847a78c12 0x2aa633185f4954f 0x1692555c15706fd)))) (q (q (q (w 0x16f42fa4aad8b7a 0x2ac615485fa955f 0x160239ac7c30e69 0x1f0c38f4ab38b12) (w 0x2ad620f852c8e3f 0x1fd255bc2a90bd1 0xae455cc899056e 0x248455c4abb851a)) (q (w 0x3240aa88669573 0x236255ec5250a52 0xa40cd4abf86a2 0x2b0e291819a9583) (w 0xf32562c7bb0ee5 0x8dc2d04ac7899a 0xf322d0c5f50bf2 0x131c1e64ac987e6))) (q (q (w 0x2b362b188d29597 0x1be637c87c70e4d 0x16a2384c7090b49 0x1e8c36c4acf8f12) (w 0x1e8e400800e8db3 0x1c42400c3270761 0x1c461df80011486 0x290e17982fd1489)) (q (w 0x19920f8c1f1001d 0x13142924ad1899e 0x159e2b9856695a7 0xf60fd803d0799) (w 0x157a56ac9c90ab5 0x1d943d04ad788fe 0x150420e85288f43 0x2b6e20f846095b3))))))) (q (q (q (q (q (q (w 0x61a33fc67f03dd 0x1f1c3554add81d2 0x199c4a7864a95bf 0x2b864a8855a929f) (w 0x145c571c9fd0f99 0x10343884ae58cce 0x26fc1ba4ae7880e 0x2ba60928add137f)) (q (w 0x149c292805d0851 0x16ac1b7860e95d7 0x2bbe2d8837e95db 0x112578c2e50bed) (w 0x157a579c02707ee 0x1d2257ac4e713d2 0x125c388474995be 0x16242fd4adf8942))) (q (q (w 0xea432682a915ef 0x251c2af4af986b2 0x2bf6092818695f7 0x162c28189410c99) (w 0x3a427a89d29283 0xbd44af4aff95ba 0x2a3c1534b018932 0x2c0e02e8464951f)) (q (w 0x105434187030e45 0x173c2d94b058002 0x662584c41b160f 0x1e843b14b0b8392) (w 0x163423d85e48f43 0x2c3e0a28196961b 0xce2588c62b0799 0x7240c8497d92fa)))) (q (q (q (w 0x2c4e4bf81868323 0xce258ac5c91131 0xba444549d793ae 0x2c563348b14962f) (w 0x179258ccafb030d 0x274c0c34b1b88e6 0x2c76238855e93a7 0x160258fc2e30761)) (q (w 0x1d0a590c76b0aca 0x139c3e9c6670fa6 0x2c964bf89329647 0x208a3e6c7cd0ccd) (w 0x2ca629a8b27871a 0x1dd238dc71b077d 0x162c2c0866713b2 0x255432647759132))) (q (q (w 0x276644c858b0b02 0x2cae07581bd15e9 0x155a596c19d0329 0x1d0a3e4c7c9129a) (w 0x3dc59147438eca 0x2cbe34787d4929b 0xec2598c66706ee 0x65441f49a7934e)) (q (w 0x1bc638786f09667 0x155a59ac1bd15c1 0x29259bc5e50f42 0xcfc1d84b3980da) (w 0x2cf611c83b09677 0x17a259fc2e50bf6 0x3dc0c34b4188e6 0x25c64b886669687))))) (q (q (q (q (w 0x189438c87590f61 0x193423c831f077e 0x1edc58685e50c8e 0x2c362c5866f0f32) (w 0x269a5a2c58b0b01 0x222c3f0880305d2 0x6740d681ab0352 0x13924d3c89510b6)) (q (w 0xefa5a3c75f0e7e 0x252458647158e2a 0x16f4449888d144e 0x12d444e8899162a) (w 0x17fc44a85cf079a 0x19922e7c5c90c66 0x10142db4b0d8c52 0x10745424b15847e))) (q (q (w 0x4dc1bb4b499122 0x16343ac8b209697 0x540008adf0d02 0x138c273840d0942) (w 0x1c9439d892308ba 0x1d6c3b287cb0eee 0x11cc1ea85570ec6 0x2c8609b851a8b1b)) (q (w 0x2d3627389e90aad 0x199238cc719077d 0x9e42e24b4f8a5e 0x161c111859696a3) (w 0x1f243334b538b02 0x128424b8ae68f93 0x116427185910036 0x1c9439d85810b0e)))) (q (q (q (w 0x1d6c3b287cb0eee 0x19ac2ab8b4d0ec6 0xe9c445472587aa 0x222c17487e0969b) (w 0x1d325aac1ad0356 0x56c296474d8eca 0x2cbe597866696af 0x22625acc0f70671)) (q (w 0x14f43324b5b92ce 0x109a5afc89116bb 0x2d862da85b300be 0xe92597cb2f06e5) (w 0x1dca5b1c64d127e 0x2d3c39247739412 0x1c964498859111a 0x16ca504c0f7110d))) (q (q (w 0x7dc50e4b65880a 0x2d5644a89a716aa 0x14625b3c9510ab9 0x1c925b4c66715c6) (w 0x2d842398b6b8ac2 0x99a5b6c50d111e 0x186c02f827d06f2 0x2d8a5b7c5b50b66)) (q (w 0x2d8e4458a69036e 0x4b43338ae30a35 0x10145b183851112 0x15843ba83cf08d2) (w 0x151c297882316de 0x22642c58b6d0cca 0xf1c44e85cf10b6 0x2d82571c633144e)))))) (q (q (q (q (q (w 0x2d8e286888f16d6 0x22241bf85b108d1 0x2c6449983cf023e 0x16c607b8b5509ce) (w 0x193415485890bed 0x222c53481bf0752 0x72c1a888029633 0x162411c83b10c9a)) (q (w 0x20fc1018af105ca 0x2c642d883950722 0x1c2c3df86b30e76 0x1d6c3b2870f0f96) (w 0x18642ab87630ece 0x1f843328b6f0a5e 0x16842358b630916 0x173c44a885b15c6))) (q (q (w 0x289c1e3889d110e 0x16c62e78b5f0c66 0x106c23284450cc9 0x22345a7858d111e) (w 0x10b42d1889310b2 0x163644a8b491132 0x14942b087251121 0x10f4222888f0b66)) (q (w 0x16342d0846b0906 0x22542d883cd144e 0x18cc44e85cf0bfe 0x16c61ea84588b1b) (w 0x2c4230cc3d51245 0x1ca430c888f0836 0x22544a287b90f76 0x2c42359c4050c3a)))) (q (q (q (w 0x1acc44c85a1087a 0x163430885b3144e 0x18cc44e85cf112a 0x1636319889d0cd6) (w 0xea2359c0790311 0xdd444447258692 0x159e0f685668e77 0x18c210dc1e70435)) (q (w 0x7ac18a46318af2 0x99e0f48266862b 0x9b2134c1e904d1 0x7a4135426d83d2) (w 0x8660f3821884d7 0xc4a3b1c5751339 0x15dc2ec431383d6 0x1ee61cf8ab88bb3))) (q (q (w 0x9422b4c1ed0ad1 0x19a44a2425183c2 0x18962b886248f97 0x105a42dc6731285) (w 0xed420a4417876a 0x104e1da8412882b 0x165a129c1e104a5 0x15c431345978ada)) (q (w 0xc260f183088c4f 0x852182c1e30609 0x15bc2e3421583be 0x129e1db84a68b8f) (w 0x1592127c1e1049d 0x15dc551456583ca 0xbe1ee802e9247 0x2a424a1c66f1311))))) (q (q (q (q (w 0x7ac188494594c2 0x26263378ad68623 0x2c12183c1e3060d 0x784523499d876a) (w 0x29861da8ae6948f 0x2b7a548c67315a9 0x19bc59b4aa3876e 0x29060f48a409573)) (q (w 0x2caa4a0c66b1281 0x19b44cc4ad589ea 0x2b5e1db8b009333 0x2340c6810001) (w 0x19e400046838d06 0x19ee33d80008cf3 0x82000c67d0001 0x1adc0f740218d26))) (q (q (w 0x1a4e35c81ee8cfb 0x7ba35bc6bb03dd 0x1afc0f746b98d7a 0xc8e372832283df) (w 0xefa35dc713077d 0x1c741f743bf8e2e 0x1af63ea866687df 0x1a8a333c7d10ccd)) (q (w 0x1f1c19146a38f8e 0xfbe3dd83ee8647 0x1a9234fc7650d3d 0x1c3c35346a58eca) (w 0x8638780208d4f 0x1a7235fc7c30ed1 0x1f0c363469d8f86 0x19e63e286788d8f)))) (q (q (q (w 0x1aea349c7c50d25 0x1ed433d46bb8f8a 0x1ade3da86b68cf7 0x1b12372c7b50e29) (w 0x1e5c3bf46c58f2e 0x63cb80008e1f 0xefa35cc7970d71 0x1d643aa43bf8f2e)) (q (w 0x1a063ac86808e27 0x1a5238ac7590e31 0x1c0c36646958e06 0x1a0e38186828d9b) (w 0x3a0f3c1e7001d 0x7b400741f583ea 0x7a60f4800e83db 0x3a0f5c1eb001d))) (q (q (w 0x21a400741f383e6 0x1c5e41e800e8e07 0x3a38cc881001d 0x2084007471d90fa) (w 0x1d66442800e8eab 0x3a3b2c879001d 0x1c101400f8fbe 0x2e0058202800f)) (q (w 0x1592006c00d0405 0x1d8a101c56b0772 0x111c49145658462 0x1da633589948ec7) (w 0x2bfa3bfc19f15d1 0x78c56b47978352 0x1eee01681e68f6b 0x1c9a2d8c40b0b61)))))))) (q (q (q (q (q (q (q (w 0x112c2fc47c393fa 0x1f1e520837e8f8b 0x1c123e8c0090192 0x1a0437147d59292) (w 0x1f7e20c84648dc7 0x1472410c5d30b41 0xa242ec483d93fe 0x3d4077868290d3)) (q (w 0xac0cc48798316 0x22063ea83a890fb 0x16241d4893f0c99 0x22162fc85f50552) (w 0x284a491c6830e71 0x24fe005800d000e 0x5924cac351129d 0x49c56e4a41800a))) (q (q (w 0x47c24a852695af 0x1824517872895bb 0x1f0e3e1851695bf 0x145c571c74d0eed) (w 0x2b9e20583d50b02 0x22541af8365127d 0x2bfe3ea83a495d3 0xc580c3df08cd)) (q (w 0x1194588c42b160b 0x2ade2de8ab69633 0x1e02595c0eb09c9 0x1a0c3c14b378e2a) (w 0x2d3e2e48b609693 0x138c2d287890e81 0x127c20583d50ac6 0x2d7e0ab852896ab)))) (q (q (q (w 0x11925b1c2ff110d 0x296c0cc4b6b8a46 0x2dbe070819896db 0x18f41d882a90bd5) (w 0x1e643db864d067e 0x139a5b8c7b70c8e 0x5445094b7396de 0x21a43324b7582aa)) (q (w 0x14a25bbc62d10d3 0x2dee2028b79823e 0x14925bec62d0cc9 0x2e0624a8b7f880a) (w 0x1cb45c1c4e908b2 0x2e163e7897b0e7e 0x99a5c3c11f1685 0x1a2c2f54b8986fa))) (q (q (w 0xcac318468b8752 0x2e2e2c485f48c63 0x16ca318c6310cc9 0x9d42e34b8d887e) (w 0x2e462d58b8f8b4a 0x20fa49fc895127d 0x1f3c4a6873f16e6 0x2dce447888707aa)) (q (w 0x147402880ad0d05 0x2b925c9c40b0b52 0x11442ab4ae58816 0x27f44d684e30a2e) (w 0x1f3c3e6897b0e7e 0x2e5e23987c8972b 0x1b943c885631721 0x1e142058ae50936))))) (q (q (q (q (w 0x127c5ca449b8f9a 0x29a41d2888a9723 0x14d4411889d072e 0x2e662a786bd0e1a) (w 0x2e6e2a385490799 0x208c5cec3971115 0x2e860d281ad173f 0xe441d88363127d)) (q (w 0x2dce5138b729747 0x14225d2c6850f29 0xe644114ba7878e 0xba449f888b036e) (w 0x1f842fc82e705c2 0x26b42ab846b08ea 0x2b425d4c97b15c2 0xb8449f4ad1899a))) (q (q (w 0x2b442844bab85ce 0x2eb656886308a13 0x155c238846d0935 0x2ebe0de83a48937) (w 0x284a5d8c49f0c11 0x113c5b94bb3827e 0x222c4908998976b 0x208c40181d1039e)) (q (w 0x15742af85350a06 0x25ec4d68bb5033a 0x2ed644e84731292 0x2aba5d4c5c91751) (w 0x126c44b4aaf8b12 0x25ec4d68a271752 0x2ed444c888d1126 0x2ea61cb88228937)))) (q (q (q (w 0x2ede0de81b1173d 0x2c5a5cccb990935 0x225a58bc5f915f2 0x22342de85c91726) (w 0x2c5c4014b9390b2 0x11ac23a87e1039e 0x2e4c5b9819d0abe 0x138c1eb83d10e36)) (q (w 0x24f43c2849f09ca 0x1d0c3a689ad0e1a 0x25ec35e87cf0f9a 0x2274227888d1126) (w 0x14d441185310a66 0x2e645da88990936 0xd8c1ae893e839f 0xfd41f885f48937))) (q (q (w 0x17e41fd85f6962f 0x2dce17485fa87f7 0x19d428d804b08bd 0x139c2c3801b14c2) (w 0x1c544f5876b0406 0x1cb44d6855708da 0x25ec39f8ac513fa 0x125c25087cf0f9a)) (q (w 0x117a3b5c3d5172a 0xf5e1eb84e7002a 0x168c2c683e10ed5 0x226c42c888d1126) (w 0x117a3b5cb95092a 0xf5c33a804b07aa 0x155c238846d13d6 0x27f439689ad0a36)))))) (q (q (q (q (q (w 0x1f3c3e6897b0e7e 0x125c3b588970816 0x22344498b950942 0x73e51381cf10b2) (w 0x191c326831f0c49 0x17242d488968ed7 0x2ca439d4b938b7a 0x117c2388aa3009a)) (q (w 0x143c28883d708b2 0x1a3c39f872d09c6 0xf5435e87cf12f6 0x73c29988591126) (w 0x174c57541cf944e 0x2e56227873b8b92 0x88400983330429 0xfbc22e85850c9a))) (q (q (w 0x1b141df84710b22 0x24f4562888d1126 0x14bc5ca88908027 0x1f3c39f84e3092a) (w 0x10c422c422187aa 0x2eac24843ef886a 0xf0c1e385f50bee 0xcac32385890c62)) (q (w 0x164644e86650c3a 0x116402780150d05 0x17fc2c846c588ba 0xfbc0098737094e) (w 0x139c25c80b10442 0x1cfc49e872d09c6 0x113c1ea87cf12f6 0x289c29781cf113a)))) (q (q (q (w 0x139c05884a68027 0x3c4443422189c6 0x1f841748ba28b23 0x6740db81b51116) (w 0x64a5cccbb71006 0x2e8e0c1883f028a 0x2c425386c50e71 0x10a25d5c4e309ce)) (q (w 0x6745d14bb58882 0x3145094ba381c2 0xe44171893e9773 0x1f845ddc3950762) (w 0x6740db81b51116 0x1b943a8853a977b 0x138c3008baa8ea3 0x22341ea87cb0eea))) (q (q (w 0x289c0e7889d10b2 0x1f3c49e873f08e6 0x4c44c897b0e5a 0x1dd42618b5a8eeb) (w 0x4e44e8a270026 0x1dd62e5841d0b65 0x117422c804f082d 0x222c24d8802882f)) (q (w 0x2efe0db81b1177a 0x17942f5843b16a1 0x16925e0c58b16a3 0x222a5e1c43b0862) (w 0x2e645e2c1b7072a 0x1e0a5e3c5451046 0x2dfc22f4bc98d0a 0x2dfe5de88231746))))) (q (q (q (q (w 0x253c30e8b950cc9 0x139c24a8b7f067e 0x1cfc57083d509c6 0x22644bd872d0f9e) (w 0x22645708bc7172e 0x73c448889d172e 0x2d92009ca270026 0x2d1c2ad41cf8b92)) (q (w 0x2d965c58580968f 0xc525bfc46b0be9 0x2e561bf8b8b864a 0x1ecc48f83bd0ed5) (w 0x89418f86850f2a 0x17ac3e5864d04f2 0x1d843af8a25127a 0xef62c585571572))) (q (q (w 0xffe1fc83ff1345 0x1e6c3d8893d0ed5 0x14cc2988bc10e2a 0x12c21dec58b077a) (w 0x138a3afc5290192 0x32c3e84ab987aa 0x2e8e1ea84e68fa3 0x5ee08d817b0239)) (q (w 0x14a25dec4050a51 0x240648bc78852 0x2e8a5e5caeb0962 0x2e406f4bcd81c2) (w 0x2ee205cc11b023a 0x14a4212819301fe 0x208c40181450a4e 0x2ee60ce81b7037a)))) (q (q (q (w 0xf325e7c33f0749 0xec229fc5430a7e 0x200c1b3854385d2 0x6d40d8888b0fc2) (w 0x9425e8c19d036e 0x2d32364c6b70d92 0x16641fd8af10552 0x107413e83cd127e)) (q (w 0x16cc2da862d0c5e 0x2d3644a85c913ea 0x2f4e20b871f13d5 0x186427883d50862) (w 0x15742af84bd08e6 0x2d3444c847317ab 0x1af439589ad0e1a 0x224c539866712f6))) (q (q (w 0x4c2d18891111a 0x2efc593826697af 0x16cc2da842504fa 0x2efc5d44b278b92) (w 0x2f5c5dc888b072a 0x268a5d4c891107e 0x11ac23988990b32 0xec1b3817a9773)) (q (w 0x13ac44587e11006 0x6dc0da81b117af 0x2ee42ae8557033a 0x1514411897b135a) (w 0x22545d4852f13ca 0x65a5d4c8910026 0x2f660a28bb9838a 0x1c225edc5d30cc9))))))) (q (q (q (q (q (q (w 0x149c2948495080a 0x22245b183728e13 0x1e14384811f02ae 0x1f3c3e68a2f137a) (w 0x224444b889b0ac6 0x2efe5e28bbe96c7 0x2d8e5d48b63107d 0x208c0a28bcd0329)) (q (w 0x1554239889917a2 0xea25d4c19d107e 0x1974154865b067e 0x2dcc2fa85fb1116) (w 0x13ac44c87e10b32 0x2b84235847308ea 0x26b4009852f0aba 0x2f1635e870d12f6))) (q (q (w 0x6d40d88bd70aad 0x2f140ce8ba9036e 0x1f3c4bd873f135a 0x14bc4f285451046) (w 0x2244009889516c6 0x128c07784e896c7 0x2f362e585b29753 0x2f525ebc5990799)) (q (w 0xf545c2845d0306 0x26b4333872b0b46 0xf325c2c47312f6 0xec25eac5070a0a) (w 0x11144934bdd86ce 0x1d7c2924927899a 0x2c9e5938b4c8ebf 0x226444688931709)))) (q (q (q (w 0x224435e870d164e 0x2c9e5b18a730026 0x151441181a51789 0x22545938b4d93ca) (w 0x149a593cb631122 0xaa41d84b858292 0x1c245c38886978b 0x1f3c517897b0d1a)) (q (w 0x2e842b187cd0f0a 0x2c9c44b8b631136 0x224444a8b4d1122 0x10745834b2796c6) (w 0x2143418722960f 0x2ea422e841700fe 0x28bc304441787aa 0x16443624b4d8f9e))) (q (q (w 0x13a42a684f10e36 0x224c24f83d509c6 0x14c42998859111a 0xda401c811a8b23) (w 0x1d0c396859096c7 0x164644d8b2712f6 0x22645d0c5891345 0x6c23584730b0a)) (q (w 0x101c38d8a610d8a 0x13a427884ed015a 0xf545c885190a2e 0x21644468893093e) (w 0x25ec3a687430e5a 0x226c59387cf158a 0x10142dc401b8b22 0xe641cd893e8b73))))) (q (q (q (q (w 0x164424f8ae49723 0x2c9c00d88971136 0x14d45c888228037 0x14d41cd88228b23) (w 0x2f7e24f8ab8964f 0x28bc3e747d38fa6 0x2f8e17085fc97c3 0x14925f2c0e7030d)) (q (w 0xf325f3c44b0882 0x10f42fa4be9888a 0xf342e98b0c97d7 0x2fbe25489e517db) (w 0x4e00986330035 0x208a00dc6bf0cf9 0x6a40d8883f161e 0x13144b44bf1833a))) (q (q (w 0x2cce0bf8b3297e7 0x139428c80e1023e 0x2b843a1874d033a 0x226c5fac49f12f6) (w 0x10643af4bf789d6 0x14144f283cd17f3 0x2fc457045058a0e 0x2244282880309d6)) (q (w 0x4c447889517ee 0x2fde13f82668a0b 0xb1e16386930db5 0x1b6e4f5871f0829) (w 0xf3c27480e11665 0x1c7e0ce811f08c2 0x1824307831b0c4d 0x6b40cb883e9667)))) (q (q (q (w 0x134c264896897f7 0x2cae27a8b2a97fb 0x2fe25bbcb770799 0x2df41e64bf9878e) (w 0x11e436d4b7d93ca 0x146438f80530aba 0x6745fd46db880a 0x1d6c28c855d023e)) (q (w 0x1c7e3e6894913fa 0x2fee0c4812310f1 0x13b43ad86db0a2d 0x252439f89fd09e2) (w 0x22643e787cd17ea 0x4c447888d1126 0x187432d46db893e 0xac013811897ff))) (q (q (w 0xe1c49f4c0187be 0x166c211827d04ce 0x17244d185b30b6a 0x15a4009888f0db6) (w 0xec236dc5a3112a 0xd9c0ce85b3156e 0x145c401855d080a 0x289427a875b1116)) (q (w 0x2fd44a4871f13fa 0x127c44c87cd0cce 0x1d1c0e785168e3f 0x10a0e7c55d0eb6) (w 0xd9c08e83b1046a 0x20fc40180db130e 0x2f440d581bb1046 0x22542b481cf033a)))))) (q (q (q (q (q (w 0x6fc0e740db8fc2 0x1f841e680db1116 0x1c7c2458483090e 0x4c44786db08d6) (w 0x36e24f88950ad2 0x19d41ed80f909d1 0xc04204841113d6 0x13c4276860f0a2e)) (q (w 0x2fd439f8a2f13fa 0x225c2b187cf0f9a 0x2234449849f01b6 0x119206dc88710b2) (w 0x261c1ef41cf883e 0x6b42448469107e 0x200c5ee888b1242 0x157415484f5033a))) (q (q (w 0x28943ad85e90aae 0x4c44786671292 0x16f4204c89908d6 0x4c447841f0b66) (w 0x14a236dc8950ad2 0x172436d471f8a7e 0x223c20f85b3039e 0x224444a85690026)) (q (w 0x1b6e44d850501b6 0x2ade0098465111d 0xefc26d87af1665 0x156c2ee84ed0b02) (w 0x8d405c4c038aba 0xe5c1c88395127e 0x2fc44018bdd06ce 0xf0c1f08c03033a)))) (q (q (q (w 0x16942de85bf16fa 0x225455b84050832 0x4c447888d1126 0x28bc56285630c6e) (w 0x1d6c3e687850f9e 0x226444d88971292 0x208c5ec883e980b 0x6dc0d68c078fc2)) (q (w 0x2df41f08c03037e 0x10642d285bd0b7e 0x30144458ab7080a 0x223444988951132) (w 0x158c31b8013111e 0x1e143e78a2f158a 0x225c4a4875b0f9a 0x16645be4ab79136))) (q (q (w 0x10642d285bd0bea 0x225455b8465080a 0x1e142b18013111e 0x2ade44d88970f9a) (w 0x122441181b50fc1 0x125429289e50a8a 0x16fc38a87b11666 0x223444988950812)) (q (w 0x158c31b8013111e 0x13c42ae87cf145e 0x1d6c235855709da 0x222a204c8991292) (w 0x208c52ac83f14aa 0x6d4601c1ab037e 0x16f45be84890fc2 0x102420284190b4a))))) (q (q (q (q (w 0x158c009888f112a 0x11ac2ae87cd0f0a 0x102644b89490eb6 0x29560d581bf14a9) (w 0x122c5e88c030fc1 0x2adc235855d0812 0x224436d89490eb6 0x4c447850501b6)) (q (w 0xffc28440db9136 0x13345f944098b92 0x2ff44f289f48a0b 0x1b6e20d8bcc8a13) (w 0x107c4b48b6b0a51 0x12544c184e2956f 0x24fa4c1c41f12d2 0x2cfc5e6c3950722))) (q (q (w 0x2fce1e1854a97a3 0x2f325ddc1d51775 0x1a125fecbbb06c6 0x160a601c2bf0586) (w 0xce2105c5930416 0x3dc0c54c058c0a 0x2e862358ba09813 0x302e19f8bbb14d1)) (q (w 0x222a24dc49b1775 0x7bc137849b0746 0x1c542ca85e30c42 0x302c524864d0c96) (w 0x11fc23c847b0fc2 0x22445f885571006 0x2b84382875b0f6e 0x224c44c894917ea)))) (q (q (q (w 0x29a224dc859111a 0x1745d9459597a2 0x20fc2328197130e 0x222c0db81ad1046) (w 0x2edc235880317a2 0x25442ad8557033a 0x226c009888f0936 0x36e06d8a27113a)) (q (w 0x1192183c319060d 0x10fc563449b880a 0x2eee0e5883e9493 0x3840cc8a09107d) (w 0x106c49b4a09833a 0x29be2418a6e926f 0xf325fac41b08c9 0x30362e483ff15a2))) (q (q (w 0x65a5d3c3c1174d 0x24ca607c46900ba 0xc3c1bf4c1181ee 0x16cc21f8aca861f) (w 0x173c30986170cca 0x200a2e7c8950b1a 0x185e44383511816 0x185c4b2c9650c99)) (q (w 0x289c23f87e11597 0x18cc44e88990b16 0x302e3198a270f92 0x17242e78b171541) (w 0x186c1bd85269827 0x2b8260ac62b0952 0x301a60bc633144e 0x269c5cc842b037e))))))))) (q (q (q (q (q (q (q (q (w 0x2c142ea85d31116 0x225423285a117a2 0x6d45cf49a7833a 0x2f642154b99837e) (w 0x119441f882300b2 0xec0d681b70142 0x2f444d3888b0782 0x200c5cc87e10916)) (q (w 0x304c60b819d176e 0x223c06d86331816 0x1b8418240db8026 0x1b8638a87b0860b) (w 0x28fa4d3c7a10abd 0x27544c14b9f879e 0x2adc235855f0eb6 0x4c44780db0a5e))) (q (q (w 0x2ade25585269307 0x2e125e8c24d0b55 0x108c1334b85895a 0x2c9c59485b30b6a) (w 0x2e7c2714b278b92 0x25ec3ad87430abe 0x127c009888f1292 0x18c2594c8911136)) (q (w 0x284a603c3c70ba6 0x11c08b898701aa 0x3e441f86830386 0x13a407880f701c2) (w 0x2d44599857b110e 0x1f343cc87431496 0xda444c894912f6 0x21642d18591164e)))) (q (q (q (w 0x14d44118013111e 0x1c543d8871b093e 0x14cc298888d1126 0x292c599459181b6) (w 0x164444b85630f9a 0x1c5440187b114e6 0x13cc51384f109ea 0x127c59484eb0a9a)) (q (w 0x224c44885330a62 0x164644d80db111a 0x2262594c46b12a5 0x16042c485dd0bea) (w 0x11ac23385bd079e 0x1e14562855f0b4a 0x25243e687cf0eb6 0x25a420288970ac6))) (q (q (w 0x223c06d852f0a4a 0x177644d85910026 0x157c384846b16d5 0x1f343ad87851496) (w 0x2d4644b85631292 0x17745a889830b21 0x223c2c880db0a5e 0x2e222eec89b0026)) (q (w 0x28a429485bb14ea 0x4c447852f083e 0x28a606d8a730b22 0x182430587b5110d) (w 0xfb411186650c3a 0x16042c382750b7a 0x10141e785ab0b4a 0x223c449846508ce))))) (q (q (q (q (w 0x292c3c285630026 0x1ed63e78ac50f9a 0x176c07f802f16ed 0x2d4c5ba8419040a) (w 0x136c41f85250b0e 0x221c5998b43092a 0x1c5440187810f62 0x13cc27884f5144e)) (q (w 0x2f0c384811f0f6a 0x1a343c28a4b158a 0x158c4bd87cd0f9e 0x224c44a8a29112e) (w 0x4c447852f111a 0x177425e889b0b22 0x121c4d1402f81b6 0x18545c8858d0b3a))) (q (q (w 0x208c2978b2713ea 0x26144ec458d8a6a 0x1afc3f082030c2e 0xef44f5846b08fe) (w 0x18cc2e7889d07c2 0x224c2d1858d1132 0x4c4478859111a 0x14c4299802f0bfe)) (q (w 0x16821dec0db1122 0x16361e685d3161a 0x163458283c70855 0x2d6c44e458d88ca) (w 0x19322c8c61d0c52 0x26242c587e10c2e 0x13402480988b9f 0x164c5c98aa30062)))) (q (q (q (w 0x143c07580f90552 0x139c2fd876b0902 0x1a543d8873309c6 0x1aec1e78b1707ea) (w 0xf84233871b0e2a 0x11ac2e788990b1a 0x26b449e87850abe 0x1f3c3e6869b0e86)) (q (w 0x18cc443889d12f6 0x22344498895077a 0x14bc009888f10b2 0x14c4299802f0bfe) (w 0x289a018c0db1122 0xbc01880998c66 0x19342f183a88063 0x26b449e87050abe))) (q (q (w 0xef64bd87cf1292 0x10644e38b6b0a49 0xdec188458d888e 0xdee293861b018e) (w 0x119a2e7c68d1811 0x14a42108a1307ba 0x12a42568b6b079a 0x223c2c6889506f6)) (q (w 0x14bc59486650026 0xbc4c1856701b6 0xbc2c8837b8062 0x200c5a18bba8b1b) (w 0x2654346859514d2 0x47c443897b129e 0x36c29786130a4e 0x18a444e861d0062)))))) (q (q (q (q (q (w 0x29bc2c6802f06f6 0x22541bd862b0b1a 0xc60178013111e 0xc21bdc7a10bd5) (w 0x24fa017c02f0132 0xc61c78b3f0726 0x282404cc49f09c9 0x1f840df8b9c8b1b)) (q (w 0x165609f81928b23 0x29405082351721 0x127c271406780ce 0xbc2a7858c8bbb) (w 0x226c06d897b0e86 0x162c2f5458d9122 0x22742c58aca8c2f 0x36c017854f0c66))) (q (q (w 0xbc2c685911132 0x36c44885351046 0x2ee44c38bb28b1b 0x222c0d68067107e) (w 0x2edc401819d0062 0x14d4411858d0916 0x4c44780db1122 0xbc5cc87e1005e)) (q (w 0x6b45fe888a8027 0x2fc44018bd9107e 0xbc0098bbf1046 0xc452a87e08063) (w 0xbc0098bbf1046 0x145c4ff84e88027 0xc64dd8374805f 0x119a033c0eb0675)))) (q (q (q (w 0x166c5e640db87e6 0x17ec1728bcc8b1b 0x19cc44585918b1a 0x19bc44c866b113a) (w 0x24fc317865a8d2b 0x17ec2ea82e515d2 0x2f323d0c58d0bea 0x2d5444d47b595e2)) (q (w 0x16f42e488970c66 0x222c275858d0f6a 0x2264335889d0ce6 0x197c32d48598cde) (w 0x1ed42ea8ae91127 0x222c44788590b1a 0x2264335889d0ce6 0x16c242cc8910cde))) (q (q (w 0x196a447c40b0f86 0x1e2a4c1c65d15d2 0x1a3c1ba49d98e5a 0x216642c80129413) (w 0x112e1e6844b0be9 0x1d6c24f89d51655 0x18cc2ac889b110e 0x200c1cb88230a6a)) (q (w 0x120c3f08bd51732 0x13ac34a846b0916 0x19cc4458891112a 0x19bc44c866b113a) (w 0x196c1b28bcc8fc3 0xf3431688038b1a 0x1e84411c483090e 0x222c44e88990fc2))))) (q (q (q (q (w 0x2254339866b0cde 0x2baa3f0c8590026 0x172442cc3cd098a 0x249c2c687b50ba6) (w 0x227444c869507f2 0x19cc335866f1116 0x1a563f08013112a 0x19bc44585911131)) (q (w 0xdca2c8c0130ce6 0x158c17f85a50f3e 0x18cc444889b110e 0x149c1c28405023e) (w 0x16f444b84c50a4a 0x120c5be8c0d079a 0x19cc337888b1132 0x22542c883f9124e))) (q (q (w 0x164634a87e10026 0x164434ac66b1139 0x1e8444c45918026 0x19ac337888b113a) (w 0x17245e5479f8ce6 0x18a431687b50ba6 0x260a3d0c58d1006 0x16343d087b50baa)) (q (w 0x19cc337888b1132 0x16363f085910026 0x1a523d0c6810f61 0x22622c6c0130b1a) (w 0x19bc3cf888b1046 0x163434a88950ce6 0x17d2009c0130b22 0x16362e986650cb2)))) (q (q (q (w 0x169a2c8c4050c31 0x4b428c4695847e 0x14d41c688248f3f 0x10e4260831c8f6b) (w 0x5b40b5822504ee 0xc7609f885e84ef 0xdfa21cc3591165 0x16c0f444c184c2)) (q (w 0x200e16b82a48fc3 0xc72411c23f0545 0x9941bf431d8282 0x14d40e2882484cb) (w 0x13d440248898fc6 0x4cc341489181fa 0xac433e4895825e 0x4d434048978556))) (q (q (w 0x10dc2e348998262 0xd4e1a983a4913b 0x260e15582b103dd 0x217a509c32506fd) (w 0x289e455800d0016 0x289a514c2d9053d 0x3f40cd4a27800e 0x12ba534c15114ab)) (q (w 0x8641534acb898a 0x27a442d4ae9951e 0x2676027899c964f 0x1492594c02d054d) (w 0xa92064c5290192 0x13142934b5185b6 0x186c31a4b5b899a 0x10f42154b6b8ace))))))) (q (q (q (q (q (q (w 0x2f7a5bac46708d2 0x138a41ec49f107a 0x217a4ffc51d13fe 0x109a5c4c153029e) (w 0x2e462dd85b50882 0x1daa5c9c9fb08b5 0xb6c51146e18dc2 0x5ce0b9809e9733)) (q (w 0xec2513c8ab144d 0x2ece1718b9d86c6 0x1194233843f1591 0x2ede339897a9593) (w 0x284052823515e5 0x19344aa858495e7 0x2eee015810292ab 0x1f2a5dfc2310431))) (q (q (w 0x7341d84bd9927a 0x2ff614085f897e3 0x302e1ae8363144d 0x1792609c1270311) (w 0x1cb423784590866 0x11be3b787990eee 0x207260bc205054d 0x25845b24c19836a)) (q (w 0x306e4f2852696cb 0x182260ec5bd0b4d 0x90c3424c1f8f4a 0x7dc1678a1c9843) (w 0x30964ee82969847 0x124236cc6d90531 0x21d41d44c27887a 0x30a606181ea90eb)))) (q (q (q (w 0x14b429484c717d1 0x9b21f8c3f117d3 0x297c574821903ee 0x30b612f8b949857) (w 0x30be0f481e7054d 0x21d2618c05f15d1 0x6cc1d348758692 0x16ec5fb85b28367)) (q (w 0x30ce1e7858697ef 0xfc623483f108c9 0x291261ac155032d 0x1f92104c2110412) (w 0xbfc3064c378576 0x30ee525860c9873 0xcda61ec9dd0529 0xae43924c3f85fe))) (q (q (w 0x1b3e36782948e4b 0x31061dc856b1489 0x1dc2621c2ff06e1 0x8d408c4c458f0a) (w 0x312632c8664988f 0x183a625c47f1231 0x3140cd4c4d9496 0x15142944c4f82a2)) (q (w 0x131c2944c51828a 0x12c25abcb570962 0xf745504c53898e 0xf342548c1a9543) (w 0x2bde2358af698ab 0x315e07e80ff10e1 0xf7a62cc56311f5 0xfcc1ef4c5b87ea))))) (q (q (q (q (w 0x1840318a4498bb 0x18e2b1860a80c3 0x16ea62fc5990be9 0x1f6a630c5b50882) (w 0x1faa631c07b0112 0x318e631884900ee 0x287a632c3d508b9 0x3dc50d4c678112)) (q (w 0x31ae07b84e498d3 0x31b642281ab0fcd 0x22e442481251055 0x214c092883498df) (w 0x11cc22d4c719186 0x2c6e3378b1a98e7 0x1af263ac6890e51 0x2244224c77954e))) (q (q (w 0x1a043654c799196 0xb5c46b4c7b849e 0x1c38c4c7d8fee 0x1a63fc90d0016) (w 0x218a640c2d10596 0x320e45f800b000e 0xa7a642c15112b9 0x2c00381e903ce)) (q (w 0x320e0068c82990f 0x1c5a643c00d190d 0x3442780070016 0x344334c89909e) (w 0x322e46880070016 0x323607e814f0335 0x323e0a7815310cd 0x3246119822d053d)))) (q (q (q (w 0x1992649c4c7095d 0x96452f4c958512 0x17546114c97854e 0x326e2e885b49933) (w 0x11fc4784c9d84b2 0x11fc4a04c9f88ea 0x14d441349418376 0x328e29a88249943)) (q (w 0x1162652c5c90bed 0x16c1364ca78816 0x32ae0cb8c911953 0xdfa656cc290335) (w 0xf544524caf862a 0x29c224806c9963 0x1ec3f1409f813e 0x46c52781148893))) (q (q (w 0x2a8a01ac0ff006a 0x29a203c40d080e 0x8b41524a4f8072 0x32d61308b909967) (w 0x28da65bc0290331 0xec2543c009150e 0x85c14e4cb986ca 0xa4152429d85a6)) (q (w 0xb541678c889977 0x32fe1e38490997b 0x2d4a660c2330bed 0x11cc2ae4cc387aa) (w 0x331e1198cb2998b 0x3222664c58b0bcd 0x1162665c2e105ce 0x27d2666c4e313c2)))))) (q (q (q (q (q (w 0x19cc59a4ccf8656 0x1974119865a966b 0x33462cd85f50bf6 0x2f544228b350ff9) (w 0x17d42fd85d305ca 0x166c42784eb124e 0x318c4ef4cd38a5e 0x18b42ae8a6f0ece)) (q (w 0x196c0df820f0ce6 0x8cc3ed883f108a 0xaa46658cbd05ca 0x11ac420859b109e) (w 0x1ff427a8b3493bf 0x196c1b28369108a 0x33444ef85f70cba 0x277e2cd852f19a6))) (q (q (w 0x2cd60db838d1039 0x1e0459984db16a5 0x13c41df87150f5e 0x15744a98431097a) (w 0x292c3ad85a5166a 0x1f344a489610f12 0x211c42286730cce 0x11ac31b85db109a)) (q (w 0x285c2fd85f70b7a 0x3294428863310aa 0x30ca1dfc3850b36 0xf34333840312c2) (w 0x268c2fa8a170ba6 0x2b543fe4b35909e 0x21240ec80b907aa 0x2cd42358a6f071a)))) (q (q (q (w 0x196c107862d0ce6 0x8cc11a883f108a 0xefc6658cbd05ca 0x2104319859b109e) (w 0xefe3398afe83b3 0x1ff40db8ad58692 0xe145ea881d108a 0x194433285d3071a)) (q (w 0x277c427884103b2 0x277e5aa884a83b3 0x285c59acbe10c15 0xe1c0ec8c8897c3) (w 0x2f865f0885483b3 0x329402f8cbd04cd 0x2f842e485b50b66 0x213c2b4884105fe))) (q (q (w 0x215430e859b03f2 0x2f860ec88430c52 0x2114619c65f15e1 0x2f862cd8be10ce6) (w 0xbfc33980eb12f9 0xda442a88450ffa 0x196c319833f06ca 0x166c420884317c2)) (q (w 0xc9c32d4be183b2 0xdca669c62f19a3 0x4b43cf874f0d1e 0x2e6c425881d093e) (w 0x2154427852f13ca 0x1f3424a8c4c8e9f 0x21141e6867309b2 0x285c19483910ba6))))) (q (q (q (q (w 0x213c3a789f50cca 0x17b4332474f90aa 0x215417f874e989b 0x334c2cc86331082) (w 0x210c5f08c890c5e 0x2f8632a874f83b2 0x1d3c42789271551 0x19cc43a4aa997c2)) (q (w 0x20fc42281bf041e 0x32f417280eb0fb6 0x17ec42082a91996 0x19942e98bd50ffa) (w 0x157a41fc651109e 0x13ac0df86731392 0xb943ed884508d6 0x21d641f82a91996))) (q (q (w 0x1c341d283491081 0x19cc0de855f0ece 0x212457589de9393 0x32e442a81d70916) (w 0x272442289ab0c66 0x2f541e687fd098a 0x32942de85d310a2 0x13ac42788750bee)) (q (w 0x322441f83f908d6 0x20fe5548be10e9e 0x25f243ac62f0cc9 0x215407582ff0692) (w 0x211431986731082 0x174c5ea87fd0722 0x1d3c554883f10ea 0x76642781d91086)))) (q (q (q (w 0x212a3a7c48b03ad 0x102c28d483f8816 0x277e24783cc9393 0x1602554c14d0a4d) (w 0x9242d34be1983e 0x26de4db8298983f 0x14d456b89470ab1 0x220266ac4f515af)) (q (w 0x335e0de86730692 0x258e2b189630ccd 0x206a017c49f005d 0x1ff266cc4f309ea) (w 0x1e943074cdb8a06 0x5540f347a58b02 0x13d44064cdd82a2 0x338627a881499bf))) (q (q (w 0x3222671c4f51031 0x3222672c2e505be 0xa92673c36506be 0x33ae11b8ce98462) (w 0x33b61e0842b1251 0x1c8a5f2c19f17c9 0x6b451e46cd8d9a 0xb9416f8a268e47)) (q (w 0x22bc23988a4947b 0x33c602c806c99df 0x33ce16e82e3144d 0x229267ac0d90239) (w 0x1f43414cf78112 0x6dc4d84cf98e36 0x2f541b08cf499f7 0x3f407f885e99fb)))))))) (q (q (q (q (q (q (q (w 0xf041e3850a99ff 0x15a2680ca530856 0xa143b145698ae6 0x1c8e3918c6c850b) (w 0x8623b1c1d51765 0x18ac5ae4bb3805a 0x31b62438c5e96bb 0x3262681c0ff1615)) (q (w 0xfe406d4c9983fe 0x31060f28c409a0b 0x2eba662c66f1989 0x13345644baf8ce6) (w 0x31ee0f08c7a9593 0xd266ac19f19a9 0x544543403583f2 0x259e3348966950f))) (q (q (w 0x2e5a67ec20119f9 0x14f460a4b978cde 0x8260ef8208982b 0x2dc24c9ca211325) (w 0x19b44424b718cd2 0x2be63368af8910b 0x40608080050209 0x30b2082c1ff1845)) (q (w 0x19c43924c238012 0xd600280348e4b 0x4025e0c6691781 0x1172616c1cd03aa) (w 0x341e1ea847500f6 0x23633d86990119 0x57234cc8bf1905 0x149a641c003000a)))) (q (q (q (w 0x111c2484d098a5e 0x160a685c5fb0bee 0xc5204d0d8ac6 0x343e20f83f09483) (w 0x20aa688c02d177d 0x1612689c7d908ea 0xf542c2476f8ede 0x345e10282a49a2b)) (q (w 0x80a68cc5c90bf1 0x16243b74d1b8eda 0x15d42bb85f68edf 0x2dd467683de9a3b) (w 0x348602f86769a3f 0x11941e7840513fd 0x348e0d8882893ff 0x99a692c3911911))) (q (q (w 0x349e2da85b300be 0x297a694c3d31545 0x107c4944d2b883e 0x30ba697c4931a5b) (w 0x32040058d31801a 0x1d62699c2cb05a2 0x2444003800b001a 0xc21186769223)) (q (w 0x34de21083f09a6b 0x16aa69cc40b0a39 0xe4434c4d3b8816 0x1136226806c9a7b) (w 0x1c005800d03d9 0x340f34d3f8ae6 0x350e2c4865a9a83 0x18253eca7d08d1))))) (q (q (q (q (w 0x5b40b580cf01a6 0x48c090868280c3 0x34e0728682819f 0x3222072c14d0a51) (w 0xb6c151412185c6 0x300e601871a82d7 0x182a6a2c3dd08c5 0xaec3ed4d479496)) (q (w 0x2b9e24f8ae69a93 0x17ea684c4951a11 0xf54424474f8e9e 0x2eae1ea8baa9a97) (w 0xd4427c80eb14b9 0xce617f833894bb 0x35364bd872d08bd 0x204c005800d0f45))) (q (q (w 0x1d926a7c813000e 0x2414006800b000e 0x3400381e89aa3 0x2c003886c9aa7) (w 0x22926aac8ed001a 0x2e4c2ac4d57841e 0x20b25c9c07b0816 0x158c5734d59824a)) (q (w 0xcf4270860e95cf 0x25843758a2f0b0e 0x83c1b886fd0df6 0x158c514893f0492) (w 0x79c0f486f71aa2 0xe5434c82ff1a7e 0x31a249fc391070a 0x261c514c1d900ee)))) (q (q (q (w 0x2f34285820f036a 0xba41d782d90fe2 0x3474418865b0552 0xf142bc83cb0aea) (w 0xe445138397000e 0x41c08a4c69872a 0x1244021850b181e 0x196c2fa82e9075e)) (q (w 0x15dc68e83df01be 0x15e41e483cb0aea 0x31fc49f800b078a 0xe445138633072e) (w 0x28a2634cc69072a 0x142c10781b5190a 0xb643f88bcd0a96 0x196c15482e9075e))) (q (q (w 0x15d468e89cf1062 0xf142bc83c90796 0xe545138c69001a 0x86a1e2c391072e) (w 0x3294020823d1856 0x332020c009000a 0x7346168aeb02c2 0x134426280410916)) (q (w 0x196c5118bd5079a 0xc4c32f85d30cc6 0xe1431985f70bf6 0x32940fd8391072e) (w 0xf14172859b1972 0x196c2838d0a8083 0x166c65c81d71866 0x3361cb83c505ca)))))) (q (q (q (q (q (w 0x17dc32f8bd50cb5 0x75c06685fb0906 0xb9465c81fb072e 0x11a2066c3c50b36) (w 0x5860b2819b1776 0x5840ebc0030ced 0x174680819a82c3 0x27da0b0c1610856)) (q (w 0x205417f820f01d6 0x86e54d8915115a 0xf4c268cb370b2d 0x18427385830a72) (w 0x1e1c353873f158a 0x83c07585a50f1a 0x227c3f288070ac6 0x218445e88b7104e))) (q (q (w 0x4c10d88c1118a 0x7c408f82a30022 0x282c293840504da 0x12d426281610a4a) (w 0x198c32d84eb0a16 0x121c2fb85bd0cbe 0x18dc2ed85fb0906 0x8741cb8395070a)) (q (w 0x18cc020819d194a 0x166c65c80cd0396 0x342a020c3c505ca 0x2e4a030c65b1446) (w 0x22ec3f288b90a6a 0x182066c8c1104e 0x166c17280411866 0x166c6194041878a)))) (q (q (q (w 0xf543cb4061878a 0x4943a788ef02c3 0xe144608833102a 0x7640ea8ca5072e) (w 0x166c65c8041039a 0x86e1ca83c505ca 0x203c40c840b1079 0x2b5c406416182c2)) (q (w 0x5860b088e91056 0x584353c1371ab1 0x22ec5aa88b882c3 0x13145758161118a) (w 0x174c331846b0a16 0x17ec511874f0b7a 0xe1432d84eb0bee 0x18cc0ce8ca5072e))) (q (q (w 0x1040e681d903aa 0xf14172859b1972 0x106030821b072a 0x1c513893f18fd) (w 0x15dc2ea800b001a 0x18cc020836506be 0x1841d585f680c3 0xcda020c0410cae)) (q (w 0x158c1078c1f153a 0x12ec59b406185fe 0xf9c11385970866 0x161c2d5860f0c16) (w 0x92403082950b06 0x1e244b089cb0ac6 0xcdc3748a4b0dda 0x1562030c20f05fe))))) (q (q (q (q (w 0x3ac27a809913d2 0x86e03d88f282c3 0xeae44f82491159 0x21c21e2c66b16cd) (w 0x1c2acc7550a6a 0x3a3a7c00b001a 0x1c3cbc755036a 0x1f5a41ec00b001a)) (q (w 0x254a49fc1b50362 0x9b41514a0b8cd6 0x207254ec0031453 0x209a56bc12d026e) (w 0x3a44024b37824e 0x2c0074b9381ee 0x30ae0068c7e979b 0x22ca619cc3d0d79))) (q (q (w 0x11d40664c3d841e 0x209c3f281b51172 0x31a624585fa819b 0xcea63fc0f7113d) (w 0x4945f24d0181ee 0x342e0d18b4297cb 0xe9a12ec25d1935 0xbf419e4c9b8572)) (q (w 0x87c18f81ee9ab3 0x18bc5024d5b8ae2 0x357e0448a1a9abb 0x30e26b0c52f199d) (w 0x248446a4c39893e 0x8d417649219576 0x220255dc0a50142 0xda46aa4d638696)))) (q (q (q (w 0xba42fc4d6586c2 0xc428d4d678b92 0x35a610b82a48063 0x16ea6b5c359175d) (w 0x13fc58e4d6d884a 0xd3c1a28684963b 0x35c60a18bb89adf 0x2a226b9c13f12b9)) (q (w 0x10ec2e24d75895a 0x35de20f80c88b8b 0x11926bcc141032d 0x4cc33a4d7b8842) (w 0x282650486bc9afb 0x28ca6bfc1ad15fd 0xb42344a338b12 0x360e41183749b03))) (q (q (w 0x19d26c2c205053d 0x3540834d8781e6 0x362e23c8c029b13 0xaa46c6c673125d) (w 0x36461fd89e49b1f 0x1e7a6c2c23f1b09 0x12ec3134d938a6a 0x365e17f8b2e9b2b)) (q (w 0x2e72621c23f1885 0x25fc3594d998396 0x367629a8b669b37 0x165a6cfc59f0cb5) (w 0x36862c1858707ce 0xcf26d1c2e918d1 0x35f26d2c29b030a 0x3b46c34d7d825e))))))) (q (q (q (q (q (q (w 0x369e10185829b0f 0x91c10682071485 0x92463b4da98482 0x36ae3168a6e98ef) (w 0x36563058d950c1d 0x36b6041807d0d01 0xfc26d7c2410529 0x2f5a6d8c5bb00b6)) (q (w 0x175e2fc85fb0bae 0x175c4efc48d13bd 0x2f5e12483708baf 0xdd41b880b3060d) (w 0x36ce2b1860e860f 0xe926dac52f13e9 0x2e942e34307860e 0x36de2028462974b))) (q (q (w 0x162c4b8c9710bd5 0x1f343c285aa9b73 0x2a626dec5631b77 0x34145884a998816) (w 0x36fe24d85a89623 0xc226e0c34b1049 0xadc53d43098dc6 0x19ec350813c8dc7)) (q (w 0x62c4c0829a827b 0xecc1db84e88d43 0x370e15280129303 0x371615482050526) (w 0xc260f180b30611 0x371e1a382c10751 0x275e07b89d71685 0x19f26e4c3d514e1)))) (q (q (q (w 0x21409e4dcb8682 0x11c457a4dcd80fe 0x1f621e8c3d109e2 0x11cc3fa4dcf80ee) (w 0x246a64fcc9f0fd6 0x20c44c4dd189e6 0x375623a88e89ba7 0x122c2cd82e70bf5)) (q (w 0xb3616682a29baf 0x201267bccf71081 0x202221cca630872 0x1ff255fca63157e) (w 0x62a6eccb9301d6 0xae44974ddb8112 0x354e0058d529bbb 0x377e3a684dd0a31))) (q (q (w 0x33e24edc20f13b5 0x129425b842f0106 0xff428c851b1826 0x1af457089fd07d2) (w 0x49c29a87cd16ce 0x33e61e785dc894b 0x2b844bd8ddf1625 0x1d0c28884e49bbf)) (q (w 0x37864bd8ae11626 0x378e10783d512c5 0x257a615c90d1855 0x379627884ed0a72) (w 0x379e3fc834b0fc5 0x37a61d383a5056e 0x17ea6f5c34b15fd 0x16bc5da4ded8b3a))))) (q (q (q (q (w 0xae45a045af80be 0x109621285b69683 0x2ed6465807b0fcd 0x2ee05d84d701bd) (w 0x1c6a06fc6750f1d 0x215a26bc5390a6e 0x19d26f5c8411bd6 0x114c28d8517016a)) (q (w 0x377a6f7c0870102 0x26dc6324ddf826e 0x15b432349b7841e 0x174c6244df18ae2) (w 0x37ce1fd8c269893 0xa6a6fac0f7114d 0x1b9c6804df7847e 0x6b433983a90dcf))) (q (q (w 0x27f4217851a9bf3 0x37ee29987cd16ce 0x2f36003800d1799 0x4726fec137113d) (w 0x299c48b40438086 0x369e35f8da694cf 0x45a36ac6d50535 0xae46b14dff81b2)) (q (w 0x19c46ee4e018cda 0x381601c81149c07 0x381e0db81bf0fb1 0x38264fc89d51755) (w 0x193268ac20f1a29 0x382e339834b09e6 0x1a02706c3d50b0d 0x370441c4e0f809a)))) (q (q (q (w 0x22941a588f49b83 0x289c1a589109c23 0x38561a086849c27 0x2c003800d0ea9) (w 0xe6c1cc86989c2f 0x386e0a081909c33 0x1c7270ec1b7125d 0x387e0058007001a)) (q (w 0x183a710c1b71055 0x3872711c2ff093e 0x238c4af4e1d8ce6 0x20a24afc87b120e) (w 0x12542954e259352 0x38a624c87109c4f 0x34a62728d2909cd 0xdda715c1a51051))) (q (q (w 0x2d2a518c60f1462 0x14d44144b4b8492 0x2640bf85189c5b 0x104428e4e2f893e) (w 0x52c4334e31826a 0x38d613d8d529c67 0x6944134e37846e 0x38ee1078d0c9c73)) (q (w 0x38f64898041122d 0x34fa71fc58b1a29 0x245a720c3950722 0x3902721c8c70492) (w 0x6ac3ec4e4585ca 0xe444884e47834a 0x35244294e49872a 0x230c12489129a93)))))) (q (q (q (q (q (w 0x150e0ea85429c97 0x30667238c190fb5 0x393645c80891085 0x1faa61bcc371185) (w 0x2bf2727c8f10576 0x158c60f4e51834a 0x205c0de88d49ca7 0x6b40d488089cab)) (q (w 0x6b40de87fc9caf 0x13d40748de09cb3 0x396e1cc8c8a9bc3 0x34005800710e1) (w 0x6a40d287fa9cbb 0x1ff40d8881c9cbf 0x242470f4e5f9cbe 0x203428188f49c3f))) (q (q (w 0x398e23989529cc3 0x39964808137118d 0x231a72ec8f91cb9 0x140c3eb4e678a06) (w 0x157473084750ff2 0x1fc45e645038ab6 0x1fec0dd87d89cd3 0x6c470b493f927e)) (q (w 0x1dc3f24e6b9a9e 0x399e73388069cdb 0x39be17181d31971 0x39c60d581bb0ff9) (w 0x39c43ed81a90fad 0x20340d8882a9ce3 0x205c0d888349ce7 0x353c0d888309ceb)))) (q (q (q (w 0x25044784e6b9cd6 0x39de40688f50fd6 0x1b8273cc41f17ed 0x11ec21a893d0986) (w 0x2b843e7858b12ce 0x17246934e7b9416 0x2644e889329a4f 0x23cc23a87f69cfb)) (q (w 0x2c0038d409cff 0x3a062c589649a83 0x2f32741cca11175 0x6ac72387f1071e) (w 0x391e09388ba979b 0x3a1657e89331059 0x482743c5630e11 0x7541d883950722))) (q (q (w 0x2c7e0ea8b1e8243 0x385a4cfc99f052d 0x13d440b4e179062 0x3a2e27a88069d13) (w 0x99a746c4f50ff5 0x2e5c7394a839506 0x3a0438e4b979cea 0x86c3fb4e738eb2)) (q (w 0xa2e145844c8437 0x248205dc32d0175 0x77c6ad432d851a 0x24861c68e18889b) (w 0x33226adc1c51af1 0x347450e4cc98cd2 0x17162b785c4943b 0x2e926d4c1e31b51))))) (q (q (q (q (w 0x19cc67d4ba58ade 0x35fe3398d7e99f7 0x175a521c1e31485 0x7dc65545d783fe) (w 0x1b866f886e09957 0x2d0258ec66b1639 0x19b43714b418ce2 0x358e3368d628dc7)) (q (w 0x12922ebc2e10bad 0x11d463244a5834a 0x32fe1e18cbe9c33 0x2f1a747c46b0bf5) (w 0x28dc25884c7078e 0xecc2ee88e4978f 0x1fb429a87d89d23 0x3a4e13f8d528fb3))) (q (q (w 0x17f274ac12d1065 0x25bc63245fd8b12 0x3a457e496f8bd6 0x3a663958c649d2f) (w 0x3a6e1c183811221 0x2f62182c0010609 0x4941b94bd989e6 0x3a7e11f83709d3b)) (q (w 0x231a750c4f31221 0xb441d84ea389e6 0x3a9e2398b709d4b 0x2722754c5351201) (w 0x4b429a8cc51372 0x3ab61028a5e9d57 0x3abe56b86a71095 0x3192758c1ab1311)))) (q (q (q (w 0x39644224eb388e6 0x6ec3f34eb59cae 0x22d40de88069d6f 0x3aee0e489ec9d73) (w 0x69441481471c65 0x1d52719cc8f108a 0xe9a75ec14f0286 0x14bc5a346cf8d9e)) (q (w 0x2d1e2968529092a 0x20224d3c9a70bd5 0x38ac4224eb79d6e 0x3afe01c800a9c57) (w 0x23326b6c2631ad9 0x6b440e4e2d9c5a 0x38ae7158ec1836e 0x3b0e46581ad1091))) (q (q (w 0x232a762c5450a4d 0x3b1e46988cd1a72 0x38cc0a381ad0e2d 0xec0504ec99c56) (w 0x7bc00a8e0e9d97 0x12dc18c8c029c1f 0x2b846fd8b2f08f6 0x4b46ce8d93074a)) (q (w 0x252438285351c3a 0x20e2601c97b0e9a 0x54c3ac4ecd8a8a 0x1f545164ecf829e) (w 0x78c0f2860e8fab 0x3b4e2de85a89da3 0x36ca76ac05f08c9 0x258c4694ed7893e)))))))))) (q (q (q (q (q (w 0x20841e64ed991ae 0x3b6e13e86f69043 0x17340824edd9a4e 0x3a1e74388d28b9b) (w 0x364276fc1eb0f8d 0x3b8668e8d918cc6 0x232a743ce8711ad 0xcfc6bf4ee387aa)) (q (w 0x37566ea87ec9dcb 0x235a773c05d0ced 0x394e46988b51ca6 0x1f5a774c3270739) (w 0x3af2775c1bf037a 0x38ce7198153036e 0x52e715814b1d91 0x261275ec5631a75))) (q (q (w 0x6d43f34ec98916 0x2342776ce071052 0x38a2777c84f035a 0x122c6bd4e298946) (w 0x34cc4f1800a9de3 0x240ad8b5693c7 0x2ade0a88ab696af 0x3bce2ba85770be9)) (q (w 0x1b7a77ac42116ad 0x12a45754ef7841e 0x6e440b4ef9878e 0xc2154efb8fea) (w 0x3bfe38683a49dfb 0x284053828300d9 0x9b40fb8bb28143 0x54c38e428394be)))) (q (q (q (w 0x97c5744f01829e 0x3c1613e82a29e07 0x2282783c33f0cb5 0x2b944284f09957e) (w 0x1462785c84b1092 0x6b44694f0d826e 0x3c460d688cc9e1f 0x3c4e46581bf0fd5)) (q (w 0x3c563f681bf1199 0x212a78bc1bf0fe5 0x3c3c4284f119e22 0x3c6e16d87e69e33) (w 0x20a4404819f1089 0x69e0d387fa9e3b 0x3c7e46981bd1029 0x1f1236ac20f0da9))) (q (q (w 0x2cf42fb47c5888a 0x3c8e1b38e709e43 0x2a0a792cd5b0ec9 0x68c0d34f2784fa) (w 0x3ca61a48bae834f 0x3a795c2d11971 0x11cc47e4f2d80f6 0xd8c7524f2f91d2)) (q (w 0x3cc64e681869d4b 0x2fca799c5c907f5 0x11cc4294bf38782 0xd5433e4f359092) (w 0x3ce615c83a29e6f 0x3cee337867311a9 0x23d275bceeb1d6d 0x19ac4884f3d8cd6))))) (q (q (q (q (w 0x3d063358a669e7f 0x385a7a1c66b1201 0x3d161c883950ec6 0x232a7a3cad706e5) (w 0x6dc41a4e219c42 0x3d2e21c83a89e93 0x32e27a6c4731ca9 0x6bc40e4f4f85c6)) (q (w 0x69e78e81a70ffa 0x228278ec20f0fc5 0x1f1a7a8cc790daa 0x26b46624f539336) (w 0x3d5e12f81e89eab 0x376a7acc20f115d 0x1ec36c49cd939a 0x23543f3832d08ee))) (q (q (w 0x3d6e0d688568db3 0x21427aec1ad1081 0x166c2fa483f907e 0x3d863a6897a9ebf) (w 0x3d8e33780411231 0x3d8c7b2c67311ad 0x274e07489d29ecf 0x2fb27b4c2a30025)) (q (w 0x37644204bed939e 0x4b40184b939726 0x3dae4e884e89bb3 0x321a7b6c3d509d1) (w 0x2cda7b7c36506be 0x62a59bc1871266 0x140438d4f7180f2 0x10ec2f444fd89fa)))) (q (q (q (w 0x11e43ad87990aba 0x1406044845c8877 0x3dce23685330ab9 0x6227baca0308b9) (w 0x2d43884f77824a 0x17545fe4f798972 0x3df64fd855c9ef7 0x1c627bfc70d074d)) (q (w 0x340c7c0c195027e 0xd041d14e1b9c36 0x904123868103de 0xa6414b8207041a) (w 0x1fda106c70d13ba 0x6dc41b81bf1c36 0x6b442a81bd1032 0x356c38c4e1b833a))) (w 0x1fdc70d80fd01fe 0x6fc42a8819106e 0x386e0d681bd036e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425454),(13,13097638680886774136866),(16,130868802688602808906743815),(23,4243165518151660650518),(24,3394610777814538207258),(26,55616823422433217888854151),(30,954875282531164297),(32,16712081601),(33,4381495706021261492624337325392006),(48,19940752691209069290901817502598619183),(49,1666395641519890482),(51,1396146674501730329),(70,1582191371073917348503010435743750),(76,1540294300586934294),(79,53199082463666751790989448),(80,62871669612204502599942280),(92,534854176828936409132123234440),(93,134700644655253),(100,120960977551507),(102,4746623651378161906593047882711087),(103,123615100178952994481725446),(105,1012654900665982928595003260938),(109,119310971953353),(111,13466420430076284846086),(114,990912328102273181),(128,10604445847),(130,1117025214578155693),(144,7121271961655010533406),(158,1825580289944514897476308764278790),(165,7084391984306607669281),(176,34760011924701701577375769),(177,125903880405126),(181,132502896590993),(184,121508115734677),(185,6493974576208207290504),(189,8154433759264942268552),(200,716157013416132753),(211,864778000343957537),(217,11806492703663765823505),(231,129207314809039),(235,13893189771),(236,1121528809910419486),(243,91819019944070),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(257,194621209395299),(260,247607957051772773401360482314),(261,1612355193629237289),(262,4828285576670432177931104467669742351640838158),(266,10846928735012546469894),(268,11275657350),(269,8929151952371149299727),(272,103375628089504463544025158),(295,10994520702001000833034),(296,10994736874783114616842),(297,10994736881380184383498),(302,129207784399021),(306,1058448728715903115),(307,837765199746654346),(308,1053944579064430763),(309,1053937981860438154),(310,1053944578930204810),(315,25942769225122153660684405521057138665577108447258),(321,8633972545088243720330),(322,130307833077937),(325,130302598029450),(334,788223404620783751),(355,2271877479334687806636249575604240),(358,96218878656657),(386,1338782651207984607975840436797446),(387,3568546647687712776216950257623727066556203040),(388,282270278373146871828672757766),(391,1094477525197996179),(392,12483715218),(393,133053390684339),(394,133052988022930),(398,716158662817660982),(401,15385107005820423782420),(406,1080969473349263407),(412,11437499272096421175318),(425,11806492703664101392409),(445,13023977838920633810992),(469,1053944571010342955),(478,38690090848689112069111840),(479,4362534944),(482,66526628151328),(488,576504187911929878),(491,12619077197076688879623),(503,1504253408134668358),(504,1026941125456904346),(509,132506990485680),(510,3547423),(511,132506923507913),(515,247615513981987629636415406086),(516,136355617005785),(521,12175256455500821782538),(522,12175328513094859710474),(523,465561775549407413167643572490744522620959),(530,1062978719373934731),(540,136349642924089),(541,15200693639616548700192),(548,648561780674912271),(549,72846340947973834312122568),(550,1819518574713471015),(567,108505815185859775874834502),(589,13960339531),(594,2596433185702952546779035680890909),(595,12470512453668838203410),(608,1058448728716075162),(616,2434166482744992868098160277864488),(619,15052993575241854238749),(638,15052993573043099418649),(640,12322785372643577421855),(641,871584748658467005222938705952),(642,1058466323519676623),(644,72846451628437177124905160),(671,1026942225773822109),(673,1085473625417654417),(684,8043483057952845250653),(690,136355079839911),(691,1917155),(692,2040035),(710,9187564037178396377293),(712,183632065863759),(714,720663362091008147),(715,13282196226605859799080),(720,9150670557827808493768),(727,130305953980587),(728,1504261105521393743),(732,1062978719843696715),(738,32947139713123221101887532),(739,1639371844329504812),(742,1117025214511046829),(743,1932074478859444238),(747,1121528812594897041),(748,1080994218401956012),(750,1540294300586934342),(766,1085497266528452713),(779,13577380165530570850352),(780,183626025787466),(786,1675403390463148084),(787,1675405039931916340),(792,1117025764334338260),(797,111830102944390724457275474),(819,3473536),(826,14351864145614343323654),(827,13893189766),(828,14499438098204019736582),(829,14647012050793696149510),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,229252134158362),(836,231454177542182),(837,316946806048744554688024018976),(838,3514655),(839,3547451),(840,227053110968362),(841,14499591230488700059682),(842,1630397080600928354),(844,837768498281513018),(845,3514641),(846,3186967),(847,3514649),(848,14206428078128464511811598),(849,3416349),(850,3514653),(851,981870484633411611),(852,3383583),(856,102815075917963),(857,10551893412126692425745),(859,14647165183078376472610),(860,14794739135668052885538),(861,14499591248083033849922),(862,3539072),(863,3187043),(864,120960977199251),(866,8296332496021207130562548075782162),(867,3186987),(868,2150183021712667094620374800023562),(870,2711851),(871,38688024520596339288227872),(874,576490992027648014),(876,4868253717377538828800217758162982),(877,1085496717980852429),(879,11437526296992653131814),(880,62476312249936261170533370821792563266),(881,96718529974000387191210001),(882,14647165200672710262850),(883,1445686270402805791),(885,3449143),(888,3547447),(891,132506923581610),(892,2744635),(896,10671570967),(897,80273610948675),(900,916185044975410292786373419106),(902,3547457),(903,3285353),(904,2028448957264014187361744988487686),(905,3318109),(906,14942313105852063088706),(907,711649014735487006),(908,1089951383434608754),(909,15052993570294320398402),(910,1080944184179867760),(911,8412701696994047139994),(913,105563720646689),(914,96718234826095207838384153),(917,3481935),(918,3514703),(922,3187027),(925,8892398117600668303566),(927,3449175),(929,3514711),(931,3383643),(932,2842911),(934,3514715),(935,68916815309192502525001821),(936,247616118703174372530829410332),(938,702641815480746012),(940,1116972981198831736),(943,1089992070801293514),(945,106114214731921),(946,1053922586415644778),(948,193524852006992),(949,931043344366741608341088960596),(951,227064788074534),(953,2941263),(954,1085496717980950733),(959,265735469839654937),(962,3416427),(964,3481963),(971,5756041755717075517473),(974,2176968032516785356826),(975,12765561280206010277917),(976,13761568335255637671942),(977,684627416971264024),(978,4243219565196016664626),(979,35063092006408789468790858),(986,102810579066934),(988,1080959577744744497),(989,109412615340170),(993,1508756458811572298),(994,132505983885488),(995,8633918497494601515146),(996,70374918914128),(997,1693419988130340952),(998,3408000),(999,3440768),(1000,1053958323832209555),(1001,576523980329648207),(1002,4722659247634904252433),(1004,981870490338172944),(1007,120410483581133),(1008,94018647244934),(1024,106115020226720),(1025,106114617491601),(1040,9150670553428688240840),(1041,11812593707),(1054,68915413320611903751454753),(1055,8634058098081557733406),(1068,579424855274829802577182949576),(1069,1585315452715278367),(1071,80273610948662),(1073,837749804301860922),(1075,864771402066083904),(1076,1099010266179010764),(1078,927821796849270862),(1080,981864992377716826),(1082,136905037152437),(1084,1012721392766666868564733050890),(1086,109412145684615),(1088,576496490189815840),(1090,596758433233301074223644999712),(1092,5940567715208625569808),(1095,3948017612972844777551),(1096,716155363745538102),(1097,1121526614914171064),(1098,123615100291544634567647238),(1099,117269494144196338226946082),(1100,122407096840658888262115334),(1102,1639371844329545772),(1160,1116991675178483832),(1167,1639370194860736556),(1168,11275575354),(1169,12507189738243388162054),(1170,24025825315),(1171,125359158403281),(1172,13893189833),(1173,11142049619144025038865),(1174,2629919),(1175,70373106647072),(1176,1117024659184681049),(1177,10551947470165694996502),(1178,708176663915671796788658446358),(1179,129206509478033),(1180,2941215),(1181,316932297167877614730114940942),(1182,3449209),(1183,85772108693537),(1184,544997681077100561),(1185,1585329197147168785),(1186,11745443991),(1187,2892063),(1188,3383424),(1189,3088695),(1190,576509135513116703),(1191,576527280542253112),(1192,2891904),(1193,70374650413088),(1194,38690090808156715758321702),(1195,2629947),(1196,2892091),(1197,1080950781651853342),(1198,720663361889706131),(1199,594245071879327059109264850984),(1200,3481959),(1201,576523981403242534),(1202,576527279736946744),(1203,66528239034456),(1204,1058466873409683663),(1205,1026940026280878283),(1206,1026940026280861894),(1207,38689795660247138962898958),(1208,576522881690370096),(1209,1026937277300465809),(1210,129205167055014),(1211,1360117327257264170),(1212,1080983767806247005),(1213,3506304),(1214,576491542320398358),(1215,2351232),(1216,22951780374),(1217,122105197422654854925770786),(1218,13960339527),(1219,87971601784967),(1220,1585329197147226129),(1221,10551947470165694996494),(1222,10551947473466041819150),(1223,11142315338119512449038),(1224,70376865005600),(1225,9150666026730457088032),(1226,4722911482202137485337),(1227,911162559004888571988586995760),(1228,124523824041323385426673696),(1229,1094477525801844870),(1230,262466865186225991416331493382),(1231,14508844018487257410519054),(1232,1288059732078305294),(1233,132506923630800),(1234,132506923581642),(1235,38689795660251537076518944),(1236,10536615994),(1237,86871955210270),(1238,3514721),(1239,2892097),(1240,4722780858020190879776),(1241,105563720523806),(1242,105563317870616),(1243,2951834866403881902094),(1244,2892123),(1245,2842939),(1246,3416379),(1247,157783878352922),(1248,105565599572026),(1249,119859653386330),(1250,6862904954082770862138),(1251,120410416455834),(1252,12765628834750780792858),(1253,3481903),(1254,195611453197918226425913270294),(1255,1876188),(1256,2810143),(1257,3246942226541063651353),(1258,3383639),(1259,2066283061724913590298),(1260,2974031),(1261,576490992094797838),(1262,3547439),(1263,1085492868750647441),(1264,2810191),(1265,8412584591307429970059),(1266,125359158419656),(1267,16643727414),(1268,2892119),(1269,14315123807345938333762),(1270,842261101920067731),(1271,120409073901718),(1272,842260551895662682),(1273,4243016879570600378390),(1274,134156593750236),(1275,2176963526167573512214),(1276,3383631),(1277,2892111),(1278,3416411),(1279,62871780468273592371134490),(1280,136350046101534),(1281,2744607),(1282,16644571265),(1283,16644055094),(1284,70372703944730),(1285,66526359715872),(1286,1089990969476669504),(1287,1612355194635993126),(1288,108207716004299957996929054),(1289,102816485294234),(1290,1053929181941620766),(1291,1089999763288121374),(1292,102816149790859),(1293,14508844000472858901004302),(1294,1117025214578163880),(1295,576478346570022926),(1296,16644964481),(1297,132505715417264),(1298,3481969),(1299,98967590600758),(1300,8633913992795529773194),(1301,1414189110826229786),(1302,96718788228417968880746513),(1303,3449203),(1304,34760233245086644238106650),(1305,132502963200105),(1306,716158662750707862),(1307,8634062630277010899082),(1308,7084382987553988771984),(1309,119852807610407),(1310,1085473625149415478),(1311,13893156945),(1312,981886983818403975),(1313,2028404386284037923462673126735878),(1314,2028404384168011861222355525255174),(1315,2170465435547780508135207559380998),(1316,1026942225639629000),(1317,3416435),(1318,11142315338119445266446),(1319,7674638261117061898385),(1320,9150639008432972570679),(1321,10201784459),(1322,87421510426771),(1323,2941243),(1324,87421510418571),(1325,114363102060679),(1326,4722911475602852986905),(1327,1053944579131490442),(1328,2028466290842674116885172300431366),(1329,1116976274834137143),(1330,176475576025114),(1331,9150639005139001606187),(1332,120407194804371),(1333,990912328639144095),(1334,765698801762885662),(1335,1085492868750647503),(1336,1612342547366469679),(1337,1982691),(1338,129207784136843),(1339,129207314800838),(1340,8892393606303452627088),(1341,96718788480624496352821280),(1342,932356185352691847),(1343,7084261359569871495198),(1344,13651108582383788974135),(1345,6862972516324592582815),(1346,1026941125658230984),(1347,8634062628074900676755),(1348,990912328639144083),(1349,15839494325),(1350,1433773),(1351,11745444009),(1352,414379548592177184),(1353,1053944579131490459),(1354,1414193508872806426),(1355,80273610948654),(1356,109411771653779054783848495),(1357,3984978645767281827866),(1358,8633913992795529773191),(1359,134706416476306),(1360,132505044328583),(1361,247615513981974117185715519494),(1362,1630366294207971370),(1363,238048227246122),(1364,990912328639144093),(1365,986391134678106271),(1366,1630433364417462346),(1367,132505110683753),(1368,132506722107441),(1369,196828218540102),(1370,1058466323049865370),(1371,990912328840241299),(1372,188022394601551),(1373,594274090083935937877033230476),(1374,66499000662541577908961344),(1375,1116998270905163831),(1376,91819892490375),(1377,986404330495271062),(1378,3449191),(1379,1026942225639637192),(1380,1026942225639669967),(1381,119861331779730),(1382,1053947873639292992),(1383,1914089222441615402),(1384,15839469781),(1385,990912329109119178),(1386,35737819152409),(1387,711654509138894875),(1388,129207314784410),(1389,1058466322915647686),(1390,120960976576539),(1391,1508769654561849426),(1392,70374918914080),(1393,2941275),(1394,4722848418613416312911),(1395,4243233079294104920143),(1396,11745443974),(1397,8634067138824709456076),(1398,7505387856700126030729720984199195),(1399,8670992143371883397274),(1400,1085497268139204777),(1401,7674741838960152158348),(1402,4722762843622016811030),(1403,132502963167313),(1404,7626978365443625745080110658355225),(1405,1292603467705745440),(1406,10551803340134145040406),(1407,70373106712608),(1408,114363102462086),(1409,114363102093451),(1410,114363102462091),(1411,129207784661197),(1412,129207784562893),(1413,87421443293329),(1414,136905507045596),(1415,120407261962397),(1416,70730204205267426326708427),(1417,576478346570055702),(1418,129758143275051),(1419,132506990485703),(1420,8634058125577939419336),(1421,1657386792527921231),(1422,1585333594590093344),(1423,869295894494912657),(1424,12765561280205473407007),(1425,70374650331158),(1426,4722776342873476685846),(1427,1544783056068943903),(1428,109413152407687),(1429,188021991727129),(1430,87421510402081),(1431,70372704010266),(1432,576493191252230170),(1433,112443752355270242096283730),(1434,576524531696156722),(1435,86445058993852977741291542),(1436,515044718053547161499015979146),(1437,106114684551225),(1438,1049444827861950624),(1439,1085481872358973600),(1440,13577312604387052888111),(1441,1288059732145463322),(1442,1612355194636222534),(1443,66196141802131443239092246),(1444,13318846477486608433158),(1445,94904624852840169098043423),(1446,576524531696156754),(1447,8892389113699881304268),(1448,132502896558225),(1449,891425031574052343069222174790),(1450,4243237584542932598863),(1451,1089991519904424075),(1452,1396146674501828639),(1453,120411087610010),(1454,133606502260949),(1455,990912328102273183),(1456,8707921672962785788108),(1457,75263602025646816876478609),(1458,15680817959919646687302),(1459,70374918848544),(1460,576511335945879578),(1461,1117026863711666354),(1462,936862532685258887),(1463,10738720791),(1464,1020120928945452853645913292880),(1465,1085495067505336465),(1466,1053962173465280650),(1467,75264487762133718606119112),(1468,120960977551387),(1469,120960976511003),(1470,9187541523578440220872),(1471,132506990739537),(1472,120960976576587),(1473,846851940294691654303453069334),(1474,1094495670428213395),(1475,1288114709270364191),(1476,842260551895662646),(1477,16241811602),(1478,1062978719844114637),(1479,901329760518984575619112189995),(1480,8670987648019868237962),(1481,10604445719),(1482,1089973925570625682),(1483,72543149938081229745881121),(1484,1085486820698218641),(1485,125359158263965),(1486,869291496448458905),(1487,13892198471),(1488,132506922590289),(1489,188022394576918),(1490,33853944681719847509622818),(1491,16644776141),(1492,1540294299177181203),(1493,56831271426890306259572685369692930082),(1494,1117025764334338265),(1495,175926222979097),(1496,1666395641519816795),(1497,13356040359),(1498,7600923328665922953231),(1499,3506241),(1500,87421711761553),(1501,109411608748178),(1502,120960977158219),(1503,15637733510),(1504,61146942257474661108179847882746691650),(1505,1630361895557636173),(1506,106115221422129),(1507,73148646149313139567640714),(1508,13318999609771288756258),(1509,73148646153823889913397452),(1510,7121217923956435329055),(1511,1441253594174595104),(1512,13355924648406880313355),(1513,454634856505781752285016908601761049657410),(1514,1121521666105114777),(1515,1414189110826254383),(1516,231455318769777),(1517,134156593627341),(1518,1121502421899804825),(1519,1540294300586934351),(1520,4280162596238945566790),(1521,8892393620597372199057),(1522,10551803352778528759833),(1523,130306826453197),(1524,8412701700842472407194),(1525,1085497268139303115),(1526,9187573055922724569288),(1527,75264598474123358187970760),(1528,869295894964723857),(1529,121510666248348),(1530,129206576603341),(1531,8670987639222433071242),(1532,1089992070801252557),(1533,1012721392766666868564733173774),(1534,132506990543021),(1535,1121523865061097589),(1536,7969894269181756645524),(1537,21269940092459379959954090940745121821),(1538,93696068076206599713513494),(1539,1117025764669882573),(1540,1288059732145463310),(1541,869296444452053046),(1542,1085496718115152076),(1543,932353985255563403),(1544,10551947470167238508575),(1545,10551947455322220896270),(1546,1094498968963555515),(1547,11745443879),(1548,86871888756769),(1549,1026941125658214554),(1550,1630433364417462314),(1551,13355929156955920621615),(1552,1012667294590698783961849856034),(1553,1089973925906169995),(1554,1950085030084952078),(1555,941365585442832528),(1556,98416425255046),(1557,1089970077414260850),(1558,106113677844625),(1559,96217066455174),(1560,111612175409286),(1561,576487143736950822),(1562,120407261962379),(1563,8855274904080005603375),(1564,13651113095329869160503),(1565,1878064824006098994),(1566,136347495292967),(1567,11437499272096421175334),(1568,29922832695026112912244742),(1569,1414224298956513335),(1570,2974055),(1571,65288783458239153595138196),(1572,9187564044325423358157),(1573,1090003058870067217),(1574,1099010815867715793),(1575,120410684514451),(1576,120410080534685),(1577,133055739748498),(1578,8966144560948097646746),(1579,8043496572600890507354),(1580,1053962167290454106),(1581,15637995654),(1582,14564253830),(1583,1121528814205796553),(1584,129207784546474),(1585,927828394320977935),(1586,183623811194894),(1587,4722722293080878473238),(1588,1085495067438088337),(1589,1540279456575709215),(1590,1121528814205788361),(1591,7600896314770914394139),(1592,8855274911783164182555),(1593,1504264403250921486),(1594,184175177547814),(1595,576519580135342127),(1596,7600923336362504347663),(1597,163425616307353245215308726278),(1598,8929021365024385925136),(1599,102258473951255),(1600,8412584591307564245127),(1601,837756402579759239),(1602,986376289995923603),(1603,8412526042313250930856),(1604,810742502202261534),(1605,864790096045736000),(1606,102815008759955),(1607,7084391984856363483200),(1608,101716571013289),(1609,121510666330258),(1610,16376365229),(1611,837765749569536138),(1612,136355616514221),(1613,11806492730053185888288),(1614,129207784300717),(1615,131955220938833),(1616,837755298839748666),(1617,85768148836406),(1618,132506923630768),(1619,12322906976431257542726),(1620,1053944578930204827),(1621,70729023469513376347193503),(1622,806231754809622662),(1623,8929066403773197533330),(1624,13825007670),(1625,101716638163113),(1626,71032730812578761746538634),(1627,91819959640199),(1628,1121502421899878560),(1629,96768768532615),(1630,8892141388779454971934),(1631,117112015798416),(1632,1085497268139139241),(1633,891425031574052343069222232136),(1634,1585329197416046624),(1635,12416573609),(1636,1657391190910009392),(1637,8892141388778314014750),(1638,3246996296128092782662),(1639,132506923532469),(1640,1121530463204868277),(1641,136904768684213),(1642,409871548636438553),(1643,35737819283481),(1644,16644243545),(1645,711652312129151006),(1646,986380138286637190),(1647,113259898937422),(1648,128653061865561),(1649,133051108442201),(1650,8892199937224012447774),(1651,9187347845151808798750),(1652,128104917229737),(1653,15637799081),(1654,1053962173465305226),(1655,131955220422710),(1656,918845935957803149),(1657,869293696008462390),(1658,65288783476248604570755208),(1659,927828388281180175),(1660,1540340481685938264),(1661,414375150545666077),(1662,75263159357832243644145800),(1663,716156463526002742),(1664,1396146674501730335),(1665,87421443252359),(1666,14564319433),(1667,183623743823889),(1668,120406858768467),(1669,10551830374376292982810),(1670,1612351895698735142),(1671,1058471271456170138),(1672,15637995687),(1673,927827294809628700),(1674,1612345846505332783),(1675,11812593703),(1676,132506923434160),(1677,224308023345251),(1678,16175112368),(1679,1053962173464789126),(1680,113810930229382),(1681,864776894657339417),(1682,869289297358077982),(1683,8892389113697733558444),(1684,6936831699963037726526991224619014),(1685,66196326490280453752537226),(1686,129207314800841),(1687,72544220132995625224077456),(1688,68915413334124902462079110),(1689,1026926829993599151),(1690,15772278923),(1691,1026941125456511115),(1692,12765628834200420999194),(1693,13355924648408021327914),(1694,869296994207989818),(1695,124806650757288),(1696,1026919682631073959),(1697,1121530462130864233),(1698,936862535504175239),(1699,1878064824006230066),(1700,8855148803289835233310),(1701,113260301443102),(1702,576504187979350030),(1703,810742502202212376),(1704,1053941280395296874),(1705,1026919682631098536),(1706,927840490828922958),(1707,113254932537383),(1708,11437247068317056942099),(1709,87421711687819),(1710,134703060787329),(1711,23878056036510077672480790),(1712,132506923212893),(1713,544971292731113504),(1714,9187406391946964574286),(1715,1085496716772778129),(1716,96768768680071),(1717,175929981149209),(1718,1058470171944280203),(1719,123617129618052973334986786),(1720,102815008792721),(1721,720663362091032723),(1722,1094495670428459155),(1723,1058466873409659027),(1724,87971601817739),(1725,120410483581067),(1726,117570471193471488694116358),(1727,4362534943),(1728,113813010833543),(1729,1414227051762114586),(1730,96768767647783),(1731,117570471175457090184601610),(1732,5829878276556489662598),(1733,18777373889420711876228171802628988962),(1734,4362469408),(1735,11878801440),(1736,1085492869354709168),(1737,1558295504352665629),(1738,112443752355270242096021554),(1739,576523978181894170),(1740,869291496448450713),(1741,4722722284834474115089),(1742,576510785451458589),(1743,9187577545777181294761),(1744,108816532174566936275124262),(1745,1085495067438227601),(1746,6288294709540321106910483858055195),(1747,14353179240691906969638),(1748,247607957310063223079140941863),(1749,9187582063122516156623),(1750,122406174417886809864421391),(1751,11142099159290017587238),(1752,71032804635591001771688075),(1753,1666395091227000882),(1754,134156593750109),(1755,114363102445643),(1756,576527280340860976),(1757,576519582752784426),(1758,576523981403275306),(1759,13356379571894910541866),(1760,1116978473857392668),(1761,11812519982),(1762,3288653839),(1763,96718788228417418722279441),(1764,1612342547970449455),(1765,960671696029278924051612762146),(1766,14955417426364607916704153666395979791),(1767,5756032695184325312527),(1768,136355548889177),(1769,1002758937318736161087940681743),(1770,981897978128842833),(1771,1121528812259319953),(1772,3394610777814538207261),(1773,10551893420373096783894),(1774,576522879072854048),(1775,4722780864067102048287),(1776,576510782230224921),(1777,4722884455655966957615),(1778,2028471244113508813980457727442973),(1779,1116971876787626000),(1780,96723215802819613362085920),(1781,9150296699674168655902),(1782,1085481872895901865),(1783,64640729236572871077548868048787881999),(1784,1693423836756484184),(1785,72846488436349784127045776),(1786,119852807479319),(1787,1360181098864492558),(1788,2398328961401165758495),(1789,576510785250131994),(1790,837719562094108699),(1791,65288783476248604570755222),(1792,4464621008333423632416),(1793,62126769430560),(1794,55616823422429918951276689),(1795,85771571175457),(1796,8376917443841174898425375559794722),(1797,1693419987324641335),(1798,196819158687782),(1799,16616688715104353277841031299877453839),(1800,1117005962520567865),(1801,9150395803062139101241),(1802,1012665177679264895597375979554),(1803,810742502202245148),(1804,183623743578126),(1805,133048557903905),(1806,4362469405),(1807,1080962878159519856),(1808,927847086824210465),(1809,13651108582384392953911),(1810,105557411708956),(1811,990912328102002771),(1812,2332724717515814161207132285911046),(1813,105563720744993),(1814,981890282352779328),(1815,856757874586225719177231212575),(1816,12765628834200420605963),(1817,7084391984856363483169),(1818,1026919682966642856),(1819,1049464069583937707),(1820,837755296490463263),(1821,13208386729564038422575),(1822,1053948423730757738),(1823,13208413754458659807279),(1824,15235293352),(1825,9150639005135377129515),(1826,132506386440369),(1827,8043618117555973234715),(1828,136352395231352),(1829,8855491099955487432747),(1830,7600896314764337471503),(1831,8855364976073895190575),(1832,1288061931101593622),(1833,896341737088643023978390618159),(1834,1080969473886650401),(1835,105563317084191),(1836,86871619674145),(1837,864785697730699328),(1838,981883686357368922),(1839,86871888822305),(1840,1117005967486820430),(1841,576522880616620064),(1842,9150566947541339070491),(1843,1116994972370542650),(1844,810742502202146832),(1845,6641602578040793268257),(1846,6862837345655286128655),(1847,1121502421430018193),(1848,86871620321313),(1849,614090800421796334048083902520),(1850,1080949682677350433),(1851,74962256181087485202907192),(1852,71032730817082911062605962),(1853,316949224269467303451868807200),(1854,34759975017691208860557334),(1855,1089984369185931345),(1856,576527280340926520),(1857,981886983817895994),(1858,86446239585456102966550550),(1859,7505387895088206826003398512558144),(1860,131951596798041),(1861,102264782659642),(1862,85772108242972),(1863,132506721845329),(1864,1540364119575298115),(1865,1067478468093370536),(1866,8633778846318163615771),(1867,10551803340134145040409),(1868,233651590258702),(1869,1116998823010697336),(1870,1414162721943052317),(1871,172634801659954),(1872,1116991675178483801),(1873,136351924822074),(1874,869290946692645017),(1875,1020120928945452853645913292879),(1876,1117012562409136157),(1877,34156102417216048789192733),(1878,1053944579131260967),(1879,981871590654828571),(1880,1585329197147217937),(1881,183626025787406),(1882,105563720712225),(1883,105563317993505),(1884,864793393237540897),(1885,842260551761551505),(1886,13355960682152842616874),(1887,68915413320603656676008073),(1888,86871888109601),(1889,927847086958428193),(1890,120410617389210),(1891,856725237389638869256136818714),(1892,132505043869767),(1893,7674750846159474008204),(1894,1117014218320576540),(1895,9150427321111833264248),(1896,203417369329699),(1897,1630433364417265706),(1898,114363102224523),(1899,1666395091227074610),(1900,73148646027673063037337638),(1901,132506923581613),(1902,1085496717980680366),(1903,70729060313450381449445510),(1904,132505984000176),(1905,113262583144512),(1906,12415672351),(1907,113809856487558),(1908,864793395453067420),(1909,83572547919905),(1910,105563586428961),(1911,125906967576609),(1912,1085487920612253835),(1913,16175112400),(1914,1089991520239968395),(1915,11437526296992653131823),(1916,8966171583096624423118),(1917,8855121781696299016225),(1918,1053962173263995015),(1919,1950129011758137376),(1920,8855279415932480438384),(1921,102816082387078),(1922,11812593837),(1923,1121530463204868153),(1924,1116998270905221177),(1925,579421832443497163427190292510),(1926,12765561280206010277919),(1927,1053947873034772511),(1928,981890282486972449),(1929,927847086018904097),(1930,981890281547448353),(1931,1053921484755968033),(1932,1053947876525031457),(1933,8892195431974982647824),(1934,79167991635984),(1935,1053947876122378273),(1936,8892393599154747941024),(1937,9187347845150869159969),(1938,70728027219216661935603818),(1939,837765199679455391),(1940,175926222970905),(1941,1121502421832769696),(1942,44131105699797614385815567),(1943,1080983771161509969),(1944,16926990787607296603275286),(1945,132506923376816),(1946,1080977170870444062),(1947,960678044181140015910979174434),(1948,11806492730053185962031),(1949,16107700353),(1950,136353267327054),(1951,1116991675178483841),(1952,9150639005139001679915),(1953,136354072633434),(1954,869280500258316316),(1955,11585266932798737309746),(1956,1080949679992610849),(1957,96723215838848410381058080),(1958,8855301930077360087073),(1959,1121502421430042769),(1960,62266763971516821129257002),(1961,73450877460084016599351430),(1962,1932106368723574816),(1963,842269349062525062),(1964,131948911910951),(1965,1116979577060073505),(1966,86865781112865),(1967,1121528814205796521),(1968,2842752),(1969,1121529361075282034),(1970,133053792919666),(1971,136905439060082),(1972,11812552750),(1973,157785422086166),(1974,188021991923734),(1975,75264044855604722401665196),(1976,10551893412126692392977),(1977,12987084338676909056032),(1978,1292577078822617102),(1979,10551803340134145040398),(1980,16617236416925606785221221818539524102),(1981,16174940333),(1982,1508776250087964704),(1983,1950129011758071840),(1984,599211341913680401271933157490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2633584f30f91 0x3e0e70d839711ad 0x3e1607f80fd0e31 0x2f7423587c91239) (w 0xe446154f87814a 0xb747c5c2e31f13 0x23fc02b85351f0e 0x1fdc7c28c35032e)) (q (w 0x20dc0d881b51032 0x386c46b819d1f06 0xd8c1ae8c2a80af 0x3e1e1cb88369f07) (w 0x3e1a7c6c46111e5 0x15c42a8f8f834a 0x235a02bce1b11ae 0x215270dce1b1f1e))) (q (q (w 0x15c0ce8e1b0332 0x386e4bf818c80af 0x28244ee8da90531 0x242c10d86bd165e) (w 0x54c1324f8f91ca 0x116200804484cb 0x2cc27c8c2a9125d 0x72c0ca4f938492)) (q (w 0x19bc0db8c029f2b 0xfe41f98ada9807 0x26e64dc851a87e7 0x2472495c2bb1255) (w 0x228256dc66b1ec6 0x2644664f6381d6 0x3e664fe851c9f2f 0x3e6e0ac80c5146d)))) (q (q (q (w 0x278663289e117bd 0x2df25b4c49f16d1 0x275a7cec48f091a 0x49c71249d785fe) (w 0x11ac22c4e25826e 0x3e8624f851c9f3f 0x215a445cf1b1115 0x158c48b4f1b83b2)) (q (w 0x3e9616a80129f47 0x171a3a4c7490a39 0x313c25840df81be 0x109e21f84269f4f) (w 0x8640128bb30805 0x1cbc1fe81889f53 0x1cac3a18b828e5f 0x34c25c1c6ed0dde))) (q (q (w 0x3dc2698c00b000e 0xa2a7bac0791eea 0x16623280a300b2 0x322a7d5c2db0145) (w 0x27f46c94fad8ce6 0x3ec61408fac9f5f 0x234c46b80611141 0x3ece33988cf1192)) (q (w 0x3dec1754fb58026 0x7ec0ff8fac9f6f 0xe2c7d64fb98402 0x10ac2324fbb870e) (w 0x354a7dfced51f7b 0x18b432d8233064e 0x9ee13d85f314de 0x9ec7df843f08c9))))) (q (q (q (q (w 0x2f6a7e0cf3b1f72 0x174c2fa8fc38c9e 0x9ea7e2cfbf1e76 0x3f047e28f3b1f72) (w 0xc690427b940a 0x3eea7e0c26d1a43 0x9aa7e2c5f70b36 0x29f433b4d219a42)) (q (w 0x348450c842b14fb 0x3cec241827d1f82 0x174c7de4a1984f6 0x286479d85f91daa) (w 0xd846a9427b84f6 0x37644e04a1986d2 0x286432d859b1f76 0x1d2c39f8b2b1012))) (q (q (w 0x235c202849f0a2e 0x15a431988a10b66 0x27d42978b9b1052 0x23442e4823f04fa) (w 0x29bc5fa83cc9f7b 0x23444668fbd0c5a 0x281433985c918da 0x3ec213dc27b1e76)) (q (w 0x17cc32d8233064e 0x2fd633988d28be7 0x20a417f812d1461 0x4c12486731142) (w 0x3d9c24f85630546 0x2e6c5fa89c30c66 0x275c4504a319f72 0x19924ebc67311ae)))) (q (q (q (w 0x18b47e289c11462 0xf3431685f304f6 0x28147dc84870906 0x24fc29a81608be7) (w 0x19cc41488a11012 0x3ecc4e08161871a 0x3eb464883690026 0x196c7b3833f064e)) (q (w 0x17cc2ea85ed0c66 0x11ac2ed827b0c6e 0x120c1e6862d1386 0x17ce5028fb9090e) (w 0x28142f985690ded 0x8cc2fd45f384f6 0x166458c42338b36 0x34642fc85fb0ba6))) (q (q (w 0x3dec1938fac9463 0x17cc648c2331633 0x19cc7294f67940a 0x3ef633988a09f67) (w 0x3eb2449c5ef1125 0x10fc7e2ca8b1ef6 0x166c58286f70856 0x31b42fa846514e6)) (q (w 0x28c47b386331126 0x9ee13d8a050be6 0x3cea2f9c2ff1185 0x78c610427b84f6) (w 0x169c2b8831b0f66 0x158c3048b330c1e 0x292c39f84e519c6 0x61c35586ad0f0a)))))) (q (q (q (q (q (w 0x1c8c4d98b930026 0x47c1be8b5f0546 0x27046638fb49843 0x12546104f67867e) (w 0x1362610ca8517d2 0x3760ac852301ba 0x306c3e384ab1715 0x3bd461082a501ba)) (q (w 0xda41168f67071a 0x196c1938fad043a 0x18cc31b85ed0be2 0x16f464a84b50bb6) (w 0x3ee41e383c316fa 0x281431689f517ea 0x196a06ec27b1e76 0x13a2610c59b0466))) (q (q (w 0x65c1e78ef59726 0x2e4c0c54fb588ce 0x3ed27e3c7231366 0x30042334fc983ba) (w 0x3ecc3c3873f1f92 0xa8c24a85230026 0xe642f78fc109b2 0x3eb432d83870652)) (q (w 0x3742328c211632 0x2df464a89f50b7a 0x18cc1e183c70c5a 0x9ec79d8fb9140a) (w 0x35741b0865a81bb 0x3eb41198c469633 0x3a1a119c5fb1632 0x1cf43c48a4b0ce6)))) (q (q (q (w 0x3e9c0ed8fb50e82 0x12c405f80c50466 0x107c5378527092a 0xf3463685d50b32) (w 0x3ee4319875f0832 0x3cec502827b01ba 0x224c19f89d683b7 0x5444e087231366)) (q (w 0x3eb2119c11f1512 0x8cc55081f503e2 0x17542fd81db0a46 0x10841e68c6d0b32) (w 0x3743af8a6f0832 0x3cec7dc8a050c66 0x198c63640dd84f6 0x3740edc9e5140a))) (q (q (w 0x37679d8fb904f6 0x372119cc911409 0x2a6c7b4427b9a0a 0x101453589c11f82) (w 0x224e20f8bf5023e 0x1c8c4d98b93030d 0x16f423385f11126 0x306c08f8ad10baa)) (q (w 0xf344f284c517aa 0x37413d84191f72 0x1c8c0c489b29127 0x311e3198f6493af) (w 0x1aac3c285a50ac6 0x107c2028bf51126 0x3ee41e68ad10b7a 0x281406e827b0832))))) (q (q (q (q (w 0x324615380129127 0x29ac4e0826d1536 0x274c4da4fb597ea 0xb47da87231366) (w 0xf3c5028bd518ba 0x175460d811f1126 0xf3456884c50b7a 0x3742758fb913ca)) (q (w 0x108420c840504f6 0x12c2449cf3b083e 0x2a1406484c517de 0x224c13d80dd13ca) (w 0x224e5028f3b1f72 0x4ec0f1801d0f41 0x17747488b330272 0x28bc1ba8bd70132))) (q (q (w 0x1e343c3868f0e7e 0x127c4e08fb30492 0x1e865fa8f650ac6 0x11ac06e84eb02c2) (w 0x58644989c31eca 0x17c40b08a7d0025 0x303431b8ad10b7a 0x29bc25a848317aa)) (q (w 0x3747dc8a0508ca 0x58679d8a050c66 0x28c42fa859b1f6d 0x26d644984830ba6) (w 0x10ac58285f10cc9 0x26d41e684cf1126 0x58413d88d11492 0x18cc3d049d381ba)))) (q (q (q (w 0x166c4e985f70b7a 0xe341cc839b0016 0x10ac31b88cd09d6 0x26d41e684b51126) (w 0x58413d88d1051a 0x65c42247a181ba 0x1e840ee882919aa 0xc7738b0508d6)) (q (w 0x26d45ea842b1012 0x234444988cd1e76 0xa3413d80dd02c2 0x3cea3d0ca050b46) (w 0x58406e841b181a 0x2c142c6842a8837 0x3740b08a491126 0x3cec468841b04f6))) (q (q (w 0x10ac0018c3081bb 0x224c79d80dd0906 0x234c3d0801302c2 0x19cc50288d10836) (w 0x23ec5eb8e9481bb 0x2a6c7d5801282c3 0x3bc4292828b080a 0xb6c150427b8b7a)) (q (w 0x9ec0098045004a 0x16f4293811f1536 0x138c1e7896c808b 0x9ee2758495098a) (w 0x1cfc13d80451621 0x3f0420285a50f0e 0x16f44e78bd508ca 0xe641c389c10ba6))))))) (q (q (q (q (q (q (w 0x2fd43198f650ac6 0x3f142ea8fad0b92 0x281406e8f3b1bae 0x1640138466808b) (w 0x136458284ab03ea 0x16642f783cd1462 0xe6419480450cb6 0x174c7d68d5d0466)) (q (w 0x3cec6eb8fc50baa 0x1164e780dd140a 0x8ce06e848b1e75 0x76e79d8fb903b5) (w 0x29cc21582670ded 0x11943198b05087e 0x3eb43318c6d070e 0x76c51882e105b6))) (q (q (w 0x3cec6eb8233008a 0x1192022ca0501ba 0x3762338c5d1dfa 0x76e02286731195) (w 0x2f7c2de8b650e81 0x8ce2b183d516aa 0x37a133c78f0b8d 0x1e9a06fc24d048a)) (q (w 0x28bc2888b330986 0x233a13dc5a50f0e 0x13ac11942a18ce6 0x270c62381db1e76) (w 0x163442c4233940a 0x3724224441b93ca 0x1e1c4ee8ac5131e 0xb540098fb30f1a)))) (q (q (q (w 0xdb40ed8f3b05ce 0xaa45fa8f650ac6 0xedc2518b488893 0x2d4c040801703be) (w 0x2b144c7829509c6 0x1e343c389dd0e7e 0x281431b82491f66 0xdb41508f3b0bb6)) (q (w 0xf545fa8f650ac6 0x6645c947a183b6 0x91434947a781c2 0x169c0ef82230efa) (w 0x1e242c0858716a6 0x1e9c273874112c2 0x3eb418b8b9903ba 0x3cec2ed86370892))) (q (q (w 0x2fd47b285630542 0x15140ed83d50a0e 0xf0c1e080451796 0xaa450287a10026) (w 0x16f42ea84eb07c2 0x18cc20d8a2318be 0x28140228bf50466 0x268a111cfb91e76)) (q (w 0x3cec50282230caa 0x8ce7af8fba8447 0x112679d8a050b92 0x8ce79d82331409) (w 0x13ac4e18b55188d 0x2d5a3d0c1db140a 0x2f2a3d3c26b00be 0x11431988598cc6))))) (q (q (q (q (w 0xf0c5028f3b0ba6 0x18a432e8bca9127 0x1e84449841a8c53 0x11245fa82330b7a) (w 0x281402282231382 0x2812111cfb91e76 0x19cc5da42338c66 0x1944332441b808a)) (q (w 0x3cec7dc89270be2 0x270a224c223140a 0x2c347ce8f6513c2 0x76c7dc8f3b140a) (w 0x1e845fa489388d6 0x224c2de848d181a 0x3cec2758fb9124e 0x13146068aeb0446))) (q (q (w 0x3cec02289df091a 0x1e867dc8223124e 0x275c5af8a2b1381 0x18243d583fd0d1e) (w 0x125408f861d0ac6 0x14945f4866517ea 0x111c6138fb90eea 0x32fc5f68f650922)) (q (w 0x224e5028f3b008a 0x92422d89d90b55 0x3b745fa85630816 0xa340ed8f3b1382) (w 0x2e9417a8fbc92db 0x169430581e10486 0x1c9c3c28a4b0b56 0x2fd42b1840b08b6)))) (q (q (q (w 0x187432c821d194a 0xe1c1c586651f5a 0x29cc44989c312da 0x2fb421684471eca) (w 0x11243d08cbf0922 0x3cec2ed8a05008a 0x3ee4493846b03b6 0x2d52224c22307f2)) (q (w 0x2fd40ed84eb0b7a 0x12346068aeb1386 0x18cc7b28045124e 0x3cec11189df098a) (w 0x277c5688a051f72 0x123679d8fb90446 0x3eb2224c4490836 0x281416782d510ea))) (q (q (w 0x31242fb46599e76 0x123424884470cb2 0x249c1fc84490026 0x281479d8fb90446) (w 0x3d8c4044223808a 0x123613a83748893 0xcf2248c4391e11 0x158c56f47a185fe)) (q (w 0x1162449c49f0b62 0x1f0e1ea849f0f86 0x28124b6c0f71ee9 0x37ca4dac49f188e) (w 0xe747bd82810bae 0x1143328a8b0c5a 0x149c53581450e76 0x26da4e9c0450a4a)))))) (q (q (q (q (q (w 0x3574668441b8836 0x106c00949d78446 0xaa479d82d50837 0x3ef4235848f1f62) (w 0xfee4eb8c5f07f6 0x3ee44e989e50b32 0x12544da8a051386 0x17c65749d99e76)) (q (w 0x251400949e18012 0x274c33189d89493 0x12544da8a051386 0x198c1fd49b59e76) (w 0x3ee44e989e50b32 0x16ca1fdca051e76 0xf0c25849d38ad2 0x10a40048a050c66))) (q (q (w 0x276602285c90ba6 0xc9c7d689e11ecd 0x27641e6862d0cb6 0x176c02285230852) (w 0x174c2ea86371f72 0x281411186330b92 0x2d7c774865a8853 0x88c1e689e50c5a)) (q (w 0x27666288fb9140a 0x18cc2e4804510b1 0x174c4ec83c3140a 0x1e92214c4290baa) (w 0x3ef44e083d505fe 0x3eb47b283870ac6 0x16242cc859b17de 0x17542e48bf50852)))) (q (q (q (w 0x3ee450289b51e76 0x27947e1442987f6 0x3ee4502859916fa 0xaa432c841a8f4b) (w 0x17d42fb846b13be 0x19943168fb91e76 0x3cec3d28fbd140a 0x14f47d3441b8852)) (q (w 0x28141fd86330836 0x1c3c1f48b5287f7 0x1ebc5aa83d50b62 0x1d3428e851704f6) (w 0x1e1c3c58ac50e5a 0x3cec2ed85630b4a 0x3d9420586370542 0x3f1213dca050c66))) (q (q (w 0x2d3c21e843f1ebe 0xa8650280450b66 0xf5414085fd17c1 0x1994545861d1f5a) (w 0xa845fa8563136a 0x281462385ff14e6 0x224a20dcf3b07f6 0x11ac214c6650c3a)) (q (w 0xa845fa89c30836 0x281462385ff14e6 0x270a20dcf3b07f6 0x29cc1508bf50852) (w 0xfec5028c470bfe 0x106c2cd8b7f1e76 0x177220dcf3b140a 0xf54447873f0aa6))))) (q (q (q (q (w 0x106c29785170e96 0x26d41508bf50816 0x311c2ff8a731386 0xa8679d83fb140a) (w 0x16f42e4827b17e9 0x3cec1fd89c30542 0x2b8c28e427b936a 0xaf434242a18b02)) (q (w 0x106e397845a87f7 0x1cfc28e818509d1 0x16c4393872913fa 0x1f9a214c40b07aa) (w 0x15a45a745538ce6 0x18cc3e18f648bfb 0x11142fe8bf50816 0x270c502804508d6))) (q (q (w 0x3d92222c52f1e76 0x16245fa863315ce 0x14bc22285fb1a32 0x3cec16d89c3140a) (w 0x127c2b182a0888b 0x270411981371eca 0xf547d6840b070e 0x16242cd85d517ea)) (q (w 0x3cec2fd85f91a32 0x8ce13d89b3140a 0x2fd4214849f188d 0x11ac4ef862d13ea) (w 0x154c16d84450466 0x270c04480790026 0x9ec79d8fb91366 0x32cc6434233940a)))) (q (q (q (w 0x18b47838d008543 0x3e744ef8b830bda 0x2a72214c0f708d6 0x166c5df8c87070e) (w 0xf5421485fb1a32 0x2a341528fbd040a 0x1e42a982db1f72 0x8cc4d980890026)) (q (w 0x3cec13d8223140a 0x277c2cc85fa8853 0xb6c214853d13ca 0x22403c80130aa6) (w 0x3cec1198fb91366 0x9a2119ca0504f6 0x275c7d642698f4e 0x16642fd82e105ce))) (q (q (w 0x3ee42a0853d079a 0x2c5a214cf3b140a 0x8d432d84030c52 0x268c02282eb1472) (w 0x14f41e685990bf6 0x3cec5028fb90a82 0x317a022c4290446 0x14f41e680450baa)) (q (w 0x3cec5028fb90a82 0xa9c3c28694808b 0x3ea42b18fc70d56 0x317c7d685bd1632) (w 0x10a402282d5059e 0x9ec4d18bf50bf6 0x16643198f650466 0x3ee42a0853d079a)))))))) (q (q (q (q (q (q (q (w 0x11650282231e76 0x26cc7de83d512d9 0x11ac247855304f6 0x3ee471583cd008a) (w 0x3cec2a085450a7a 0x2e0422f404584f6 0x1abc39f872b09d2 0x3ef460480f70d5a)) (q (w 0x26cc022823307aa 0xa46c4404584f6 0xe411e811d0236 0x46e2cd82e706d2) (w 0x46c11ec3991f59 0x1c8c715839b1d6a 0x3cec1118045033a 0x3ef2022ca0504f6))) (q (q (w 0x7dc0ec82331812 0x10a65028f3b04f6 0x268c4e1840b17e9 0x1cac632845f08d6) (w 0x8cc1ea84290d5e 0x281479d859b008a 0x38ac08d8eb48853 0x9ec79d82230e46)) (q (w 0x46e214819d140a 0x9ec715839b0479 0xf547b5411b8236 0x3ef460480f7093e) (w 0x46c11986331eca 0x1144e1827b1366 0x1d244c54045940a 0x313432d411b826e)))) (q (q (q (w 0x11602281da8447 0x22ea0edc49f0a31 0x3a12017c8c5005e 0x69c01786a7137e) (w 0x29040cd81d91726 0xf3c62d802b1802 0x8fc6a9838708ce 0x10ac1e686f709aa)) (q (w 0x10fc2978b9b1ef6 0x11943328405160a 0x166c32786570bde 0x15a43198ef30b32) (w 0x69e669802f9462 0x397407b849f09d1 0x3082119cc2b144e 0x1f3c39f82330cbe))) (q (q (w 0x119c1e785d50c66 0x8ce2ea804503b2 0x1f343c2892f1ca5 0xdfc0cb8013033a) (w 0x245818ae9062a 0x8cc232842b0006 0x16f42e98fbf034e 0xaa401789a30bea)) (q (w 0xbe31980451462 0x34360865d1841 0x83c4b141a79de6 0x8ce38c876510be) (w 0x1c1e6862d1841 0x4a11ecef31542 0x69c11e8c2f0466 0x119c23283cf0842))))) (q (q (q (q (w 0x17243ef8633008a 0x279455b41a7805e 0x16646684233879a 0x1f7c77981f50466) (w 0x8f60d3862f005e 0xca40158ac309b1 0x11941e689e508ce 0x69c317823d1542)) (q (w 0xbc6bd87df1de6 0x8f66368b7c834f 0x119c1e78c011de9 0x136424a87cf0e7e) (w 0x11400383270652 0x17543168c211de6 0x7d425584d884f7 0x9ec58044298652))) (q (q (w 0x1f7c11e83cd13ca 0x3b94645427b9de6 0x175432f8c210cb6 0x166466985d503b2) (w 0x8f42ea81a704f6 0xbe779802f0fbe 0x1c8c0d3c46b16cd 0x8f601780450916)) (q (w 0x11ac13dc04516cd 0x3a1459b88ba887f 0x14662bc8daa888b 0x322c27a83691011) (w 0xcfc0228d7f12a6 0x1c8c2358c9503b2 0x146411183270916 0x8f6017823d0a5e)))) (q (q (q (w 0x14bc0df82a91361 0x23444e787f11a3a 0x330432d4553808a 0x20f45b345ed8b36) (w 0x10a2f7c0451736 0x10fc0ce893f130e 0xe6419484870916 0x154c24385ef064e)) (q (w 0x19842f6846b0916 0x3bb45b340438cc6 0x122c02280430736 0x444529404388d6) (w 0xc773819b032e 0x19dc43e84688223 0x10ac13d819d0653 0x219c0df81a6887f))) (q (q (w 0x69e2458045001e 0x17b60ce8b0f127d 0x69c003836904f6 0x154c241843f0466) (w 0x1754111832708d6 0x122c24385190cca 0x146411181110086 0x44411141a78086)) (q (w 0x17c415041118a32 0xc9c32986650baa 0x27d213dc5190446 0x10e02181a70a32) (w 0x7c433b82330855 0x394c0ab8e86834f 0x1c145178785074a 0x1144a487cf0f9a)))))) (q (q (q (q (q (w 0x5dc0ee42338bda 0x10ac259832909b2 0xda40d380050466 0x5de33285bd067e) (w 0x322c00781bf0fa9 0x5dc022800d000e 0xc9c2ea8a6f0c66 0x27d41118665067e)) (q (w 0x44413d80130a32 0x11ac2a980430a5e 0x8f424184870916 0x10f45b0402f805e) (w 0x4b451540438b66 0x5de39d86648223 0x16647108bcf0cb5 0x23a40bb89e50a8a))) (q (q (w 0x183c30e8495093e 0x28bc47682ff0c16 0x22944a487050f9e 0x69e022802f1196) (w 0xcfc2358ab11101 0x1664710865b16ce 0x23b4022852f13ca 0x2122111c02f1196)) (q (w 0x1c2408f81571a16 0x28bc1c6882b0446 0x1a343e687850f9e 0x232c452804512f6) (w 0xbc47981a71172 0xe940d7880c8467 0x166c32d833f1aca 0xe2c1c68d551056)))) (q (q (q (w 0x2524382861d070e 0x69c45c80451196 0x2d9a13dc02f11e6 0xa86297865d16fe) (w 0x1cec2928beb15d5 0x8cc3278e210542 0x125424f88e9071a 0x168c022827b169a)) (q (w 0xbc47981a71172 0xbc31988f30ac6 0x109c2a28222834f 0x17242d9805f13ea) (w 0xbc0d388ef0dee 0xaa4789892e8447 0x166c7af8ca513be 0x18bc316827d1aaa))) (q (q (w 0x232c47686f70446 0x69c47785c9008a 0x1572017c569005e 0xf4c2c041a78a5e) (w 0x8ce70888ca8447 0x199c4408a25132d 0x1054366825084f7 0xa8612c82cc84a3)) (q (w 0x2c4a166c74309d1 0x138422f432981ee 0x220220ac72d031a 0x30ec3e644278572) (w 0x7840f285aa887f 0x154e044818c8a33 0x14740c6845709d1 0x17b624585f888af))))) (q (q (q (q (w 0x3dfa2f7cacf0ccd 0x1144bd45fd856e 0x195e06583148c53 0x109a32cc47f0ab9) (w 0x11cc2af44278ce2 0x1a5629a851a8cbb 0x3652366c6070a39 0x98437b47278ac6)) (q (w 0x1cbe1978da08e53 0x17ba3a4c72d12f5 0x283476345ef8816 0x22b424f8d388e97) (w 0x1c423c3c8a7114a 0x2c8405884b7009e 0x543a68dfb0f3e 0x2c4c4bd868d0312))) (q (q (w 0x2d9c57083e9024a 0x16842d684648f3f 0x16b62b485730ace 0x13400a82451489) (w 0x1a34589818906ea 0x1e963e689bd12f6 0x1e9e27684f10e35 0x8fc1be8a09113d)) (q (w 0x1d242d847c3823e 0x1c143db8af88b63 0x20f613e826c8fab 0x25d426080291851) (w 0x229c096851a90b3 0xf3c2348a77080a 0x227c4ea874709ce 0x223e02088ae90fb)))) (q (q (q (w 0x156c4a18893940e 0x13d45d1496d89ea 0x21f44524997900a 0x71c41280e1132e) (w 0x1d6c4ea838509ea 0x1f8c0e5880512da 0x251243ec19d039a 0x1984535494584be)) (q (w 0x265e3198b6b1a3e 0x1e2c4d688910ab5 0x29ac20285ab0a5e 0x67468f86770ac6) (w 0x8fc0cb8385008a 0x3144cb88b106fe 0x21644568c2910be 0x1e2e5c4819b128a))) (q (q (w 0xe144a2c38d03b9 0x1da24cbc197013a 0x22cc7a5870b135a 0x2284022846b033a) (w 0x157c4f480989363 0x18cc45889b389ea 0x20140ce80451362 0x26c6453846b0552)) (q (w 0x21f60e38ca310f9 0x297c53b88a71362 0xac65d8a5b132e 0x65c56080e101fe) (w 0x1f0a4cbc0030336 0xa41538997008a 0x26c60ab8d2a8f87 0x984640838f02c9))))))) (q (q (q (q (q (q (w 0x11a44d88b750f86 0xa40158cbb054e 0x265c00280031156 0xc0b781648f87) (w 0x1f0c0cc8997000a 0x29940d9416f92ea 0x1f8c1d780451142 0x5140e78825013a)) (q (w 0x8fc154889f02de 0x47c15382a512ea 0x5be3e18199132e 0xc0e3838502c9) (w 0x26e42ae49b1800a 0x10140ce811f0a6a 0x26c402288a708d6 0x50c4128a7708d2))) (q (q (w 0x5bc0168467132e 0x254a4dac7c30332 0x5940e1880509ea 0x11ac4d88045136a) (w 0x5bc016846714ee 0x6744cb80050006 0x2a2a0b7c7c30332 0x2a345138a9d050a)) (q (w 0x14840018a5f042e 0xb4234846716ea 0x5bc4cb800314be 0xb41be82a68f87) (w 0x5bc3e1815716ea 0x3f020b7c003132e 0x1e2c574828304ae 0x7dc10c425782de)))) (q (q (q (w 0x17c141c26d14be 0x5bc3c5825708d2 0x2ba212bc16f15d2 0x19bc44747c382de) (w 0x1da42ae88b3008a 0x14d40ce87470eb6 0x101433b4747914e 0x229c29a87470a36)) (q (w 0xc744128151023e 0x98c42f80c10332 0x11ac0b782570f86 0x21f402289528e8f) (w 0x343c43ec19d114e 0x1d1c0cd81971122 0x98c42f88ab08d6 0x1d1e0b782570f86))) (q (q (w 0x268a34ac12d0d29 0x1f8c23f88af18b6 0x27f434a88251772 0x2244273887d0e7a) (w 0x217c44f80e1031e 0x376243ec8a7079e 0x223e45388250a6a 0x4fc0cd887d032d)) (q (w 0x8fc3c5889f111e 0x119c0b7826310be 0x1d1c2328405039e 0x3dba0b7c2570f86) (w 0x11450383b11e0a 0xf5459142579156 0x1e2e2568a368e8f 0x22ba3e1c49f1ed9))))) (q (q (q (q (w 0x114337825705b2 0x22943e1874312f6 0x19bc449425782de 0x223e4a8887d808a) (w 0x157c2ad84751111 0x22260ce887d111e 0x20943f184751b39 0x13d440281c30392)) (q (w 0x21f40b788a51112 0x158c5e94889833a 0xb14562872d16a6 0x1df40d987cf12f6) (w 0x1d6c2ae85390d76 0x1f8c23a89490e0a 0x72c0e488251142 0x13cc40283d50386))) (q (q (w 0x22a427a84ed09e2 0x21f40b788a51146 0x254c0d9c889033a 0x229443e8475033a) (w 0x1724318477d82de 0x21647cd8bc6911f 0x21660ab89ef1846 0x5ac68c815504d9)) (q (w 0xaa4235819b151a 0x38744a980e1115e 0x209442c87471cc6 0x1f8c0e681c51142) (w 0x222445381b30efa 0x21f40b788a5033a 0x398c45741b38bfe 0x6c465d84f505b6)))) (q (q (q (w 0x33fc412885f100a 0x30d40cc8b0f0182 0x21f40b788a5032e 0x11d443e89528efb) (w 0x22940d9877d0fc6 0x2c3c412485982de 0x30d442f4889836a 0x201464289871123)) (q (w 0x1f8c444885909ea 0x95a3bec1b30efa 0x6cc3be88a716de 0x5bc3a388a48367) (w 0x22c431989e710fa 0x8143b742578366 0x228415285fb0faa 0x7240e682db100a))) (q (q (w 0x6643f188af033a 0x22cc235847508e6 0x22c41ea863313ce 0x3840d9816f114a) (w 0x6740cc416f84ae 0x3840b789530edf 0x22c431989e704ae 0x3cda0b7c87d0366)) (q (w 0xe9c1d282bd0582 0x95e55184e28367 0xb0610182110b0d 0x2e923bec1a30749) (w 0x1143e647d58866 0x139c6fa884a90b3 0xd2c45a48898bba 0x7c41764893918e)))))) (q (q (q (q (q (w 0x15c60442ed83e6 0x230a4a8c8b110aa 0x9924cbc8fd026e 0x198429342659716) (w 0x19d2309c6130cc3 0x175450e49b1809e 0xbfc59849b583ee 0x270615c82949373)) (q (w 0x1f5e3eb83510ff1 0x23824e1cc0d005d 0x275e1da83b90b4a 0x139c27484b7094d) (w 0x278611e891c93b3 0xf3401e83f90145 0x24541248c3287f3 0xac41834a05918a))) (q (q (w 0x1c14124898f0556 0x1af434789dd1292 0xdca183c39f008a 0x35f46e5498f830a) (w 0x290c4c78b1312fa 0xe7c02286bd0d1e 0x121c2848a6e931f 0x283620f8db08a13)) (q (w 0x240ac87d1146d 0xb7c1728c2a8fa3 0x3962a280e485bf 0x268a515c0370231) (w 0x462518cd19046e 0xda425880c5017e 0xf0c1e0803f17aa 0x2fe03b899e807f)))) (q (q (q (w 0x984151822b12e9 0x8ae275865a8233 0x45408b8401158d 0xda6044845e822f) (w 0x2a2200c0771435 0x3dac604499f83aa 0x158c59a4a1b81ee 0x299633788529473)) (q (w 0x23a44798ed711dd 0x2b8468484e494fb 0x1e9a54dc7cf0e7e 0x110c6784ab78d06) (w 0x18e03188fa8887 0x2162563c3c716ed 0x285e42a8a171a8e 0xec2567c2610b69))) (q (q (w 0x25fc4c54adf8396 0x2b9e0208f3c95c7 0x139a57cc2d70761 0x2c0e27a8b0181d6) (w 0x2c360cb80c10331 0xf0436d84830b59 0x2c460168b748b5b 0x119a58bc0031dcd)) (q (w 0x66258cc469087a 0x19bc4784b35839a 0x2d2633587f8966f 0x138a05fc125017d) (w 0x3b5c4664b55892a 0x235a5abc8d311ae 0x28e602288d31472 0xa8a5afc54117f1))))) (q (q (q (q (w 0x15046034b6186fa 0x1f2e27987ca96cb 0x2d525bfc4f30ab5 0x166c2fd4b8187aa) (w 0x2e662bb8e929707 0xba56dcadb0089 0x2b9c022402f8082 0x67e0cf8e9695cf)) (q (w 0x35ca5e7c6711935 0x19bc32c4be18386 0x1976337865c8cb3 0x1e2a21dc66f0875) (w 0x3bcc2d0478b8012 0x269e33789a68b43 0x270a364c1e10d91 0x7ec01f49c38082))) (q (q (w 0x2fa60d48de0807f 0x36e2338c6710d15 0xcac214468b8cd2 0x10a61db8f788657) (w 0xfe24b6c1bb12d9 0xedc71443f983f6 0x996004826497d7 0x37a1dec6730779)) (q (w 0x19b457f40df83c2 0xe7c02283a68cdb 0x3a025f6c705074f 0x11476c46698cd2) (w 0x2fd63378e6297df 0x1292600c0451ea1 0xd7400344a58cd6 0x2240094c0786c6)))) (q (q (q (w 0x184e309861a9843 0x28d2618c0ff0335 0xe1c69f4a35828a 0x29fc4204c3b8716) (w 0x311e07b8f6c94ff 0xb2635b86dd0591 0x283a13fc27f1439 0x1ade42b88531a96)) (q (w 0x1fd236ec6a71c8d 0x31d46324c4980f6 0x33ac6524c4d87aa 0x17e471b85f498a3) (w 0x10e63085cb0086 0x4dc45c45cb969e 0xa8a630c84911d2 0x11d45b3425984b2))) (q (q (w 0xc641844c6d8356 0x32067ad88d898eb 0x227a64dca7f10ad 0xd2c48d48939126) (w 0x1e7a651c8af11aa 0xd444a0479f8a6a 0x215c3fe88530fb6 0x25fc0c449419082)) (q (w 0x23d45fa891a995f 0x2bee57d81889967 0x8de2fc82370be9 0x3306429808911e1) (w 0x314e2948c530a59 0x16ea668c38f1831 0x16125ccc5b31732 0x1dcc5074cd3879e))))))))) (q (q (q (q (q (q (q (q (w 0x544433477388ba 0x29a44334cd582aa 0x2a3454e4cf19862 0x7740168467013a) (w 0x55c0a28cd514be 0x119452d8ac299ff 0x297c04e89449587 0x2b0c0cd8ac11976)) (q (w 0x297a4a2cc4f10ce 0x25140ab85231b02 0x7724a2cc4f10ce 0x32ec04e8ac19d8a) (w 0x66c0cb8cf114b6 0x28aa67fccff1a17 0x21a424986530176 0x13ac27988d9005e))) (q (q (w 0x11ac67f8d0312a6 0x11a42338b190a42 0x113c0228a5f005a 0x63c0ce814502ae) (w 0x24a454240bb9a16 0x2ee46880bb083e 0xac0c7ca7714bd 0x2ec0cc86538052)) (q (w 0x2a6a05dcd0b02ae 0x3840ce880909ea 0x33540cd819719e2 0x251205dc0450176) (w 0x66c678802b14ee 0x251605d8c4f10ce 0x7e617781f90739 0x29bc2d984a914e5)))) (q (q (q (w 0x325c04e81f90be2 0x11a401682a514be 0x55405d85231586 0x23440ab814519aa) (w 0x27469b8944813b 0x554329409d91a2 0x65c0cc815719aa 0x26ec1bb409d813a)) (q (w 0x2ee24f82ff0a3a 0x1f9c0ddc1bb12a5 0x13e433488d50916 0x235c31988d90922) (w 0x25d411f88b50176 0x3fc0148809054e 0x303c202846b10ce 0x2334022846908ce))) (q (q (w 0x65c08f8b0d013a 0x2ba20fcc1991142 0x7e4015886700b6 0x7e60cc8197161a) (w 0xbbe4ba814f0f75 0x32422f8c3d511e1 0x112a329c205041e 0x155a225c4cd124e)) (q (w 0x232a3ddc55b1e9a 0x230a468c8d508e6 0x3a94391494588e6 0xb545c149bb833a) (w 0x10c41da8bd29457 0x2bf25c1c4591587 0x26dc4784bd381ee 0x138c6358cb0992f))))) (q (q (q (q (w 0x24ba66ac4e31a96 0x9c43644cf18f72 0x1b261b9837100a2 0x39c213bc3e904ed) (w 0xe3471549bb9376 0x1d1a685c38519ff 0x34ae3fe8b9309f2 0x26da4b7c58b12dd)) (q (w 0x2dd269bc07b0576 0x29ec48b4d398006 0x236253dc8d3115a 0x185e02288d50c2e) (w 0x209a6a3c40b08b5 0x1a9c45d812715ae 0xb8c01e80a68d4f 0x1147b0874a807b))) (q (q (w 0x105634684148e97 0x1a3445286b30fc5 0x2b5e589897b01ee 0x2a526aec2491411) (w 0xd244664d65937a 0x37f44534d7b901e 0x214c0d188349b03 0x18a420a8f988347)) (q (w 0x1056044840b10b2 0x20926c4c2b90bd1 0x13c426b4dab86a2 0x161a6d8c55d10b6) (w 0x1fe26dcc3db0426 0x14d46ea4dcb837e 0x344e57089531a26 0x375641c81c50ff1)))) (q (q (q (w 0x19f26d5cdab0ff5 0xd041a388971b5e 0x91c04086d4912f 0x35660788d589b5f) (w 0x10be21784370b49 0x10de114821f0b05 0x26b432c81690135 0x2eba04dc47f0d36)) (q (w 0x5a640d88d9157e 0x2022021c7750085 0x230234dc7fb036e 0x158c4564abf8ac6) (w 0x1e474c86ae975f 0x34e26f0cf7108ea 0x34e61538ae9005a 0x22826f9c24912ed))) (q (q (w 0x2d946064dfd81ee 0x14141f983cc9c23 0x261c07e87e087e7 0x1416585819702d6) (w 0xbae68c8a3105d5 0x1f8602283d51a99 0x2282129c6cb04a5 0x102c3f046cb9436)) (q (w 0x2d3a3f0c8cd11a6 0xcea50dc5c9171a 0x35bc4b28b4f89be 0x25842c182030eda) (w 0x2e3635e86f10cce 0x38860ca813f10cd 0x2822714c58b1c75 0x2a426d4cb2f1b52)))))) (q (q (q (q (q (w 0x11d40dd4a91836e 0x1a143d986268377 0x320c29f89689c6f 0x391e1e18d0f0952) (w 0x127c729c1370a39 0x23dc5d8890a9cc7 0x11925d8c5710ad6 0x3b5c4284e8188d6)) (q (w 0x1dc4294e859096 0x1ee44404e878fea 0x3a460d688528f73 0x1392749c5fd0d79) (w 0x262446a4e958e86 0x29bc11b4e978fce 0x100a11bc1fb16ba 0x269a01bc3dd006e))) (q (q (w 0x30455a43dd8572 0x19ac71e4403818a 0xc78149a7808a 0xae413d8a0a9c7b) (w 0x9411782189d33 0x50409f8758804b 0xe3c1c9800c8433 0x2abe2358aae9d8f)) (q (w 0x7840f28d3b10ed 0x9fe13f82a29db3 0x299a1bdc37b0ab9 0xb447244ee59046) (w 0x65a772ca671dca 0x6744974ee7839a 0x47c41182a9032e 0x23640228a6710ae)))) (q (q (q (w 0x7942d348239dca 0x54c38c4ee583c2 0x22c41078c329dd3 0x3bd61ca8f829de3) (w 0x27b46818ee9032d 0xcfc6d4833a93db 0x36a635e86f10762 0x4dc45880570651)) (q (w 0xe14462885515b6 0x36747c34ee991fe 0x14d47c34efd88fe 0x15c020891d16fe) (w 0x36a2781c97b135a 0x65c070811f1f16 0x1fdc0e683950332 0x239478189191dfa))) (q (q (w 0x2314458889b1216 0x15c56d88ff070a 0xb7c1d84da99dd2 0x86c04d8f8e9dd3) (w 0xb7c17189190fee 0x20dc1c882a91856 0xe547c183970762 0x226c02b8adb1162)) (q (w 0x254c6718385118a 0x2b6c4bd8057089e 0x86e14380a48137 0xba45f8823916e5) (w 0xb7e6428718850f 0x2004143821b1855 0x11cc73f891905d2 0x26e227809b08d6))))) (q (q (q (q (w 0x1fdc40c8ce30375 0x2b6c04d81cd0396 0x39c0d48a1e8137 0x86e0448adb1162) (w 0x12f421883e513d5 0x2fd46398cc50a02 0x3ba2143c08908e6 0x24641c9838f1f06)) (q (w 0x35f441b81d1050e 0x26b407981891eee 0x25ec50f868d0e5a 0x22410d881900ae) (w 0x21fc56d809b10aa 0x2314458890b11ca 0x39e204dc89b070a 0xa1e539821b941a))) (q (q (w 0x26c4798385121a 0x92477845019b52 0x1c6648a8adb118a 0x1c4506ca4306e1) (w 0xacc15686d500ea 0x2b6c3e689bd0e32 0x924458890b11ca 0x226c28088c5122a)) (q (w 0x47c3434719870a 0x73456d81970f9a 0x3e1a343c9150492 0x39c56d8b13024a) (w 0x15c458868710aa 0x199c3c48dbe9cf3 0x47c6878e789b7f 0x39e602b890d030e)))) (q (q (q (w 0x231444d85010d0d 0x140638c87f7070a 0x2154073897f1cf1 0x1c643fb8adb0a02) (w 0xe1446288b11136 0x140604d88f31b52 0x25dc1548ef50761 0x245435e824913ba)) (q (w 0x24340ea8adb050e 0xe1446288b11136 0x20646d4809b11e6 0x38419e42878a02) (w 0x215452181cb0332 0x1b5403b807500e2 0x1bac15982ad0492 0x86c3e78a05122a))) (q (q (w 0x242c4728a73041e 0x2314458889b121a 0x36a404d88f3070a 0xa1c3fb85011032) (w 0x1d6279891c80e3 0x19a038cadb00e1 0x1bc44588349041e 0x235c022889b0d7a)) (q (w 0x1c6a033c81900e2 0x2b844a9853108e2 0x25ec4d68f7309fa 0x14bc5de8c728137) (w 0x11402b8ddc850f 0xace44d807111ae 0x4c458980b10a39 0x24ba280c97b0e9a))))))) (q (q (q (q (q (q (w 0x1c446b804500ae 0x20dc55488c48d0f 0x403e8bfb060e 0x73c39b8739122a) (w 0x239443f88ff094e 0x235c02b889b1216 0x2452000c49500e2 0x34642fc82911da6)) (q (w 0x12e400085110312 0x139c27180ef01ea 0x1d0c346889b129a 0x119420286670f12) (w 0x14bc1548467079e 0x1144bd89ad0ab6 0x2464245807100ae 0x2782000c6870566))) (q (q (w 0x4275807109e6 0x6159891902fa 0x226c044817d12a1 0x25ec00088f30d1a) (w 0x139a000c071008a 0x116a159c3d509e6 0x149c202852f1efa 0x69c29243078a5a)) (q (w 0x106c35484050eb6 0x69e183811f0312 0x235c02b80451d25 0x226c00087f700e2) (w 0x346414082ea8003 0xc1e15b868685d7 0x106e03888d71136 0x356c343cf851f01)))) (q (q (q (w 0x21540338d030392 0x367441b47198002 0x11420d87f70e32 0x106e235807100ae) (w 0x7246818c3505bd 0xb7e000885500ce 0x23fc16f83070fed 0x226c03888d70836)) (q (w 0x20dc08888c4860f 0x72438c868f13da 0x34643fb89150d7a 0x19c02282a9056e) (w 0x23fc183800110aa 0x226c02b8e031232 0x114497807111ae 0x603888d700ae))) (q (q (w 0x416f8e930fed 0x235c02b80451136 0x1914268400180e2 0x1a1a033c22907da) (w 0x1c60e189871af2 0xcea088c02912e9 0x19412842df86a2 0xdd428d82730092)) (q (w 0x1a8c4de89fd02da 0x19627c8b008093 0x11620b6cd9113e9 0x3bc22b42518a1e) (w 0x137c22e42738942 0x31f416c8c4a860f 0xc1a20dc00111ae 0x2b7a183cbf508e6))))) (q (q (q (q (w 0x17c5ba445785b2 0x17c67644d188d2 0x2822322c3df0cee 0xa8c0004687826e) (w 0x1c434388548d47 0x2314351823f19c6 0x14d441b8953071a 0x1c656d805716ce)) (q (w 0x15c56d807512a5 0x2d8401f852680eb 0x1a8c13e8fc11856 0x2fe44348b770c5e) (w 0x4486807519c6 0x15c5b3852f12a6 0x1c447f85db15b6 0x1d7c1e18ac68c5f))) (q (q (w 0x18bc4798619080a 0x199c395890d00ea 0x2b6c02b8b670a5e 0x18be03888ff0bb6) (w 0x18b44798973039d 0x1624218865b0c32 0x1fdc34285e50f4e 0xb1419f83410b8a)) (q (w 0x24bc57f82bf0586 0x243448588e510fe 0x199c39589490f32 0x247445885a309d6) (w 0x2d9c25e84f109e6 0x1a1e02b8adb12a6 0x72c41b8bd310a9 0xe145ee88c503a2)))) (q (q (q (w 0x1a1c46b46a380ae 0x13cc48e88b10d46 0x1c447f862f19c6 0x2b6c4a9897b0d1a) (w 0x193c4fa407180ae 0x254c279891d194a 0x2b6c02b8b670a5e 0x350a317c0711232)) (q (w 0x8143af85850c5a 0xa9454684051432 0xf5447f84590546 0x1d40178ce30b62) (w 0x1cac3e78ac5121a 0x14bc4a984eb0cce 0x246456d805716ce 0x18bc48a800100e2))) (q (q (w 0x18be0e88ea480e3 0x30ac2f485bd10e9 0xb6416582d11232 0x14bc4a487990002) (w 0xaa402b8adb16ce 0x235a03ac07500e2 0x1c41548075125e 0x24ba038cadb00ae)) (q (w 0x246202bc05715b6 0xf3c50740758bf6 0x23cc1528467040a 0x193e235800108e6) (w 0x11ac1e784511f19 0x119c4794451880a 0x1612343c46b08e6 0x16a422886a39a2e)))))) (q (q (q (q (q (w 0x16f448a82a3047e 0x2b1400085f91a32 0x2b6c33387890f9e 0x1146154807108d6) (w 0x246434383cf0d45 0x1f3c562800108a2 0x1146154807115b6 0x11442c485e300e9)) (q (w 0x15c154807108d6 0x39bc22180a280af 0x11945d981f7045e 0x1a1c47987f7054a) (w 0x10448c847308fe 0x1c420d846b0002 0x3e2203ac05711ae 0x235c20d85f90baa))) (q (q (w 0x2464038846b00ae 0x33ac03888f308e6 0x23cc23989190bf6 0x15c20d846b0002) (w 0x193c48c41f780e2 0xa9423385650bf6 0x2b6c3e78ac50002 0x247402b841b08d6)) (q (w 0x60fb807100ea 0x17ec1528d1108cd 0x1c639c89d880af 0x1d61e085d30b41) (w 0xe7c022863d15fd 0x8be096882883ef 0x14a420dc40515d9 0x47c7628545092a)))) (q (q (q (w 0xbec24e860e88a3 0x1e3c3c886750dca 0x89c2ef85c7174a 0xf9c027801904f2) (w 0x2774686829b1866 0x292c33389610d7a 0x158c6dd84330f9a 0x12763a48ca685f7)) (q (w 0xdc22b2c7b11665 0x1a3c61f85d39b0a 0x7a2327c2ff0de2 0x1162343c141027e) (w 0x13a42788555080e 0x1d0c39683d50e8e 0x14cc4f5455592f6 0x9442ab46a38a62))) (q (q (w 0x102c160840684a3 0x27ac35f8def08be 0x944238846d0aa2 0x199c3a689ad12c2) (w 0xf5424b849f0c52 0x38400885548583 0x65c09f81990f46 0x19cc40887ff1af2)) (q (w 0x67472c839f0d36 0x14cc23685568aa3 0x1afe0ce81968aab 0x121458c806b15e5) (w 0x1216319800080d7 0xf4c5e086331035 0x168c000854f09ce 0x205c25a8fa10a36))))) (q (q (q (q (w 0x122c4b984050856 0x1ac52d846908d6 0x67440988111016 0x1e8c01580e10a1a) (w 0x2ee40cc811f027e 0x1e643a1874d1ab6 0x1544406894912f6 0x39641cf869b0ce6)) (q (w 0x2c3a035c19d1dd6 0xe7c34d8e59033a 0x205a035c06b101e 0x19ac337881b0082) (w 0x26e456e843e8aa3 0xe5c404467385fe 0x1e4452469b80d6 0x1e447a46e58fc6))) (q (q (w 0x282c42b40798ff2 0x1cde33788ae8e33 0x1d2642b81ab0ff1 0x22ba3c8c66f11f9) (w 0x157a3d1c81701d6 0x1f642ad47f78cd6 0x494736480b9312 0x287c6e78b13143e)) (q (w 0x1043378e4a9027 0xa6240cc0131e82 0x1bac1038d01044a 0x81e35789cb0d5a) (w 0x112357c66f134d 0x325a40cc28d1032 0x113c45787f500f6 0x21560208044906f)))) (q (q (q (w 0x206443ac3850089 0x15462a880449033 0xcf243fc40508d1 0x13842c347018e02) (w 0x1b4452585630c1e 0x1b4c375833d158a 0x318a368c20f12ee 0x68405f46d388ce)) (q (w 0x161462285a8817f 0x385c05f87f08343 0xba4672800d0d32 0x2fe02282a905ca) (w 0x28c26c8c5d0da5 0x198c32f828b1042 0x17ec2fc859d0476 0x32c05e80bf03f6))) (q (q (w 0xc4479f80050012 0xe141cb83950082 0x28e1928819008a 0x1dc573848b1691) (w 0x1040518a010112 0x19ac46340a3808a 0xdc42e786fe817f 0x381226cc2f11032)) (q (w 0x67472f8c1906c6 0x30c05e80bf09b2 0xc4479f8a071402 0xe141cb83950082) (w 0x28e0518325008a 0x28841c286330625 0x1c0205ec325008a 0xdc437d86eb041e)))))))) (q (q (q (q (q (q (w 0xc4450380bf018e 0x11417883850082 0x28e40c80bd0146 0x302205ec3911e7d) (w 0x1a3402283971832 0x2064107829b0dae 0x28045a48077140e 0x3062061c0450082)) (q (w 0xe4402240c7872e 0x1141cb805889b3 0x175426c8f3f0476 0xba46d185ed0916) (w 0x2b9c02280410186 0x10141e781a080b3 0x16f4107846508ce 0x20642fd85f90b12))) (q (q (w 0x2b9c0208a070d5e 0xdc2061c04505ca 0x68617f8d0d14ae 0x1bf42fb87891839) (w 0xbfc0d083710b12 0x68602282e50ac6 0x240441c8faf0e79 0x12a4075839709ca)) (q (w 0x18ac5b58cd9092a 0x281c35781a10002 0x68602280410aa2 0x30f40d08385017d) (w 0x120c24383cd0cd6 0x20641728d990186 0x273c0208ae70146 0x392202cc04500b2)))) (q (q (q (w 0x19ac02c80450082 0x1141ca80bc80b3 0x30e2ff8634817b 0x68602280410179) (w 0x2daa11dc5891b45 0x17e453784d3098e 0xb940fd80410cc6 0x2b9c02c81a1008a)) (q (w 0x1cb463240598146 0x2d2403d829b0dae 0x281c107846b13be 0x7340448a008343) (w 0x6841d88cbf189a 0x17e42c4823908d6 0xb940fd844f15e2 0x206402c8a07041e))) (q (q (w 0x3d0a241c0450082 0x1e1430d8a990952 0x345441087710c56 0x281c2fd85890b3a) (w 0x11417281fb0082 0x33342058f42898f 0x186c66c84950952 0x68465f862b0ec6)) (q (w 0x20641ea84c708d6 0x113c02280410146 0x16f40fd86af00b2 0xe1405f85670906) (w 0x169a02cc0450082 0x1bf4051c7890ac6 0xe1405f82ff06e2 0x40228041140e))))) (q (q (q (q (w 0x206424185bd00b2 0x11402080bd0d5e 0x68633788c280b3 0x1212241c66f1069) (w 0x19bc70f44c78c0e 0x3c7415d8f5889b3 0x16440c829b052e 0x173e3378e868b3b)) (q (w 0x11416e82e309b1 0x32e41ca84d88c0f 0xbfc3684635808a 0x1b4e02c87368da3) (w 0x169c15683430fa9 0x158c36880610b56 0x21ec48388e30fea 0x1abc31b80591032))) (q (q (w 0x3662030c66f043a 0x167436885cf0552 0x1abc02c8819008a 0x272c3c480610aa2) (w 0x136417f83710dfa 0x206431980010342 0xe141c8839500b2 0x1542030c6d3008a)) (q (w 0x1bfc3468be50ec6 0x453282ff06e2 0x181c1b2863317e2 0x20640d084d90906) (w 0xe141c8839500b2 0x1843698045072e 0xdca02cc0591442 0xd7c26c406185f2)))) (q (q (q (w 0x23c2156c04506ca 0x167664f866f106e 0x364a2e7c3950089 0x127c54a86ff0e9a) (w 0xe5c241812d0e6e 0x1e4402283850342 0x120a368c48510aa 0xe140d08afd072e)) (q (w 0x215439b8a6501ee 0x181c60c46d3808a 0x6741d883970722 0xcf4377868d0da6) (w 0x173c1568a6501ee 0x684319800105fe 0x11442a8737070a 0x7ec10d859c8da7))) (q (q (w 0xe4415484d90c0e 0xe1402c828d0762 0x21542e782ad008a 0x16763198a730da2) (w 0x2c0c484821b0be1 0x1b4402c828d0cde 0xcf4377874314e6 0x16740e5855101d6)) (q (w 0x18cc00082ff0da6 0x1cdc10783850342 0x3b722cec04510aa 0x1641468045070a) (w 0x20e22e7c59d1442 0x19ae2ce86078cd6 0x4b41ba8b150a35 0x15cc2978d911e86)))))) (q (q (q (q (w 0x1a3c1728875017e 0x160c3bb874d0ef2 0x17247208af10b12 0x281c1078a2100b2) (w 0xe5c33585cf0ac2 0x16da335c0450b3a 0x2b9c613807b1bee 0x18ac4ef8a6f1692)) (q (w 0x1de44ee866b13ea 0x2bc479985890b06 0x172472082e51462 0x281c1078a2100b2) (w 0x15cc2b080450b3a 0xab202cc5cf14e6 0x3764241459d8082 0xe5c20287910342))) (q (q (w 0x10411f852f070a 0x198c4e945cf808a 0xdc437c84588cd7 0x327c59b82ff07aa) (w 0x107c00087370342 0x19ac20285cf0c66 0x8fc02283850082 0x3cfc6288a208b9f)) (q (w 0x4c0228391072a 0x173e2e7866b80b2 0x15a411885f71441 0xe5414f85b51a7e) (w 0x16400986630722 0x1dfc5324231808a 0x19ac02081a10906 0x173c5f881d50aa2)))) (q (q (q (w 0xe5c1d68231047e 0x1672118c045070a 0x11411883b1072a 0xa7c6638f3e853f) (w 0x16400982310762 0x8c60228391072a 0x154214fc6110001 0xeb60228a651b32)) (q (w 0x6822cec0f701d6 0x8141c2859d13e6 0x4151823f054a 0x8c44e78c870c66) (w 0x19ac0208391072a 0x1cdc02c8013008a 0x8c6022866b0082 0x167616c82d109b1))) (w 0xe5402c80130462 0x4a118c0450722 0xe441ca80590b3a 0x59d808a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425454),(13,13097638680886774136866),(16,130868802688602808906743815),(18,1368201),(23,136905372663886),(24,3394610777814538207258),(26,55616823422433217888854151),(27,70125667467950870095929479),(30,64080743203950447631270033),(31,9187568535829147361433),(32,16712081601),(33,72846451628441024945823924),(34,1572993),(36,567608602161276519391558844322060475514897),(43,1085481873298555055),(44,1056815),(48,1414193508872790042),(49,111834272372428192889913394),(50,1540297597712261145),(51,277330306792439746886575341625),(53,83567246057496),(56,123323051687098433394622482),(58,136355616784589),(60,9150512881256066441231),(70,1582191371073917348503010435743750),(76,1540294300586934294),(77,1010197761372856658194415747097),(78,8080606254972510920768),(79,53199082463666751790989448),(80,62871669612204502599942280),(81,1914093070799691818),(92,534854176828936409132123234440),(93,34759974954640815620964378),(94,16644374657),(95,136351925149754),(97,2031731),(99,106113476460577),(100,120960977551507),(102,4746623651378161906593047882711087),(103,123615100178952994481725446),(105,1012654900665982928595003260938),(109,119310971953353),(110,8634058130525808877772),(111,2271899778879121177442568313651206),(114,120410080764061),(128,10604445847),(130,1117025214578155693),(136,1058448728514551943),(139,564567458592767445992035500180),(140,129205167055017),(141,27506087995559712257204238),(144,7121271961655010533406),(158,1825580289944514897476308764278790),(165,7084391984306607669281),(176,6369256037377223101650376545656859),(177,125903880405126),(180,11807033205445018714167),(181,132502896590993),(182,9003096604688376357040),(183,11745353782),(184,121508115734677),(185,6493974576208207290504),(187,9003096596441435095246),(189,8154433759264942268552),(199,66196326467762455615684746),(200,716157013416132753),(207,1288061931101593625),(208,131953878638650),(209,8855148809891133005857),(211,542281210535253142710180372494),(217,7870367246532081557997139387482129),(221,576509136116850705),(231,129207314809039),(235,13893189771),(236,1121528809910419486),(237,1558308699163549722),(243,91819019944070),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(251,544999883389018144),(252,71032029719193326229643328),(257,194621209395299),(259,10588678822130062974990),(260,247607957051772773401360482314),(261,1612355193629237289),(262,4828285576670432177931104467669742351640838158),(266,10846928735012546469894),(268,9150301219222755262584),(269,71032804635591001771557038),(272,103375628089504463544025158),(273,196819561496649),(277,1121530463204606041),(279,7084252335878412132379),(280,1925249),(281,1117005970171084857),(283,8966203117090108989609),(285,1085481322602963049),(286,9187564034978701901982),(295,10994520702001000833034),(296,7140235163120614554705016107163718),(297,14905446625006609326090),(299,56826525286097205055880275287808753670),(300,129204428857517),(302,129207784399021),(306,1090000314990583947),(307,1747458235386396716),(308,8929278094396429271211),(309,1053937981860438154),(310,1053944578930204810),(313,856757880895007682185375465491),(315,3166841946426044148030950625025317933238427674),(317,316949224232465717916732882976),(319,9150670524838902603944),(321,8633913992245505245318),(322,130307833077937),(323,100953386305342292135370766),(325,130302598029450),(334,788223404620783751),(335,16443531378),(336,129204361732241),(342,1121528261027135617),(345,188024609169430),(352,3724485806282085744227110537220160425969336353),(355,2271877479334687806636249575604240),(356,2271877482961575959455378239143952),(358,235850747658262),(367,11437526291493953937430),(373,8892389103802531561616),(374,72542633523834856305410182),(375,71031734548770148672823434),(381,174243681727007497651125164108248529551394),(386,1338782651207984607975840436797446),(387,12322933991428730314766),(388,282270278373146871828672757766),(391,1094477525197996179),(392,12483715218),(393,133053390684339),(394,133052988022930),(398,716158662817660982),(401,15385107005820423782420),(404,576490991020924954),(405,66499000725603519040667782),(406,1080969473349263407),(412,11437499272096421175318),(425,11806492703664101392409),(436,12322780866295170981919),(445,38689795660253736099774496),(467,175926222913568),(469,1053944571010342955),(470,8855229881832391819288),(478,4464621020978478514208),(479,4362534944),(482,66526628151328),(488,576504187911929878),(491,12619077197076688879623),(494,34155991723241357808361504),(503,1504253408134668358),(504,1026941125456904346),(505,8670996655769617293516),(508,65592048052411977927106700),(509,1012665177679242374300435759121),(510,3547423),(511,132506923507913),(512,14508844000472858901004305),(513,1058466322848080019),(515,247615513981987629636415406086),(516,136355617005785),(521,12175256455500821782538),(522,58032387354604974184325146),(523,465561775549407413167643572490744522620959),(525,7505387883296789250697935456788507),(530,1062978719373934731),(531,508942495779250208),(532,2028471242300489109506482273075206),(535,1630361895557537869),(539,196819158507561),(540,136349642924089),(541,1855545174051389472),(543,576524531696025650),(545,111611974221965),(546,86446239720617418101612566),(548,105563317338135),(549,8892375604000712237256),(550,1819518574713471015),(552,7505387888134042091692389652979739),(555,8892199939422901493913),(567,108505815185859775874834502),(577,131951865372700),(578,2039922),(582,1414190210337841178),(584,136352327991353),(589,13960339531),(590,4722848418062922276934),(594,2454456318477390853811404921888797),(595,12470512453668838203410),(608,1058448728716075162),(611,136895842115635),(616,1053962173465280683),(619,15052993575241854238749),(620,1080962878159519873),(638,15052993573043099418649),(640,4722776351119813894163),(641,871584748658467005222938705952),(642,8892118861434395500689),(644,8892389114799460065487),(652,199018785882147),(671,1026942225773822109),(673,1085473625417654417),(680,10201604120),(681,10551893420373029634070),(682,12987084338677513052237),(684,8043483057952845250653),(690,122115158912187275493933138),(691,1917155),(692,2040035),(710,9187564037178396377293),(712,183632065863759),(714,720663362091008147),(715,13282196226605859799080),(718,1450113),(720,1117025214578426056),(726,132506923425997),(727,130305953980587),(728,576519582283071567),(732,1062978719843696715),(738,32947139713123221101887532),(739,1639371844329504812),(741,72846451628441025751138484),(742,1117025214511046829),(745,11585348008035242885159),(747,1121528812594897041),(748,1080994218401956012),(750,1540294300586934342),(758,1085497266461343889),(759,4722852930459380867114),(760,131955220676679),(761,8855274888140710928435),(766,15975456864322057404433),(771,136349911883804),(777,8966135553749245378714),(779,111230326070575913064988720),(780,183626025787466),(786,1675403390463148084),(787,1675405039931916340),(788,3506368),(791,869290946692620441),(792,1117025764334338260),(794,9187559511585784594561),(797,111830102944390724457275474),(802,8634058125027646464134),(807,130872714015390714592428087),(809,11408957479),(811,133055068405939),(812,1585329197415661585),(814,1585329197147611168),(816,134704872964250),(819,3473536),(820,66528037503032),(822,66524816015392),(824,34155991687204313848217632),(825,544759810697080185555228483626),(826,14351864145614343323654),(827,13893189766),(828,14499438098204019736582),(829,14647012050793696149510),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,770202957992124550),(836,231454177542182),(837,66528037437488),(838,3514655),(839,3547451),(840,227053110968362),(841,14499591230488700059682),(842,1558295503815794717),(844,837768498281513018),(845,86321863598104),(846,3186967),(847,3514649),(848,14206428078128464511811598),(849,14315123812294747291714),(850,3514653),(851,8043618172539943247899),(852,3383583),(855,15704531050),(856,102815075917963),(857,10551893412126692425745),(859,108208011521547041943896094),(860,14794739135668052885538),(861,14499591248083033849922),(862,3539072),(863,10671570977),(864,120960977199251),(866,8296332496021207130562548075782162),(867,3186987),(868,6368939089060275454118814315561000),(869,58031464922817449188122638),(870,104576326593708772664172570),(871,38688024520596339288227872),(874,576490992027648014),(876,4868253717377538828800217758162982),(877,1085496717980852429),(878,8043618171432042995739),(879,11437526296992653131814),(880,62476312249936261170533370821792563266),(881,96718529974000387191210001),(882,927820691699654671),(883,1445686270402805791),(885,3449143),(888,3547447),(891,132506923581610),(897,80273610948675),(900,916185044975410292786373419106),(902,3547457),(903,3285353),(904,2028448957264014187361744988487686),(905,3318109),(906,14942313105852063088706),(907,711649014735487006),(908,9150296677684942733342),(909,15052993570294320398402),(910,1080944184179867760),(911,8412701696994047139994),(913,105563720646689),(914,96718234826095207838384153),(915,112443752355270242700001330),(916,1085496717980688559),(917,3481935),(918,3514703),(919,7302553858654636785393327671762984),(922,3187027),(925,8892398117600668303566),(927,3449175),(929,3514711),(931,70374650404886),(932,1116979578671136801),(933,73148646144809542489735194),(934,3514715),(935,68916815309192502525001821),(936,247616118703174372530829410332),(938,702641815480746012),(940,1116972981198831736),(943,1089992070801293514),(945,106114214731921),(946,1053922586415644778),(948,193524852006992),(949,931043344366741608341088960596),(951,10671538209),(953,36574175367834596490395662),(954,1085496717980950733),(958,11806492703664302710813),(962,3416427),(963,104580717454789895864631322),(964,3481963),(965,8966171582545995710611),(968,131956026122330),(971,5756041755717075517473),(974,2176968032516785356826),(975,2596396044780768522501843235102749),(976,11437499272096353927190),(977,131951596797975),(978,1427393350175690775158579862549573200995631122),(979,1837523629521862722),(986,102810579066934),(988,72541969292404120854396960),(989,871582330290318933102212874319),(993,1540294300586860566),(994,132505983885488),(995,8633918497494601515146),(996,8120926288),(997,206716307144817),(998,3408000),(999,3440768),(1000,8634062628076712738963),(1001,576523980329648207),(1003,9150269686871960772624),(1004,981870490338172944),(1007,120410483581133),(1008,8634058116773255315470),(1019,1585333595194130464),(1024,106115020226720),(1025,106114617491601),(1029,871575679870109450539054596128),(1033,460560848034365212621613031446),(1040,9150670553428688240840),(1041,74962034730069009176444955),(1054,128655344099466),(1055,8634058098081557733406),(1068,3408064),(1069,1585315452715278367),(1071,80273610948662),(1073,837749804301860922),(1075,864771402066083904),(1076,1099010266179010764),(1078,927821796849270862),(1080,981864992377716826),(1084,1012721392766666868564733050890),(1086,1056822),(1087,13893156939),(1088,576496490189815840),(1090,596758433233301074223644999712),(1092,12618554818005236908102),(1093,8892195431967533416464),(1095,9150675064176684794068),(1096,8080394567646136287286),(1097,1116998273186873401),(1098,123615100291544634567647238),(1099,64473683330876377718920003313610309666),(1100,122407096840658888262115334),(1102,1639371844329545772),(1128,1080977173152145472),(1160,1116991675178483832),(1167,1639370194860736556),(1168,11275575354),(1169,12507189738243388162054),(1170,24025825315),(1171,125359158403281),(1172,13893189833),(1173,11142342353119804121105),(1174,2629919),(1175,70373106647072),(1176,1117024659184681049),(1177,10551947470165694996502),(1178,708176663915671796788658446358),(1179,129206509478033),(1180,2941215),(1181,316932297167877614730114940942),(1182,3449209),(1183,85772108693537),(1184,9150666011342126841886),(1185,1585329197147168785),(1186,1080966170586767418),(1187,2892063),(1188,3383424),(1189,3088695),(1190,576509135513116703),(1191,576527280542253112),(1193,70374650413088),(1194,38690090808156715758321702),(1195,2629947),(1196,2892091),(1197,1080950781651853342),(1198,720663361889706131),(1199,594245071879327059109264850984),(1200,3481959),(1201,576523981403242534),(1202,576527279736946744),(1203,66528239034456),(1204,1058466873409683663),(1205,1026940026280878283),(1206,12987377073200765804561),(1207,38690090848684714962059278),(1208,576522881690370096),(1209,1026937277300465809),(1210,129205167055014),(1211,1360117327257264170),(1212,1080983767806247005),(1213,3506304),(1214,576491542320398358),(1215,2351232),(1216,22951780374),(1217,122105197422654854925770786),(1218,13960339527),(1219,87971601784967),(1220,1585329197147226129),(1221,10551947470165694996494),(1222,10551947473466041819150),(1223,9135121246392914320891094153031535434934031302662),(1224,70376865005600),(1225,9150666026730457088032),(1226,4722911482202137485337),(1227,8855419042361449373723),(1228,124523824041323385426673696),(1229,1094477525801844870),(1230,262466865186225991416331493382),(1231,62871263855890825760309384),(1232,1288059732078305294),(1233,132506923630800),(1234,132506923581642),(1236,10536615994),(1237,86871955210270),(1238,3514721),(1239,2892097),(1240,117570803266390011985125382),(1241,38689869388676635490983958),(1242,136355616522413),(1243,2951834866403881902094),(1244,4722884429266077171738),(1245,788222854126764065),(1246,3416379),(1247,157783878352922),(1248,11142342363015744405542),(1249,9187564045425471750222),(1250,6862904954082770862138),(1251,120410416455834),(1252,12765628834750780792858),(1253,3481903),(1254,195611453197918226425913270294),(1255,1876188),(1256,2810143),(1258,3383639),(1259,199027308986435),(1260,103375628089504462335557650),(1261,576490992094797838),(1262,3547439),(1263,1085492868750647441),(1265,8412584591307429970059),(1266,125359158419656),(1267,16643727414),(1268,2892119),(1269,14315123807345938333762),(1271,120409073901718),(1272,842260551895662682),(1273,4243016879570600378390),(1274,134156593750236),(1275,2176963526167573512214),(1276,3383631),(1277,2892111),(1278,3416411),(1279,62871780468273592371134490),(1280,136350046101534),(1281,2744607),(1284,70372703944730),(1285,66526359715872),(1286,52174227238944232049366363492227039238),(1287,1612355194635993126),(1288,108207716004299957996929054),(1289,102816485294234),(1290,1053929181941620766),(1291,73148646027689558798647326),(1292,9187505471138766872729),(1293,8892389113700082729166),(1294,1117025214578163880),(1295,576478346570022926),(1296,16644964481),(1297,132505715417264),(1298,3481969),(1299,98967590600758),(1300,8633913992795529773194),(1301,1121528812326477993),(1302,96718788228417968880746513),(1303,3449203),(1304,132506923434153),(1305,132502963200105),(1306,986375740105891990),(1307,8634062630277010899082),(1308,8929278079549129097266),(1309,119852807610407),(1310,1085473625149415478),(1311,13893156945),(1312,981886983818403975),(1313,2028404386284037923462673126735878),(1314,2028404384168011861222355525255174),(1315,2170465435547780508135207559380998),(1316,11409743918),(1317,3416435),(1318,11142315338119445266446),(1319,7674638261117061898385),(1320,9150639008432972570679),(1321,10201784459),(1322,87421510426771),(1324,87421510418571),(1325,114363102060679),(1326,4722911475602852986905),(1327,1053944579131490442),(1328,2028466290842674116885172300431366),(1329,1116976274834137143),(1331,9150639005139001606187),(1332,120407194804371),(1333,990912328639144095),(1334,765698801762885662),(1335,1085492868750647503),(1336,1612342547366469679),(1337,1982691),(1338,129207784136843),(1339,129207314800838),(1340,8892393606303452627088),(1341,792356587177400470944654688288),(1342,111834567592447047480492082),(1343,864777997994369054),(1344,13651108582383788974135),(1345,6862972516324592582815),(1346,1026941125658230984),(1347,8634062628074900676755),(1348,990912328639144083),(1349,15839494325),(1350,1433773),(1351,11745444009),(1352,414379548592177181),(1353,1053944579131490459),(1354,1414193508872806426),(1355,80273610948654),(1357,8080367529002048684054),(1358,8633913992795529773191),(1359,134706416476306),(1360,132505044328583),(1361,247615513981974117185715519494),(1362,1630366294207971370),(1363,238048227246122),(1365,986391134678106271),(1366,1630433364417462346),(1367,132498466873425),(1368,132506722107441),(1369,196828218540102),(1370,1058466323049865370),(1371,247614909260764835951126069254),(1372,188022394601551),(1373,594274090083935937877033230476),(1374,66499000662541577908961344),(1375,1053944575104409658),(1376,66196437121191554804023440),(1377,454634856505789181738788928763192979030086),(1378,3449191),(1380,1026942225639669967),(1381,119861331779730),(1382,1053947873639292992),(1383,1062978719843836079),(1384,15839469781),(1385,990912329109119178),(1386,35737819152409),(1387,7600707147085568532506),(1388,129207314784410),(1392,70374918914080),(1393,4722776342873476685838),(1394,4722848418613416312911),(1396,11745443974),(1397,8634067138824709456076),(1399,8670992143371883397274),(1402,4722762843622016811030),(1403,132502963167313),(1404,869295894897623185),(1405,38688873214930670927953934),(1406,10551803340134145040406),(1409,188021186420761),(1410,114363102462091),(1411,129207784661197),(1412,129207784562893),(1413,87421443293329),(1414,10738720915),(1415,120407261962397),(1416,8634058125025498710151),(1417,576478346570055702),(1419,13892804747),(1420,13893214406),(1421,1657386792527921231),(1422,1585333594590093344),(1423,869295894494912657),(1424,12765561280205473407007),(1425,70374650331158),(1426,4722776342873476685846),(1427,1544783056068943903),(1428,109413152407687),(1429,188021991727129),(1430,87421510402081),(1431,70372704010266),(1432,576493191252230170),(1433,112443752355270242096283730),(1434,106113543618705),(1436,515044718053547161499015979146),(1437,106114684551225),(1438,1049444827861950624),(1439,1085481872358973600),(1440,13577312604387052888111),(1441,1288059732145463322),(1442,1612355194636222534),(1443,66196141802131443239092246),(1445,94904624852840169098043423),(1446,576524531696156754),(1447,11437382185103179309094),(1448,132502896558225),(1449,891425031574052343069222174790),(1450,188030649040966),(1451,111834567592447046540853298),(1452,1396146674501828639),(1453,120411087610010),(1454,133606502260949),(1455,133055605498061),(1456,102816149790875),(1457,75263602025646816876478609),(1458,1117025764669874381),(1459,70374918848544),(1460,576523980396781594),(1461,1117026863711666354),(1462,936862532685258887),(1463,10738720791),(1464,1020120928945452853645913292880),(1465,1085495067505336465),(1466,1053962173465280650),(1467,75264487762133718606119112),(1468,120960977551387),(1469,120960976511003),(1470,9187541523578440220872),(1471,1585337445699518496),(1472,188030649040975),(1473,55497419007054343473973257905663180870),(1474,1094495670428213395),(1475,1288114709270364191),(1476,842260551895662646),(1477,16241811602),(1478,174244678749413909686205376616030844272674),(1479,901329760518984575619112189995),(1480,8670987648019868237962),(1481,10604445719),(1482,1089973925570625682),(1483,72543149938081229745881121),(1484,1058470170803470504),(1485,125359158263965),(1486,869291496448458905),(1487,13892198471),(1488,132506922590289),(1489,188022394576918),(1490,33853944681719847509622818),(1491,16644776141),(1492,1540294299177181203),(1493,56831271426890306259572685369692930082),(1494,1117025764334338265),(1495,128650578780214),(1496,203425893269605),(1497,13356040359),(1498,7600923328665922953231),(1499,3506241),(1500,87421711761553),(1501,109411608748178),(1502,120960977158219),(1503,15637733510),(1504,61146942257474661108179847882746691650),(1505,1630361895557636173),(1506,106115221422129),(1507,73148646149313139567640714),(1508,13318999609771288756258),(1509,73148646153823889913397452),(1510,7121217923956435329055),(1511,1441214007527989280),(1512,13355924648406880313355),(1514,1121521666105114777),(1515,1414189110826254383),(1516,231455318769777),(1517,134156593627341),(1518,1121502421899804825),(1519,1540294300586934351),(1520,87421711753363),(1521,8892393620597372199057),(1523,130306826453197),(1524,70374851338265),(1525,284756435243629658348332335110),(1526,226503757791264),(1527,8929278079546042089510),(1528,869295894964723857),(1529,121510666248348),(1530,62128313196576),(1531,8670987639222433071242),(1532,1089992070801252557),(1534,132506990543021),(1535,1121523865061097589),(1536,7600923336362504347690),(1537,279804675381591002585202180125),(1538,93696068076206599713513494),(1539,8412584594056007590023),(1540,1288059732145463310),(1541,869296444452053046),(1542,1085496718115152076),(1543,932353985255563403),(1544,10551947470167238508575),(1545,10551947455322220896270),(1546,1094498968963555515),(1547,11745443879),(1548,86871888756769),(1549,1026941125658214554),(1551,13355929156955920621615),(1552,95662813470735),(1553,1089973925906169995),(1554,1950085030084952078),(1555,941365585442832528),(1556,98416425255046),(1558,106113677844625),(1559,96217066455174),(1560,87421510426759),(1561,576487143736950822),(1562,120407261962379),(1563,8855274904080005603375),(1564,13651113095329869160503),(1565,15235244200),(1566,136347495292967),(1567,11437499272096421175334),(1568,29922832695026112912244742),(1569,1414224298956513335),(1571,1540276157839499295),(1572,8855085735304879267855),(1575,120410684514451),(1576,1085496714625147049),(1577,1089991519904153746),(1578,8966144560948097646746),(1579,8043496572600890507354),(1580,1053962167290454106),(1581,15637995654),(1582,14564253830),(1583,1121528814205796553),(1584,8043708259925788049435),(1585,927828394320977935),(1586,183623811194894),(1587,4722722293080878473238),(1588,1085495067438088337),(1589,1540279456575709215),(1590,576511335140155409),(1591,7600896314770914394139),(1592,8855274911783164182555),(1593,1504264403250921486),(1594,282270278373169389826809610246),(1595,576519580135342127),(1596,7600923336362504347663),(1597,163425616307353245215308726278),(1599,102258473951255),(1600,1116998271308333089),(1601,837756402579759239),(1602,986376289995923603),(1603,8412526042313250930856),(1604,810742502202261534),(1605,864790096045736000),(1606,102815008759955),(1607,7084391984856363483200),(1608,11409866798),(1609,121510666330258),(1610,16376365229),(1612,136355616514221),(1613,1116998271307816990),(1614,129207784300717),(1615,131955220938833),(1616,837755298839748666),(1617,1117024661869035577),(1618,132506923630768),(1620,1053944578930204827),(1621,70729023469513376347193503),(1622,806231754809622662),(1623,576478346570055694),(1624,13825007670),(1625,9150666037728257966112),(1626,71032730812578761746538634),(1627,91819959640199),(1628,1121502421899878560),(1629,96768768532615),(1630,8892141388779454971934),(1632,8855364983772758269967),(1633,891425031574052343069222232136),(1634,1585329197416046624),(1635,12416573609),(1636,1657391190910009392),(1637,8892141388778314014750),(1639,132506923532469),(1640,869294244489199649),(1641,196825936887846),(1642,1540344332862292050),(1643,35737819283481),(1644,16644243545),(1645,711652312129151006),(1646,986380138286637190),(1647,113259898937422),(1648,128653061865561),(1650,8892199937224012447774),(1651,9187347845151808798750),(1652,128104917229737),(1655,131955220422710),(1656,8855220860889174908960),(1657,869293696008462390),(1658,65288783476248604570755208),(1659,927828388281180175),(1660,1540340481685938264),(1661,414375150545666077),(1662,75263159357832243644145800),(1663,105565666918433),(1664,1396146674501730335),(1665,87421443252359),(1666,14564319433),(1667,183623743823889),(1668,120406858768467),(1669,12550651937),(1670,1612351895698735142),(1671,1058471271456170138),(1673,65894057930196373654405152),(1674,1612345846505332783),(1675,11812593703),(1676,132506923434160),(1677,224308023345251),(1678,16175112368),(1679,1053962173464789126),(1680,1053956123936522411),(1681,864776894657339417),(1682,869289297358077982),(1683,8892389113697733558444),(1684,6936831699963037726526991224619014),(1685,5829855744812443623454),(1686,129207314800841),(1687,72544220132995625224077456),(1688,1026919682832433320),(1689,1026926829993599151),(1690,15772278923),(1691,4169324492062948974609),(1692,1053962173465092266),(1693,13355924648408021327914),(1694,869296994207989818),(1695,124806650757288),(1696,1026919682631073959),(1698,936862535504175239),(1699,12322906976431257542670),(1700,8855148803289835233310),(1701,113260301443102),(1702,576504187979350030),(1703,810742502202212376),(1704,1053941280395296874),(1705,1026919682631098536),(1706,927840490828922958),(1707,113254932537383),(1708,1396148323769171987),(1710,576519580135317530),(1711,23878056036510077672480790),(1712,132506923212893),(1713,544971292731113504),(1714,1878064270491967514),(1715,1085496716772778129),(1716,96768768680071),(1717,175929981149209),(1718,1058470171944280203),(1719,123617129618052973334986786),(1720,102815008792721),(1721,720663362091032723),(1722,1094495670428459155),(1723,1058466873409659027),(1724,87971601817739),(1725,8043645190834743615543),(1726,117570471193471488694116358),(1727,4362534943),(1728,981886976972283931),(1729,1414227051762114586),(1731,117570471175457090184601610),(1732,111225898279994890608189487),(1733,18777373889420711876228171802628988962),(1734,4362469408),(1735,11878801440),(1737,1558295504352665629),(1738,112443752355270242096021554),(1739,576523978181894170),(1740,869291496448450713),(1741,4722722284834474115089),(1742,576510785451458589),(1743,9187577545777181294761),(1744,108816532174566936275124262),(1745,1085495067438227601),(1746,6288294709540321106910483858055195),(1747,14353179240691906969638),(1749,702645112874147868),(1750,122406174417886809864421391),(1751,4722722299679491874827),(1752,67797767510154071060407430715504058397),(1753,1666395091227000882),(1754,134156593750109),(1755,114363102445643),(1756,196819158491143),(1757,576519582752784426),(1758,576523981403275306),(1759,7674777850162031976490),(1760,1116978473857392668),(1761,11812519982),(1762,3288653839),(1763,96718788228417418722279441),(1764,1612342547970449455),(1765,1116971880478679073),(1766,14955417426364607916704153666395979791),(1768,136355548889177),(1769,1002758937318736161087940681743),(1770,9150310227519171952656),(1771,1121528812259319953),(1773,10551893420373096783894),(1775,4722780864067102048287),(1776,355801964828868625),(1777,4722884455655966957615),(1778,2028471244113508813980457727442973),(1779,1116971876787626000),(1780,96723215802819613362085920),(1781,9150296699674168655902),(1782,1085481872895901865),(1784,1693423836756484184),(1785,11142315338119982219311),(1786,119852807479319),(1788,2398328961401165758495),(1789,576510785250131994),(1790,105557411487767),(1791,65288783476248604570755222),(1792,4464621008333423632416),(1793,62126769430560),(1795,85771571175457),(1796,8376917443841174898425375559794722),(1797,1693419987324641335),(1798,196819158687782),(1799,16616688715104353277841031299877453839),(1800,74962330125735402369933529),(1801,9150395803062139101241),(1802,1012665177679264895597375979554),(1803,810742502202245148),(1804,183623743578126),(1805,576477796478664718),(1806,4362469405),(1807,1080962878159519856),(1808,475417337985142373782020735040),(1809,13651108582384392953911),(1810,864741160529420315),(1811,990912328102002771),(1812,108203325485551235583369263),(1813,105563720744993),(1814,981890282352779328),(1815,856757874586225719177231212575),(1816,12765628834200420605963),(1817,7084391984856363483169),(1818,1026919682966642856),(1819,297140974198442139580014854178),(1820,837755296490463263),(1821,13208386729564038422575),(1822,12550791307),(1823,13208413754458659807279),(1824,15235293352),(1825,9150639005135377129515),(1826,132506386440369),(1827,4929207434422672393067064959680647),(1830,7600896314764337471503),(1831,8855364976073895190575),(1832,1288061931101593622),(1833,12765556771658043711519),(1834,1080969473886650401),(1835,105563317084191),(1837,864785697730699328),(1838,981883686357368922),(1839,86871888822305),(1840,1117005967486820430),(1841,12765664862996902928415),(1842,9150566947541339070491),(1843,1116994972370542650),(1844,810742502202146832),(1845,6641602578040793268257),(1848,86871620321313),(1849,614090800421796334048083902520),(1850,1080949682677350433),(1851,74962256181087485202907192),(1853,316949224269467303451868807200),(1854,34759975017691208860557334),(1856,13893189713),(1857,981886983817895994),(1858,111834272372451282633768990),(1860,131951596798041),(1861,102264782659642),(1862,85772108242972),(1863,132506721845329),(1864,1080950779504238625),(1865,576496489585704977),(1866,235851150409750),(1867,106394327428013047157358624),(1868,38690090848684714022527008),(1869,1116998823010697336),(1870,1414162721943052317),(1871,172634801659954),(1872,1116991675178483801),(1873,136351924822074),(1874,869290946692645017),(1875,1020120928945452853645913292879),(1876,1117012562409136157),(1877,34156102417216048789192733),(1878,1053944579131260967),(1879,981871590654828571),(1880,1585329197147217937),(1881,183626025787406),(1882,105563720712225),(1883,105563317993505),(1884,864793393237540897),(1885,842260551761551505),(1886,13355960682152842616874),(1887,68915413320603656676008073),(1888,86871888109601),(1889,927847086958428193),(1890,120410617389210),(1891,1026926829188128915),(1892,132505043869767),(1893,7674750846159474008204),(1894,1117014218320576540),(1895,9150427321111833264248),(1896,203417369329699),(1898,114363102224523),(1899,1666395091227074610),(1900,1630431714076123171),(1901,132506923581613),(1902,1085496717980680366),(1903,70729060313450381449445510),(1904,132505984000176),(1905,113262583144512),(1906,199018853261347),(1907,106113543651473),(1909,83572547919905),(1910,105563586428961),(1911,125906967576609),(1913,16175112400),(1915,11437526296992653131823),(1916,8966171583096624423118),(1917,8855121781696299016225),(1919,1950129011758137376),(1920,8855279415932480438384),(1925,579421832443497163427190292510),(1926,12765561280206010277919),(1927,1053947873034772511),(1928,981890282486972449),(1929,927847086018904097),(1930,981890281547448353),(1931,1053921484755968033),(1932,1053947876525031457),(1933,1085462078800461854),(1934,79167991635984),(1935,1053947876122378273),(1936,8892393599154747941024),(1937,9187347845150869159969),(1938,70728027219216661935603818),(1939,837765199679455391),(1940,175926222970905),(1941,1121502421832769696),(1942,44131105699797614385815567),(1943,1080983771161509969),(1944,16926990787607296603275286),(1945,132506923376816),(1946,1080977170870444062),(1948,11806492730053185962031),(1953,136354072633434),(1954,869280500258316316),(1955,11585266932798737309746),(1956,1080949679992610849),(1959,1121502421430042769),(1961,73450877460084016599351430),(1962,1932106368723574816),(1963,842269349062525062),(1964,131948911910951),(1966,86865781112865),(1972,11812552750),(1976,10551893412126692392977),(1977,12987084338676909056032),(1979,10551803340134145040398),(1981,16174940333),(1983,1950129011758071840),(1992,97315369525280),(1993,4722848400468722704410),(1994,869282149592932502),(1995,103371201222221288081719318),(1998,75264524664629065212895377),(1999,1504317179809054790),(2000,1558308699096301594),(2001,1117021358502338659),(2002,132503030800430),(2016,1053956124741828779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x914058831f1489 0x182c2b6801d049a 0x169c77289d70c1e 0x1e245178d0d0b0e) (w 0x27dc37e86fb12c2 0x16f410e8a950f3a 0x1abc2b182ff040a 0x288467485f7054a)) (q (w 0x164009859d0462 0x49441c45cf817a 0x34342d386411046 0xe141cb89610f12) (w 0x18462b18231008a 0x15c431c831f1c6d 0x182c0f082450976 0x1bf43d483710c1e))) (q (q (w 0x3d0a308c5630c22 0x101428a84950a56 0x1e343d585a50c1e 0x173c08f86110c9e) (w 0x87435782ff0ac6 0xa9410286630b7a 0x8c45108ce90bee 0x2f402c80130b3a)) (q (w 0x121c2d782a28a2b 0x4b47a18c550a52 0x111c3318d1d023e 0x17dc28a80010bf6) (w 0x167451080bd19d2 0xe5c30380590026 0x1a3c6c14447808a 0x186c24a84e50e8a)))) (q (q (q (w 0x336407589f705e2 0x197c66384570aa2 0x17dc1528567040a 0x8c42ce80bd19d2) (w 0x4c51085150002 0x115e223804500b2 0x190c1ed890f1485 0x9341228c6b09d2)) (q (w 0x186c1ba89d7092a 0xbc44de87850e7e 0x27dc79886ab0d5a 0x115c50080f71686) (w 0x159c28a8001088e 0x16f432f82a5040a 0x33a41d885f7033a 0x288405e8cc7043a))) (q (q (w 0x167402280590026 0x28a205ec2310d5e 0x36543d68675008e 0x27dc19c81df0686) (w 0xeb46dc84a301d6 0x28bc30783b71686 0x1bec4b0868d0dd6 0xe1454a86fd0dfe)) (q (w 0x167431a819d0c6e 0x164009856305fe 0x136431980010d5e 0xe4405e8041072a) (w 0x1eaa1a1c0450462 0x19f46ca8245154e 0x77c10986750f5a 0x158c17f821d0c6e))))) (q (q (q (q (w 0x136431980010d5e 0x4ac1188391072a 0x10424183430252 0x111e0228397017a) (w 0x1de433e8db90ce9 0x27cc37881e1048a 0xbfc10e8447067a 0x18cc00086af0ac6)) (q (w 0x3ac094812b0462 0x120c1a18125075a 0x2f402084d9072e 0x16740228391072a) (w 0x115e33788e2888f 0x43c4f284eb1b3d 0x1e2434f8a4b0e12 0xce437686ef0dd2))) (q (q (w 0x15c4223831f0642 0x158c31a819d055a 0x7ec31980010d5e 0x4b43c8811f0462) (w 0x4941d680eb08ae 0x13641cb84830686 0xe441ca80bd0082 0xcf2087c59d008a)) (q (w 0xab6378868f0ba6 0x18cc00082ff0f56 0xeb407580590026 0xe5c2418343024a) (w 0xe5405e804109b2 0x1662ce80450722 0x164305861d021d 0x4357856305fe)))) (q (q (q (w 0x21f411880bd0c66 0x16402081a080b3 0x16405f8045070a 0x34da022c045070a) (w 0x1144bf405988ee 0x2fe0d28838817b 0x215c05f83291165 0x11408f814f028e)) (q (w 0x51e05e8b42821f 0x2fc19441a19166 0x2dd40ab814d10ae 0x57a118c045023e) (w 0x2a3c1b6817d1242 0xb4459823114ee 0x57e71e8759054e 0x3a6c46c8f910545))) (q (q (w 0x11435e4231808a 0xcf4194c6f10643 0x215c05f82308687 0x30a4488819b0712) (w 0x24087837f1426 0x244205fca8f000a 0x43e5478a13151a 0x2fe08780bf02bd)) (q (w 0xa40cc819d0461 0x2fc42b8ecf054e 0x205fca8f021e 0x68c497415f861e) (w 0x32ba118c04511aa 0x397a153c0450112 0xc3e0be8e570726 0xe26075806b0891)))))) (q (q (q (q (q (w 0x32221d6c06b1011 0xb5c5ee4447979a 0x120e0228f3888af 0x9ca243c04512e1) (w 0x2d1446a42738262 0xbfc1a086c889b3 0x3cb44364515844a 0x3c7403d8d568a57)) (q (w 0x167662488f08aa3 0x22e7ccdb10ad 0x186c000430d861a 0x181e4cd80008ba7) (w 0xea2308c6150001 0x1141d143a9808a 0xc562ff83148747 0x156a2afc0450abd))) (q (q (w 0x18ac000455b808a 0x186e022864a8c2b 0x191a315c0450c99 0x1143244633808a) (w 0x12a625480008c6b 0x12ca258c5ff0961 0x12b400044b38bfe 0x17a602285e8895b)) (q (w 0x179a2f2c0450bc9 0x1142ae45e7808a 0x155e02285568abb 0xe92189c5ff0625) (w 0x1142f543a5808a 0x18e60228a1e8bd7 0x2a7a320c0451275 0x17fc53946438bfe)))) (q (q (q (w 0x19260228af48c8f 0x25f2325c04515c1 0x1144a6464d808a 0x18c62ff86308c9f) (w 0x253a32fc0451291 0x1143e7466b808a 0x1a7e02287cc8cdf 0x199a355c04512f5)) (q (w 0x1145724667808a 0x1af6022876a8d5f 0x2364c0451661 0x11458946d196ba) (w 0x1b5e2ff8bca8da7 0x1f4a374c5ff0ebd 0x17fc5d646ed808a 0xd4e02283528ddf))) (q (q (w 0x237ccc150001 0x1144a946fb970a 0x1bfe62a80008dfb 0x1b82380c5ff1845) (w 0x11423746e1808a 0x1c26022896288df 0x2d9a39bc0451699 0x11452e475f808a)) (q (w 0x1dc60228b2e8ed7 0x31da3bbc0451a99 0x1146ce4779808a 0x1e366ba80008eff) (w 0x36f23c8c0451b35 0x114619479d808a 0x1eae0228dea8f53 0x37c23e6c0451bbd))))) (q (q (q (q (w 0x11451647cf808a 0x1f5602289da8fa7 0x37ea3f8c04518cd 0x1145044819808a) (w 0x21560228dc6906f 0x378a1e8c04507a1 0x1142814875808a 0x21f60228be88a07)) (q (w 0x365a44dc04512a9 0x11473d48b1808a 0x235e0228e72918b 0x2fba472c04512c9) (w 0x11436748f38bfe 0x23fe0228b248d9f 0x2d92485c045168d 0x11436a490d8bfe))) (q (q (w 0x245677c80008dab 0x2e2a36cc0450db1 0x11478549198bfe 0x24be7a98000923b) (w 0x3dfa49dc0451ee5 0x1145b44949808a 0x9a62ff8268929b 0x22024a7c5ff178d)) (q (w 0x1141064881808a 0x1df6022877c841b 0x26e2447c5ff111d 0x1143d24951808a) (w 0x254e0228de88f4b 0x9ea4aac0451365 0x1140d9427b808a 0x1e2e3c580008367)))) (q (q (q (w 0x36ea3a3c0450e8d 0x1142f74963808a 0x1e7e022879e8bdf 0x2fe2132c5ff04c9) (w 0x17fc01f49658bfe 0x16c602285b0807f 0x2a6a4b8c04516fd 0x11470d497b808a)) (q (w 0x25fe0228b2292fb 0x3bfa4cdc5ff16ad 0x17fc53e49a7808a 0x26e62ff8a389367) (w 0x2e524e9c5ff16bd 0x17fc50b49d78bfe 0x10fe022843e93b7 0x314a309c6130001))) (q (q (w 0x11457d49e18bfe 0x27ce0228d1293db 0x1d2a4fbc04515ad 0x1143dd474b8bfe) (w 0x28060228cf08f77 0x25ba502c0451a55 0x1147c9496f808a 0x26560228994940f)) (q (w 0x36c2504c04515c5 0x11453d4a17808a 0x28860228dae943f 0x2514c0451d25) (w 0x1146ae4237846e 0x1ee602287b8945b 0x31b21bdc04506f5 0x11474c4a39808a))))))) (q (q (q (q (q (q (w 0x295e2ff8bb0948b 0x17f204dc0450135 0x1146c445fd808a 0x195e2ff865694bb) (w 0x20ddc0450375 0x17fc70840019c8e 0x29960228dbe8bff 0x14020d3c045034d)) (q (w 0x1145c64501808a 0x2646022899094e7 0x127217dc04505f5 0x114128449d808a) (w 0xb0602282c084a3 0x19ca2aac0450aa9 0x1144054673808a 0x11602288129017))) (q (q (w 0x20e2409cde70fcd 0x38b44e44a7b9d52 0x2a664fe869e94fb 0x2a6e001826315d1) (w 0x199a21cc4391101 0x13cc48040a38146 0xdd44ac855c953f 0x23021bac12d0a6a)) (q (w 0x285460f49598e12 0x162c6864aa990a2 0x230471d889e958f 0x2b6e23d8d8a95af) (w 0x2b7645082ff1371 0x192a56fce3b1141 0x1ebc6ca4ae19d06 0x2b7e56f88d295c7)))) (q (q (q (w 0x2b964618bf51171 0x22bc1a482ff0c99 0x2142573c8d5102e 0x281a576c833034a) (w 0x18743354af185fe 0x2140c64af396d6 0x2bee096894c95eb 0x2bfe0db83851141)) (q (w 0xefa580ce03115d 0x2fd44574b13836e 0x33cc1fc4b15914a 0x17642218a8b144e) (w 0x1ba41ca8869099e 0x25941f98869099e 0x2fd44c488a50fc6 0x229c29788ab0bb6))) (q (q (w 0xfe627588250a6a 0x133e2028baf0b49 0x1ba22ecc5bd115a 0x199c3c485d915a6) (w 0x10420480410dde 0x229c29783f9115e 0x1b5a1fcc8250a6a 0x138a2eccaeb098a)) (q (w 0x135c31983e30c02 0x9c42fd86850b12 0xe9c2d485a50552 0xf0c2628a85080a) (w 0x1d0c32f87b708d6 0xd5c33387890d56 0x1806275866d06aa 0x176430080db0799))))) (q (q (q (q (w 0x16f445683210e1a 0x22cc5d386ef0812 0x22ac451885d1152 0x209429a88a70a5e) (w 0x2284275855f08d6 0x2ebc55640db87f2 0x1ba41e6840518be 0x102645689651156)) (q (w 0x2b4454285bd099d 0x1e2420483c3098a 0x25941f988ad0cce 0x2ebc66144099156) (w 0x18dc454866f158a 0x163460644cf914a 0x1c543c084ce8bb3 0x22a420488a508e2))) (q (q (w 0x176429b85391146 0x157c23588af01b6 0x209429a88a709d6 0x363206dc8ab0a5e) (w 0x2ebc20285a50bc2 0x22ac5bb83c30dd2 0x1e2445689650bb6 0x2b6c6c644098cce)) (q (w 0x102445983bd06aa 0x1974452896507e6 0x157c1fc88a101b6 0x22ac451885d1152) (w 0x229c29b852f09d6 0x1d6a06dc8250a6a 0x224206dc0db0cbe 0x20143f18d03190a)))) (q (q (q (w 0x6940d881b51082 0x229c06d83f9833a 0x192a06dc8250a6a 0x36c41284eb07f2) (w 0x10742a086e887f3 0x2bfc44f4409878e 0xfe44538afb0c96 0x36e41284eb01b6)) (q (w 0x2641fcc73f0cdd 0x133e1c680da883b 0x4d40c4804f1f41 0x192c1f186a30cea) (w 0x107407780f51416 0x1766355874d0d1a 0x1d342a28e2f114d 0x14bc355864b0e86))) (q (q (w 0x180642080db09d6 0x36c377c3971141 0x22bc2f183a69123 0xe9a4b2c65f0e0a) (w 0x11444534aad95b6 0x20dc1b881370c06 0x14344444451848a 0x1d4c38d853b07c6)) (q (w 0x22b422886b90d0a 0x187c55688af13ea 0x18cc1aa83570c3a 0x228c42e88a90c56) (w 0x22cc44f80db02ce 0x1aac3a187b70e0a 0xc84347866f145e 0x192c21a86670f12)))))) (q (q (q (q (q (w 0x197c3ad84eb10b6 0xe9a228c841035a 0x11442c489651562 0x22440d6885b08d6) (w 0x13ac32f87050eb6 0x114630084cf1082 0x2092300c75b0abd 0xe5c412461f8362)) (q (w 0x6f40d888a10c67 0xe446794753900a 0x22461ca8c0b17e2 0x1d4c44881b50fc5) (w 0x6dc45081a51082 0x20940df86ee8ea7 0x3d7437747538ea6 0x65c681831c8ddf))) (q (q (w 0x210218ec19d0dde 0x6dc0d288a11122 0x201218ec31d104a 0x228230fc31d0c3e) (w 0xc744028397037a 0x1d4c3f1431d8c3e 0x208c1b8431d863a 0x1bbe279864a8c3f)) (q (w 0x1f223a9c9610ccd 0xa044da482388d6 0x11ac62f4891890a 0x1ec3ea49658ebe) (w 0x14bc4b289e480f7 0x2f8a4b2c5d503fe 0x3bb44b2448f891e 0x7fc4f28599091e)))) (q (q (q (w 0x123e1ca85450baa 0x34341df832f0c15 0x2b1445a88c1157e 0x389a4b2c66f145e) (w 0xbfc458860d023e 0x183477689648c1b 0xe6c7bd85d7087a 0xe543378a2f0c3a)) (q (w 0x1bdc2cc8b7d0b12 0xe2c2ea827d0c8e 0x32540ff862d1122 0x175414085f7091e) (w 0x209c4498b12887b 0x3bdc469448f916a 0xbfc1b8877914ce 0xc84378868f091e))) (q (q (w 0x191c64c8edd0026 0x10f41cd838b072a 0x13cc335443d9122 0x23640db8838891f) (w 0xe541cd848f0b33 0x325429787c8891f 0x166417085f908d6 0xe542ea839b1dda)) (q (w 0x2362247c48f0c3a 0x38b441145d79b96 0x17542cc834b17fa 0x123c1ca839b087a) (w 0x22d40db8826891f 0x3b743bc81608bab 0x121432382ff1162 0x4c190868f0baa))))) (q (q (q (q (w 0x10421e8eed02d6 0x123c1c5827d0736 0x1836297875e82c3 0x1f52448cdf3118d) (w 0x11ac3af496580ee 0x2b463a985829563 0x2b4e46384f315c1 0x2b6e6808c3f1085)) (q (w 0x29ee3af899114f5 0x1ebc3c1872f1b29 0xd041a386b90d0a 0x218457fc3bf0e5f) (w 0x58413785db117a 0x2c4e3378a2f158a 0x2c4a591c2550545 0xe2c55f4b138716))) (q (q (w 0x191c76d86371626 0x2c4c1c588b49627 0xefc45a4b13872a 0x2c4c1c58893164b) (w 0x1cba589c39502c2 0x8fc47b86f718b2 0xdc41a5812d03c2 0x9bc2ed83a5152a)) (q (w 0x1c3417f864702c2 0x28bc56283210d1e 0x2cbe21e8b130cde 0x2cbc466812d1161) (w 0x4b6589843d072a 0xd2c39785631065 0x20bc13e83bf0dee 0x28bc096881f1052)))) (q (q (q (w 0x176c323866f158a 0xe541cd816104de 0x58611788cc825b 0xa0409684851369) (w 0x232c5da87e0825b 0x9be23c8556845f 0xa066528e451a4d 0x227c4538a091081)) (q (w 0x1f866688722887b 0x3c3a4dac0e10839 0x1abe761891d0d5e 0x1a617080690151) (w 0x1a400682e71bd9 0x2e6c4ef803b0732 0x6743918eef1d6a 0xd8c00640a98a8e))) (q (q (w 0x2a208bc11706ba 0x69441840a9872e 0xec4cf42e1909e 0x267e17489df079a) (w 0x2dac3b185c91439 0x240028c29018a 0x45a50ec04105d2 0x267c2698a1d01ae)) (q (w 0x1f12036c00900da 0x1b472f40d785d2 0x67460c80d705c2 0x38ac18e8041091e) (w 0xcc08e406d8152 0xd8c00540a9980e 0xe4475f411786ba 0x2a438b8117023a)))))))) (q (q (q (q (q (q (q (w 0x29a266c4cd09aa 0x13344ef83cd0076 0xba4170806d1cbe 0x123c0ce8c1901ae) (w 0x35e715831d0082 0x1d52266c1170761 0xcc04f44d3834a 0x35c72f84cd09a6)) (q (w 0x104174831d091e 0x6747158c1905c2 0x6ac007406d80da 0x35e1cb806c813f) (w 0x3ad401d819d014d 0xf5c341448f8e46 0x4c409a84970e36 0x1abc236872d0e86))) (q (q (w 0x1f242058629082a 0xffc6828f0f1d86 0x233c43283e109d6 0x47220ac1ad1192) (w 0x33f46408415064e 0xb9c0098c8b01b2 0x14bc0d6848f05b6 0x1a42a28f110a92)) (q (w 0x1b43918eb50076 0x1c8c1e689df033a 0x1b42a4854701ae 0x3b0c160891c80d3) (w 0x4c3148d050e5a 0x20ec423884d05b6 0xffc27587231096 0xf342a2852f1446)))) (q (q (q (w 0x1a403685470a92 0x332c1938cf481af 0x277c01d80d7014e 0xf340ce87231d6a) (w 0x1b42a3854900d2 0x3bba034c06d072e 0x1a60368069072e 0x19a2036c39705c1)) (q (w 0x43420e40d789e6 0xe2419483391af6 0x151434d8eb9063a 0x348a06cc38d072e) (w 0x364086c3ad037a 0x25cc4ef8b968583 0x3a341c88e6b007a 0xf040d88831033a))) (q (q (w 0x3641ca852f0786 0x47c3b843298582 0x65420ac2ff07ff 0xb8c19f8bf0891f) (w 0xe443788e6b0672 0x3ac41380990e8a 0x279441683851d1a 0xc740d888310652)) (q (w 0xb0406c8e5f072a 0xf4411881a8653 0xe4473582e31972 0x2bec407853d0a82) (w 0xca43fd8385100e 0x364297819d072a 0x36606c893f0582 0xb0673481b51c2d))))) (q (q (q (q (w 0x16dc56488b10199 0x1e5c0aa805d124e 0x47c0b8811501fa 0x65c2758013033a) (w 0x3a9411a8a8302f6 0xe4416081fb006a 0xec41ca83850cc6 0x306418e80d9033a)) (q (w 0x6d43f240359dda 0xe5416040cd904e 0x3bb401a836306ba 0x83c19e403581b2) (w 0x45619086f105fe 0x45608a817f1161 0x34920b8c1a51e89 0xf20bdc3951d4a))) (q (q (w 0x15042db80b912d6 0x21441b180390a7a 0x1de4644884b047e 0x198c1c88f4706e2) (w 0x1a3c1c28843072a 0xbfc0bd80130642 0xc741c281711086 0x3640ce8e2b05c2)) (q (w 0x198c5444035806a 0x382425d8ab88073 0x62201ec9d508e6 0x1cd403f822113a2) (w 0x1c6c4f588950d06 0x2c7423680ef01ea 0x22a445989e71322 0x143418e88a310ba)))) (q (q (q (w 0x2ae205cc6ab135a 0x2e44b880d98972 0x1d0c18e88b313ce 0x227c24286ab135a) (w 0x11ac37e40b987aa 0x1d420b8c4eb063a 0x22a455c8bdf0932 0x59c27584711146)) (q (w 0x17720bfc43501b6 0x5c41f988a7130a 0x1cfc0bf88a51156 0x13ac32586fd0cde) (w 0x143406e4235863a 0x1264261873681bb 0x1c5424f856485c3 0x8d45d782e10ea2))) (q (q (w 0x59c45188a908f6 0x1bf4325843501b6 0x19bc51784eb063a 0xfac11142358c6e) (w 0x2ebc17087510447 0x22bc60680dd05c3 0x22a40bf88a5046a 0x36c0b388ab1146)) (q (w 0x1bf4325843502e2 0x2b1439f84eb063a 0x22a417040dd8cde 0x10d406d81671146) (w 0x13ac18e86fd0c96 0x24320b8c66f158a 0x11ac325852f0b1a 0xc745fa88af0dfa)))))) (q (q (q (q (q (w 0x4e41bb417f89d6 0x7bc07d82450606 0x22b435187150d3a 0x1774606801d07c6) (w 0xd5455688af083a 0x2174454835906ae 0x14c437e88ab1146 0x26f4337873f0a66)) (q (w 0x22cc32f87050d3e 0x3743da889f02fa 0x229c18e84eb0c96 0x7dc33542359142) (w 0x22cc450823511ca 0xe5c18e84eb01ba 0x176444441f781b6 0x1cfc45981f71082))) (q (q (w 0x13ac453866f01ba 0xc74451885d1152 0x37606e845083ef 0x143445583f302e1) (w 0x2e04293417183ee 0x192c2978171114a 0x19bc39f831d09d6 0x7dc06e80db028a)) (q (w 0xc0c09c877081b7 0x19d403e898a81bb 0x27ac34e80dd01f6 0x1774298801d07c6) (w 0x1cfc37e864b083a 0x376355868d0cde 0x3ee4e9817f1149 0x133c44f80dd114e)))) (q (q (q (w 0x22a4275850b0212 0xf0418e88a310ba 0x36c443842d078e 0x3ee07d80da81bb) (w 0x3bc4f589b11f41 0x14c409b83e3003a 0x229c444841d1412 0x1bf439f89fd01f6)) (q (w 0x13ac325866f0d3e 0xc74451885d1152 0x227c42080db085a 0x3740b780db899e) (w 0x3ee192831281bb 0x2bea09cc31d1629 0x385c72e86990e9e 0x5fe29a8afa82e3))) (q (q (w 0x7de3fd880f100e 0x19ba11ac4f114c1 0x54c38042e1945e 0xc964f487f68627) (w 0x328429a8d651049 0x2b92194c69f129a 0x127c59543599d16 0x26b42ad43779af6)) (q (w 0x8cc1df43eb8e16 0xd2c1d243f39196 0xc8438683a2885b 0x5440aa88628747) (w 0x11460cb884e82ab 0x321461a8d0302c5 0x674735806d0582 0x152c0ff81fb0402))))) (q (q (q (q (w 0xf241e589cf072e 0x1214750864a80db 0x58e0ff81fb0402 0x242432c8ee71cd1) (w 0x494235884f1de6 0x22c43af875b023e 0x7fc0fd82010cbe 0xe5c41889cf0a5e)) (q (w 0x1b40b188ab00da 0x1b645f89cf0a5e 0xc40b1c13708a1 0x2e642da8405047e) (w 0x15dc0fd85730402 0x23e445f89cf0a5e 0x104404a808c8063 0x2c844c680150162))) (q (q (w 0x36343af89331e1a 0x113c0cb8eef1912 0x7ec64588df10e6 0x1a7c4fe832107fa) (w 0x5e447c8031120a 0x151429788bf02ea 0x7fc100806d073a 0x1142160c28d139e)) (q (w 0xb04476840b1642 0xc4482869f13fa 0x22fc0ba817911f2 0x1b41ce85450a5e) (w 0xb064e781ff0402 0xb0400981631459 0x151447c8031120a 0x1b41ce817502f2)))) (q (q (q (w 0x273c0ff8201117e 0x10b44d789708063 0x192c19f822a80db 0x273c2978575077e) (w 0x15e41c68831036e 0x7ec01883851916 0xefa0b1c1ff0402 0xe3441881b71c26)) (q (w 0x7ec01883851916 0xc60b181ff0402 0x58e1a584f30779 0x5d623f82c50bd1) (w 0x13920bcc2bb12c9 0x7fe27981fb87f2 0xb34355420190ae 0x113c01784928457))) (q (q (w 0x2c640808bd514b6 0x12c41e181070056 0x2dda15dc031018a 0x12c41e182bb0916) (w 0x11a428f8a5b14ee 0x314083802b1632 0x236215dc4850062 0xb146c642c19322)) (q (w 0xb0427987f9059b 0x1aac3a184e51ba2 0x3842548a6f0e46 0x41c52d846b092a) (w 0xf2601882bb018a 0xb041e5c70512a5 0xa9400984118cbe 0x190c2358665050a))))))) (q (q (q (q (q (q (w 0x296c53b80290792 0x41c01584690a3e 0xf2639182bb018a 0x245c279832509c9) (w 0x114652f8012864b 0xe14001863900ee 0x3840ff88570ff2 0xac53b8029092a)) (q (w 0xf2415d80c5020e 0x2a2014c3c9018e 0x3a8c67f80310706 0x67408e833f0672) (w 0x275c4c940c793ce 0x158c11f860f05fe 0x279c06383250f3a 0x1d0c3788a2f09ca))) (q (q (w 0x12a435583210cde 0x122c4b984c50996 0x125407082bb0052 0x11ac53b80230202) (w 0x11a4291840514b6 0xc406281070056 0x41c2498a5a8047 0x8c25783c70786)) (q (w 0x24d446c4029818a 0xc2158468818f 0x41c01489f50056 0x12bc26483c71926) (w 0x802014c0c50046 0x13920ffc0e1090a 0x2ada100c4f3164e 0x4d40988883121e)))) (q (q (q (w 0x145c28e84f30a66 0x1d0c3a684e51302 0x7fc00880e10d56 0x41c0158469080a) (w 0x8c2598485092a 0xe5405442bb818a 0x2332054c031185a 0x2a415d89010402)) (q (w 0x7fc26580e1090a 0xa452d846b095e 0x8c56584b30202 0x8e24a80c5020e) (w 0x1c5a014c1ab0fd9 0x6a4403409f813e 0x6a440740a99086 0x326c21341019096))) (q (q (w 0x1802083c853108a 0xf3c11541ff93aa 0x131401788688403 0x12c44e9851f083e) (w 0x1214321844f0966 0x139423581fe8577 0x3840818cd914b6 0x31415d80c5092a)) (q (w 0xf1c20c84ae8207 0x121475081fa83ff 0x12cc0f981f103ea 0x1254070841f0846) (w 0x8c08180ff018a 0x7d62358a7a83e3 0xf0c2598485160a 0x3140ff842b095e))))) (q (q (q (q (w 0x8c08181c303e2 0x7fc215805d032e 0x1760f880c50046 0x7244338a29001d) (w 0x148c00981970396 0x3fc02e8421185e 0x1760118103018a 0x125407083cf09d1)) (q (w 0x80402e84688207 0x35e202ec49501c2 0x147443841f18386 0x47c23484050a46) (w 0x40c0cb80c5092a 0x67435587430e9a 0x3362081c02300ba 0x7ec01180ff090a))) (q (q (w 0x314259849501c2 0x7ec291819683f7 0x8c081802b08d2 0x303a081c05d033a) (w 0x12bc1e183df033a 0x8c0818003018a 0x67461a41fb80ba 0x40c0fd802300ba)) (q (w 0x1763d588448047 0x40e0188393190d 0x10e36d80310085 0x1ea419085511849) (w 0x7fe01883cc83f7 0x32100c03113c9 0xc4005400d8062 0x1e01880068017)))) (q (q (q (w 0x2dda15dc03116f9 0xc429f43258062 0xf260188bd48707 0xfc21e6c0311735) (w 0xc437f43f18062 0x12660188a848847 0x29ba257c0311835 0xc464344b38062)) (q (w 0x132e0188d32898b 0x1c7a266c0311aa5 0xc441044cf8062 0x135601889e289a7) (w 0x2862285c0311f39 0xc44ef45238062 0x15260188d308a7f 0x25ca2a5c0311c69))) (q (q (w 0xc428445518062 0x159601889c28a13 0x112a2b9c0311a81 0xc4687444b8062) (w 0x15de01885ca8aeb 0x86a2bcc0311d8d 0xc40b6421b8062 0x6018800082db)) (q (w 0x45a2c6c0310bfd 0xc40b841178062 0x5c617f87788063 0x28b216fc0eb05bd) (w 0x331c26245cb823e 0x9b22ecc8010762 0x129a2eec2a3151a 0x8ac25b80b51246)))))) (q (q (q (q (q (w 0x12c04283d50e8e 0x25c205ac6390da6 0x32f468c44a79832 0x11ac4ad852f199e) (w 0x12de279855f0ab6 0x17fe3fe8b9312a9 0x2644300c48510ad 0x198e1c288428c87)) (q (w 0x40a34dc48511cd 0x40e16c862f071e 0x18be1db83b91501 0x1a761db83b51ca5) (w 0x3ada170c2e10c5d 0x296c65d848b05b2 0x2c340cc8703130e 0xea4464462f833a))) (q (q (w 0x16242fd82a905b2 0x1edc2af862b08d6 0x1d144ea870d0eb6 0xedc1d984f309c6) (w 0x2a6c24288e70c5e 0x19dc00084b28c5f 0x1a7446e841f039e 0x8144238975116e)) (q (w 0x1cf437889fd1a02 0x211c07b89810e8a 0x2e842c040018c5e 0x1d04395896108b2) (w 0x18be1dc83b50766 0x18bc27184f30d35 0x446d83b3076e 0x22da170c2e10003)))) (q (q (q (w 0x432382e10e52 0x83c3a985868003 0xecc00082e1911a 0xccc4c040018772) (w 0x131234dcac50b0e 0xb6462882d90722 0x17341a588c90d3b 0x16b42b2800111ce)) (q (w 0x1a6c33746af91b6 0x18bc34dc3b90766 0xecc17080010d5e 0x2abc2d240018772) (w 0x1cac3c4858108b2 0xecc3378667158a 0x447083b9076a 0x1a6c0df83a88c5f))) (q (q (w 0xaa4190870d0e7e 0x17d424587e90bee 0x19bc56285810b12 0x1e242d285bd0766) (w 0x447083b90cce 0x17d631788db076a 0x17dc2fa82d91191 0x16042d285890b7a)) (q (w 0x19bc3338ac50f12 0x23841dc83b50766 0xee41d982e10002 0x12145a288e68003) (w 0xb863a983b90766 0x238a1dacd2d0931 0x2602000c00105c2 0x28bc2c3860f066a))))) (q (q (q (q (w 0xecc337873f158a 0x600083b70772 0x228a170c53d0649 0x4d40c440018002) (w 0x38c06943b380fe 0x2b344b140d38002 0x14fc2fc40e38b46 0x247c6b78794876f)) (q (w 0x14a4064815c8773 0x21b44ba8c2082bb 0x15220f3c71703ce 0x98408c8a8d1426) (w 0x18be13e84cc8beb 0x139234dc9bf030d 0x12c63a46af8852 0x2d0c604833d1a02))) (q (q (w 0x1bfe00083fd0de2 0x22bc3fa81bf1ac5 0x2e92381c91b11aa 0x1c5e13c82b90562) (w 0x1f4a0d7c1af0749 0x14d479741b98372 0xefa38fc64b0dfa 0x1c145e7873d9946)) (q (w 0x20433a47418cbe 0x1d023a2c001010e 0x7142ca474f873e 0x20c14986fe8b2b) (w 0x3dc31c83211102 0x62c6e981868eab 0x11ac6db47958002 0x286c66747c58a36)))) (q (q (q (w 0x1fa62c5862a8fa7 0x147402583ef0e21 0x13bc53087770a2e 0x13be000849f09ee) (w 0x1c460ef81e51c19 0x23d23fbc4f30fed 0x13d42af48219322 0x115e0ea8456905b)) (q (w 0x11c41d98d870d45 0x1aac37e864b0d1a 0xf9424e48318002 0x1536000854d0d46) (w 0x17d22bbc7d30aed 0x23523e9cb43023e 0xb5c46a48479d22 0x20d40d28852909f))) (q (q (w 0x21ce1df88d490e3 0x9c41128e0f1eed 0x21cc118868d05f2 0x1aac3698771106e) (w 0x230c429890710f6 0x446a81a3106a 0x8c608f81468347 0x21c4457815110a6)) (q (w 0x3b140a4c14902a2 0x251c4b84887895a 0x221c41a887115fa 0x12b40a485270a5e) (w 0x214c07b891b1186 0x149c29786ee910f 0x121448d84ad0292 0x32147628e749113))))))))) (q (q (q (q (q (q (q (q (w 0x67444384ad0292 0x221e45784851112 0x22262428dd10c95 0x143038aef0c25) (w 0x524256852d110e 0x181c30985670012 0x5240048005110e 0x115437e4887895a)) (q (w 0x3a243dd445592fe 0x3ec44347bb8a5e 0x1134109868081f7 0x407b8b59067a) (w 0x22361c280fa889b 0xc2c1bc8a8f1c3d 0xc2e07d838b01f6 0x302419e82931b19))) (q (q (w 0xa4e33786eb01ee 0x235414989ef10a5 0x3a42149c6290d1a 0x4c149819d032a) (w 0xbc444688d50616 0x22bc00280091852 0x1eea07dc14901f6 0x32343608197039a)) (q (w 0x15d44788cc10b3a 0x197c3ad88af0daa 0xdfc11f84c10026 0x13a2149c14901f6) (w 0x17c2185c709066a 0x1254307830b07e2 0x1d0c52584050a5a 0x158c355869f12c6)))) (q (q (q (w 0xa4c4898335915e 0x3ec1bf823f110e 0x147c1f840fb8292 0x68a260c1490527) (w 0x1de448941a398e2 0x4c44388c305fe 0x35dc2608ab48a3f 0x36ca260c1490a3e)) (q (w 0x244c24a869f1496 0x147e44381490aea 0x230c1bf823f0f39 0x101428f88af05fe) (w 0x5242ba89130196 0x5241498529110e 0x130626088ae8527 0x147e0a482931d89))) (q (q (w 0xd0e52f82050685 0x2ad4004819b01c2 0xbfc26081490526 0x15e2149c8871186) (w 0x2ba22bcc1d11d4a 0x230c17f86c9047e 0x14149851f18e2 0x3ec45784c1110e)) (q (w 0x130674481ba8527 0x268228fc5631225 0x6a445780bd08aa 0x23c440b8e8901d2) (w 0xfbc3af40bd90a6 0x1a0c3d3846d07aa 0x18e4099808508aa 0x4355872d0da6))))) (q (q (q (q (w 0x15e47ac801281d3 0x20d407481ad11aa 0x1a343758e51067a 0x21ec05586ab0cde) (w 0xa4c05e88f1120e 0x221c07d88c305fe 0x387a055c85301ee 0x22ba05ec36306ba)) (q (w 0x3e5443940ab8156 0xd760a480ab01fa 0xaf437e8de50ab9 0x241c43d8c9f1c3a) (w 0x72441a80010fea 0xd041a381950386 0x2cb41ae8f9511aa 0x3f432f875b0526))) (q (q (w 0xd7645781490156 0x387a2bcc7a315cd 0xec416882cb0722 0x3843268ae7067e) (w 0xbfc1ae8149032a 0x221c07d88c3115e 0x130447846c18156 0x1fd41ae88170526)) (q (w 0x7340708ae68527 0x52436082930336 0xd7444380fb1186 0x3d6419e44c18156) (w 0x5240e6819501c2 0xbfc33786eb0156 0x221c07d88c3115e 0x15e414984c10026)))) (q (q (q (w 0x221c07d88c306ba 0x295409f89790157 0x235459a87f481f7 0x52641a8f49036a) (w 0x23f40a4894d1111 0x4fc055811f01fa 0x156a07dc0fb14aa 0x6e20a4c9791cea)) (q (w 0x1a5441a41b98692 0x66c33b813f080a 0x23f4355874d000a 0xd240d742938156) (w 0x4c15482a4835f 0x3bec0dc83a906bb 0x20d41028bb90fea 0x205c1a481af0676))) (q (q (w 0x6bc1cb88d4835f 0x197c38283210de2 0xa4c07080c1115e 0x3a240a441af81f6) (w 0x1d6c07d81af0373 0x65a0d7c0ab0cbe 0xfec04d4293827e 0x235466b885506a6)) (q (w 0x6740e281c70fea 0x21ec32f87050526 0x23f407d8817120e 0x40d788f10156) (w 0x3a2438f409b915e 0x6bc04d88351cea 0x235204dc0fb0156 0x1d9c38683851e52)))))) (q (q (q (q (q (w 0x2ac457838d0372 0x26c46180fb102e 0x6be10782de8137 0xa4e4298cc112f9) (w 0xd4e2058b8f1a75 0x19ea1fdc001148d 0x434044c18002 0x19ee00086828af3)) (q (w 0x2f02340c00110f1 0x43a846838002 0x1c5600087148d83 0x1c6a3a8c00113d5) (w 0x435d471b8002 0x19d600086748d77 0x1b1233cc0010cf1 0x420b46c58002))) (q (q (w 0x1eee0008898882f 0x31ea43cc0011129 0x437048878002 0x82600082088dc3) (w 0x2eaa067c001019d 0x46d648898002 0x22560008d86911b 0x35f244cc0011485)) (q (w 0x42e248a38002 0x135e00084d68b8b 0x129209ec0010279 0x418444a58002) (w 0x22ae0008dcc8613 0x300a45bc0011189 0x427e48bf8002 0x37e00080de89fb)))) (q (q (q (w 0x1e92106c0010419 0x44c747a58002 0x1e9e00087a6918b 0x2323cfc0010f3d) (w 0x413b408d8002 0x23260008a1684ef 0xc12033c00100cd 0x417d43058002)) (q (w 0x236e0008a0c85f7 0xf2351c0010d45 0x405a403d8002 0xc84378833a8003) (w 0x2d645780131eb2 0x1a9a36ec1670db9 0x15b403346a782fa 0x52e719814a80cf))) (q (q (w 0x1e7a177c2ef0be9 0x49441b479f834a 0x22d445888a091bb 0xe941628de691bf) (w 0x2386190870d1b1a 0x238e45786590fc5 0x210a0ebc42103ad 0x12a424c4421945a)) (q (w 0x13c427686c091cf 0x1cac3af885b07de 0x216e32f875b0cce 0x221a476c6750ea1) (w 0x34ec2d2888784ea 0x1d4c68648f98816 0x24261f787a6920b 0x247607884df0d8a))))) (q (q (q (q (w 0x193435586051d29 0x18161a880eb132a 0x10a61f184350851 0x186e1a58c050c35) (w 0x1f0c1ea8ba91155 0x247e2078bd09157 0x188c06882f70645 0x19e435d869306aa)) (q (w 0x307a068c2150d86 0x188c31a857d0b8e 0x8243c7875106aa 0x1de451680b30cea) (w 0xdca059c6670f12 0x1b4a104c37100a2 0x230a10ac7710662 0x156a17bc9971162))) (q (q (w 0x27544d684e51a12 0x1202191c7050e16 0x19d4399806f00fe 0x14c429986a30d76) (w 0x23d41a8880c8c47 0x17ec11c836a8c6b 0x8e616c83b11002 0x213a1b5ccb7185d)) (q (w 0xb945ce469385b6 0xe4c1c784470d77 0x25a2223ce71033a 0x30ba1c1c4950706) (w 0x1b0e6bc8987161a 0x261c00780fd0edd 0x3bb4391819d1af2 0x1cce4c38e20801f)))) (q (q (q (w 0x210a2cac0fd0b29 0x2e623b7c8b5035a 0x2a9c190484f9a7e 0x11cc0d3492385fe) (w 0x24ce17d80a2924f 0x1dda4aac2050e11 0x17c4032477787aa 0x98c2124965902e)) (q (w 0x10962f988ae84c7 0x17ce54a89570859 0x35fc6c686a504ed 0x49c5db864b0ebe) (w 0x116c218875e84ef 0x1a96355872d08da 0x255e46681371169 0x641f286750d45))) (q (q (w 0x4c4289845908b6 0x13ec3a843e58766 0x1a341d988951062 0x38e4421445b8d56) (w 0x206c0d4885692d7 0x123e070848e92e7 0x19a42c48da310a5 0x42c19e466991ca)) (q (w 0x4a085c2ff187e 0x45418e497595f2 0x9041238898822b 0xc843478373106e) (w 0x26063238d2686e7 0x27e003800b013d 0x11924c2c3970f2d 0x7a45c8498d8aa2))))))) (q (q (q (q (q (q (w 0x5ac009498f83da 0x267e16d80129327 0x1a2653986890cdd 0x26860ca80fd1e49) (w 0x26840a0813f0ec9 0xcbc1b8413f9a06 0x1d1433e88970482 0xe841a38341041a)) (q (w 0x4fc419414193ba 0x3c6478f8f17036e 0xe5c09fc19d11a6 0x45c58f8d50836f) (w 0x205408bc391072a 0x4fc0da87f30362 0x2cd2197c1b71066 0x340c197876501fa))) (q (q (w 0x6d43f981b1102a 0x6dc4198aed027e 0x1d9407e8198827f 0x45e0e58d03022e) (w 0x22b41c8812d1aa1 0x244c0d8c1cb0d76 0x1fcc09f86fd08fe 0x15f419e41b7822e)) (q (w 0x121430e82ff0c16 0xaa42f585890cb6 0x137448b836717ba 0x72c456813f1322) (w 0x244c23f81b709d6 0x1e6408b87f30362 0x1bc434f8a4b0cbe 0x8c0cc432f8642)))) (q (q (q (w 0x26c627f86829343 0x12f44898903122e 0x10fc2c48bfe937f 0xaa417f85eb087f) (w 0x26fc1b38bdd090a 0x6c4489847f0cb2 0x6dc3ad879909d6 0x22b409f832f0cbe)) (q (w 0x45e08b87f30396 0x45e08b83851181 0x1d6c47f893b08b5 0x116c36941b18cbe) (w 0x3dc09f86d2836f 0xcbe456811710a2 0xcbc09283971065 0x45e460811710a2))) (q (q (w 0x45a197c4570025 0x47c4bd4117870a 0x270e08b8ce0937f 0x1bf24e7c08510f1) (w 0x4fc4efc97f173e 0x45c40a80eb1386 0x3ac3a388ef115a 0x270c08b8815115a)) (q (w 0x1bf457b88e4822f 0x33a413f8fc09387 0x4c4369427f8546 0x5c00c870893c7) (w 0x104e1dd841293cb 0x27a6028805312c5 0x1b1607784df0d89 0x4a12ac2550025))))) (q (q (q (q (w 0x158455949eb951a 0x46608c8012941b 0x285e4ab894d1199 0x229a04cc0991201) (w 0x18e250cc8a50dda 0x11ac442445588aa 0x286e29a864a910b 0x1f4a50ec7d30025)) (q (w 0x1f4e00983a5125a 0x88a2fac5f50025 0x88e203867b1a36 0x1bac39f861b09c9) (w 0x1d4c6e44407927a 0x12c21a86ae8c37 0x192c3a183e30032 0x1aac4bf86d30c72))) (q (q (w 0x107443788f70dfa 0x23ac43584288d5f 0x6422a864b0dfa 0x139436986390096) (w 0x10a64bf86ab0e86 0x1d4222ac6db0ac9 0x25fa110c2210e6a 0x23a236dc4291a96)) (q (w 0x3ac39f841d1746 0x96239aca190cde 0x28ac00942598596 0x24b671886748ea7) (w 0x1fc0c480530eed 0xfbc2388ab917d6 0x3d41fe873f0e56 0x19bc333864b0dfa)))) (q (q (q (w 0x24f61ea87470642 0x25fe17f849f1175 0x20647d0899d0311 0x2866355874d0d1a) (w 0x37fa511c5150671 0x101c04c436186c2 0x1cfc7cb80998e7e 0x1e8607b87a0880f)) (q (w 0x11cc1ea83ef082d 0x1b9470c4417998a 0x1fbc0744a298fc6 0x1c4451480f71bc2) (w 0x19bc097872d158a 0x2b0a3f7c9f70d56 0x11cc514c4ed09e2 0x2b9430c83d5198a))) (q (q (w 0x28ae46188b9117a 0x214a521c2a91385 0x211442b8c9b077a 0x2343518658948f) (w 0x3dc73e4a558cea 0x97c0ad810e94c3 0x24f4452415b8eb2 0x3dc45480f710ba)) (q (w 0xb3e1678b2294df 0x1b1636289091989 0x23d448b840b0c31 0x24262798dd1153e) (w 0x1a8c07780f51259 0x245c441849f0f9a 0x3a8c54f80c710ae 0x1b6a063c4f109e6)))))) (q (q (q (q (q (w 0x15b43a846db94de 0x158c04285810cea 0xfbc5d4840f18ca 0xf5430c8473082e) (w 0x2faa496c711198a 0x11ec37e4a6f8876 0x29ce33a877a88f7 0x8140518a331209)) (q (w 0x3dc3e14a81847e 0x7840ef829a9507 0x2a264f38138950b 0x1e1a04fc00d013d) (w 0x2fac1154a959686 0x9f613e84c4954f 0x12ca556c4f3116d 0x22dc4594aaf8c2a))) (q (q (w 0x197c3824ab39152 0x2ade23985b0956b 0x23d4480891b122e 0x2ae41ea82509587) (w 0x240448d847304a3 0x94478a4ac991ea 0x1d6c64f86fd1e26 0x1aac3a1872d0cbe)) (q (w 0x2b2e16d83b684a3 0x215c47a8f710ff1 0x2b9e35589910d1a 0x2bb631c84f300f1) (w 0x215c47a807908b9 0x1bf44c8872d09be 0x229203cc6ab15ce 0x23d222ec0f70172)))) (q (q (q (w 0x10a2573ccc512e2 0x447a4aed95da 0x10a42798aef9106 0x215c64d866c95ef) (w 0x80c33d876c95f3 0x1f3e3e7890e8edb 0x227c412879f114d 0x146a3cfc8a910ba)) (q (w 0x10b2229c75f08a6 0xc8446689010e1a 0x2c4e44a854c95f7 0x243c45989171062) (w 0x20c6355868d0766 0x1e3c2b583531205 0x102c2808674962b 0xecc45488ad0ea2))) (q (q (w 0x2c5258cc6ab0d1a 0x2c7458c81b1112a 0x24ec22988310a62 0x1b4c1d98ed9135a) (w 0x1aac3468189010a 0x23d42f988a48363 0x5f446588b918c2 0x1cfc67c84608be7)) (q (w 0x27b4356840508d6 0x127c09b898b0236 0x1c1c75180988237 0x231c44f842d01ee) (w 0x27fc2334099916a 0x20c633a81b28e0f 0x1f8c3b3806f0e1a 0x1c1c235848b0fee))))) (q (q (q (q (w 0x217407780f50236 0x13cc5308e7d1152 0x3b0a08dc49f026e 0x224c1df470782fa) (w 0x4dc45888b29317 0xb1423f899893db 0x231c44983bc9333 0x3bc3d243bd9d46)) (q (w 0x22a442e88ad11fe 0x4dc1a5835506ae 0x5b426484ae93ff 0x29864868f3303fe) (w 0x204c7098d611471 0xefa51cc8810466 0x2144624b158a2a 0x18e415f82c300fe))) (q (q (w 0x380c0094b1f9b1a 0x142628481ce9647 0xb02593cd2d0401 0x2b9c48d4b2f91a2) (w 0xbfc74e4ae792e2 0x2cc646388b31072 0x22ba163c357058d 0x2cde32f8705085a)) (q (w 0x2d1e2b6856f1635 0x3ddc57e807f1129 0xdc25a4c6c10ea2 0x10b444f4b4d848a) (w 0x49410a877c96af 0x62a10ac65f0e0a 0x26fc3694b5d81e6 0x18e44e786d2937f)))) (q (q (q (w 0x3cc076867a939f 0xdbc19e4b5f939e 0x2d9e701891a96cb 0x229c4528d810361) (w 0x21643a68785113e 0x176c32385770d56 0x2dae08f883696d3 0x223c4fa84c91d8a)) (q (w 0x227c46e88250a8a 0x2da432386f7047e 0x2c7410880b28993 0x20e441782ab149a) (w 0x1a945428d8d1066 0xa9c04481250266 0x277432f87b70eb6 0x31bc51640b38642))) (q (q (w 0x2ce059817d11de 0x237413886b3058d 0x3874092877d00c2 0x197c38288250166) (w 0xc8434786ab0d1a 0x217445988a9114a 0xd5c1b787a480c3 0x19942de8d7f0146)) (q (w 0x182418182f90c3a 0x151457584950c1e 0x21744568baf00c2 0x28bc44f88a91166) (w 0x2da448684c90cde 0xcac1ce40618bb6 0x29e429f85211906 0x16342e48d1914c2)))))))) (q (q (q (q (q (q (q (w 0xb1e55a842c8167 0xe76030832b918e 0xaa416a82db1471 0x4b4583817d0166) (w 0x15dc76e826300c2 0x2ce32385c90b66 0x15144fa861d0ce5 0x15dc11f839d0166)) (q (w 0x2ce03086470dee 0x1aac3a681370361 0x6c421689008363 0xcac2f9865f0e0a) (w 0x2cc20d8c8590f0a 0x1a3c32f8705085a 0x158c52842638642 0x2bac24a860f077e))) (q (q (w 0x98a1cec66f145e 0xcac17f839d0a8a 0x18405981b1121a 0x107c04c40618bb6) (w 0x2660308647134a 0x107c459811b114d 0x2ea059c647134a 0x101437b823f026e)) (q (w 0x1c1205dc647134a 0x240408dc42d0d22 0x26405982ff0176 0x1bdc4d2823f083e) (w 0x2d5a04cc0610c8e 0x2ce46383210e1a 0x258c2d2850101bd 0x2ee47f8a09002a)))) (q (q (q (w 0x119423580c70df9 0x1d343c280bb080a 0x158c42c88190d1a 0x240448b81370d56) (w 0x31e2ed817d121e 0x282c2c0850f0c75 0x11a423583cf078a 0x1e1405d840508ca)) (q (w 0x216440c8ac5145e 0x36044568baf0cde 0x1842ed80c7114e 0x31a05dc0b30132) (w 0x2ec04c8061058e 0x3b3429440bb8166 0x2d4a063c11f024a 0x1dec39083cf0826))) (q (q (w 0x13c33a84c108d2 0x1b4c0c480f501de 0x113c2ed8405018e 0x1a34441890f0a1a) (w 0x98e3378ac50d56 0x258c1228aff1165 0x19bc5628a2f04c6 0x243c44189170ac6)) (q (w 0x9143ce42638bb6 0x3bc3d288a30cfa 0x26fc1aa835701ea 0x146427987cf0cda) (w 0xcae456865f0f6e 0xcac2028e811321 0x21643828785085a 0x2cc05d82630cbe))))) (q (q (q (q (w 0x106a030c0610132 0x11cc3414099892a 0x22bc6628b1d09f6 0x22cc45288a90272) (w 0x197c3cc875b00c2 0x98e4f689008177 0x197c38280bb085a 0x540778a188177)) (q (w 0x229c6c08a0911fe 0x23dc33e432b90ba 0xcaa1cec1371146 0x197c3828263085a) (w 0x10c44ce432b889e 0x544a68e6301de 0x168c19580ba8827 0x2c546c6432b8166))) (q (q (w 0x231c4878b671166 0x106e2d183210d1e 0x10c63cc84fb1361 0x1794260c46b039d) (w 0x2c7427d86828993 0x2d1c2398bf5198a 0x148421688a48a43 0x18420d85a3166e)) (q (w 0x197c3cc875b0e0a 0xf3c6e88b548b1b 0x107c6968a770932 0x12642c584c88933) (w 0x163420f85b30b7a 0x197c35587990e86 0x184195841b0c8e 0x98e13188c68657)))) (q (q (q (w 0xcac03081b1115d 0x34444a89ce8363 0x2f0c1ec87510e36 0xafc161891f0b02) (w 0x13ec2c5856303be 0x2fd46628ac704f6 0x2ec0d88b4708e6 0x17cc1318b1d0166)) (q (w 0x197c3cc875b0e9e 0x21643c2866f158a 0x215446240bb80c2 0x2544122824d011a) (w 0x282407980ed15e2 0x245c49a88b3026e 0x5f448788831202 0x1aac346865f0e0a))) (q (q (w 0x1014280808c8363 0xa345ba8469008e 0x27fc2134047889e 0x27941e780470026) (w 0x229c5d7843d168a 0x2b140be88ad10ba 0x6c439e89990cde 0x197c05d844f0166)) (q (w 0x6c421680610656 0x1c1405d844f0166 0x1d5a023c32b0cbe 0x247c5e1853b16be) (w 0x158c66284bd042a 0x246c47a8cb31166 0x197c3ad8883122e 0xb0c00f80d08177)))))) (q (q (q (q (q (w 0x2d1448f8bc3057e 0x2c742398cc5090e 0x22944548baf158e 0x1e1432f875b115a) (w 0x19bc562858b124a 0x2cc05d873d02c6 0xcac42c87850e9e 0x2ee023850d00c2)) (q (w 0x1254292841910d1 0x1514305860f0c3a 0x22cc598856305fe 0x1a3c3378a2f122e) (w 0x3ab461f40d18642 0x1d3c65188af0026 0x6c60eb866f0dd6 0xf3c233846b1321))) (q (q (w 0x19bc5628baf168a 0x2cc06881b1058e 0x11c030832b0176 0x1e3c15585c6808f) (w 0x18615388a31b1a 0x2ce12282790b4d 0x179205dc06f0311 0x396a068c42f0b7e)) (q (w 0x494530882905aa 0x8fc41b811f12ae 0x191c76e86f70b9a 0x255a0d8c047116a) (w 0x856071811f177a 0x22d4325863f15b9 0x47c294895684c7 0xcae29788df04f7)))) (q (q (q (w 0x1e142d2840504c6 0x106e4698acd10b2 0x22d413a82150919 0x188417c89b8842b) (w 0x14bc5e18215174a 0x234c21b841b04c6 0x22d443281b1159a 0x19bc56285db11b2)) (q (w 0x21643c283210d1e 0x1c543c94263808e 0x10bc1f4889d09f6 0xce220dc75f0c96) (w 0x13ec3a888a1112a 0x1d7c325842f07d2 0x19bc37588cf10ca 0x1e142d28055116a))) (q (q (w 0x101419580a310b2 0x2b3442c87850b4a 0x1514414405591a6 0x123410a8957024a) (w 0x12d43184215916a 0x22d409b81250a76 0xc0c06f432b8a5e 0x20dc3b88189002a)) (q (w 0x1e4c389832b0da6 0x85420d8bc30b8e 0x22d446780550b7a 0x1aac34685db11b2) (w 0x21643c283210d1e 0x6c44698acd04c6 0x11ac1604055808e 0x236426c83cf08ce))))) (q (q (q (q (w 0x37e465866f158a 0x6c608f857512ad 0x23344ab86cd0d91 0x16d4202841f047e) (w 0x1aac3a688b50b66 0x283c6e28188842b 0x11ac23383cf0362 0x8542de8cc90bca)) (q (w 0x191c29088cb01be 0x1d6c46c88d50b16 0x1aac346865f0f32 0x168c02a866f158a) (w 0x26413d40df808e 0x49441485451d8a 0x28bc45a811f12ae 0x26642c87850cde))) (q (q (w 0x232c58e845b1141 0x197c3ad88cf10ca 0x23427f8eb0842b 0x92412686750d46) (w 0x219407185011642 0x1d3432f875b119e 0x854227887f0d56 0x1e1446980d1116a)) (q (w 0xf3c32f879910b2 0x162c5668583003e 0x228200fc66f158a 0x331458e84fb1692) (w 0x233c43288cb17ea 0x21fc0714215916a 0x38c124845081c7 0x7c466821503ae)))) (q (q (q (w 0x1e14068875b116a 0xf3c32f879910b2 0x162c2c1820509b2 0x1b4c3378ac511aa) (w 0x2b3446980990312 0x15406f86ab0d1a 0x331200fc04711b2 0x3602023c47307ca)) (q (w 0x262c09b8901058e 0x346259846680ab 0x411583cf11ea 0x220c28688b301ee) (w 0x234162843a81bf 0x22cc6358c090f4e 0x4443c8b23051a 0x186447a81d70eb2))) (q (q (w 0x220c487812f0266 0x1cb4346865f080a 0x37c48d86ab0e86 0x3b1437d84950952) (w 0x47c06388390a8a 0x6cc24040c7824a 0x1cc455c84e307a6 0x149c42e88a3092a)) (q (w 0x14bc21a80f701ea 0x26444b8897b0f9e 0x1d6c382811f09e6 0x1aac3a1865f0f6e) (w 0x1544c580c70bb6 0x2acc65140df803e 0xf8c36084c30cd6 0x3dc293849509c6))))))) (q (q (w 0x1f3c4bd852f086a 0x1434279899112e2 0x197c3db875b024a 0x262c06386ab0e86) (w 0x37c00f8055023e 0x27d43088edc80ab 0x1d3429a8452818f 0xb1433840df8d56)) (w 0xafc46240e388fe 0x6ce6c6807f0586 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,34457706628753263606095894),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,864775250758606864),(9,1425454),(13,13097638680886774136866),(15,9150449853950691901471),(16,130868802688602808906743815),(17,14161666199),(18,1368201),(20,981863889644036127),(23,136905372663886),(24,65893320168535212176932979),(26,995382389537398817),(27,70125667467950870095929479),(28,1067473522304442515),(30,1022573837736314440017636876322),(31,9187428918740993122419),(32,16712081601),(33,1085496717980836020),(34,56220806644775441016283158),(35,3925385819705789055908942782879184890057973787),(36,567608602161276519391558844322060475514897),(42,74960485203536580266156059),(43,1085481873298555055),(44,508950192293535761),(46,1116998271307612190),(48,152464612714521546332034976020544144793606),(49,111834272372428192889913394),(50,1540297597712261145),(51,4132543599405718667321),(52,132505983500321),(53,83567246057496),(54,544986136809234464),(56,123323051687098433394622482),(58,136355616784589),(60,9150512888954258849824),(61,355814610353643537),(70,193132550029904561722414415878),(76,475425194379431181811578036251),(77,131952066846832),(78,8080606254972510920768),(79,6641602578040927420449),(80,62871669612204502599942280),(81,63229167231018),(84,837756402310529057),(85,131956093378672),(89,13355924648405873598509),(90,1080959575597187094),(92,66195551326150159122030615),(93,10551681742394114580491),(94,8855306451825036828784),(95,9150517408498885935224),(97,2031731),(99,72846451592403980247220338),(100,120960977551507),(102,837755302262030369),(103,15089589791726120427526),(104,132505379922118),(105,15089589791725851959306),(107,8121098296),(108,1540282205757677647),(109,119307615756342),(110,14563565622),(111,3357663223379833077775),(113,4169432570757491458065),(114,120410080764061),(116,247611886318882384585349578770),(125,1080951332012187760),(128,981871590386647073),(129,1085473624813707417),(130,1117025214578155693),(131,74962256118040382444666910),(133,93695994037013331371630617),(134,105563586494497),(135,9150427329908933083256),(136,1058448728514551943),(138,517946395895013407),(139,15705055338),(140,129205167005742),(141,36572404385814732716982304),(144,7121271961655010533406),(150,16174653495),(156,131955220480054),(158,222846737750257574251306500102),(159,15704342561),(160,4828538746751685027472768763911684393686802450),(163,30238717501466),(164,106394327545113238834118744),(165,864793943195303969),(170,8080511661237051899962),(173,74961481332280641000095864),(174,66499000662538279307149450),(175,842266599142613106),(176,8043645193032022056987),(177,544997681681326112),(180,11807033205445018714167),(181,132502896590993),(182,1099010816001925296),(183,11745353782),(184,517972784979566639),(185,6493974576208207290504),(186,1657386792527601681),(187,9003096596441435095246),(188,508936997617000465),(189,7121231430358211436574),(191,63228025987101),(199,66196326467762455615684746),(200,716157013416132753),(207,1288061931101593625),(208,1116958680433287194),(209,594269254159224484082668666898),(211,66196436616743308373516302),(215,1396182408629706777),(216,71032029719199367100096539),(217,153824246800682805661130817378852448362502),(219,164713282785576419195440857789105092943898),(220,12987588811659330912368),(221,48383813427217),(231,129207314809039),(235,14698537099),(236,1121528809910419486),(237,1558308699163549722),(243,581894085043632815187193544719),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,87421711753355),(249,95117554827398),(250,1117012568382341152),(251,8043618171440163872792),(252,71032029719193326229643328),(253,927820691297132586),(255,14228750536),(256,14832853192),(257,194621209395299),(259,10588678822130062974990),(260,172627285393419),(261,1612355193629237289),(262,71946493673768975580257750110984880142),(268,9150301219222755262584),(269,8670987648569691291822),(272,6936866365004294652354585824919622),(273,32702370422051609810656532087336656914115534602246),(277,5503500310),(279,70730204155719030103605295),(280,85215842402335),(281,1117005970171084857),(282,2028466292354015876860243641253894),(283,8892393613450479476850),(284,74962293083605373946167448),(285,1085481322602963049),(286,9187564034978701901982),(295,10994520702001000833034),(296,8855419053361935286360),(297,14905446625006609326090),(298,102815948431406),(299,56826525286097205055880275287808753670),(300,129205569708205),(302,129207784399021),(306,1058448727440711795),(307,1747458235386396716),(308,8634062610483520036979),(309,1053937981860438154),(310,1053944578930204810),(311,1585329197416120397),(313,104584702257691367454269459),(315,247615816508527365535605973021),(318,810744701695385768),(319,614091105900306076778926309551),(320,72846451646437280171016364),(321,8633913992245505245318),(322,130307833077937),(323,100953386305342292135370766),(325,130302598029450),(329,72543149947066435747659798),(334,788223404620783751),(335,16443531378),(336,129204361732241),(339,355810211233259546),(342,130872714015359927998365718),(345,188024609169430),(349,1121526064285843656),(352,1116998266073382944),(355,66524816007200),(356,2271877482961575959455378239143952),(358,62126769307665),(359,132503701938349),(367,1396182408629633049),(368,75264487762128770334032072),(373,8892389103802531561616),(374,72542633523834856305410182),(375,8670866033785418539146),(379,72543592795026647973027871),(381,2332747007690961654941349126127650),(386,143617366974359995321851920390),(387,12322933991428730314766),(388,34456525915544701768908806),(389,103367400810117992437702707),(390,102816485367922),(391,95117956620319),(392,12483715218),(393,842269348257161331),(394,98968060182643),(398,442401),(400,432),(401,11843796068308227457046),(402,9187559541275551695048),(404,837755300316143642),(406,1080969473349263407),(407,1121502420356177966),(410,72543629544399607316701226),(412,11437499272096421175318),(417,70729023424457031457062934),(425,901329760518984575620118863948),(428,8855364999168605503520),(430,11140472878),(432,75263602079690012673384598),(436,12322780866295170981919),(437,6457112614907715666058),(441,30225322453890247807942662),(442,3357667741823739887645),(443,846816880412603439994594844697),(445,4169432585602509176864),(449,8670956116774759931987),(452,864774695030104087),(462,4421711386238358975924283461820422),(465,4362534960),(466,175926222979104),(467,175926222913568),(468,1441187618644951072),(469,1053944571010342955),(470,105563317084184),(473,10551947481160811274251),(474,1058466323049865418),(475,1085497266796888209),(476,2454441465010640245104871907622946),(478,74960485203562970760036384),(479,4362534944),(482,66526628151328),(484,136903761952921),(485,15201234088613458075680),(486,14832697501),(488,43435608506390),(491,12619077197076688879623),(494,34155991723241357808361504),(501,176477790994464),(503,1504253408134668358),(504,120410416431258),(505,1117005970171084832),(508,343),(509,264949393471234821048244518918),(510,3547423),(511,10402357298),(512,14508844000472858901004305),(513,1058466322848080019),(515,1042420474522751468967538647062),(516,129207314784371),(520,9150449830858599030816),(521,470969905621178988249440804485897151242255),(522,85219869155383),(523,479174403896110729694757163301665419558943),(526,63228026224662),(528,6862900422988104187930),(529,986400482003206258),(530,1080966172868739123),(531,508942495779250208),(532,927789903897681942),(534,1441218405574565920),(535,1630361895557537869),(536,1020099166546638286250096402512),(539,196819158507561),(540,1116976274834063392),(542,8043618172533098151950),(543,75263602093176069053628466),(545,111611974221965),(546,86446239720617418101612566),(547,8892199925128042250273),(548,105563317338135),(549,1085495068377948360),(550,6287836671725785502693573783601162),(552,1053944578527281198),(554,9187564045425337557070),(555,1121502421832638609),(558,8080601748070253977623),(567,13245271208861257801798),(573,62128313147424),(577,1441214007528063023),(578,2039922),(579,62129386946608),(583,5903674239153686896663),(584,136352327991353),(589,13960339531),(590,481935193277063238),(594,299616249814134615263167111197),(595,12987219482404220510300),(596,120410819158130),(598,120410684416114),(599,120410617741466),(600,116562393710707),(601,132505379938511),(603,871580818505882146705422680094),(608,129207314800721),(610,810744701695393960),(611,136895842115635),(613,106114953126063),(614,98967590625448),(615,986399382491603098),(616,1053962173465280683),(617,1117025212967813320),(618,869293695874433163),(619,1837523629790265373),(631,3858483556694910338239653052761086873103908870),(638,1837523629521862681),(640,409868250168680467),(641,106394622638973023098208288),(642,8892118861434395500689),(644,132506923524303),(645,9187564045974623625361),(650,52174531574135881825906638357912756270),(652,199018785882147),(655,1080992561147805795),(656,111234162457371460030292000),(657,1121498023584948377),(661,62265066808017147323080719),(671,132505379938449),(673,1085473625417654417),(676,98967791960232),(677,98967926169768),(678,117269752556261899925921871),(680,116562259992721),(681,10551893420373029634070),(682,1585317102519705677),(683,193520221225040),(684,8043483057952845250653),(685,193520221224992),(686,193520221159456),(687,193519952724000),(690,1121528814138654798),(691,1917155),(692,2040035),(697,98967590600871),(698,129207314800794),(699,1085496717980942542),(700,1823976541990764550),(712,183632065863759),(714,716158662683549841),(715,13282196226605859799080),(716,1116998271174115361),(718,8855364976076176875535),(720,1117025214578426056),(726,132506923425997),(727,130305953980587),(728,58829979648079),(732,1062978719843696715),(738,4021867640762111950892),(741,85219332284463),(743,1116979579207753758),(745,1099002567986659442),(746,864793393505976353),(747,1116998270368808993),(748,869291496851210400),(750,1053944579198673034),(754,1657386792527921232),(755,1657386792527921200),(756,1657386792527724592),(757,1657386792259289136),(758,1085497266461343889),(759,486447589735653418),(760,131955220676679),(762,129205166882862),(766,1950094375933706257),(767,47758178202940250400227358),(768,86869472591902),(770,544998782736457753),(771,842271545871089778),(774,14831714336),(777,8338914725095779025010),(778,16443416690),(779,111230326070575913064988720),(780,183626025787466),(781,53881371811887),(783,6369290704535133238451407776104475),(785,152463117617017165790162741837097605390342),(786,1675403390463148084),(787,1675405039931916340),(788,3506368),(789,1693419987324829752),(791,12080996520),(793,12952453148),(794,9150512885651294593079),(796,17594266599438),(800,19647110820264355939139598),(801,711631418656292894),(802,8634058125027646464134),(803,1859699),(804,396360752371597334),(805,6174736416),(806,30790016974870),(807,48383209693215),(809,11408957479),(811,116010557792371),(812,1585329197415661585),(814,1585329197147611168),(815,413),(816,134704872964250),(817,106113475756062),(819,424),(820,512565512764768055430463553566),(821,66528238829624),(822,66524816015392),(823,420),(826,1751918947952836614),(827,13893189766),(828,1769933346462318598),(829,1841990940500246534),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,123623216746345976574361610),(833,7464226349789387342307110337249352),(834,15089887040847405711394),(835,770202957992124550),(836,2454453844411180780945501382295586),(837,66528037437488),(838,3514655),(839,3547451),(841,797233351043711040),(842,1558295503815794717),(844,837768498281513018),(845,2176904969476343283734),(846,1085496715765997740),(847,416),(848,14206428078128464511811598),(849,1747451637243011144),(850,43435876941838),(851,981886983817388059),(852,3383583),(853,428),(855,8043298378475171471382),(856,102815075917963),(859,108208011521547041943896094),(860,14794739135668052885538),(861,1085473624411078809),(862,113652751966364216383438932),(863,10671570977),(865,788217906391654553),(866,3925385790960969948497283780361125748380262423),(867,3186987),(869,58031464922817449188122638),(871,2398292928205697630240),(872,129757070663794),(873,17594266632214),(874,30239724224526),(875,70730278001253119375802483),(876,594269252609454745176567570470),(877,7600770190337284243487),(878,981886975428763675),(879,11437526296992653131814),(880,930967483754975380807849967688),(881,96718529974000387191210001),(882,927820691699654671),(883,1445686270402805791),(884,990912328773484659),(885,3449143),(886,63228026224719),(887,8120926240),(888,3547447),(891,132506923581610),(892,1017933926604693618),(894,5906235424),(895,8782565626241584057686447997763590),(896,842269347921617011),(897,9150666030033287381040),(899,927847081589350431),(900,63229099819046),(902,3547457),(903,3285353),(904,24025620515),(906,1824012830304206920),(907,32946032782360415232712738),(908,9150296677684942733342),(910,1080944184179867760),(911,8855419053354955046941),(913,105563720646689),(914,96718234826095207838384153),(915,112443752355270242700001330),(916,1085496717980688559),(917,3481935),(918,3514703),(919,4126125166018348756270741029803800078183661602),(921,475417337985142375432093515840),(922,981897976182669337),(923,63779392733266),(925,8892398117600668303566),(927,3449175),(928,9150666030027985248288),(929,3514711),(930,14351922699557398528015),(931,5906227222),(932,1116979578671136801),(933,70730204155719028157448218),(934,3514715),(935,1117024653345677344),(936,1747451636638908488),(937,1121528812326428718),(938,282269976141709984770254176287),(940,1116972981198831736),(943,6174670880),(945,106114214731921),(946,1053922586415644778),(948,193524852006992),(949,544992733207773209),(950,34458297014635613919461382),(951,864793393640194081),(952,3959832602),(953,36574175367834596490395662),(954,1085496717980950733),(955,5302206478),(956,58827831918639),(959,50033148035101),(962,3416427),(963,104580717454789895864631322),(964,3481963),(965,8634062628074497925234),(966,990912327095312498),(968,355801964828901393),(970,1002817873374779577945752330262),(971,5756041755717075517473),(974,63229099851818),(975,981886983817576479),(976,11437499272096353927199),(977,131951596797975),(978,17780452830676257114353342652107407378),(979,224307083681868),(980,26391433527334),(981,1116979573368815646),(986,102810579066934),(988,8855220860884946976800),(989,14942272545964605792262),(993,1540294300586860566),(994,104579721240475249228259354),(995,8633918497494601515146),(996,8120926288),(997,206716307144817),(998,414381197456834591),(999,206724829847640),(1000,8634062628076712738963),(1001,581888338144524674517537390623),(1002,30239791374350),(1003,9150269686871960772624),(1004,981870490338172944),(1007,120410483581133),(1008,99516406693921),(1012,1693419987928809528),(1015,7600707120149345599519),(1016,355810211233259542),(1019,193522167316512),(1024,106115020226720),(1025,106114617491601),(1029,106393515609144219029667872),(1033,1116998270368292880),(1036,50032946708506),(1040,1117005962654892064),(1041,14026743900),(1046,193519415459865),(1048,53171574250566330924441094829604159494),(1051,3959767066),(1054,128655344099466),(1055,8634058098081557733406),(1059,1080969474289303585),(1063,1058456975187476648),(1068,3408064),(1069,2028463813753669703988146765815836),(1071,80273610948662),(1073,837749804301860922),(1075,864771402066083904),(1076,1099010266179010764),(1078,927821796849270862),(1080,1080950782457413665),(1081,1080969471201837088),(1082,517972786321743919),(1084,15089702383366206349318),(1086,6107160601),(1087,13893156939),(1088,35737886392352),(1090,596758430023418982762189094944),(1091,32945368614000418885812230),(1092,6937411062852820588326743819542562),(1093,8892195431967533416464),(1094,14942074387581001416719),(1096,747790743991915079250703941679),(1097,1116998273186873401),(1098,14351814606019314769930),(1099,64473683330876377718920003313610309666),(1100,247605841542286926641138581510),(1101,4464580488582167724070),(1105,14351832620417824284678),(1109,56826829492521630394729225313650393103),(1112,63225878470682),(1115,4464625538324350304288),(1119,34155844162791320274092061),(1124,1010265461218705530133435113501),(1128,1080977173152145472),(1131,74962255910863810308276280),(1133,6368924221388166768519781139169286),(1135,864793390754562074),(1136,1116971880008917024),(1137,12987588770973104914464),(1138,66527433523256),(1139,986405429940125810),(1142,247613398103517339262421909510),(1145,8633940980851142033446),(1148,60149737269758787654810196241998233606),(1151,409860003831472150),(1154,63229100097574),(1156,100954456603874664086356057),(1157,8080583716077813628950),(1158,1117025213437550707),(1160,1116991675178483832),(1162,8634067138824910782578),(1164,12013682803),(1166,6774572423738324184470014956683287),(1167,13355924648407215857675),(1168,11275575354),(1169,63225878470698),(1171,66196436765362096076742670),(1172,13893189833),(1173,11142342353119804121105),(1174,3992312564940877653064587737644526421070315551),(1175,70729060313450380912541810),(1176,1117024659184681049),(1177,284758551490980750714017726498),(1179,129206509478033),(1180,2941215),(1181,1585317101915709472),(1182,34760307059095530882990111),(1183,85772108693537),(1184,9150666011342126841886),(1185,1585329197147168785),(1186,1080966170586767418),(1187,2892063),(1188,238048629882912),(1189,3088695),(1190,63228093358106),(1191,70730241049186286936604787),(1192,517946396431958042),(1193,11807033179050900578336),(1194,91816939315270),(1195,8043645209524696244251),(1196,8633913959253377761318),(1197,1080950781651853342),(1198,720663361889706131),(1199,594245071879327059109264850984),(1200,3481959),(1201,58830449360938),(1202,103372012942031269265276983),(1203,66528239034456),(1204,1058466873409683663),(1205,837756402578964513),(1206,12987377073200765804561),(1207,4464621016581371461646),(1208,193522167414816),(1209,1116979579208007713),(1210,869295893890867246),(1211,1360117327257264170),(1212,1080983767806247005),(1213,986372986695319574),(1214,17044175241230),(1215,8043618148895544500275),(1216,8892389091706695680115),(1217,122105197422654854925770786),(1218,7121100817171582337057),(1219,87971601784967),(1220,1585329197147226129),(1222,116562125734033),(1223,8670951612621752713350),(1224,8120827936),(1225,132502560841774),(1226,544999332492271641),(1227,8855419042361449373723),(1229,111834272372469974331555890),(1231,132503030603822),(1232,116012369576095),(1233,132506923630800),(1234,132506923581642),(1235,238048629948448),(1236,10536615994),(1237,86871955210270),(1238,3514721),(1239,2892097),(1241,111834272372477670913065010),(1242,83020846162008),(1243,2951834866403881902094),(1244,8633940981403917746226),(1245,788222854126764065),(1246,3416379),(1247,986336699053498390),(1248,11142342363015744405542),(1249,8892123343588780605472),(1250,6862904954082770862138),(1251,120410416455834),(1252,12765628834750780792858),(1253,3481903),(1254,195611453197918226425913270294),(1255,123615579906890551083130902),(1256,2810143),(1257,120410416455795),(1258,3383639),(1259,842266599142604915),(1260,103375628089504462335557650),(1261,70729244708812631705010206),(1262,3547439),(1263,113805359317014),(1264,986399379404505203),(1265,409845160357314579),(1266,63229099368455),(1267,16643727414),(1268,58830448975883),(1269,1417262),(1271,120409073901718),(1272,842260551895662682),(1273,8043708243432174190624),(1274,134156593750236),(1275,927820690223259674),(1276,3383631),(1277,2892111),(1278,3416411),(1280,1080959577744744480),(1281,2744607),(1282,711652312129069086),(1283,481917599077490714),(1284,409860003831472142),(1285,66526359715872),(1286,196828219596870),(1287,1612355194635993126),(1288,108207716004299957996929054),(1289,102816485294234),(1290,1053929181941620766),(1291,65893541556454353273356319),(1293,50033684906013),(1294,86446866914363999456067615),(1295,96723216208178766948991008),(1296,355816809846661131),(1297,427446162770274953533887961668028731867158),(1298,3481969),(1299,98967590600758),(1300,55497419007054343473995775903800057926),(1301,7140235196974780696416994732752928),(1302,58827831894042),(1303,3449203),(1304,132506923434153),(1305,132502963200105),(1306,986375740105891990),(1307,8634062630277010899082),(1309,119852807610407),(1310,1085473625149415478),(1311,13893156945),(1312,981886983818403975),(1313,8891875627465185828896),(1314,4464621016580431929376),(1315,74962256118040385196130334),(1316,11409743918),(1317,3416435),(1318,11142315338119445266446),(1319,7674638261117061898385),(1320,9150639008432972570679),(1321,10201784459),(1322,32154296149511649499722228245633590960677097390086),(1323,203424281813093),(1324,87421510418571),(1325,114363102060679),(1326,13577312604387119996975),(1327,1053944579131490442),(1328,74962293205216857603391603),(1329,1116976274834137143),(1330,936862529195171882),(1331,9150639005139001606187),(1332,120407194804371),(1333,990912328639144095),(1334,765698801762885662),(1335,560804450630305894261677483576710272204806),(1336,1612342547366469679),(1337,1625818158386462726),(1338,129207784136843),(1339,129207314800838),(1340,8892393606303452627088),(1341,1117012564824948768),(1342,7018253522754801600073995938955290),(1343,864777997994369054),(1344,8892123371081873383531),(1345,12618090910407562027039),(1347,8634062628074900676755),(1348,136355549659190),(1349,15839494325),(1350,1433773),(1351,11745444009),(1352,414379548592177181),(1353,1053944579131490459),(1354,7018421895296153359879682633490458),(1355,80273610948654),(1356,347),(1357,15772016779),(1358,8633913992795529773191),(1359,136354072313945),(1360,132505044328583),(1361,247615513981974117185715519494),(1362,1630366294207971370),(1363,2332724715400046393904149307670534),(1364,896339316432751875460639875102),(1365,986391134678106271),(1366,544998234658734112),(1367,1103514413884366962),(1368,14026506272),(1369,9150098533045770829856),(1371,62129588363343),(1372,188022394601551),(1373,594274090083935937877033230476),(1374,66499000662541577908961344),(1375,1053944575104409658),(1376,66196437121191554804023440),(1377,9150666053127998390392),(1378,3449191),(1380,7140255032426715793203330640969816),(1381,1085497266796880017),(1382,1053947873639292992),(1383,1062978719843836079),(1384,6980124710),(1385,9150566947543755210784),(1386,35737819152409),(1387,108207494769468566795665455),(1388,129207314784410),(1389,93698613920561147794612262),(1391,108207494796490164559937583),(1392,8043618171435868438560),(1393,120906233092572646318964786),(1394,8855364999164310536224),(1395,12987624852554332733472),(1396,11745443974),(1397,8634067138824709456076),(1398,9150512881250160861206),(1399,614080523592990807280446595094),(1400,4243233054552609906714),(1401,74962034838187291305508920),(1402,10551893411576601034759),(1403,74961001388125214858272790),(1404,9150449838554173669406),(1405,9150566950837860884512),(1406,10551803340134145040406),(1407,4126125166018348756270741029803798977933754400),(1408,1080899648321085472),(1409,188021186420761),(1410,114363102462091),(1411,129207784661197),(1412,129207784562893),(1413,87421443293329),(1414,10738720915),(1415,120407261962397),(1416,8634058125025498710151),(1417,145657470278598398939005237911994838999050),(1419,13892804747),(1420,318519417110368479424967466094091122761734),(1421,1657386792527921231),(1422,1585333594590093344),(1423,18777373877036475300431007980816949270),(1426,864793386929291296),(1427,129207449116879),(1428,109413152407687),(1429,188021991727129),(1430,87421510402081),(1431,9150666037733089607712),(1433,112443752355270242096283730),(1434,106113543618705),(1436,515044718053547161499015979146),(1437,106114684551225),(1438,1049444827861950624),(1439,1085481872358973600),(1440,13577312604387052888111),(1441,1288059732145463322),(1443,202317723639887),(1445,94904624852840169098043423),(1446,1414189110826254381),(1447,11437382185103179309094),(1448,132502896558225),(1449,891425031574052343069222174790),(1452,1396146674501828639),(1453,120411087610010),(1454,10551785325735635435527),(1455,1012658830597341971164761939978),(1456,102816149790875),(1457,75263602025646816876478609),(1458,93693927983656080322551830),(1461,10402357290),(1462,936862532685258887),(1463,10738720791),(1464,1020120928945452853645913292880),(1465,1085495067505336465),(1466,1053962173465280650),(1468,120960977551387),(1469,120960976511003),(1473,55497419007054343473973257905663180870),(1475,1288114709270364191),(1476,842260551895662646),(1480,8670987648019868237962),(1481,10604445719),(1487,13892198471),(1492,1540294299177181203),(1495,128650578780214),(1497,13356040359),(1498,7600923328665922953231),(1499,3506241),(1500,87421711761553),(1501,109411608748178),(1503,15637733510),(1505,1630361895557636173),(1506,106115221422129),(1508,13318999609771288756258),(1511,1441214007527989280),(1515,1414189110826254383),(1516,231455318769777),(1517,134156593627341),(1520,87421711753363),(1523,130306826453197),(1525,284756435243629658348332335110),(1526,226503757791264),(1528,869295894964723857),(1529,121510666248348),(1530,62128313196576),(1531,8670987639222433071242),(1536,7600923336362504347690),(1540,1288059732145463310),(1544,10551947470167238508575),(1545,10551947455322220896270),(1547,11745443879),(1548,86871888756769),(1551,13355929156955920621615),(1555,941365585442832528),(1556,98416425255046),(1559,96217066455174),(1560,87421510426759),(1562,120407261962379),(1563,8855274904080005603375),(1564,13651113095329869160503),(1565,15235244200),(1566,136347495292967),(1567,11437499272096421175334),(1568,29922832695026112912244742),(1569,1414224298956513335),(1571,1540276157839499295),(1575,120410684514451),(1579,8043496572600890507354),(1581,15637995654),(1582,14564253830),(1583,1121528814205796553),(1584,8043708259925788049435),(1585,927828394320977935),(1586,183623811194894),(1588,1085495067438088337),(1589,1540279456575709215),(1591,7600896314770914394139),(1592,8855274911783164182555),(1593,1504264403250921486),(1596,7600923336362504347663),(1599,102258473951255),(1600,1116998271308333089),(1601,837756402579759239),(1602,986376289995923603),(1604,810742502202261534),(1605,864790096045736000),(1606,102815008759955),(1607,7084391984856363483200),(1608,11409866798),(1613,1116998271307816990),(1614,129207784300717),(1615,131955220938833),(1617,1117024661869035577),(1618,132506923630768),(1620,1053944578930204827),(1621,70729023469513376347193503),(1622,806231754809622662),(1624,13825007670),(1625,9150666037728257966112),(1626,71032730812578761746538634),(1628,1121502421899878560),(1629,96768768532615),(1632,8855364983772758269967),(1634,1585329197416046624),(1635,12416573609),(1636,1657391190910009392),(1637,8892141388778314014750),(1641,196825936887846),(1642,1540344332862292050),(1644,16644243545),(1646,986380138286637190),(1647,113259898937422),(1648,128653061865561),(1650,8892199937224012447774),(1651,9187347845151808798750),(1655,131955220422710),(1659,927828388281180175),(1661,414375150545666077),(1664,1396146674501730335),(1665,87421443252359),(1667,183623743823889),(1669,12550651937),(1670,1612351895698735142),(1674,1612345846505332783),(1675,11812593703),(1676,132506923434160),(1679,1053962173464789126),(1680,1053956123936522411),(1682,869289297358077982),(1684,6936831699963037726526991224619014),(1686,129207314800841),(1687,72544220132995625224077456),(1690,15772278923),(1692,1053962173465092266),(1694,869296994207989818),(1698,936862535504175239),(1699,12322906976431257542670),(1700,8855148803289835233310),(1701,113260301443102),(1703,810742502202212376),(1704,1053941280395296874),(1706,927840490828922958),(1707,113254932537383),(1708,1396148323769171987),(1711,23878056036510077672480790),(1713,544971292731113504),(1714,1878064270491967514),(1715,1085496716772778129),(1716,96768768680071),(1717,175929981149209),(1718,1058470171944280203),(1719,123617129618052973334986786),(1720,102815008792721),(1721,720663362091032723),(1724,87971601817739),(1725,8043645190834743615543),(1728,981886976972283931),(1734,4362469408),(1735,11878801440),(1737,1558295504352665629),(1738,112443752355270242096021554),(1740,869291496448450713),(1744,108816532174566936275124262),(1745,1085495067438227601),(1746,6288294709540321106910483858055195),(1747,14353179240691906969638),(1749,702645112874147868),(1754,134156593750109),(1760,1116978473857392668),(1761,11812519982),(1764,1612342547970449455),(1768,136355548889177),(1770,9150310227519171952656),(1771,1121528812259319953),(1773,10551893420373096783894),(1779,1116971876787626000),(1785,11142315338119982219311),(1786,119852807479319),(1788,2398328961401165758495),(1790,105557411487767),(1792,4464621008333423632416),(1793,62126769430560),(1795,85771571175457),(1797,1693419987324641335),(1802,1012665177679264895597375979554),(1806,4362469405),(1807,1080962878159519856),(1809,13651108582384392953911),(1810,864741160529420315),(1812,108203325485551235583369263),(1813,105563720744993),(1814,981890282352779328),(1816,12765628834200420605963),(1821,13208386729564038422575),(1822,12550791307),(1823,13208413754458659807279),(1824,15235293352),(1825,9150639005135377129515),(1826,132506386440369),(1830,7600896314764337471503),(1831,8855364976073895190575),(1834,1080969473886650401),(1838,981883686357368922),(1839,86871888822305),(1840,1117005967486820430),(1842,9150566947541339070491),(1843,1116994972370542650),(1844,810742502202146832),(1851,74962256181087485202907192),(1856,13893189713),(1857,981886983817895994),(1858,111834272372451282633768990),(1860,131951596798041),(1861,102264782659642),(1862,85772108242972),(1863,132506721845329),(1867,106394327428013047157358624),(1871,172634801659954),(1872,1116991675178483801),(1873,136351924822074),(1874,869290946692645017),(1875,1020120928945452853645913292879),(1876,1117012562409136157),(1877,34156102417216048789192733),(1879,981871590654828571),(1880,1585329197147217937),(1881,183626025787406),(1882,105563720712225),(1884,864793393237540897),(1885,842260551761551505),(1886,13355960682152842616874),(1888,86871888109601),(1889,927847086958428193),(1890,120410617389210),(1892,132505043869767),(1893,7674750846159474008204),(1895,9150427321111833264248),(1896,203417369329699),(1898,114363102224523),(1899,1666395091227074610),(1901,132506923581613),(1902,1085496717980680366),(1903,70729060313450381449445510),(1904,132505984000176),(1905,113262583144512),(1909,83572547919905),(1910,105563586428961),(1920,8855279415932480438384),(1928,981890282486972449),(1932,1053947876525031457),(1933,1085462078800461854),(1936,8892393599154747941024),(1937,9187347845150869159969),(1939,837765199679455391),(1941,1121502421832769696),(1943,1080983771161509969),(1945,132506923376816),(1946,1080977170870444062),(1956,1080949679992610849),(1959,1121502421430042769),(1962,1932106368723574816),(1963,842269349062525062),(1964,131948911910951),(1972,11812552750),(1976,10551893412126692392977),(1979,10551803340134145040398),(1995,103371201222221288081719318),(1999,1504317179809054790),(2000,1558308699096301594),(2001,1117021358502338659),(2002,132503030800430),(2016,1053956124741828779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16820d0c0550341 0x2c7412b421587ea 0xf5403f89e71032 0x2d0c454885d114a) (w 0x1d0c32f875b1bea 0x1aac3468189002a 0x1bc418424d8da6 0x172410a89a280df)) (q (w 0x2c141f08622842b 0x1d421589710fee 0x122c2328467042a 0x22a442e806f0fc6) (w 0x9346fa8b4301de 0x1d6c3468189002a 0x197c35586d30e0a 0x2acc457406f8bb6))) (q (q (w 0x7c5a1807589e6 0x1a3402a81a100de 0x28344d1401f8d56 0x3dc459406f8aee) (w 0x2c7425c88ec8343 0x5f41198cd500fe 0x1e94456424d92e2 0xd541ab824d039e)) (q (w 0x25c4336846b086a 0x22a442e89e71322 0x1d0c3ad8b4301de 0x1aac3468189002a) (w 0x1b4c32f8c7f0342 0x149200fc01f00aa 0xedc1008c27018e 0x17243688f331a32)))) (q (q (q (w 0x31e565801280ab 0x1fda0d0c0f70565 0x18544fa424d8982 0x3ccc25983cd04c7) (w 0xe6448882d51462 0xafe16d85ec84f7 0xb560c3811f1215 0x22d44668dfd11fd)) (q (w 0x10c41e24303803e 0x2ae2195c65f17ea 0xd5e762849509e6 0x23642798dfd137d) (w 0x13ba00fc01f0606 0xf5413987c301ea 0x1d0c396868d0dda 0x2a8a139c6ab0e9a))) (q (q (w 0x21403f874709ee 0xc0e28e87770306 0xf544e4840b07de 0xeec21a8682878b) (w 0x16fc21a85e48777 0xf8e0d6801e879b 0x60c07a822318c9 0x1c441e28747081a)) (q (w 0x2b14355874d0e5a 0x1c20c1c4a10cde 0x13a403f80b70cf6 0x1d0c346818d15ea) (w 0x2ae40c1830280e3 0x1d6c27982730aaa 0x1aac3a687430cbe 0x60e3e287c8816f))))) (q (q (q (q (w 0x4c24586930bf5 0x16242c5807d108e 0x60c29986e11a52 0xf3c1e983db092e) (w 0x101c4be864f18d6 0x2dc76188a101ee 0x19bc3db87430e9a 0x23344ab865f0d56)) (q (w 0x5f439188cf10ca 0x7c1f188d909e6 0x13cc327831c816f 0x2f620c1cee311b2) (w 0x13cc3cc879b007a 0x7c1f18182807b 0x83c0c780128307 0x75c45a87a1040a))) (q (q (w 0x6361e783e31142 0x234a0c7c48b08cd 0x1b844b4826f079a 0x162c4b384bb0a8a) (w 0x12540c6818f11aa 0x1bac1e783d318d6 0x1d6c3cc87b70e86 0x197c355866f0c9e)) (q (w 0x13cc0be87231c56 0x60c45080b711b2 0x15da00fc3e3003e 0x3dc35740b78ad2) (w 0x1d5c352853a8307 0x2c7c5af84bd030a 0x21bc47b86fd0ebe 0x1b746c08133026e)))) (q (q (q (w 0x88e16183a8831b 0x21e406980850315 0x251445c40d38266 0x88e1a3822284df) (w 0xda2139c08516b9 0x1b1c33a824f07b2 0x16941a982750f1e 0x258c3c2893b0766)) (q (w 0x14043ad868d0e5a 0x197c355840b10b2 0x218445c8abf1182 0x14041d986748587) (w 0x102c346854d07b2 0x1aac37e849d0ebe 0x218445c826f1182 0x191c2bb4303917a))) (q (q (w 0x2b940238b4286a7 0x22ec45c88c3113e 0x197c3ad88bd10c2 0xda6355872d0d1a) (w 0x9cc0d9818d0311 0x3cbc47488a711fa 0x1aac346886f11ee 0x3b4411a88a4831b)) (q (w 0x3e8436d84ed01de 0x5452b849f01ee 0x63447f8a09026e 0x1d34517835306d2) (w 0x12140be86ab0cde 0xb0c45d41b3803e 0x4dc54a42358bb6 0xb0e355874d0d1a)))))) (q (q (q (q (q (w 0x128c2264353846a 0x247c05980630c1e 0x23ec6c682ff0ac6 0xd4c43788e9114e) (w 0x19bc51786eb046a 0x632031c8590f0a 0x6cc03183690586 0x24f2031c01f090a)) (q (w 0xc1c31c418d8f4e 0x6320d9c6ab0e5a 0x6cc07a8879120e 0x1a3435286390312) (w 0x11b442d41b38d56 0x241c0d1818d02ce 0x1d0c1ea8ba902fa 0x232442d418d8d56))) (q (q (w 0x1d6c0c68473168e 0x19ec1ea865f0f32 0x2ea40d9808500fe 0x636355874307aa) (w 0x1eb424a84ed1665 0x6144518ec50852 0x22e40be811f18de 0x68e3378a2f10d6)) (q (w 0xf5400086c517e9 0x1d6c45e88c304de 0x1c44355872d0cbe 0x34620d9c66f158a) (w 0x29e211ac5c90a16 0x1cba161c5c9160e 0xc1e2b183bf0166 0x19ec5f5846d1191)))) (q (q (q (w 0x2ea4115807f1156 0x30245a1827309e2 0x227c36d83d501ee 0x5f445e88611172) (w 0x1d0c346865f0eb6 0x15ac6ca43538d56 0x4bc1a087b301d2 0x3dc5a18b59139e)) (q (w 0x1bac355868d05fe 0x1c22074c66f145e 0x3a445683d51a2e 0x1c443f782db046a) (w 0xb6e3378ac50c6e 0x5f401784eb0db5 0x307c07a806086d3 0x22b45d787f10d4a))) (q (q (w 0x3a40098edd19ee 0xd4c1b4871105b6 0x19bc56285db0c6e 0x18c32388590f0a) (w 0x3632030c01f02fa 0x2f9c33242db860e 0x183c30e849510d2 0x21740c643078c16)) (q (w 0x170c2f3418d914a 0x15f462087a71446 0x23ac4788d570ac6 0xd0433d80e90346) (w 0x4bc0ef821f002e 0x2d0c3d083bf0096 0xd4c0c680f71812 0x1a34375868f0db6))))) (q (q (q (q (w 0x1aac33783210f32 0x7c31b817d0cbe 0x18603080630a1a 0x26fa031c3970f3d) (w 0x251c16a40e989e6 0x68e4f389de831b 0x22cc36980e91b01 0x934279818c85ab)) (q (w 0x26a44b5418d883e 0xb2c3f0809e86a7 0x6741d882d105ae 0xbfc326833f0597) (w 0xda618e80f702fa 0x131201ac5450069 0xe3c752809f05ae 0x5ca04fc19d0726))) (q (q (w 0x4dc01441738066 0xf161cb86a68053 0x2bca156c2ad0641 0x1d8c34c43d3892a) (w 0x2841fb846287c7 0x14f410085410aa2 0x10143f1839702ba 0x2ebc45785ab1256)) (q (w 0x1e1419089dd0492 0xf960eb817d0d3e 0xbfc578820f1b49 0x1bac12483e507eb) (w 0xf9619089dd0cde 0x754412819f1009 0x22bc49587e3072e 0x2774355868d0492)))) (q (q (q (w 0xfd408b83e50642 0x19bc37581170492 0x18ca0cfc32113ba 0xfd40be8cf71eee) (w 0x1aac3468249033e 0xc844ee866f0dd6 0x3604516419f822e 0x2d2c51d8da487cb)) (q (w 0x67c1f282ff15e2 0x1bac4ee868f022a 0x45c124866f0642 0x12246a2885e833f) (w 0x75c29684cf095a 0xfd624288b287cb 0x22a445783f7955a 0x67e009819f080f))) (q (q (w 0x2262206c4f506b5 0x31c415ac2b5055e 0x20bc6f9820f067a 0x2bf40998083072e) (w 0x67c07b8b431812 0x1a34009811702fa 0x277433786eb0d56 0x60436a419f8642)) (q (w 0x106e18e8a2d0492 0x67e0098117033e 0x10ae2348b2915d1 0x2412218c1250c65) (w 0xbe43d2858f182e 0x20dc11f8771015e 0xfdc369885d1152 0x22a40cf81170862))))))) (q (q (q (q (q (q (w 0x91422642f9915e 0x14b440f84050b56 0x183c30584951d8a 0x28bc37582ff0ac6) (w 0x91634f87850cde 0x14ec5e1857b0799 0x1ce43ab865913b2 0x1e643ad8879011a)) (q (w 0x1e1435587430cbe 0x4bc09981250d3e 0x20e2000c1370002 0x8ac26383cd872e) (w 0x84c1ed833d0b0e 0xfde3378ac50dd6 0x221ac397103d 0x3a44bd83f709da))) (q (q (w 0x1a3412280f71812 0x10d409781330d56 0x31c2000c11f024a 0xa340be8001072e) (w 0x3a946aa4001878a 0x1a340008b42848b 0x67c08b82f90d56 0xd7c1878d4e8003)) (q (w 0x5f4165836706ca 0x205c1c980bc85f3 0x244205ec2cb10e2 0xcfc06b89731d4a) (w 0xe5416582f9017a 0x40ce81a90722 0x2bda000c17d033e 0x2f624280f70aea)))) (q (q (q (w 0x84c31c8019141d 0x67e3378ac501e6 0x84e23c83bb0ebd 0xd6a187c3910995) (w 0x228c26586f3062e 0x5c10f84f5054a 0x3a44df820503be 0x3dc60487a116b2)) (q (w 0x1aac346839f05fe 0x494319866f0dd6 0x279c559421f878a 0x39921afc8af062f) (w 0x2f44cb88f7155a 0x410f848506be 0x73a05ec137023e 0x115c0e7cd2d0926))) (q (q (w 0x105c0618b93114a 0x22c442e88af160e 0x1b4c3ad872d0e86 0x5f4323865f0d56) (w 0x143405e80010b46 0x117412688b2843f 0x197c369875b01ee 0x405e821f090a)) (q (w 0x2f44588062843f 0x2f40a3421f843e 0x2f610f848506be 0x87e3f88d570679) (w 0xad61b782b512ed 0x15d410f88eb11e2 0x3dc31c87f10106 0x19bc375811f0266))))) (q (q (q (q (w 0x1a345a1832113ba 0x4dc6fa435f8d56 0xcf404182b486cb 0x28ec47b83650c72) (w 0x1bac09b8133132e 0xad619089dd0cde 0x2d0a0f2c1e50ed9 0x4c000835f056a)) (q (w 0xad605e86ab0d1a 0x229467b82871989 0x5f408f8d810436 0x13fc23d42878026) (w 0x86c20988a686bf 0xa9c3698189114a 0x1a34396874d050e 0x191c32f86ab0eb6))) (q (q (w 0x22bc42e80130b46 0x14a429788e2850f 0x1fc21b2c41f07ca 0x1d6c1b288a508ba) (w 0x4946c088250cbe 0x15a44594365823e 0x197c10d875b049a 0x18e03180b9114a)) (q (w 0xad400080bd050e 0xad414383650da6 0x2e605e80130002 0x11942a8848911cd) (w 0x45400940bd883e 0x20aa15ac369050f 0x1cb4759880d013e 0x1d1c47843658d56)))) (q (q (q (w 0x3dc0be83651ba2 0x6040d481a5063a 0xd96242811f0aea 0xb5c1ea80710559) (w 0x5f4441874911ea 0x1c6355831d01ee 0x1c415983971055 0x3dc3558743034a)) (q (w 0xe0c1154071863a 0x29dc33b83cf1906 0x69620f85751a5a 0x3dc0be836500e2) (w 0xad4242850d063a 0x1b52038c0010172 0x6041b2c20f16ca 0x1bac009831d01ee))) (q (q (w 0x2e403883678cde 0x10dc2c5835a86d3 0x22340f286f50b06 0xcf419d8d5905e6) (w 0xe7c149886b1aae 0x19bc56286eb02fa 0x20c355868d0aa6 0x69407b897d00fa)) (q (w 0xad4038801306d2 0x42d1817d0352 0x1c605c831d01ee 0x22c415682d70051) (w 0x3dc17f81150026 0xa605c8071063a 0xd94080809f0025 0x5f40c081370d4e)))))) (q (q (q (q (q (w 0x1bac038831d01ee 0x20da038c0b90cde 0xc3c080c2a3047e 0x10dc2b68372822b) (w 0xcec6ac81e515a2 0x606041807d041e 0x1c44be81150026 0x19bc3758ac50052)) (q (w 0xc7407b80010b46 0x345c19e40018172 0x19bc37580f70053 0x1c600082ff05b2) (w 0x1a940dd80d309f9 0x217445488a50dca 0x2e6355868d0fc6 0x8fc016887f12c5))) (q (q (w 0x75c15182a50506 0x209408188050172 0x2ebc16c81251b02 0x1c2426f86fc805b) (w 0xa9402b820508d6 0xb436981890dca 0x45c03886ab0d1a 0x2bb2016c00105b2)) (q (w 0x2e601680f7090a 0x2e41518a8d1f81 0xb5205cc00105b2 0x209408184851726) (w 0x2642069c17d024a 0x1214459827f1d1e 0x34c3c888a505b2 0x401680b90fc6)))) (q (q (q (w 0x2e651980a2805b 0xb645a88a8102d5 0x36ac02088388207 0xcec19f83970a86) (w 0x19bc3758b51040a 0x5ae2458056822b 0x51c09280f70229 0x20045468a26824b)) (q (w 0x5f45c981d50ec6 0x49406986d305b2 0x45c000802d0206 0x3dc1cb8044805b) (w 0x1bcc20640458026 0x228c11289bf01d2 0x21ac6f982f30676 0xe7c630821f1aae))) (q (q (w 0x277433786eb02fa 0x1aac3468ddb0642 0x34e07b86390106 0x122c2f685bd14c9) (w 0x2d0c174824901a6 0x4c355868d008a 0xb40098a2d0862 0xa2016c001022e)) (q (w 0x1bf2014c66f0dd6 0x15c2ba846b153e 0x1c407b848515ee 0x47c00082d9005a) (w 0x8fc34d4045826e 0xb6402280f70546 0x402022c4310002 0x116022800105b2))))) (q (q (q (q (w 0x402bc6471db9 0x160a038c02d008a 0x318451d87ed0476 0x15d40208af681a7) (w 0x1dc0f280d30203 0x19bc31c8ac50106 0x47c3f885a302fa 0x4c09b8133025e)) (q (w 0xb4022807101ee 0x1c607b86d30002 0x11743ad824d07e9 0x4dc6c081010cbe) (w 0x1140388057023e 0x1b4a069c02d0002 0x1c402b80d300c6 0xb6000802d008a))) (q (q (w 0xc7407b82d90559 0x418e82ff050e 0x9f41514045805a 0xb641658801198e) (w 0x4a02bc19d02fa 0x408b80570836 0x1d1c4064057805a 0x26ec1b1816b19b2)) (q (w 0xbe412c8801098a 0x6740be82d90596 0xd9c031c31d01ee 0xb400080570352) (w 0x1bac562818080e3 0xc7407b866f12fa 0x168c031801300e2 0x40d4804500ae)))) (q (q (q (w 0xa7c1614001805a 0x1b4416c8acb02da 0xc04443402d8b92 0x101430789630b4a) (w 0x14bc2938529092a 0x22e41818cc51176 0x28bc32f875b113e 0x230c34f87850cde)) (q (w 0x230431c89e5157e 0xf9c26b40458002 0x4f44ac8d0d0cb2 0xc04102808d0cf6) (w 0x14340eb834314be 0x197c3ad8861117a 0x27a4146866f158a 0x230431c89e5157e))) (q (q (w 0x13fc5994057889e 0x196428885310d46 0x1ec404686751d62 0x15c45d87bb13c6) (w 0x18e44f28045089e 0x22f455f89e918fe 0x1d6c460889f10c2 0x230c3378a2f0cbe)) (q (w 0x11608f828d0002 0x22e45fa80470365 0x197c3ad8861117a 0x230c355872d0d1a) (w 0x121407488c680c7 0x2ab446340718002 0x230c45e8045090a 0x1a3444f8b430002)))))))) (q (q (q (q (q (q (q (w 0xfea022c0010d56 0xcf4041830105ea 0x34e33786eb0c72 0x4062c7893301ee) (w 0x218445e8ad712b2 0x83c3378ac51182 0xe541f14103913e 0x1f9407388070722)) (q (w 0x114009889f02f2 0xc22073c0011186 0x20c03e81258632 0x1b4c31c833d0676) (w 0x83c08180e700fb 0x1bac44f80450026 0x11600088c30cde 0x39e4b5839f1351))) (q (q (w 0x116000804502fa 0xbd449983db07f5 0xcf44ac858f0602 0x218445e820f15ae) (w 0x2b1437588c1113e 0x463f41038cde 0x227c107807d0267 0x1f6000866f0dd6)) (q (w 0x1cc092c1250675 0x45415287e5040a 0x1c401486dd0096 0xb6409986d30c72) (w 0x1bac44f807d0026 0x1c602280010cde 0x1dc2c48da30fc9 0x1ce0be8ad71c9a)))) (q (q (q (w 0x81411f80b91a19 0x4c16c82a50546 0x1c4099863900e6 0x43378ac51182) (w 0x40be80e7008a 0x20c092833c808b 0x2952038c04b041e 0x1214463819f06be)) (q (w 0x15d445d89e300e2 0x47c031804b089e 0x1bac09986d30c72 0x230c32f866f0eb6) (w 0x444f8861117a 0xf6c3274063808a 0xa941028ea30dfe 0x1c400982d9090a))) (q (q (w 0xc8436986390dd6 0x18c000889f0cde 0x5f41cf83530266 0x15e412940638002) (w 0x1b543ea805104e2 0x14607680f3030a 0x1ce32f87990425 0x1fc0c4805318e5)) (q (w 0x1a341cb844480a7 0x11408f85750d56 0x28aa03ec1330da6 0x1f445c8ae5008e) (w 0x218445e81330da6 0x1d6c46180450b46 0x1aac396868d0cbe 0x27c4b5407f8002))))) (q (q (q (q (w 0x153c28b40b98152 0x22ec202841d093e 0x34d405c821b17ee 0x1d340318647008a) (w 0x1fc44f80f70d56 0xcba05cc00102fa 0x1d1c7598ea31c9a 0x3dc3f280b91172)) (q (w 0x1cb403f81ab0152 0x227c0be88c30d56 0x48c05d407f8002 0x131c7458c6a8173) (w 0xd441a688c71b42 0x15e40ea8781100e 0x22e47b882730fca 0xcec19f83b100fa))) (q (q (w 0xa41528301040a 0x18c44f886105b2 0x1d0c346807f0bb6 0x19bc56286eb0d56) (w 0x4cc36986390096 0x334c23340298002 0x1f946d1848b0b12 0x4c1078e4d00ee)) (q (w 0x2b1409986390052 0x444f817d0cde 0x27c76e402980fe 0x1fc014896b0152) (w 0x5f402280630c8e 0x1c40c540018002 0xa61fe86f1030e 0x23d431a8e610fd1)))) (q (q (q (w 0xb7c463404591e2 0x3aba031c20f100e 0x19e434b4071872e 0x210a03ec0150116) (w 0x1c203fc001032e 0x47c0cb807f0aea 0x22e16b85dc80e3 0x1f602580ad00f9)) (q (w 0xaa403e8b3b0675 0x9241078df30daa 0x1fc0eb808b0026 0x214441d844f011e) (w 0x27e08f81970002 0x27c054c9ab1d5d 0xc8437889dd073e 0x65c000807100fe))) (q (q (w 0x8b45d94071823e 0xb5c152897514ee 0x1584538407f851a 0x19bc56280130436) (w 0x1fe53b807f079e 0x25d4400822d0a91 0xa3416b82a50542 0x14d426e864a813f)) (q (w 0x1d341cb881d1b26 0x212c00088430d56 0x215a05dc00100fe 0x12146b383cf1422) (w 0x1dfc202846b08c2 0x1d341cb881d0d2a 0xbfc3378ac50d56 0x1bc410780bb067a)))))) (q (q (q (q (q (w 0x1fc42588430642 0x27e000809f0026 0x2fc417182dd1a79 0x2ee107833b067e) (w 0x28ec62b82df101d 0xe5c0b240e79202 0x30403f8d35022b 0x1fe04f8197166a)) (q (w 0x135204fc0010841 0x25d40458cc7064e 0x27c08b408b8026 0x1bc405d409f8116) (w 0x2cd4070808b0642 0x1c4045809f145a 0x256a038c07f022e 0x25a4297875f0b92))) (q (q (w 0x16dc2b0860f092a 0xbfc4a8823f0b76 0x107c421866f145e 0x26b4126860080ff) (w 0x47c03f809f8d56 0x17e205dc0010aea 0x16f4235895b05b2 0x101429785a50ebe)) (q (w 0x183c24a852d0a4e 0x1a7c3c2866f145e 0x210c17f8013142a 0xc843478bd70002) (w 0x442182ff023e 0x3e433d4123822e 0x135c4bd812b0252 0xe5c4b884f3103a)))) (q (q (q (w 0x1aac4d6848510ae 0x4421883b109a 0x264478d4125823e 0x1b546a48095025a) (w 0x210c12487db1be6 0xf8409241298002 0x48c08f89c70846 0x17ea091c0710176)) (q (w 0x214c23582d904fe 0x121442b8aad1322 0x4a4000884d0026 0x22c4092c32113ba) (w 0x210c05d81170246 0xed205dc0710002 0x30ba091c41f1342 0x2c342348bbb01fe))) (q (q (w 0x652094c0130332 0x29da095c1510806 0x7b44c381991776 0x4a4146821b0256) (w 0x2a4a094c1d7083e 0x4ae0cb8b0d06d6 0xac4038a3f1059 0x28b40aa89870332)) (q (w 0x4ac00986ab135a 0x65c08f81d70252 0x2ee05d8129022e 0x2072099c2ff17ad) (w 0x256c3bf8137872e 0x83c17d8a70827b 0x19bc5628aa90ac6 0x20ec426869f0f0a))))) (q (q (q (q (w 0x14d409b41658492 0x4f402088570dde 0x1b5209bc0011096 0x2561248df3012a) (w 0x1c605d8071026d 0xcf209bc11f032d 0x40a09ec2ff091e 0x5e6461819901c2)) (q (w 0x2c5c08ac0c10229 0x2ec0cb81990303 0x16c095407180e2 0x65a02dc1971a72) (w 0x2a6c61740bb8b96 0xb642ec4185961a 0x6620d2cedd0317 0x6ae0c282d91976))) (q (q (w 0x20b20d9c151032d 0xac402846308d6 0x6cc42f89870332 0x6ce0eb80011082) (w 0x10144b18baf080d 0x45c35589ad0366 0x75c09580130756 0x6ce00088410252)) (q (w 0x1fdc42f846b16d9 0x104459819702a2 0x210435589ad03ae 0x6ce03881b30002) (w 0x1014109c6950c65 0x21040b7889f17ee 0x29d40cb421f8002 0x229c323821f045b)))) (q (q (q (w 0x1d3420380011082 0x2ec009421f8d56 0x87c08b805b0477 0x87e0008841113e) (w 0x11ac1c88b3f144d 0x1041ca88b30fee 0x6cc10f86ab135a 0xfb42e2407180e2)) (q (w 0xdc424385e904ea 0x215c67383b10552 0x1a3c42683950656 0x2fd43af84bd0642) (w 0xbfc32f8f350f32 0x4421884910a6 0x1cb451541b38b46 0x337a10fc6ab135a))) (q (q (w 0x2e0a129c86d190a 0x11cc66283d5168e 0x94a13ac4f109da 0x94e0cc8cdf01fe) (w 0x2ac38e8987102d 0x13d412982750157 0x3d3c2a442538a1a 0x94c37e8c9f0722)) (q (w 0x168c6b683950186 0x1aac4d6872d0c8e 0x94e038865f0f32 0x4f4129820f0025) (w 0x168c19086f1043e 0x87e03881b30a1a 0x191c10f812d0349 0xe5c7958030834b))))))) (q (q (q (q (q (q (w 0xc61ca80c30722 0x1bc445d8a3b0279 0xe5c194421f8642 0x2e42129c21f023e) (w 0x6cc32380311e4e 0x6940d98647045a 0x1c40d2857700e2 0x4dc45841a58c8e)) (q (w 0x13c44f28bea826f 0x247c5e1860f1d66 0xbfc5fa8cc5142a 0x20ec421884910a6) (w 0x1aac4d6872d109a 0x1a7c3c2866f145e 0x2a1c20a894e8367 0xbfc4d9822d986a))) (q (q (w 0x9f63378a2f1172 0xfbc20789e5154d 0x3acc66284f1123a 0x2b9413783d50c32) (w 0x26b439688bd1186 0x19bc56287110d56 0x6cc13e813704ff 0x69403881170002)) (q (w 0x62e0c5801284fb 0x4421812d02ca 0xb641514283822e 0x231c5b782b2850f) (w 0xa0c35587431172 0x81416c82a48527 0xa4c099813d0026 0x1a3c37881170506)))) (q (q (q (w 0x200431742838642 0xa0a149c2d9050e 0x9f40d280710082 0x168c426832a834b) (w 0x3cd4429884904fb 0x69403886010002 0xcfc4e142838002 0x11d43ed82e90a86)) (q (w 0x13cc42b8719140a 0x2124141848510ae 0xa0e0d280710002 0x23c447581a51559) (w 0x1d42150c07111ea 0xd7c45b84fb00e6 0x38458587a280e7 0x26441598bf5193e))) (q (q (w 0xab6355874309e6 0xa0e150828300e2 0x168c15ac77f04e9 0x11cc32f87990e5a) (w 0xf34161c6ab135a 0xa841418cb31236 0xe44122428380e2 0x39dc1028802848b)) (q (w 0x91440686350ed6 0x23c447a858b04b2 0x69424282828543 0x1547228edc8507) (w 0xb94790402d805a 0x172401685771c82 0x6940388283005b 0x479a864280ab))))) (q (q (q (q (w 0x23c455688f48507 0xaa40fd42d591d6 0x36643b1801314ce 0x32cc4888cd91d4a) (w 0xe541c882d5055a 0x1540388283090a 0x1aec69241a5834a 0x44248857140a)) (q (w 0x6bc00942838082 0x355435d8239101a 0x23d4410846b0722 0x10409683210de2) (w 0xa4c11d8698855b 0x8ee09686bb0722 0x1cec57583c10b41 0x1254235852f0527))) (q (q (w 0x336455c86fd0c96 0x1aac3a182ad0476 0x10409681170506 0x4c05d8ad2855b) (w 0x1bf42358239072e 0xab4141823b19b2 0x694020812d022e 0x9d202ac07100aa)) (q (w 0x197c39689ad0f32 0x168c45281390d56 0x143402a8071115e 0x229c3bf86328273) (w 0x1540388cef0272 0xb40b789808273 0x4e40008841072a 0x4a016c05500e2)))) (q (q (q (w 0x3d3c16887e31a0e 0x2a241c88a271972 0xe54355872d114a 0x6964f386fc8273) (w 0xba461a83971671 0xe5423584750fc6 0x104452890d034a 0x229c20582128473)) (q (w 0x1aac3a682390427 0x2104452889f0272 0x15401681170002 0x12140d2413980e2) (w 0x14e411041a599de 0x20941ea89710a6e 0x22a4286839713ce 0x1aac4d68b1d0e86))) (q (q (w 0x22940d280411166 0x227c355874d0426 0xb409c8117114a 0x1fa016c07100aa) (w 0x14a40ae811f03a6 0x2c9c20f81d70002 0x5fc40e4055805a 0x212c0008843072e)) (q (w 0x1bf202ac0550002 0x230c3f2847f1d16 0x1024697846480e3 0x1540e6807f883e) (w 0x202c0a44139805a 0x52427a81f68293 0x72c35589ad02ff 0x4e401681c7039a)))))) (q (q (q (q (q (w 0x2854305405580aa 0x57420c88690c3a 0x7443ed86590a5e 0x1aac4d6885303aa) (w 0x75c000866f145e 0x2c0c5cf882c8273 0x210c17f81390ffa 0x435589ad0e86)) (q (w 0x126a09cc02d00aa 0x20743bf869508d6 0x1aac3a6884303a6 0x17fa0d2c0011096) (w 0x256c3bf881d03a2 0x409c884b034a 0x132c1514139805a 0x38ec2ef8df2834b))) (q (q (w 0x20f40d28013183e 0xc844ee85630722 0x1a7c3c2866f158a 0x14bc43441a583ae) (w 0x182c744861d0c96 0xbfc4e98563034a 0x7340e5811700e2 0x19bc517802d0272)) (q (w 0x19643f2405580aa 0x5fa038c8c31d06 0x72c35589ad00aa 0xb409c81c7039a) (w 0x74415a881c80ab 0x1e6435589ad0e5a 0x214c5fa8f350cbe 0x4e62d180011092)))) (q (q (q (w 0x2fd409c84f50ff9 0xb4000884910a6 0x6cc08b413980aa 0x4e600080550272) (w 0x143466f82751d11 0x197c3cc89ad0b46 0x327c37e86ab0e5a 0x4e401681cb039a)) (q (w 0x20b40fb417f80aa 0x72c35589ad02fe 0x4e40e68c9f038e 0x33620bfc055005a) (w 0x73464f86fd0396 0x1bf40e58cde834b 0xb409c81cd193e 0x158c18341d380aa))) (q (q (w 0xbfc297866f145e 0x3aac416880e83ef 0x26b41ac81f71d1a 0x72c37e875f0d56) (w 0x327c0bf8117038e 0x1540168139039a 0x7dc4bc41d383a6 0x45c0e381d31186)) (q (w 0x73464f817f0ebe 0x15602a802d0272 0x27c40e877f1095 0x7540e581d112b6) (w 0xd44334409f8002 0x173c3fe89410273 0x13040a4417f90ae 0x7340e38cd90dfa))))) (q (q (q (q (w 0x1aac4d6809f02fe 0x121402a802d0002 0x9f442b409f80aa 0x442488531e6a) (w 0x27c01681a5013e 0x2ab204fc055090a 0x215c429884d00aa 0x22dc3fc41498002)) (q (w 0x1edc66c89890f9e 0x72c355865f135a 0x1540168149039a 0x25e43ef886882ff) (w 0x23c430e846b0a5e 0x6ec4ca86fd0c96 0x205c3fa89311236 0x7340e5809f02fe))) (q (q (w 0x12140168149038e 0x173c37e405580aa 0x1046b381d508d6 0x191c74f85b4813f) (w 0x27d20a4c5c905fe 0x12dc2978edd053e 0x1a3c0a48397094e 0x1aac190809f135a)) (q (w 0x40968f1b1086 0x3b7204fc055005a 0x5b40fa417f8d3a 0x191c14f83af1a32) (w 0x154096804102fe 0x27e016809f038e 0x814686863d187d 0x4c30582d9054a)))) (q (q (q (w 0x210c0b28a1505fe 0x28bc56283210de2 0x40968f1b0cde 0x27c08b812502db) (w 0x173c09c412580aa 0x3c6c09281d50ffa 0x154016812d0082 0xebc4e141258002)) (q (w 0x201c4638e6706a2 0x4e602a8041005a 0x25dc3eb8a430ff1 0x277437e8249012a) (w 0xa1c00981390642 0x4b40208fc119b2 0x72c02a809f022e 0x4960168125039a))) (q (q (w 0x7543ed847500f1 0x1040928849005a 0x2dca03cc0550002 0x239423587db0b12) (w 0x173c1a887190376 0x10478d80790ffa 0x44248055025a 0x2ae44064079824a)) (q (w 0x125414941399656 0x1bf44f9846b0272 0x26b4281852f19b2 0x27c09286ab0e86) (w 0x1e40e381cd0396 0x15602a8041005a 0x65a03cc4f90c09 0x16c204fc1851482))))))))) (q (q (q (q (q (q (q (q (w 0x387c7348e5d08ee 0xe5475282451aa2 0x352463187d4824b 0x5fe17f83068273) (w 0x230c4638e3f1171 0x79412381fa834b 0x345456883db1c9e 0x19bc562858b141e)) (q (w 0xc84378820f1ab2 0x25c07c80208377 0x372463287d503ca 0x17c42ce87f51442) (w 0x1bc41078d5911e2 0x23d402c87f88043 0x1cb419080210376 0x863378ac50d56))) (q (q (w 0x1d1c02cc0f903c9 0x205a04bca211b92 0x4a0ddc1af0b16 0x30dc03d41d185ae) (w 0x4f403dc8b90fca 0x16f42dc41d3841e 0x40b6885083ab 0x8ec075880682db)) (q (w 0x7de45c88c10e8e 0x2ec48b81af1029 0x18e19086f100c6 0x4a109c2610025) (w 0xb640094217842e 0x8e6146826a8443 0x4a122c25f0025 0xb4c009424785a2)))) (q (q (q (w 0x986549801284bf 0x4a135ca8f0025 0xa345fb427d95d2 0x4160828012850f) (w 0x1f1a149c7010025 0x32ac00942a3851a 0xa7614e8012854b 0x4a156ccb50025)) (q (w 0x132c00942b5898a 0xb4e65d801285a3 0x2aea16aca9d0025 0xa3476e42d7851a) (w 0x86e146821a85b3 0x4a16ec28d1dbd 0xa3449742df9ada 0xbce1468d2085c7))) (q (q (w 0x4a134c28d04d1 0x327400942fb8a92 0xc2675280128607 0x4a0b7c16f0025) (w 0x1ca4009430f959e 0xc9e14687d08633 0x4a176c28d05d9 0x35a4009432996c2)) (q (w 0x27604e8012865f 0x4a1a6c28d1401 0xbbc00941f983f2 0xbae14682ea85df) (w 0x4a1a8c28d0f71 0x141400943539a72 0xd8e71e801286b3 0x4a088c1110025))))) (q (q (q (q (w 0x2fc009410f821e 0xd967ab8012817f 0xa020bdc17b0025 0xb3c0094281851a) (w 0xd9e54d8012859f 0x2d2189c3130025 0xd0c00940b5851a 0xd0e5a88012851b)) (q (w 0x4a0adc15b0025 0x1b0c009425984b2 0x15e02b801286d3 0x4a150c2a10025) (w 0x200c009416b82d6 0x4ae095801286d7 0x4a0c2c1850025 0xc4009436f8856))) (q (q (w 0xbe617c80128063 0x4a02dc05b0025 0x6ac00942cb8596 0x9ee13d80128357) (w 0x4a15fc2bf0025 0x494009409f813e 0x4e7958012824b 0xe443b18395109d)) (q (w 0x107c1cb8e5f1832 0x11bc1dc438380aa 0x5ec1078d151136 0x17ac13c83971cbe) (w 0x352c79a803d1636 0x20ec0ce83831092 0x162c27985a3109a 0x30c286885710a6)))) (q (q (q (w 0x207201ec0550002 0xa1c20286951356 0x1adc5688d350ac2 0x27f419f82cb041e) (w 0x19bc34f80d7158a 0x214c2c5803d1096 0x442b8843073e 0xedc60c403d80aa)) (q (w 0x2a2c1cb861519ca 0x172403481490cca 0xf4190868f1086 0xb2a01ec0550002) (w 0x1ff20a4c39519ce 0x42c09c833f0242 0x210c323821b187e 0x5242428001041e))) (q (q (w 0xf402a83210de2 0x2a46b2410b8002 0x42c34f8485073e 0x10401e80011086) (w 0x2f146f9403d807a 0x214c06b833f0596 0xc844ee8851033a 0x215c421803d00aa)) (q (w 0x5cc33b40a98002 0x10141f887db02ba 0x29342d487fd0122 0x83c1248df3035e) (w 0x75c11b85bd0316 0x27744288843033a 0x1a7c3c283210de2 0x41c88c8919ca)))))) (q (q (q (q (q (w 0x4b40348283025a 0x2a40b68857033a 0x42e02a8001007a 0x67404584471831) (w 0x62c14481048243 0x9c62d4105833a 0x63c6d18027814e 0xaa404887db0916)) (q (w 0x4841078df3149a 0xc844ee8851033a 0x1540008843007a 0x20412b41218152) (w 0x1ddc1eb810508e2 0x352c20585550b62 0x42c42581211092 0x20ec42b84f30152))) (q (q (w 0x197c3ad8851109a 0x1aac396866f0e7e 0x2a6000803d00aa 0x6740458f230595) (w 0x22c0b284848117 0x154421803d10a2 0x27a01ec0010152 0xac1688a77071e)) (q (w 0x6740c2819905a6 0x146a045c03d00aa 0x39c1cb84050ab2 0x34d433b811f01fa) (w 0x2a64c38197166a 0x34d40cc80fd0f2d 0x6744c380a9072e 0x1a7c4fe83210de2)))) (q (q (q (w 0x2cd469a81148153 0x24fa073c129032e 0x39c0548105872e 0x67401e808b0252) (w 0xe4415a408b80aa 0xdac0e88cdd042e 0x3fc66c40a9832e 0x3840608a970e8e)) (q (w 0x3060ce81970332 0xd9c150803d00aa 0x39e0458055033a 0x35543ac8e3f0e39) (w 0x32141c88d030ec6 0x162085c395186a 0x11202ccdc91442 0x35640858cd9012e))) (q (q (w 0x1bc456281a5027a 0x197c190866f0f6e 0x83c01e8055033a 0x1bc409e8020812f) (w 0x86107832100f6 0x1fac0da8b0f1055 0x1dcc3ac407b833a 0xf544c3852b0e3a)) (q (w 0x674642820f00f6 0x327c082819d186a 0x168c01e8055012e 0x3a9a03dc0e70116) (w 0x387c6aa858b0cbe 0xe443b18ea11222 0x25e1ca8055033a 0x2b2402281bb1a29))))) (q (q (q (q (w 0x1bc439f8ac50e5a 0x19bc355875b0f6e 0x11666c865f0642 0x67402280970041) (w 0x39c03d803d00aa 0x2cf2010c08b0b46 0xb641408e4105ca 0x1540ce812d0356)) (q (w 0xbea010c021007a 0x964009809f071e 0x153c4da40458252 0x10141298517032a) (w 0x11410f8287093e 0x12142b4869f13fa 0x1540ce8d350252 0x2a2022c021007a))) (q (q (w 0x164445c407b872a 0x191c09e82871186 0x1cb419086f1090a 0x674020820f0d56) (w 0x1540108045007a 0x67461a807b0117 0xbea03dc03d00aa 0x9640ce80130722)) (q (w 0xc8437881d28027 0x1ec0098097890a 0x104022803d033a 0x1212009c02100aa) (w 0x2a018c19d0062 0xe547a7808b0722 0x840098031033a 0x4c018809700aa)))) (q (q (q (w 0x1540ce8041008a 0x552005c021007a 0x65c0cc880701fe 0x4e45c83d51606) (w 0x8602d81d70255 0x2dc2018c1d11ed1 0x2ac4888ea10b16 0x41464f81090612)) (q (w 0x9b432f83910062 0x2c01083950316 0x1540ce803d186a 0x841168484808b) (w 0x114337873f0026 0x1540ce803d0042 0x133401840458016 0xe544ba8391054a))) (q (q (w 0xe4409281048063 0x62c02280210062 0x2c02a819d072a 0xec5dd4031807a) (w 0x106423380a103fe 0x174c30a898d0aa2 0x65c0a88b0f186a 0xc440618b350046)) (q (w 0x1162b3819702a2 0x67401880bb022d 0x16e02a800b007a 0x16c0d28ea303ed) (w 0x674022866f158a 0x2c018803d00aa 0x32144c38984808b 0x1540ce81d7020a))))))) (q (q (q (q (q (q (w 0x18a022c045007a 0x2ec009405b8476 0x674022866f0e7e 0x45c018803d00aa) (w 0x60459a40138016 0xe5c0664045832e 0x4c022819d0176 0xf400581170062)) (q (w 0x692009c055033a 0x4c3378ac50176 0x45c02a8031033a 0x67402d803d0016) (w 0x45c018803d00aa 0x4cc0bc40138016 0xc843478041090a 0x2c08b80310026))) (q (q (w 0x2e02a819d007a 0x261c5f08d7910c5 0x162451e85fa8027 0x22cc06186bd0722) (w 0x22bc38a80410f62 0x14e429b846b08fa 0x13d44b6855f1286 0x1f8c0e388251152)) (q (w 0xb40e58805039a 0x1d6c0008841063a 0x6005865f0f6e 0x215c64d80d710a5) (w 0x2222005c001003e 0x27544d6855701b2 0x18ac3db87bf13f2 0x1c8c08d402d8b16)))) (q (q (q (w 0xbfc2e48845057e 0x29844cf87228063 0x2544382811f085a 0x8fc01885770cbe) (w 0x210c32382d90b6a 0x400f884510ae 0xeda018c00b0b92 0x3b0439183991996)) (q (w 0x1a413185c9108a 0xc432f8705085a 0x7c42288570016 0x35c461400b8002) (w 0xf6102835c8063 0xc843788c3f1102 0x1560e18368808b 0x231a02dc5151b19))) (q (q (w 0xc600088930062 0x370c0e28025014d 0x1fdc1548e8308d6 0x1c344d683a90ab6) (w 0x13cc70587c10f7e 0x30c07187e5017a 0x162c0008893116a 0x612012c00b118e)) (q (w 0x940ce8eb9130e 0x17aa012c00b0002 0xf3c512846708d6 0x13cc705889b0f7a) (w 0x162c012820f0572 0x230c46388b51126 0x67455640258002 0x18e00088cf03f2))))) (q (q (q (q (w 0x19bc0398ac51b4d 0xabc14a40738b16 0xc8434489dd0482 0x18c03dc20f0b16) (w 0x219446788d911aa 0x2c06185a30002 0x58c4394063804a 0x18c045c34b0002)) (q (w 0x261c0de806a812f 0x2c04b819d030a 0x261c38e40a180c6 0x1c14241809b0153) (w 0x6f4035819d0cbe 0x28404b8d350696 0x48a04bc0630016 0x22fc47089010392))) (q (q (w 0xefc53180551072 0x1aa050c90f1106 0x175c0de81851a06 0x2c00080a1033a) (w 0x25c48d8063004a 0x2860008740804b 0x1ac2ca89870eb1 0x175c2cc81bd1a6a)) (q (w 0x25c01280a1033a 0x96005800100c6 0x2354468832b1195 0x22c2d18001119e) (w 0x3044654063804a 0x94204bc0010117 0x235c07e8c851616 0x13cc03589870002)))) (q (q (q (w 0x25c1a5819d037a 0x2c1b3802500c6 0x336407f821880c7 0x20e46ea81970332) (w 0x25c04788e0812f 0x446c8cb30586 0x94005891b11ea 0x18c47a80c100c6)) (q (w 0x18e012800b06ce 0x2194467807b11a9 0x16203dc001116a 0x3d6447880b51ab2) (w 0x1c143788ac50906 0xc432f83210cde 0x94031807b0696 0x236202cc5a30186))) (q (q (w 0x7946e4407b8e9e 0x19bc3788ac51ab2 0x26dc04380810642 0x246c61e84730572) (w 0x16446388d911ea 0x168c000802500c6 0x85423340258186 0x20a40b0804880b3)) (q (w 0x1f9c3fb875d1b6a 0x168c00088b5119a 0x124297806c8093 0x12cc30a89f50a8e) (w 0x142415f805908d6 0x30c01285c9089e 0x11d44458d188093 0x232c27986fd08d6)))))) (q (q (q (q (q (w 0x22143fb40638002 0xb1c031406d89e6 0x3baa024c0250092 0xafc0fc8185130e) (w 0xd9c0454063833a 0x942e4804900c6 0x2a5a031c0010016 0xd644c38e071ae6)) (q (w 0x2060ce81bd00d6 0x941b3804900c6 0xaa47b440498016 0xdd47548cfb047e) (w 0x164480883908d6 0x2364463850904f6 0x28a422c40638002 0x1fe423a86fd0ebe))) (q (q (w 0x243c28686d1018e 0x22e355872d07aa 0xa7c235860d13e9 0x2b14045857700de) (w 0xf542e485a30cde 0x2364040806311ea 0x2c00083670092 0x2e012812d0186)) (q (w 0x268c024c46b0fed 0x26b456285830b12 0xb642b086290cde 0x446c8001041e) (w 0xb1c031c0250016 0x16246c78ca480df 0x2063378ac50b06 0x202045c61b11e9)))) (q (q (q (w 0x1584031806f187a 0x18e012800b05b2 0x12cc3e486151b69 0x2b442c489a308d6) (w 0x1bc30d88ca80df 0x30c00088d9041e 0x9400582d90ac2 0x268c297882280df)) (q (w 0x239430e858913ea 0x162040c4f30cd6 0xd2c04040978916 0x22a037c06f004a) (w 0x18c03785d7012e 0x9400582d90ac2 0x35640a0400b8002 0xdcc08f8192804b))) (q (q (w 0x83c19d80e101f2 0xe8c15883210de2 0x2d3c47240638696 0x83c50783210de2) (w 0x1be3378ac50b16 0x261c39980fd10cd 0x27e091809e8103 0x2d0a032c57f00c9)) (q (w 0x28642280010362 0x2ae000832107fa 0x232c2428c11082d 0x211445a85a30156) (w 0x197c3ad88d510ca 0x1d0c396832107fa 0x2ae00580010d56 0x424281b111bd))))) (q (q (q (q (w 0xd429240b58016 0x153c24a8485142e 0x18643a3822b080a 0x3dc05a8ec31dc6) (w 0x2354355872d0156 0x2ae0058001108a 0xaa456d82051b85 0x2d619086f11102)) (q (w 0x127c115801914a9 0x1abc45d84f10262 0x3dc08f804b0aea 0x210c4618b431812) (w 0x197c3ad8861117a 0x66227832107fa 0x265c3d385c302e9 0x23452b86af073a))) (q (q (w 0x77c00b857510f2 0x1e8408f804b025e 0x113c5a18c0901ee 0x2ec426805a8177) (w 0x2d41a383410032 0x292c4de80ab0b46 0x197c3cc800110b2 0x121419086f107fa)) (q (w 0x18442140198016 0x18205dc001016b 0x24743e140bd8002 0x2fd466282750183) (w 0x213442988491e6a 0x2ac2d180bd1076 0x1cb432f87990eb6 0x121400c86ab0e86)))) (q (q (q (w 0x2d8c64440198016 0x8fc53640bd86c2 0x2f40708923067a 0x1bc40ce89370792) (w 0x2f618182ff0642 0x18642028c430b75 0x191c0d680bd1092 0x1dbc75a87230156)) (q (w 0x1cb442c89bd1c56 0x400c88470d56 0x6600584850016 0x58459580551011) (w 0x2744668d65093e 0x9d42898d648157 0x232c5fa8cc50c32 0x445a88d50156))) (q (q (w 0x197c3cc875b0d3e 0x2ae35587430e5a 0x3840758b0b100d 0x370c3f282050676) (w 0x1bc444082a9058a 0x73c03840bd8642 0x201c02a809f0392 0x197c3ad80bd0692)) (q (w 0x2c242d184850156 0x1c600580190ad2 0x7240e78a5700b5 0xc843478055013e) (w 0x15a4584866f145e 0x12140558071008a 0x27e2d1800b0032 0xd2404f881100b5)))))))) (q (q (q (q (q (w 0xc843478071008a 0x168c00584850156 0x15441a40718032 0xd2428a88171c3a) (w 0x1c448388c3008a 0x121405583210d1e 0x1c600c85a30016 0x28ac13780c11989)) (q (w 0x22f446188b915ca 0x1cb432f875b10c2 0x2e4204fc6ab0e86 0x70c51a81950d0e) (w 0x30407e8a968183 0x1612060c1c3130e 0x13ac26f84dd087e 0xccc5858c9f0dfa))) (q (q (w 0xcfc3378ac501c2 0x254408f8c30818f 0x194c534823f152e 0x1a3c475805a819b) (w 0x14545f640d98642 0x1e642d180d9168e 0x114190868f0cbe 0x33452040d9890a)) (q (w 0x261c618833d0386 0x2c0c40b8045018e 0x36404d85f10e3a 0xd9c2d1809f05fe) (w 0x1d0c19086f1090a 0x2ac038800b0d56 0x2c00c84850b46 0x340c03f8a40808b)))) (q (q (q (w 0x15624280551862 0x15408f88b11d71 0x12140008185032e 0x1140ce800b0032) (w 0x3045858eec80ab 0x6744c38a9701fa 0xce4587837680e3 0xeb41c4810d1d72)) (q (w 0x1bc43a1805500e2 0xd9c00083210d56 0x2c00c84850ad2 0x28200cc045033a) (w 0xbdc42940458002 0x121410d80451c06 0x6419083fd0ad2 0x1eb431340458016))) (q (q (w 0x130c18f80f90cea 0xcf46ac813b0a2e 0x359424f8c39066e 0x219446682ff041e) (w 0x1bc434f8001116a 0x28bc355874d0642 0x4ec33a40558cde 0x356444b8d650022)) (q (w 0x3d6447e871d187e 0x380c43d809b1186 0x295c143840500aa 0x18dc323821b1a6a) (w 0xc8437889dd0d3e 0x1214005866f145e 0x1160058019008a 0x2fd4662891d0679))))) (q (q (w 0x232c46882ff041e 0x22d443288cf11aa 0x1bc432f875b0002 0x1c6355872d0642) (w 0x1fe2b8856b0c15 0x19d204fce0300e1 0x28846ac80a181f2 0x109461f833d112e)) (w 0x241c4618f5911e2 0x2774038809f10f6 0x11424283210de2 0x22c00b0032)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(3,98967590600839),(5,136355213951031),(6,98967590600851),(7,864775250758606864),(9,6862909458782044233786),(12,1080993115667882030),(13,13097638680886774136866),(15,136352328269855),(16,8634008573884255952942),(17,14161666199),(18,39555389699230481466102756763497104607414732472353),(19,8597119596484363550865),(20,1072090530547068371364605059094),(22,2454453846526284402407589286445090),(23,136905372663886),(24,136355549495354),(26,995415924776263713),(27,70125667467950870095929479),(28,1067473522304442515),(30,3288711207),(31,9187428918740993122419),(32,16712081601),(33,1085496717980836020),(34,1080993115667882016),(35,3925385819705789055908942782879184890057973787),(36,193528073232416),(40,262460819782238566385962934295),(41,100955857984381888701390859),(42,539798076606774412446307639343),(43,21376903659348400976158832281620010765177824960534),(44,1117025214511317199),(45,52174531574135881825906638357912731680),(46,1116998271307612190),(48,62266764097610463937036319),(49,396188871837213831015950639151),(50,12618117939700296900633),(51,4132543599405718667321),(52,132505983500321),(53,83567246057496),(54,106394364519646932253474848),(55,544997681077346351),(57,36574212409956377032966176),(58,9150665990998610853920),(60,66528171450393),(61,9150666030031676235808),(62,23575307996205114928005135),(63,203417369485362),(64,58034343015764450125889600),(69,9150512868060450709551),(70,193132550029904561722414415878),(74,91277847348960285635764241),(75,1117025214511308945),(76,475425194379431181811578036251),(77,131952066846832),(78,8080606254971436400686),(80,14351814606018777858058),(81,63229167231018),(84,72541452851137800729346160),(89,13355924648405873598509),(90,510089331487818602846183964704),(91,1121528814138769614),(92,10551681742394315907083),(93,62266542610580789856256032),(94,3772921885366256191864031492292640),(95,9150517408498549981230),(97,2031731),(100,120960977551507),(103,15089589791726120427526),(104,132505379922118),(105,156547669236452464418905822690118446866454),(107,8121098296),(109,119307615756342),(110,14563565622),(111,3357663223379833077775),(114,120410080764061),(116,986354840995356694),(125,1080951332012187760),(128,1282446674325913439064890791210526669675954207),(129,70729023154227310120787990),(131,74962256118040382444666910),(134,105563586494497),(135,9150427327159079993390),(136,1058448726903808046),(140,129205167005742),(150,16174653495),(155,720663359271690295),(159,15704342561),(163,30238717501466),(165,864793943195303969),(173,74961481332264697276071982),(175,842266599142613106),(177,544997681681326112),(180,11807033205445018714167),(181,1085481321462112302),(183,10670751790),(184,517972784979566639),(187,9003096596441435095246),(191,7505085835300253040592220368363575),(193,8043298378476714983455),(198,71032472508575394264506390),(199,132505044304017),(200,716157013416132753),(207,4464621002834321858567),(208,1540297598316240927),(209,1117006510665498646),(211,66196436616743308373516302),(215,1396182408629706777),(217,39881586467482247743871269057203535902),(219,164713282785576419195440857789105092943898),(220,12987588811659330912368),(234,1058470168655405131),(235,14698537099),(236,1121528809910419486),(237,1558308699163549722),(243,581894085043632815187193544719),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,87421711753355),(249,95117554827398),(250,1117012568382341152),(253,927820691297132586),(255,14228750536),(256,14832853192),(257,194621209395299),(259,10588678822130062974990),(260,172627285393419),(261,1612355193629237289),(262,71946493673768975580257750110984880142),(265,129205167022126),(267,92919940833326),(268,9150301219222755262584),(269,8670987648569691291695),(272,132504104607790),(273,11806425149669825126432),(277,5503500310),(279,70730204155719030103605295),(280,85215842402335),(281,1117005970171084857),(282,9187564045424867541137),(284,1053936882281431087),(286,9187564034978701901982),(290,102815813951534),(291,106114751733806),(294,12987566294214372171808),(295,10994520702001000833034),(298,102815948431406),(302,129207784399021),(303,97318121644078),(304,1053944578527420462),(306,1058448727440711795),(307,1747458235386396716),(308,8634062609383940841519),(309,11409891374),(313,10551893424771143294983),(314,7464798344880947003139356401197088),(315,247615816508527365535605973021),(318,11409604654),(319,4868288392391880323566403299237920),(322,130307833077937),(323,8670987639222432776239),(325,130302598029450),(326,70729023257778215176224790),(329,842257802042695726),(334,765704855117422638),(337,8633918497493259206703),(339,355810211233259546),(342,71032730812578761746235438),(345,188024609169430),(349,1121526064285843656),(352,1116998266073382944),(355,66524816007200),(356,2271877482961575959455378239143952),(358,62126769307665),(359,132503701921838),(361,96767157788718),(362,8633913992795328143406),(363,594274090083926924079702048815),(364,1085496717980680239),(365,33801262285462354209723918470414729339171005284384),(366,70729060223373990318620719),(367,1058470171943985198),(368,75264487762128770334032072),(369,70729060223369592003510319),(373,8892389103802531315759),(374,72542633523819462605717551),(375,8670866033784344625198),(377,1053956123802296367),(380,9187347768726421495832),(381,98967590600750),(385,129207784284206),(386,143617366974359995321851920390),(387,916148173254425419994167525426),(389,103367400810117992437702707),(390,102816485367922),(391,1062978719843835950),(393,842260550821765166),(394,98968060182643),(395,1116955387334410272),(396,1085496717980688430),(398,442401),(400,432),(401,11843796068308227457046),(402,9187559541275551695048),(403,8634062628076712517679),(404,102816149626926),(406,1080969473349263407),(407,96768365748270),(410,72543629544399607316701226),(412,11437499272096421175318),(417,132502292406318),(422,1080943079768580128),(424,8855085709464812511264),(425,1053962173465051182),(427,12618559321057725980751),(428,8892051306889826410542),(431,66528037380128),(433,12550496302),(434,842267148361449518),(435,15771721774),(439,113813010858030),(443,846816880412603439994594844697),(445,4169432585602509176864),(466,175926222979104),(467,175926222913568),(469,1053944571010342955),(473,10551947481160811274251),(475,1085497266796888209),(478,74960485203562970760036384),(479,4362534944),(484,136903761952921),(485,15201234088613458075680),(488,43435608506390),(489,74962034694040764933627960),(491,12619077197076688879623),(494,34155991723241357808361504),(501,176477790994464),(504,120410416431258),(505,1117005970171084832),(508,343),(509,264949393471234821048244518918),(510,3547423),(511,10402357298),(512,14508844000472858901004305),(520,9150449830858599030816),(521,470969905621178988249440804485897151242255),(522,85219869155383),(523,479174403896110729694757163301665419558943),(526,63228026224662),(529,986400482003206258),(530,1080966172868739123),(531,508942495779250208),(532,927789903897681942),(534,1441218405574565920),(535,1630361895557537869),(539,196819158507561),(540,1116976274834063392),(542,8043618172533098151950),(545,111611974221965),(548,105563317338135),(549,1085495068377948360),(552,1053944578527281198),(554,9187564045425337557070),(577,1441214007528063023),(578,2039922),(584,136352327991353),(594,299616249814134615263167111197),(596,120410819158130),(598,120410684416114),(599,120410617741466),(600,116562393710707),(601,132505379938511),(614,98967590625448),(616,1053962173465280683),(617,1117025212967813320),(619,1837523629790265373),(644,132506923524303),(645,9187564045974623625361),(652,199018785882147),(655,1080992561147805795),(656,111234162457371460030292000),(657,1121498023584948377),(671,132505379938449),(677,98967926169768),(678,117269752556261899925921871),(684,8043483057952845250653),(686,193520221159456),(690,1121528814138654798),(691,1917155),(692,2040035),(697,98967590600871),(698,129207314800794),(699,1085496717980942542),(700,1823976541990764550),(715,13282196226605859799080),(716,1116998271174115361),(720,1117025214578426056),(726,132506923425997),(727,130305953980587),(728,58829979648079),(746,864793393505976353),(754,1657386792527921232),(755,1657386792527921200),(756,1657386792527724592),(758,1085497266461343889),(759,486447589735653418),(760,131955220676679),(762,129205166882862),(766,1950094375933706257),(771,842271545871089778),(777,8338914725095779025010),(779,111230326070575913064988720),(780,183626025787466),(783,6369290704535133238451407776104475),(786,1675403390463148084),(787,1675405039931916340),(788,3506368),(789,1693419987324829752),(796,17594266599438),(800,19647110820264355939139598),(802,8634058125027646464134),(803,1859699),(804,396360752371597334),(805,6174736416),(806,30790016974870),(811,116010557792371),(812,1585329197415661585),(814,1585329197147611168),(815,413),(816,134704872964250),(817,106113475756062),(819,424),(821,66528238829624),(822,66524816015392),(823,420),(826,1751918947952836614),(827,13893189766),(829,1841990940500246534),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,123623216746345976574361610),(834,15089887040847405711394),(837,66528037437488),(838,3514655),(839,3547451),(847,416),(848,14206428078128464511811598),(849,1747451637243011144),(850,43435876941838),(852,3383583),(853,428),(855,8043298378475171471382),(856,102815075917963),(860,14794739135668052885538),(863,10671570977),(867,3186987),(869,58031464922817449188122638),(871,2398292928205697630240),(872,129757070663794),(873,17594266632214),(874,30239724224526),(875,70730278001253119375802483),(876,594269252609454745176567570470),(877,7600770190337284243487),(879,11437526296992653131814),(881,96718529974000387191210001),(883,1445686270402805791),(884,990912328773484659),(885,3449143),(887,8120926240),(888,3547447),(891,132506923581610),(892,1017933926604693618),(894,5906235424),(897,9150666030033287381040),(899,927847081589350431),(900,63229099819046),(902,3547457),(903,3285353),(904,24025620515),(906,1824012830304206920),(907,32946032782360415232712738),(910,1080944184179867760),(911,8855419053354955046941),(913,105563720646689),(914,96718234826095207838384153),(915,112443752355270242700001330),(917,3481935),(918,3514703),(919,4126125166018348756270741029803800078183661602),(922,981897976182669337),(923,63779392733266),(927,3449175),(928,9150666030027985248288),(929,3514711),(930,14351922699557398528015),(931,5906227222),(933,70730204155719028157448218),(934,3514715),(935,1117024653345677344),(936,1747451636638908488),(937,1121528812326428718),(938,282269976141709984770254176287),(940,1116972981198831736),(943,6174670880),(946,1053922586415644778),(948,193524852006992),(951,864793393640194081),(954,1085496717980950733),(955,5302206478),(956,58827831918639),(962,3416427),(963,104580717454789895864631322),(964,3481963),(965,8634062628074497925234),(966,990912327095312498),(970,1002817873374779577945752330262),(974,63229099851818),(976,11437499272096353927199),(979,224307083681868),(980,26391433527334),(981,1116979573368815646),(986,102810579066934),(989,14942272545964605792262),(993,1540294300586860566),(997,206716307144817),(998,414381197456834591),(999,206724829847640),(1001,581888338144524674517537390623),(1002,30239791374350),(1004,981870490338172944),(1007,120410483581133),(1016,355810211233259542),(1019,193522167316512),(1033,1116998270368292880),(1036,50032946708506),(1055,8634058098081557733406),(1059,1080969474289303585),(1068,3408064),(1071,80273610948662),(1078,927821796849270862),(1082,517972786321743919),(1086,6107160601),(1088,35737886392352),(1094,14942074387581001416719),(1096,747790743991915079250703941679),(1097,1116998273186873401),(1098,14351814606019314769930),(1099,64473683330876377718920003313610309666),(1105,14351832620417824284678),(1109,56826829492521630394729225313650393103),(1112,63225878470682),(1115,4464625538324350304288),(1119,34155844162791320274092061),(1128,1080977173152145472),(1133,6368924221388166768519781139169286),(1136,1116971880008917024),(1138,66527433523256),(1145,8633940980851142033446),(1148,60149737269758787654810196241998233606),(1151,409860003831472150),(1154,63229100097574),(1156,100954456603874664086356057),(1162,8634067138824910782578),(1164,12013682803),(1166,6774572423738324184470014956683287),(1168,11275575354),(1171,66196436765362096076742670),(1172,13893189833),(1174,3992312564940877653064587737644526421070315551),(1177,284758551490980750714017726498),(1180,2941215),(1181,1585317101915709472),(1188,238048629882912),(1189,3088695),(1190,63228093358106),(1191,70730241049186286936604787),(1192,517946396431958042),(1193,11807033179050900578336),(1194,91816939315270),(1198,720663361889706131),(1199,594245071879327059109264850984),(1200,3481959),(1201,58830449360938),(1202,103372012942031269265276983),(1207,4464621016581371461646),(1208,193522167414816),(1211,1360117327257264170),(1212,1080983767806247005),(1213,986372986695319574),(1215,8043618148895544500275),(1217,122105197422654854925770786),(1219,87971601784967),(1223,8670951612621752713350),(1224,8120827936),(1225,132502560841774),(1229,111834272372469974331555890),(1231,132503030603822),(1234,132506923581642),(1235,238048629948448),(1238,3514721),(1239,2892097),(1241,111834272372477670913065010),(1244,8633940981403917746226),(1247,986336699053498390),(1248,11142342363015744405542),(1249,8892123343588780605472),(1250,6862904954082770862138),(1251,120410416455834),(1252,12765628834750780792858),(1253,3481903),(1254,195611453197918226425913270294),(1256,2810143),(1257,120410416455795),(1259,842266599142604915),(1261,70729244708812631705010206),(1262,3547439),(1264,986399379404505203),(1266,63229099368455),(1267,16643727414),(1268,58830448975883),(1269,1417262),(1271,120409073901718),(1272,842260551895662682),(1273,8043708243432174190624),(1274,134156593750236),(1275,927820690223259674),(1276,3383631),(1277,2892111),(1281,2744607),(1283,481917599077490714),(1285,66526359715872),(1287,1612355194635993126),(1289,102816485294234),(1290,1053929181941620766),(1293,50033684906013),(1294,86446866914363999456067615),(1295,96723216208178766948991008),(1296,355816809846661131),(1298,3481969),(1302,58827831894042),(1303,3449203),(1304,132506923434153),(1305,132502963200105),(1307,8634062630277010899082),(1309,119852807610407),(1314,4464621016580431929376),(1315,74962256118040385196130334),(1316,11409743918),(1317,3416435),(1318,11142315338119445266446),(1319,7674638261117061898385),(1320,9150639008432972570679),(1321,10201784459),(1323,203424281813093),(1324,87421510418571),(1325,114363102060679),(1326,13577312604387119996975),(1332,120407194804371),(1333,990912328639144095),(1335,560804450630305894261677483576710272204806),(1336,1612342547366469679),(1337,1625818158386462726),(1338,129207784136843),(1341,1117012564824948768),(1342,7018253522754801600073995938955290),(1343,864777997994369054),(1345,12618090910407562027039),(1348,136355549659190),(1352,414379548592177181),(1354,7018421895296153359879682633490458),(1355,80273610948654),(1356,347),(1360,132505044328583),(1361,247615513981974117185715519494),(1362,1630366294207971370),(1365,986391134678106271),(1366,544998234658734112),(1367,1103514413884366962),(1368,14026506272),(1371,62129588363343),(1372,188022394601551),(1374,66499000662541577908961344),(1375,1053944575104409658),(1376,66196437121191554804023440),(1377,9150666053127998390392),(1378,3449191),(1382,1053947873639292992),(1384,6980124710),(1386,35737819152409),(1387,108207494769468566795665455),(1388,129207314784410),(1391,108207494796490164559937583),(1392,8043618171435868438560),(1393,120906233092572646318964786),(1395,12987624852554332733472),(1399,614080523592990807280446595094),(1404,9150449838554173669406),(1405,9150566950837860884512),(1407,4126125166018348756270741029803798977933754400),(1408,1080899648321085472),(1409,188021186420761),(1412,129207784562893),(1415,120407261962397),(1416,8634058125025498710151),(1417,145657470278598398939005237911994838999050),(1420,318519417110368479424967466094091122761734),(1422,1585333594590093344),(1426,864793386929291296),(1430,87421510402081),(1431,9150666037733089607712),(1433,112443752355270242096283730),(1440,13577312604387052888111),(1441,1288059732145463322),(1443,202317723639887),(1446,1414189110826254381),(1449,891425031574052343069222174790),(1452,1396146674501828639),(1453,120411087610010),(1461,10402357290),(1463,10738720791),(1466,1053962173465280650),(1468,120960977551387),(1469,120960976511003),(1475,1288114709270364191),(1476,842260551895662646),(1480,8670987648019868237962),(1487,13892198471),(1495,128650578780214),(1497,13356040359),(1498,7600923328665922953231),(1499,3506241),(1500,87421711761553),(1503,15637733510),(1505,1630361895557636173),(1508,13318999609771288756258),(1511,1441214007527989280),(1517,134156593627341),(1529,121510666248348),(1530,62128313196576),(1536,7600923336362504347690),(1540,1288059732145463310),(1544,10551947470167238508575),(1545,10551947455322220896270),(1551,13355929156955920621615),(1556,98416425255046),(1560,87421510426759),(1562,120407261962379),(1565,15235244200),(1566,136347495292967),(1567,11437499272096421175334),(1568,29922832695026112912244742),(1571,1540276157839499295),(1575,120410684514451),(1582,14564253830),(1583,1121528814205796553),(1588,1085495067438088337),(1589,1540279456575709215),(1596,7600923336362504347663),(1600,1116998271308333089),(1605,864790096045736000),(1606,102815008759955),(1607,7084391984856363483200),(1608,11409866798),(1613,1116998271307816990),(1615,131955220938833),(1617,1117024661869035577),(1620,1053944578930204827),(1622,806231754809622662),(1624,13825007670),(1625,9150666037728257966112),(1632,8855364983772758269967),(1634,1585329197416046624),(1636,1657391190910009392),(1637,8892141388778314014750),(1642,1540344332862292050),(1644,16644243545),(1647,113259898937422),(1648,128653061865561),(1655,131955220422710),(1659,927828388281180175),(1664,1396146674501730335),(1665,87421443252359),(1667,183623743823889),(1669,12550651937),(1670,1612351895698735142),(1674,1612345846505332783),(1679,1053962173464789126),(1690,15772278923),(1699,12322906976431257542670),(1704,1053941280395296874),(1707,113254932537383),(1708,1396148323769171987),(1711,23878056036510077672480790),(1713,544971292731113504),(1714,1878064270491967514),(1717,175929981149209),(1719,123617129618052973334986786),(1720,102815008792721),(1721,720663362091032723),(1724,87971601817739),(1725,8043645190834743615543),(1728,981886976972283931),(1734,4362469408),(1738,112443752355270242096021554),(1744,108816532174566936275124262),(1760,1116978473857392668),(1761,11812519982),(1764,1612342547970449455),(1768,136355548889177),(1771,1121528812259319953),(1773,10551893420373096783894),(1779,1116971876787626000),(1785,11142315338119982219311),(1786,119852807479319),(1788,2398328961401165758495),(1792,4464621008333423632416),(1793,62126769430560),(1797,1693419987324641335),(1802,1012665177679264895597375979554),(1806,4362469405),(1809,13651108582384392953911),(1810,864741160529420315),(1812,108203325485551235583369263),(1813,105563720744993),(1814,981890282352779328),(1816,12765628834200420605963),(1821,13208386729564038422575),(1825,9150639005135377129515),(1834,1080969473886650401),(1844,810742502202146832),(1856,13893189713),(1858,111834272372451282633768990),(1860,131951596798041),(1867,106394327428013047157358624),(1871,172634801659954),(1873,136351924822074),(1876,1117012562409136157),(1880,1585329197147217937),(1881,183626025787406),(1884,864793393237540897),(1885,842260551761551505),(1886,13355960682152842616874),(1889,927847086958428193),(1892,132505043869767),(1893,7674750846159474008204),(1895,9150427321111833264248),(1896,203417369329699),(1898,114363102224523),(1899,1666395091227074610),(1901,132506923581613),(1904,132505984000176),(1905,113262583144512),(1910,105563586428961),(1920,8855279415932480438384),(1928,981890282486972449),(1932,1053947876525031457),(1933,1085462078800461854),(1945,132506923376816),(1946,1080977170870444062),(1956,1080949679992610849),(1962,1932106368723574816),(1964,131948911910951),(1972,11812552750),(1995,103371201222221288081719318),(1999,1504317179809054790),(2000,1558308699096301594),(2001,1117021358502338659),(2002,132503030800430),(2016,1053956124741828779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c08e80d505d9 0xb5c01d80370516 0x196c316800f03fe 0x179c23580930b12) (w 0x16d42de85d114ba 0x6743ea8977047e 0x1ac58483c90572 0x4241833f0692)) (q (w 0x277432f87990e0a 0xa1c20280550642 0x191c10d80451a6a 0x3e00586370032) (w 0x35941d0807d0419 0x6fc61f8d59067a 0x230c7ac842502fa 0x154007884710f6))) (q (q (w 0x34d452b8287080a 0x18dc00086470436 0x28bc19086f10d3e 0x11400580190cde) (w 0x3e0058485089e 0x3acc19e8b6f18f1 0x235446582ff041e 0xc843788001116a)) (q (w 0x186201bc6ab0e5a 0xee45c8b4103aa 0x1fc19e80a10cf9 0xec17f8d590482) (w 0x8fc24183470682 0x1f544bb804d03c2 0xee15c8647041e 0x3d644788025187d)))) (q (q (q (w 0xec43d89071186 0x197c3cc8705006e 0xc8434786f113ba 0x19bc51786ab0e5a) (w 0x3c022819d0032 0x19d2007c00b090a 0x1f546ac833d002a 0x784120867d041e)) (q (w 0xd1c1a0820906e2 0xbfc03f82b90906 0x6608f8190802b 0x2ee2012c4950a49) (w 0x6fc4c387e5138a 0x445a8eb90baa 0x113c22a4037833a 0x2c2d685648077))) (q (q (w 0x5aa022c44f001e 0x3a7c37b4055933e 0xbfc32383210d1e 0x10147cf8c5e80d7) (w 0x1dd42e489a50576 0x22e41ea86ab0e5a 0x3c0058647008a 0x1f60e4835880e3)) (q (w 0x15dc007806b00e1 0x12140078647008a 0x13b4033400b8016 0x1166e488b8801f) (w 0x291a035c09d1089 0x202038c85709e6 0x4da040c1f10386 0x27601b8093833a))))) (q (q (q (q (w 0x1b621689af00d9 0x1d6204fc34b0b92 0x7c44c3821912ba 0xffc59640a18386) (w 0x2ae17f864d01c2 0x1cda060c1c914a5 0x19bc517860b12fe 0x405a88b4818f)) (q (w 0x336000876f016b 0xde00080370edd 0x356000801f00e1 0xbfc06cc0f70519) (w 0x2c00088b500d6 0x15c5a140e383ae 0xff4461884301ee 0xb8202bc00b0642))) (q (q (w 0x2c06c40e78786 0x36342f1858081b3 0x14bc3af864b09b6 0x183c4298ac5060e) (w 0x3643378a2f142a 0x75c071805705fe 0x6cc42840578016 0x17c64840e38016)) (q (w 0x47c102800913c2 0x38c5a187a101b2 0xff402b80cd05fe 0x1c9a02bc3210de2) (w 0x2d6445183410f5a 0xc8437883fd1686 0x3363378a2f05fe 0x234c56680991161)))) (q (q (q (w 0x189a04cc00b0002 0x12fc4f287bb0f62 0x30245a182f518d6 0xff476b849f018e) (w 0x28bc35587430642 0x2afc43086370cde 0x210c45d800b1182 0x23ea063c05701aa)) (q (w 0x304400b81df019a 0xff404c8c090f42 0x18dc00583210de2 0xbfc02b80d51d0a) (w 0x2c3378a2f018e 0x3c4401a8306802f 0xdc2b182ff1c46 0x28bc00080171e32))) (q (q (w 0x1cda00bc00b0cde 0x11ac30e86fd09b6 0x201c28384670cb6 0xd240ff8589079e) (w 0x39c6868709067e 0x11444e98205017a 0x2afc3378ac503ae 0x230c00088b51182)) (q (w 0xc600b800b0062 0x2c460827f1171 0x15e2ef8d8c806b 0x134405183cf0b02) (w 0xd40188353047e 0x230455f866f158a 0x445a800b1186 0x38420a819a8063)))))) (q (q (q (q (q (w 0x75c2288205067a 0xbfc00583210de2 0x66c0158644806b 0x8fc2688951023e) (w 0xd6005803506a6 0x244c48b852111dd 0x2f632f87990eb6 0x31e3378a2f02fd)) (q (w 0x158c063852f15cd 0xd432f875b017a 0x33600580170062 0x23bc06ac2750cb9) (w 0x197c3cc875b1226 0x36628686ab0e5a 0x365426e831f0671 0x10bc1f487150f62))) (q (q (w 0x12ec297875f0c96 0x1bc4307860b018e 0x1fc34f87850642 0x18dc3378a2f05fe) (w 0x2c06680d90ac6 0x31e00b8031006a 0x3363378a2f1335 0x257a06cc1631585)) (q (w 0x82c3108b1d0166 0x36448d8d8d11e2 0x197c3ad8ae71786 0x12ec34f8785158a) (w 0x28bc2b1860b0c1e 0x2ce05e82ff0cde 0x70c4c38d730ec9 0x22fc40a883303e2)))) (q (q (q (w 0x21dc48988fb15aa 0x19bc51782ff00fe 0x19bc51789b281b3 0x13c438a87b081c7) (w 0x2f0c1df83411b2a 0x12ec071865d198a 0x1d6c2b1860f0c16 0x1fc34f87850cbe)) (q (w 0x18dc3378a2f05fe 0x21ec16d40e381b2 0x1fc34f8785158a 0x38c3378a2f05fe) (w 0x334059863701b2 0x2c0008035018e 0x27401882ff002e 0x187c4584017802e))) (q (q (w 0x1a3c32f8705085a 0xc617f800b0642 0xfec35c830115c5 0x37cc2ef8c1e806b) (w 0x23544698acd15be 0xc844ee8001116a 0x1a7c3c2866f158a 0x1cda04ec0170016)) (q (w 0xfec30780b38636 0x3e407889c109c2 0x40c1078a710b1e 0x2afc56b88c11186) (w 0x2b1419089dd117a 0x5c005866f145e 0xd2c24140c7813a 0x1c1400a8912819b))))) (q (q (q (q (w 0xc8434786f10cbe 0x5c005866f145e 0x31c0b880c7013a 0x8041924015802e) (w 0x5c4469401793a6 0x41de88b4813b 0x36600a8484818f 0x31e01b88c3018e)) (q (w 0x38e42282c710ad 0x3ae4678aad11b1 0xb1c48b40f18002 0x23840e481688207) (w 0x197c382802102c6 0x400f800b01c6 0x1014012822a81c7 0xf5430c852f123a))) (q (q (w 0x23d44848ae708e6 0x58c48788831966 0x1d6c00a80f101c6 0x2c355872d0cbe) (w 0x2354216891a804b 0x432f8705004a 0x40c15c8890804b 0x277400a80eb1c02)) (q (w 0x4012800b0642 0x3ae3a788d481c7 0x96000802501c6 0x66446580e10565) (w 0x2c46c88450042 0x38e0ce8001003e 0x35e6408c9b01ad 0xd2c19d820504c1)))) (q (q (q (w 0x1d0c07183210de2 0x664070800b0d56 0x7c06b819d032e 0x2c3c56140f18002) (w 0x35c01080f10b32 0x674000801f0016 0x35e40544021804a 0x3d24429809b1caa)) (q (w 0x1aac3a180e30042 0x940ce8001003e 0x2a606b88528043 0x189419884bb09c9) (w 0x35bc02587b3140e 0xd1415783db1882 0x283c6ac8ad1069e 0x1f2c6f986d509e6))) (q (q (w 0x2364107806f0b16 0x197c3db8865119e 0x1d0c19086f113ba 0x9243378ac50d56) (w 0xae4066889080df 0x197c382801500de 0x84000832113ba 0x2c012813f018e)) (q (w 0x2354031891a802b 0x840548015120e 0x7c0638025033a 0x66a00ac0d90002) (w 0x38b4377402184c2 0x3841028020804b 0x11d403588ca8043 0x1f404087e71c5a))))))) (q (q (q (q (q (q (w 0x19419d406b908a 0x1244404844911ca 0x38c160864b00d6 0xc8435586f10e86) (w 0x7c00a88d909e6 0x293c3f340658002 0x11ac6f980950552 0x70c4c883991916)) (q (w 0x211446c88b5025a 0x19419089dd003e 0x4005801511a6 0xcc2218abc80d7) (w 0x1f9c0e480a7014a 0x11ac6f980950552 0x26444b8852f1c5a 0x236445a812d00d6))) (q (q (w 0x18a44d6801f108a 0x234c032832113ba 0xce000800b002a 0x31a4245802708cd) (w 0x1ad43a288cb004f 0xaa404887e70382 0x83c6f986d51ab2 0x59c0ce824910ca)) (q (w 0x1ae19086f113ba 0x1d1c55c833107a5 0x37cc15480271196 0x1de417888d311b2) (w 0x674279806b1dda 0x7c46c81090066 0x27743148743116a 0x5446980650642)))) (q (q (q (w 0x6ba019c0010016 0x2024035c3210de2 0x403288d90066 0x444983bf0067) (w 0x7c0184065806e 0x31a40bb40318002 0x382c742899f0b12 0x1254018872300d2)) (q (w 0x276c30e85630c1e 0x28bc32f87b710a2 0x215c00580150cde 0xbfc0198001003e) (w 0xc4019406f80ca 0x1bc032809300ca 0x400f8af88063 0xa1436840658066))) (q (q (w 0xd4c5d9846701a2 0x3f047b4826b1922 0x1be00a812d0016 0xb545df80490bf5) (w 0x358c3ad82a91b86 0x54096800b0cbe 0x28440d40498066 0x1d0c47a83d51606)) (q (w 0x19403786ab0092 0x13cc4e140498062 0xd2c00a8d630552 0x14dc29c80668103) (w 0x11d42c2875f0dfa 0x370c03e8de7040a 0x2b141548169077e 0x19bc1ea8e1d0e0a))))) (q (q (q (q (w 0x20447a88390cbe 0xcc2ed80010092 0xc4032806f002a 0x24542d88f108093) (w 0x16242fd846b0a7e 0x267c02a8ec311ca 0x215c391806909e6 0x2922033c13f1936)) (q (w 0x19c0cc81971952 0x4b40058049033a 0xc400a8001003e 0x10145bc883e8063) (w 0x31a42d48a2d1d86 0xe643328ccb0b7a 0x382c33585890c3a 0x38ac391806909e6))) (q (q (w 0x215c64d803300ca 0x21643c288430492 0xc4428865f0f6e 0x2c000801f002a) (w 0x19616380328093 0x23d4510808711b5 0xaa448781c5004e 0xadc3fc82b10556)) (q (w 0x1d14013823280cf 0x1de444b81c905fa 0x29343fc83a502d2 0x224461e82a9056e) (w 0x231c02480330002 0xc44418917121e 0xc844ee865f0e0a 0x9e00a800b00ca)))) (q (q (q (w 0x29c40228ec90fc9 0x540558abf037e 0xaac3d440458016 0x2bc07c867f07f6) (w 0x164c36f833b0636 0x3a8c705820f0cd6 0x1edc1a58861117a 0x19619086f10cbe)) (q (w 0x1edc0ce87cf00c5 0x11403284f30cbe 0x4fc024866f158a 0xd2c018800b004e) (w 0x19c52640458066 0x1a3c4ee8891187a 0x390c46380150642 0x4fc02285990016))) (q (q (w 0xcc000800b004e 0x2482013c0490062 0x13ac37e846b0ea6 0x540138001047a) (w 0xc405a84848063 0x45924031804e 0x4e0e180128067 0x4c40383490065)) (q (w 0x4e00088b50062 0x14dc3a88895137d 0x192c05c842f08fa 0x13ac3f28ae10dfa) (w 0x2afc05d823d00aa 0x2c46088bd10c2 0x209c00a8001116a 0x1e1419083fd0026)))))) (q (q (q (q (q (w 0x4e42180270d3e 0x1f92018cbc90b2d 0x201c03e8d8d057a 0x4c01983490e5e) (w 0x2b145178485157e 0x18dc2ed800b0cde 0x22d445e8861004e 0x25da009c0150002)) (q (w 0x2bfa019c2430556 0x18dc00a85db157e 0x28bc56288bd10c2 0xc844ee80330cde) (w 0x230400088b5004e 0x4c01384850016 0x30fc01083388027 0x8600583210de2))) (q (q (w 0x36543d78b4d0d71 0x84022c31f086e 0x26e4566809903b2 0x2c000886511a6) (w 0xc843478637025a 0x28bc17f807f158a 0x5400980270cde 0xc84347805a8043)) (q (w 0x19bc51782ff00fe 0x1cba024c013077e 0xc843478563169a 0x28bc17f807f158a) (w 0x1c3c6d0405b8cde 0x16c6ca81df0f5e 0xd041a380490ac6 0x2b1431b85db077e)))) (q (q (q (w 0x9c00a866f145e 0x1214010801305fe 0xefc04e4021804e 0x400580130042) (w 0x356410486748093 0xcf443b889701f2 0x1bc44ee820f02e2 0xbfc03f83210d1e)) (q (w 0x274024866f145e 0x84009800b0002 0x112009c027090a 0x219446989b9159a) (w 0x1fc56283210d1e 0x4a010c66f145e 0x24c0ec4037806e 0x1bc400a812d16b2))) (q (q (w 0xbfc00980270642 0x78402d4045806e 0xbfc022802106e2 0x4190868f006e) (w 0x9c31b80150bb6 0x1214009800b027e 0x112c5ed400b804e 0x2c42040138782)) (q (w 0x3e8200ac001003e 0x2c0b740219532 0x15d201bc015004f 0x107c2dd823f16d6) (w 0x1b4c2098188808b 0x1d340228d81114e 0x21744208bb70d1a 0x2c00088a1113e))))) (q (q (q (q (w 0x9c2d18647089e 0x241402b85a4808b 0x11444948205080a 0x39c0ff869f0f0a) (w 0x22bc00088a113a6 0x75c01b800b115a 0x126022800b175e 0x38c4599867b0f65)) (q (w 0x1f3424f80ef0a62 0x279447f866f145e 0x18dc024843d114e 0x2ebc456885d113e) (w 0x11401b86ab0e9a 0x2c0b7800b1082 0x39a01bc037090a 0xc7401b4045878e))) (q (q (w 0x37401740378016 0x400f800b0093 0xdc227801f090a 0x5bc420401f8002) (w 0x1d0200fc00b003e 0x400588a1063a 0x11ac02c4037803e 0x22cc01b89e71416)) (q (w 0x6440240378016 0x22846b58a2d12a6 0x2c459889f0002 0x6600f865f0e0a) (w 0x22b400c80e10345 0xc740058015006e 0x380c45040198016 0xae418e8d8c806f)))) (q (q (q (w 0x2c00088a1115e 0x113c024401f803e 0x7c0058019090a 0x458088a08033) (w 0x184420401f8016 0x6400580011142 0x12424280148093 0x7e00f8027002b)) (q (w 0x1264668e2d1299 0x7e005831d003d 0x5202bc68509ad 0x9c00ac00b063a) (w 0x1661aa8716804f 0x203a02dc2d9003d 0x1602030c80d0f86 0x22b41d585a71466))) (q (q (w 0x7c1ea805b175e 0x1e244b088a50c8e 0x646c682a90cce 0x2c00088a1063a) (w 0x1d0c314401f804e 0x2294000814506ae 0x5600a800b0032 0x117a02dc65f0795)) (q (w 0x1a8c250850f0e8a 0x279c1ea897109c6 0x1d6c3958743163a 0x229c32f86670d56) (w 0x6445288a910ba 0x9c00a800b1166 0x15a00ac00b1166 0x192c15882ab06aa)))))))) (q (q (q (q (q (q (q (w 0x1bf42388e1d077e 0x2294454885d13ce 0x209445980270032 0x2c00088a1002a) (w 0x7c242800b063a 0x2362005c36d0003 0xe1400ac8d51992 0x16f41098f690552)) (q (w 0x1e640008647061e 0xe1400040198cbe 0x32441028072803f 0x233c46a88d91c56) (w 0x84c2d1838d003e 0x2fa00cc0190002 0x9e0008213049a 0x328c01380d50465))) (q (q (w 0x14341c68e2b074a 0x1d6c382839f0b46 0x199c395865f0f32 0xdba00cc0190002) (w 0x9e0008213083e 0x22bc4298ca30fa5 0x186202bc001073e 0x23544228a1d1406)) (q (w 0x18e00088cb1142 0x44528a1d1091 0x2464065803880cb 0xa7417d40398002) (w 0x116422f8c9f03ce 0x1941ea80010426 0xe9c38286a913f2 0xe1c19481590552)))) (q (q (q (w 0x38ac031803906fe 0xc0c1c68405003e 0x191c18782df0b76 0xe600080270426) (w 0x6601c84850031 0x201cc38d0001 0xe4715406386fa 0x19e0d482f880cb)) (q (w 0xdfc1498657146d 0x196a034c0011426 0x3384291803f0cc2 0x3dc08f89bf09d6) (w 0xff445688511686 0x13342cf8e2b0642 0x24a201fc00104aa 0x8fc01f879d080a))) (q (q (w 0xe1c00f838d002e 0x5e00080c30032 0x201fc30d0001 0xe1c000406f8702) (w 0x1fe109800080fb 0x2040c6070001 0x55c0004087829a 0x24e0a980008123)) (q (w 0x204ac1430001 0xdfc0004099829e 0x286005824e813b 0x2052c2550001) (w 0xde400040a7848a 0x2ae12d80008153 0x205ac38b0001 0x2e2400040b993e2))))) (q (q (q (q (w 0x31e4f780008177 0x2065c6f90001 0x57c00040cd8f6a 0x356149800081a3) (w 0x206bc2a30001 0x323400040d9991e 0x39e156800081c7 0x2078c78d0001)) (q (w 0x3aec00040f985ba 0x41676780008207 0x2084cf010001 0x29ac000410b85c6) (w 0x45e18c8000822b 0x208cc1190001 0x994000411b864e 0x48661d8000823b))) (q (q (w 0x2091c25d0001 0x342c000412593ae 0x4ae17780008253 0xc12097c3630001) (w 0x44400041338016 0x43e08780008223 0x209bca130001 0x2aac00040bf817e)) (q (w 0x4ee0a580008273 0x209ec3650001 0x35c40004141859e 0x51618980008287) (w 0x198a0a4c6b10001 0x394000414b8016 0x5362fa800081cb 0x20a7c00b0ea9)))) (q (q (q (w 0x2c47c4151943a 0x60ad800082a7 0x1420aac00b1155 0x2c01440518016) (w 0x214420b88ee8017 0x1d6c286891310ee 0x1d0c333872b0cbe 0xa600b80190d56)) (q (w 0x17840f783411101 0x1c5446588a510d6 0x13c42768cc50ebe 0x87437486db0a5e) (w 0x1704202807d099a 0x28c4b1856f0b7e 0x8fc32f875b0ac6 0x11401480a5003e))) (q (q (w 0x11600b80c30032 0x258c20280630a51 0x212466285630a5e 0x8fc32f875b008a) (w 0xcd200bc029002e 0xff44578853170e 0xa400b823f0642 0x1e7420280e4802f)) (q (w 0x8fc00b813f1c56 0xbea00bc01f0032 0x11603e802984d6 0x363446840e5816a) (w 0x1e642e082710bd2 0x2ebc30741578cbe 0x2be07680af0162 0xa2058cb43115d)))))) (q (q (q (q (q (w 0x2d0c08f813713d6 0x5e00b80e48053 0x245c481803d00e5 0x197c382801f143e) (w 0x88c70a89a6807b 0x3a44df88d90f4e 0x197c382832101ee 0x15ac2df85c1062e)) (q (w 0x101428c89630b52 0x7c4e384231252 0xc5a0acc6670f12 0xf40ac811f1686) (w 0xf619083fd047e 0xf446a8ca3134d 0x7c02e8321003e 0x184a00cc019002e))) (q (q (w 0xcbc09e8081095a 0x29403784cd048e 0x121400c403d814e 0x3a45774019802e) (w 0x1434544807101ee 0x5c00c801f00df 0x1d200cc017090a 0xff405f80710052)) (q (w 0x5c00f84850642 0x121403740198032 0x5e00c8017003e 0x3cd464d84f30059) (w 0x214c41d884910ae 0x5e09480168033 0x1332014c0670295 0x3e94197402d80fa)))) (q (q (q (w 0x215c62388f480cf 0x1be66a89e709e6 0x12cc55087df03fd 0x1c41fc806e80e3) (w 0x125425684a903d2 0x30c05380170c26 0x2a4031807f0ace 0x363403e8c8a80eb)) (q (w 0x3e9411082a90282 0x4a400b80751ed2 0x5c2b4811680eb 0x317423340a580ea) (w 0x8f45ad80710966 0x10600b80750082 0x51c06d407180c6 0x8840a081d9047a))) (q (q (w 0x10408f80711ed2 0x10603a8017090a 0x15402080290e45 0x1b5a020c01700ea) (w 0x3b842fb80c90882 0x1f40068fa50b36 0x253c51b84ab090a 0x1c60a0848501aa)) (q (w 0x2940208075002e 0xf544aa8342814f 0x27dc5a188ad114a 0x47c0ec832107fa) (w 0x5c2428141014e 0x29e052804100ea 0xa4715808700e1 0x1d40528041014e))))) (q (q (q (q (w 0x2c446e14017802e 0x13c076808c8053 0x1964609851b0da6 0x38b4414819f1c4a) (w 0x22844668865108a 0x197c3ad832107fa 0x9da020c6ab0e9a 0x22a44538825019a)) (q (w 0x10421687ab10ba 0x106190870d0072 0x19b2038c01f089e 0x7c03888d51946) (w 0x20e429a827680e3 0x1d6441890f0072 0x1c442b88d91202 0x1c60948017003e))) (q (q (w 0x324405a82170ae5 0x34409b809d03d6 0x10b406688a6810f 0xe40208cc51c5a) (w 0x197c3ad83210e1a 0x11c49d81b68083 0x23344328845116e 0xff445088cf1196)) (q (w 0x1cb432f875b0642 0x102052c35f0d56 0x2a8c03740a7803e 0xecc49d8273163a) (w 0x214c47e88af11e2 0x5c053887b120e 0x197c3ad832107fa 0x29e03886ab0e86)))) (q (q (q (w 0x11c6628b130da5 0x32cc47a890100a6 0x220c48d88571166 0x1d6c39680a7121e) (w 0x197c35580bd07fa 0x1fc03880170642 0x3c4455b8846814f 0x7c053813f1d86)) (q (w 0x29e03f8071002e 0x1c34457842d11a9 0x2352020c3210082 0x104087405780ae) (w 0x5c01c801f1c56 0x2d1c47540a7814e 0x2c605888528153 0x3264538ebd1149))) (q (q (w 0x54a066ca7501cd 0x1b4c0798053015e 0x22cc47a8fa31202 0x2f4020891b10ae) (w 0x1cb419083fd023e 0x28bc33387890d56 0x1c432380cd0cde 0x34600f8017014e)) (q (w 0x2941d285210465 0x1d6c190870d0b46 0x22ca052c65f0f32 0xc841fe885702a2) (w 0x7c052805681d3 0x344038801701d2 0x33140298b1280af 0x32cc47a89010da6))))))) (q (q (q (q (q (q (w 0x10444188571166 0x1e6439680b10152 0x1aac05e83fd0eb6 0x1c400f83210cbe) (w 0x5c053811f00ae 0x3e846fa40418252 0x14e35586d30e9a 0x47c02980211095)) (q (w 0x1fc2dd8405029a 0x29bc47e40218c8e 0xaa4115849f10de 0x2dd40088029079e) (w 0x1abc02584f11a3e 0xff432f80f71812 0x19bc5178a570642 0xa601c88248023))) (q (q (w 0x4bc00888a7024e 0x3b5c05981328023 0x21744568baf093e 0x13c6fa80ef01ea) (w 0x14c0c38b430312 0x28bc19083fd0022 0xf3c26840118cde 0x127c178830b013a)) (q (w 0x2104428884b1d0a 0x28bc35587430022 0x3ac2008c0210cde 0x23433d88190f4e) (w 0x3bc07a885d115e 0x2d0c0c4804f1bea 0xc841fe8053030e 0x28bc52b865f0eb6)))) (q (q (q (w 0xe440e40218cde 0x84425894d0a6a 0x113c2428011023e 0x33406a80e68023) (w 0x20aa010c4850ad2 0x24b447e404b8072 0x2a0c457404f91d2 0x49c768804b008e)) (q (w 0x13c4276804f093e 0x28bc52b86db152a 0x1cb43a1874d12c2 0x199c33783fd0eb6) (w 0x84190865f0d56 0x2fd441540478022 0x11c242404f8e3e 0x1340ab80a0808f))) (q (q (w 0x1e2475e86c71a8e 0x199c242854d0e5a 0x212c37e875f0d56 0x21344248f3510a2) (w 0x8400f804710a6 0x4600b80410022 0x42010c14b1089 0x1fc02240118252)) (q (w 0x11600880418282 0xb668f80670059 0x1b4c016811f010d 0x279c50d402d81ee) (w 0x172023c825114e 0x30c01c8047005a 0x50400f812f002e 0x36a016c011008a))))) (q (q (q (q (w 0xbc24284eb0306 0x5c016844f03b2 0x1c8a016c0110282 0x4402a802d003e) (w 0x13657d88a6805b 0x236445081a11195 0x10a4279807480a7 0xf5c58c405581ee)) (q (w 0x279c58e840b1276 0x217445688b3114a 0x1d0c396865f0eb6 0x125c02980550d56) (w 0x1aac3a1806f009a 0x5c00f805d003e 0x1e0a026c045005a 0xf440aa8b53019e))) (q (q (w 0x302413983d50ac6 0x23a443788fb1bea 0x199c4b08743114e 0x2a543378a2f14ae) (w 0x1aac3a6832107fa 0x19ec042868080a7 0x24ec66a8ed10f4e 0x4c409a81270096)) (q (w 0x197c3ad8053093e 0x19bc5178a570e86 0x1d3419083fd152a 0x5042ed81d90d56) (w 0x5c02684850c6e 0x4a4022802d0022 0x3605a800c8023 0x2b0200bc5351299)))) (q (q (q (w 0xbec1698c3104be 0x8c309803f0102 0x65c0cd89eb007a 0x5342b381d7010e) (w 0xb600880c30122 0x245c4698a510cd9 0x33646188000807b 0x31a000c09109e6)) (q (w 0x1e2c000897b01c2 0x2440a6802d0122 0x24435f80c30022 0x10430b40018022) (w 0x4ac233846b003e 0x1c34512842d06ce 0x5bc3b487670ec2 0x66405f8f690552))) (q (q (w 0x11ac03f827d0222 0x441b3812b08ce 0x33408c8120805b 0xb6000814d005a) (w 0x347c01580630335 0xb4097835316ea 0x3b8a01fc0110002 0x124407084e7077e)) (q (w 0x1d0c618819b19b2 0x3e942fc40418d56 0x17bc23985bd0136 0xf457d83f308d6) (w 0xe403e800d14f6 0xfc0008041027a 0x8fc008801f005a 0x25c42168e2c801b)))))) (q (q (q (q (q (w 0x40068039021e 0x197c3ad8705003e 0x25c2006c01102de 0x24c04a81050ab2) (w 0x58c4b2403d8132 0x27cc71689931a06 0x197c3ad84f312e2 0x2722020c6ab0e86)) (q (w 0x23d441c80458a6a 0xf40208901122e 0x3408f809500c6 0x1aac3ad874d02de) (w 0xb401f80010cbe 0x4f2000c011003e 0x261c09d400d81fa 0x7c01c810d032e))) (q (q (w 0x44000802d833a 0x23a400b882a8003 0x1e245528ce0802f 0x29a4309866712f6) (w 0x9f454b8c29047e 0x384013856703ae 0x66c01183f1080a 0x296a013c0110122)) (q (w 0x149c29780271562 0x44048819b0046 0x44048814c804f 0x4f46278a36807b) (w 0x440488069028a 0x42428027007a 0x25ec1ea8cde807f 0x31c24a80e10456)))) (q (q (q (w 0xfc0018c31146e 0x440488027007a 0x2dd40158d1e804f 0xae097819b029a) (w 0x4201ec4f50e69 0x3404e403f8336 0xfc0708c2900c2 0xf43558743028a)) (q (w 0x121400880270056 0xf4030400d8002 0x66c0708485007f 0x1aac00687431862) (w 0x9c00880010056 0x2e42ac81da8003 0x2640498095023e 0x38407f803e801b))) (q (q (w 0x1f641668978804f 0x392015cc9f0ebe 0x44016800100c6 0x4606488ac8003) (w 0x3002016c6e70749 0x1d0401fc0010aea 0x8fc01c8e2b0002 0x1b2c4224041803e)) (q (w 0x20a2025cc791dc6 0x219446788cd094a 0x38ac083874111b2 0x104026c0010072) (w 0x328c6804041803e 0x3002029c8531eb2 0x2d43a0823903ae 0xe6c7154055847e))))) (q (q (q (q (w 0x104026805504d2 0x3002020c01f0002 0x1440c4404d8e9e 0x16145cf85e480a3) (w 0x2364450858b041e 0x258432f87990e82 0x16d42de80eb0cce 0x14431c404d809a)) (q (w 0x16d42de801480a3 0x168c45080510522 0x1e64314868d020e 0x1343a081e10cbe) (w 0x10400f80010c8e 0x228471488d2802b 0x199c4b0874111b2 0x7c000801501d6))) (q (q (w 0x2b4430187ca802b 0x3dc107858b067a 0x197c3db884511b2 0x106000866f0dd6) (w 0x6b442b8a7f0905 0x432f87050082 0x19bc3758053063a 0x7c0008015063a)) (q (w 0xbd443e835a802b 0x1eec19e821d0dea 0x2d0c07b8d011916 0x20c2ba88cd0246) (w 0x191c2d1805118f2 0x18a434680150c6e 0x2194422866f0dd6 0x400f88a1041e)))) (q (q (q (w 0x2b7c08088f28083 0x233c107804111a6 0x7c42288a110ca 0x380c000866712c2) (w 0x260c6c640418002 0x3dc68087950682 0x144660857511fa 0x18a4337868d0dd6)) (q (w 0x22bc429890710f6 0x10446a80011eb2 0x2bfa026c5a3003e 0x292c4e589610066) (w 0x147c48988590cce 0x241c45788d5009a 0x7c000804110f6 0xcda00ac0150c6e))) (q (q (w 0x52020c2f50682 0x30f200ac01f00ca 0x432f8705085a 0x1b7c180888c809b) (w 0x21dc48b89031306 0x24cc234886a80a7 0x258c1e7856d080a 0x14c2b18709120a)) (q (w 0x272c36a89770112 0x19bc37580410cce 0x24142b683fa80a7 0x14405780f30562) (w 0x1aac34686390faa 0x19bc3758041145e 0xa446c6405183c2 0x4026805300a2))))))))) (q (q (q (q (q (q (q (w 0x363402c83a4809b 0x1c1405189630866 0xa3c4a440538cbe 0xaa46348cb080ab) (w 0x16242c385fd0fc6 0x2ebc19080550b06 0x14c4a4866712c2 0x21745d788b3115a)) (q (w 0x1360008321009a 0xfc6c682a91e65 0x17242bb823f0576 0xee01d86f70086) (w 0x92c6d088950ef5 0x322c499821d01a6 0x2b34107812d14e2 0x228443288cf11a6))) (q (q (w 0x199c4b085db108a 0x35446eb88ee807f 0x17b43ee40538fe6 0x15b449985bd10d6) (w 0x14c71d87090146 0x25dc04480770552 0x1cba02ac20f0daa 0x158c71d80330ada)) (q (w 0x1dc14880531102 0x1540f080510112 0x272c31b85db041e 0x19bc517866712c2) (w 0x19d41334033825a 0x28c4b182110866 0x14633389cb0536 0x1c246d083d914e5)))) (q (q (q (w 0xac41558051051e 0x2246c680ad13d2 0x22b401782a70fe2 0xcc42e80dd175e) (w 0x199c4b086370bb6 0x21040968f1a8067 0x18dc01d803f0066 0x191c000801f0186)) (q (w 0x3b244794033802a 0xc201dc34b1026 0x1f5436a82270486 0x9c446782c88063) (w 0x1f5436a83a1044a 0x1b5411f809c807f 0x144044856480a3 0xcf417880c30086))) (q (q (w 0x4107866f0dd6 0x191c019831d01ee 0x23c01f4043802a 0x1f5415483b10e46) (w 0xfe19f819d0bb6 0x158c01d84371b41 0xee2ed8a510466 0xec417482e51cd1)) (q (w 0x1c62e4051872a 0x375c096802f08ce 0x1c8c383803b0916 0x1dc446878100a2) (w 0xc0417a803f0112 0xcec19e833f03c6 0xc7407b819d041e 0x19bc375866712c2))))) (q (q (q (q (w 0xcc00a80430002 0x3b6c0ec80c2800f 0x122c391403b8c8e 0x21241e7801f08ce) (w 0xec42888750e12 0xcc18e8007041e 0x1e03e80150002 0xa5a00ac01f006d)) (q (w 0x1bda019c6671396 0xee323803780c6 0x3c6a01fc231000d 0x380c4298edb085a) (w 0x7c422865f0e0a 0xfe3238001007e 0xec45780150001 0x1c2200ac03f000e))) (q (q (w 0x8a401a403f9266 0x27941488d631102 0x19bc5628e3b145e 0x83c020803f0486) (w 0x15e201ac3210de2 0x1b7c19d8301003a 0xae44c180310696 0x277402080350532)) (q (w 0xfc12583210de2 0x19bc5628e3b07ce 0x8400ec20f0e12 0x20ec4268851142a) (w 0x5400080070462 0x22bc11e804c8043 0x229406e88a11c06 0x4003811f054e)))) (q (q (q (w 0x7c0108841002a 0x376c4e882b2800f 0x1e0948006802b 0x3312010c1e90249) (w 0x35a018c8cb1c5a 0xd60018005062a 0x65c07c81c914b1 0x380c018403f8002)) (q (w 0x401f809b0236 0x1c01c86ab135a 0x1fea01ac001006a 0x35ec66f8ce1008a) (w 0x6e4213804f0e4a 0x1d2c3c3800d1a06 0xe401a811f0122 0x26b43a680070002))) (q (q (w 0xd6190870d0d56 0x8fc019834d1769 0x32b201fc32d024a 0xfc00480d7000a) (w 0x192201fc0070002 0x202422488d109ea 0x3d546ab40419dc6 0x1b3c29780438e16)) (q (w 0x4e408a823f074e 0x415c8c29018a 0x26c08180410336 0x136003811d0042) (w 0xae45e780430d9d 0xd2419183a48087 0x10c40b88af1d12 0xf0c25881150a5e)))))) (q (q (q (q (q (w 0x10411f85af0576 0x340c09289e101c2 0x2b6402680050336 0x66a021c0070002) (w 0x1d0c0038021004e 0x2f3c01840278d56 0x26b438680270136 0x47402186ab0642)) (q (w 0x9e00380390002 0x1fea018c07d0069 0x355c51d803d01be 0xc844ee89c10066) (w 0x8fc5c840338572 0x340c0dc80410066 0x1aac3a689ad001a 0x9c08f80930122))) (q (q (w 0x1c00080390062 0x38c0ee40278c8e 0x1c0cb80210072 0x49411f81fa8063) (w 0x408e8031000a 0x9c196803f000e 0xac71640338002 0xcc04880950ebe)) (q (w 0x9e0038027193e 0xae0cd80c1032d 0x49418a81fd0471 0x2ac179403381ae) (w 0x40108125023a 0xdda01ac027000e 0x202419d84f512f6 0x1bc435587430892)))) (q (q (q (w 0x38c01fc8a10642 0x26c70188a1041e 0xd60038001006a 0xfe450820f007d) (w 0x12bc020ce030371 0x10e00081430912 0x65c021803903b9 0x26b401f8a5b000e)) (q (w 0x66c07f80230d56 0x9c0038001006a 0x2e42ac894c8047 0x26404a8093023e) (w 0x340c02040278122 0x1aac4d680070002 0x253447e40358092 0xd41a6403f92f2))) (q (q (w 0x24404a8049004e 0x4011811f000e 0x9e35f80068047 0x1d3400640358046) (w 0x3bb408686ab1a06 0xd4006c091012a 0x2cba011c023000e 0x8c00080358e9e)) (q (w 0x20240818e968083 0x843558079135a 0x2284020800703ae 0x10601188d909e6) (w 0x202407081911d2d 0x1aac03c841d135a 0x23642798041119a 0x10601180071142))))) (q (q (q (q (w 0x10401187410001 0x1d0c4bd8f968083 0x3fc66c87410d56 0x4020819b01c2) (w 0x362020c023000e 0x41405d81091c02 0x15745228ea88087 0x1aac4d684271b82)) (q (w 0x1344bc855c809b 0x204a026c6ab135a 0x109c21c8d0308fe 0x124026803f0572) (w 0x47c04880950086 0x8c00380010082 0x3600680268047 0x2782011c0070046))) (q (q (w 0x9e092802100be 0x1fca01fc23f0249 0x7ec15b87eb10ea 0x8bc01f80118022) (w 0x1e14010811d0056 0x1c00080270d3e 0x1f4173854a8043 0x1c6148139046a)) (q (w 0x408d819b0012 0x8c0048031000e 0x1f4518854a804f 0x8d42e486f70a16) (w 0x9e01380208063 0xfe40288751029 0x19bc51789b3007a 0x10417880d68083)))) (q (q (q (w 0x240718027016e 0x8c00380010042 0x7740cb40218186 0x8c2b480390062) (w 0x1c0108c31000e 0x30c01185690aee 0x1400180010066 0x12441df40218042)) (q (w 0x16b42b280c2804f 0xc60118021089e 0x1060008c2901ad 0x70c76a802f03e9) (w 0x75c52981250226 0x1c02080090292 0xc40118021089e 0xca004c0070336))) (q (q (w 0xc40048003000a 0x27243b240038002 0x1564355874d006e 0x47c05c886d03da) (w 0x24404c80950126 0xc01d8022800b 0x233453e88d28013 0x158c00e40219196)) (q (w 0x7640888150ffe 0x209445380451159 0x1a9438a4031914a 0xe9c1a089830522) (w 0x13b4190870d077e 0x340c00889f309e2 0x5c01e8711007e 0x1a7c3c2866f158a))))))) (q (q (q (q (q (q (w 0x19bc5178a570062 0x24355874d0042 0x47c0118001000a 0x1c0018091012a) (w 0xf2456a801c800b 0x195406e86510026 0x401d80c3005e 0x47c0118049089e)) (q (w 0x1c0018091012a 0x340034003800a 0xc82001c01f0006 0xc24240058016) (w 0x2601c810c800f 0x215a005c0d9032d 0x362e4884100da 0x2008c0910ae9))) (q (q (w 0x2364450880900d6 0x1c0134013800e 0x2600f80090026 0x1600180050001) (w 0x37e432080891aad 0x302449c8a708027 0x5e4298cc10be2 0x232c0258495124d)) (q (w 0x6a00ec00118f2 0x273410182710682 0x302410386a11abe 0x3d64483801701ee) (w 0x2354660887b11e2 0x5e000800310a6 0x8cc1a58c3d1abd 0x3dc00e82b90026)))) (q (q (q (w 0xc00b80190002 0x4e003850d0b46 0x33dc15c8cef12dd 0x228445988af114a) (w 0x4e00380010026 0x3dc000818d00f5 0x162c74083dc802f 0x228445989e7115e)) (q (w 0x4c20f8107002e 0x2362009c0070002 0x139a00ac8cb002a 0xf5468a89cd001e) (w 0x12540d3846d041e 0x1ab439f8ac500de 0x3dc00080891bb6 0x8cc6ab802c801f))) (q (q (w 0x176c0008015001e 0x3e003801301ee 0x364228c9b0019 0x3e0038013001e) (w 0xaa415b83b70fc5 0x17243688d8d0002 0x4c00788a10006 0x1ca007c0130a12)) (q (w 0x233c45088d9041e 0x1c00085a30006 0x4e00380010e82 0x23544578ca3029d) (w 0x4c000800310a6 0x3dc0024015800e 0x22ca00bc8a1000b 0x15dc2b080010116))))) (q (q (q (q (w 0x144c3bb4019800e 0x33dc4f3864b054e 0x6404f88a7114a 0x1fe200cc0070002) (w 0x6e15482b70bda 0x6c20080970ff1 0x17244598c3d01ee 0xa429a8a908037)) (q (w 0x7600389e7114e 0xaa415b85ed0fc5 0x6400d809f003a 0x3c2e48001002e) (w 0x1c0068015000e 0x162c36c400d802a 0x252c19d400f91aa 0x19400640158c56))) (q (q (w 0xa9c2978b7a801b 0x33dc452864b0eee 0x1c00289e70002 0x134c550885e802f) (w 0x22bc29780f10196 0x264445b864b08d6 0x22cc4f3801703ae 0x159c00180051152)) (q (w 0x11a006c007001a 0x3400380050072 0x16032800700ba 0x360eb8c310215) (w 0x340c084802b0e39 0x244006401781f6 0x3600480030002 0x6600481c9032d)))) (q (q (q (w 0x640498091131d 0x6e0048d030206 0x83c007401d800a 0x1d3c45088d91196) (w 0x3e0038001003a 0x162c1a584f30029 0x2c00b80e1041e 0x6640a4885f0eb2)) (q (w 0x40e48d030206 0xdea005c0050012 0x442c5847f1c5a 0x1446c88d50fce) (w 0x1b8a00ac001065a 0x246c41a853507d6 0x23f44578dd10fea 0x2c00a80110026))) (q (q (w 0xe40038001001e 0x10c0cb400b800a 0x2400081c91a06 0x1c01a400f800a) (w 0x11fc34540118002 0xcb446c88d50fce 0x204c23f87028027 0x340098351009a)) (q (w 0x2c007832d0022 0x400280070072 0x340c09d80188017 0x3e00280090016) (w 0x3c7768095032d 0x2e002800b033a 0x40488c350215 0x2468181c90006)))))) (q (q (q (w 0x27243a68628801f 0x2e43b2886d0ab2 0xe40cb811f0126 0x240818d030392) (w 0x1400d8005001e 0x7cc2218eca801f 0x122c0a4867707be 0x40c0078143031e)) (q (w 0x1400481c91a06 0x27ec3fb40098016 0x232c46c84751a0e 0x4004805b0fce) (w 0x2abc1754007800e 0x3e001800113ea 0x2fcc2d0846b0821 0x428485c9001e))) (q (w 0xc24280390012 0x2362005c00b000e 0x2c006805b004a 0xc0008039090a) (w 0x60038009000a 0x2400080391dd9 0x3e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h43 h48 h51 h55 h59 h61 h71 h91 h94 h95 h97 h107 h112 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u115 := (R u51 Z2594 51)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3921,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z914 82),(R u98 Z1840 98),Z2920⟩,⟨⟨Z316,Z4012,Z316,Z316⟩,(R u94 (R u82 Z1113 82) 94),Z2034,Z3325⟩,⟨⟨(R (R Z561 u91 91) u107 107),Z4131,(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,Z1251,(R u48 Z2241 48),Z3596⟩,⟨Z726,(R u94 Z1527 94),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨Z113,Z3942,Z113,Z113⟩,(R u18 Z973 18),Z1893,Z2969⟩,⟨⟨(R Z401 u71 71),(R Z4035 u91 91),(R Z401 u71 71),(R Z401 u71 71)⟩,(R (R Z1178 u71 71) u119 119),(R u43 Z2077 43),Z3445⟩,⟨Z619,(R u18 Z1308 18),Z2311,Z3665⟩,⟨Z779,Z1623,(R Z2697 u115 115),Z3831⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z3964 u91 91),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1025,(R u98 Z1937 98),Z3089⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1199,(R u34 Z2132 34),Z3496⟩,⟨Z646,Z1395,(R u126 Z2363 126),Z3721⟩,⟨Z798,(R u98 Z1735 98),Z2757,Z3864⟩⟩,⟨⟨⟨Z249,Z3985,Z249,Z249⟩,Z1064,(R (R Z2005 u111 111) u119 119),(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,Z1224,(R u43 Z2185 43),Z3559⟩,⟨Z667,Z1436,Z2488,Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2875,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3925,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u51 Z924 51),Z1860,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z320,Z4018,Z320,Z320⟩,(R u94 (R u82 Z1120 82) 94),Z2044,Z3333⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,Z1260,(R (R Z2270 u107 107) u112 112),Z3617⟩,⟨(R (R Z748 u31 31) u47 47),(R u94 Z1534 94),Z2647,Z3806⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z985 18),(R Z1901 u97 97),(R u126 Z2992 126)⟩,⟨⟨Z405,(R Z4042 u91 91),Z405,Z405⟩,Z1182,Z2096,Z3460⟩,⟨Z624,(R u94 (R u82 Z1331 82) 94),(R (R Z2326 u111 111) u125 125),Z3683⟩,⟨(R u48 Z784 48),(R Z1631 u31 31),(R (R Z2724 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3969,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1038,(R u98 Z1944 98),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z450 65),Z4065,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1208,(R u98 Z2151 98),Z3521⟩,⟨Z651,Z1400,(R u126 Z2375 126),Z3735⟩,⟨Z808,(R u98 Z1740 98),(R u126 Z2781 126),Z3880⟩⟩,⟨⟨⟨Z287,Z3991,Z287,Z287⟩,Z1071,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u63 Z3269 63)⟩,⟨⟨(R u43 Z519 43),Z4104,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1228,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3574⟩,⟨Z680,Z1440,(R (R Z2538 u97 97) u115 115),Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),(R Z2883 u55 55),Z3904⟩⟩⟩,⟨⟨⟨⟨Z88,Z3932,Z88,Z88⟩,(R u51 Z936 51),Z1872,(R u123 Z2940 123)⟩,⟨⟨Z361,Z4024,Z361,Z361⟩,Z1132,(R Z2059 u112 112),Z3341⟩,⟨⟨Z597,Z4150,Z597,Z597⟩,(R Z1282 u91 91),Z2283,Z3632⟩,⟨(R (R Z771 u71 71) u95 95),(R u126 (R u94 Z1539 94) 126),(R u51 Z2655 51),Z3813⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3954,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1000 82),(R u34 Z1910 34),Z3015⟩,⟨⟨(R u1 Z421 1),(R Z4047 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1187,(R (R Z2114 u97 97) u107 107),Z3465⟩,⟨Z631,Z1344,(R u48 Z2330 48),Z3689⟩,⟨(R u48 Z790 48),(R (R Z1657 u95 95) u128 128),Z2745,Z3848⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3976,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1046,Z1959,(R u123 Z3100 123)⟩,⟨⟨Z469,Z4072,Z469,Z469⟩,Z1213,(R u98 Z2158 98),Z3538⟩,⟨Z657,Z1404,(R u48 Z2450 48),Z3745⟩,⟨Z815,(R u43 Z1751 43),(R u126 Z2788 126),Z3884⟩⟩,⟨⟨⟨Z303,Z3998,Z303,Z303⟩,(R u18 Z1077 18),(R u48 Z2016 48),(R u63 Z3273 63)⟩,⟨⟨(R u43 Z528 43),Z4110,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1235,(R u48 (R u43 Z2228 43) 48),Z3579⟩,⟨Z704,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3786⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),Z2901,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3937,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z967 u91 91) u115 115),Z1880,(R u123 Z2953 123)⟩,⟨⟨Z374,Z4030,Z374,Z374⟩,(R (R Z1154 u31 31) u55 55),(R u43 Z2067 43),Z3385⟩,⟨⟨Z615,Z4162,Z615,Z615⟩,(R u18 Z1290 18),(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u126 (R u94 Z1545 94) 126),Z2690,Z3826⟩⟩,⟨⟨⟨Z184,Z3959,Z184,Z184⟩,(R u82 Z1011 82),(R u34 Z1918 34),Z3084⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1191,(R u34 Z2122 34),Z3489⟩,⟨Z637,(R (R Z1364 u31 31) u59 59),(R u48 Z2344 48),Z3706⟩,⟨Z794,(R u34 (R u1 Z1669 1) 34),(R Z2751 u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3981,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1053,(R (R Z1979 u47 47) u55 55),Z3111⟩,⟨⟨Z497,Z4077,Z497,Z497⟩,Z1217,Z2166,Z3543⟩,⟨Z663,Z1413,(R u48 (R Z2457 u47 47) 48),Z3756⟩,⟨(R Z827 u112 112),(R u51 Z1765 51),Z2802,Z3896⟩⟩,⟨⟨⟨Z309,Z4008,Z309,Z309⟩,(R u18 Z1089 18),(R u48 Z2025 48),Z3319⟩,⟨⟨(R u43 Z532 43),Z4126,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1242,(R u43 Z2233 43),Z3591⟩,⟨(R u94 Z713 94),(R u94 Z1478 94),(R u98 (R u82 Z2587 82) 98),Z3792⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3922,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R Z916 u66 66) 82),Z1850,Z2921⟩,⟨⟨Z317,Z4013,Z317,Z317⟩,(R u82 Z1114 82),Z2040,Z3327⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z4143,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,Z1254,(R u48 Z2242 48),Z3613⟩,⟨Z729,(R u94 Z1528 94),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3943,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z974 18),Z1894,Z2981⟩,⟨⟨(R Z402 u71 71),(R Z4036 u91 91),(R Z402 u71 71),(R Z402 u71 71)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u43 Z2080 43),Z3452⟩,⟨Z620,(R Z1311 u30 30),Z2320,Z3670⟩,⟨Z780,(R (R Z1628 u30 30) u31 31),Z2700,Z3832⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3965,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1027,(R u98 Z1938 98),Z3090⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1200,(R u34 Z2134 34),Z3500⟩,⟨Z647,Z1397,Z2364,Z3722⟩,⟨Z804,(R u98 Z1736 98),Z2769,Z3866⟩⟩,⟨⟨⟨Z261,Z3986,Z261,Z261⟩,Z1065,(R (R Z2006 u71 71) u111 111),(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨Z513,Z4095,Z513,Z513⟩,Z1225,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3560⟩,⟨Z668,Z1437,(R u51 Z2499 51),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2878,(R Z3901 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3926,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u51 Z926 51),Z1866,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z322,Z4019,Z322,Z322⟩,(R u82 Z1121 82),Z2047,Z3335⟩,⟨⟨Z571,Z4147,Z571,Z571⟩,Z1267,(R (R Z2271 u107 107) u112 112),Z3618⟩,⟨(R (R Z749 u31 31) u47 47),(R u126 (R u94 Z1535 94) 126),(R u51 Z2652 51),Z3808⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),(R Z1903 u97 97),(R u126 Z2997 126)⟩,⟨⟨Z406,(R Z4043 u91 91),Z406,Z406⟩,Z1184,Z2097,Z3462⟩,⟨Z626,(R u94 (R u82 Z1332 82) 94),(R Z2327 u125 125),Z3684⟩,⟨(R u48 Z786 48),(R u94 Z1643 94),(R (R Z2726 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3971,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1039,(R u98 Z1948 98),(R Z3094 u59 59)⟩,⟨⟨(R u65 Z452 65),Z4067,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1210,(R u98 Z2152 98),Z3524⟩,⟨Z652,Z1401,(R Z2377 u112 112),Z3737⟩,⟨Z809,(R u98 Z1742 98),Z2782,Z3881⟩⟩,⟨⟨⟨Z288,Z3993,Z288,Z288⟩,Z1072,Z2011,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u43 Z522 43),Z4106,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1229,Z2223,Z3575⟩,⟨(R Z694 u30 30),(R Z1444 u91 91),(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),(R Z2884 u55 55),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3933,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u51 Z937 51),Z1874,(R u123 Z2941 123)⟩,⟨⟨Z362,Z4026,Z362,Z362⟩,Z1135,(R Z2063 u112 112),Z3349⟩,⟨⟨Z598,Z4158,Z598,Z598⟩,(R Z1283 u91 91),Z2285,Z3633⟩,⟨(R (R Z772 u71 71) u111 111),(R u94 Z1540 94),(R u51 Z2656 51),Z3816⟩⟩,⟨⟨⟨Z172,Z3956,Z172,Z172⟩,(R u82 Z1007 82),(R u34 Z1911 34),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u1 Z423 1),(R Z4048 u91 91),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1188,(R (R Z2116 u97 97) u107 107),Z3467⟩,⟨Z632,Z1349,(R u48 Z2331 48),Z3690⟩,⟨Z791,(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3977,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1048,Z1962,(R u123 Z3101 123)⟩,⟨⟨Z471,Z4074,Z471,Z471⟩,Z1214,(R u98 Z2160 98),Z3539⟩,⟨Z658,Z1406,(R u48 Z2452 48),Z3746⟩,⟨Z817,(R u51 (R u43 Z1754 43) 51),(R u126 Z2793 126),Z3885⟩⟩,⟨⟨⟨Z305,Z4002,Z305,Z305⟩,(R u18 Z1082 18),(R u48 Z2019 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z529,Z4111,Z529,Z529⟩,Z1236,(R u48 (R u43 Z2229 43) 48),Z3581⟩,⟨(R u94 Z705 94),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3787⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z2904,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z969 u91 91) u115 115),Z1881,(R Z2963 u125 125)⟩,⟨⟨Z377,Z4031,Z377,Z377⟩,(R (R Z1155 u31 31) u55 55),Z2070,Z3397⟩,⟨⟨Z616,Z4163,Z616,Z616⟩,(R u18 Z1297 18),(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u126 (R u94 Z1546 94) 126),Z2691,Z3828⟩⟩,⟨⟨⟨Z185,Z3961,Z185,Z185⟩,(R u82 Z1012 82),(R u34 Z1922 34),Z3085⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1192,(R u34 Z2125 34),Z3491⟩,⟨Z638,(R (R Z1366 u31 31) u59 59),(R Z2354 u62 62),Z3716⟩,⟨(R u48 Z795 48),(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3982,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1057,(R (R Z1982 u47 47) u55 55),(R Z3123 u128 128)⟩,⟨⟨Z498,Z4079,Z498,Z498⟩,Z1218,(R u43 Z2172 43),Z3546⟩,⟨Z664,Z1420,(R u48 (R Z2458 u47 47) 48),Z3758⟩,⟨(R Z828 u112 112),(R u51 (R u43 Z1766 43) 51),Z2859,Z3897⟩⟩,⟨⟨⟨Z310,Z4009,Z310,Z310⟩,(R u82 Z1103 82),(R u48 Z2028 48),Z3321⟩,⟨⟨Z533,Z4128,Z533,Z533⟩,Z1245,(R u48 Z2235 48),Z3593⟩,⟨(R u94 Z716 94),(R u94 Z1479 94),(R u51 Z2597 51),Z3793⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3923 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,Z1852,Z2922⟩,⟨⟨Z318,Z4014,Z318,Z318⟩,(R u82 Z1115 82),Z2041,Z3328⟩,⟨⟨(R (R Z563 u91 91) u107 107),Z4144,(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,Z1256,Z2265,Z3614⟩,⟨Z735,(R u126 (R u94 Z1530 94) 126),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3944 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),Z1898,(R Z2990 u62 62)⟩,⟨⟨(R Z403 u71 71),(R Z4038 u91 91),(R Z403 u71 71),(R Z403 u71 71)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2083,Z3456⟩,⟨Z621,(R u94 (R u82 Z1319 82) 94),(R (R Z2323 u111 111) u125 125),Z3680⟩,⟨(R u48 Z781 48),(R (R Z1629 u30 30) u31 31),(R (R Z2721 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3966,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1032,(R u98 Z1942 98),Z3091⟩,⟨⟨(R u65 Z447 65),Z4062,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1202,(R u98 Z2145 98),Z3503⟩,⟨Z648,Z1398,(R u126 Z2365 126),Z3724⟩,⟨Z805,(R u98 Z1737 98),(R Z2778 u62 62),Z3868⟩⟩,⟨⟨⟨Z262,Z3987,Z262,Z262⟩,Z1069,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z517,Z4097,Z517,Z517⟩,Z1226,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3564⟩,⟨Z669,Z1438,Z2513,Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),(R Z2880 u55 55),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3928,(R u65 Z31 65),(R u65 Z31 65)⟩,Z934,Z1867,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z323,Z4020,Z323,Z323⟩,Z1129,Z2053,Z3337⟩,⟨⟨Z584,Z4148,Z584,Z584⟩,Z1268,Z2276,Z3619⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 (R u94 Z1536 94) 126),(R u51 Z2653 51),Z3809⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),Z1905,(R u126 Z3003 126)⟩,⟨⟨(R u1 Z417 1),(R Z4045 u91 91),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1185,Z2109,Z3463⟩,⟨Z628,(R u82 Z1334 82),(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨(R u48 Z787 48),(R u94 Z1644 94),Z2732,Z3842⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3973,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1043,(R u98 Z1950 98),(R Z3096 u59 59)⟩,⟨⟨Z455,Z4069,Z455,Z455⟩,Z1211,(R u98 Z2154 98),Z3525⟩,⟨Z654,Z1402,(R u48 Z2446 48),Z3739⟩,⟨Z811,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2783,Z3882⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3994,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1074,(R u48 Z2013 48),(R u63 Z3271 63)⟩,⟨⟨Z524,Z4107,Z524,Z524⟩,Z1230,(R u48 (R u43 Z2224 43) 48),Z3577⟩,⟨(R Z695 u30 30),Z1447,(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2897,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3935,(R u1 Z99 1),(R u1 Z99 1)⟩,Z938,Z1875,Z2946⟩,⟨⟨Z363,Z4027,Z363,Z363⟩,(R (R Z1151 u31 31) u55 55),Z2064,Z3359⟩,⟨⟨Z612,Z4159,Z612,Z612⟩,(R Z1285 u91 91),Z2294,Z3635⟩,⟨(R (R Z773 u95 95) u111 111),(R u126 (R u94 Z1541 94) 126),Z2665,Z3817⟩⟩,⟨⟨⟨Z175,Z3957,Z175,Z175⟩,(R u82 Z1008 82),(R u34 Z1916 34),(R u123 (R (R (R Z3068 u91 91) u107 107) u115 115) 123)⟩,⟨⟨(R u1 Z424 1),Z4050,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1189,Z2117,Z3469⟩,⟨Z633,Z1355,(R u48 Z2333 48),Z3697⟩,⟨(R u48 Z792 48),(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3978,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1051,Z1965,(R u123 Z3105 123)⟩,⟨⟨Z486,Z4075,Z486,Z486⟩,Z1215,(R u98 Z2161 98),Z3540⟩,⟨Z659,Z1407,(R u48 Z2453 48),Z3747⟩,⟨Z820,(R u51 (R u43 Z1763 43) 51),(R u126 Z2794 126),Z3886⟩⟩,⟨⟨⟨Z306,Z4004,Z306,Z306⟩,(R u18 Z1083 18),(R u48 Z2020 48),Z3317⟩,⟨⟨(R u43 Z530 43),Z4112,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1239,(R u48 (R u43 Z2230 43) 48),Z3586⟩,⟨(R u94 Z707 94),(R (R (R Z1471 u30 30) u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3789⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3940,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,Z1886,Z2965⟩,⟨⟨Z399,Z4032,Z399,Z399⟩,(R (R Z1176 u71 71) u95 95),Z2074,Z3422⟩,⟨⟨Z617,Z4165,Z617,Z617⟩,(R u18 Z1302 18),(R (R Z2302 u47 47) u61 61),Z3654⟩,⟨Z777,(R u94 Z1547 94),Z2692,Z3829⟩⟩,⟨⟨⟨Z186,Z3962,Z186,Z186⟩,Z1021,(R u98 Z1932 98),Z3086⟩,⟨⟨(R u65 Z440 65),Z4057,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1196,(R u34 Z2128 34),Z3493⟩,⟨Z643,(R (R Z1367 u31 31) u59 59),(R u126 Z2361 126),Z3718⟩,⟨(R u48 Z796 48),(R u34 Z1723 34),Z2753,Z3862⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3983 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1058,(R (R Z1983 u47 47) u55 55),(R u126 Z3220 126)⟩,⟨⟨(R Z506 u66 66),Z4083,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1222,(R u43 Z2174 43),Z3547⟩,⟨Z665,Z1432,(R u48 (R Z2459 u47 47) 48),Z3759⟩,⟨(R Z829 u112 112),Z1779,Z2871,Z3898⟩⟩,⟨⟨⟨Z314,Z4010,Z314,Z314⟩,(R u94 (R u82 Z1107 82) 94),(R u48 Z2029 48),Z3323⟩,⟨⟨Z539,Z4129,Z539,Z539⟩,Z1247,(R u48 Z2236 48),Z3594⟩,⟨Z724,(R u94 Z1481 94),(R u51 Z2598 51),Z3794⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R Z2911 u128 128),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,Z1854,Z2932⟩,⟨⟨Z319,(R Z4017 u91 91),Z319,Z319⟩,(R u94 (R u82 Z1119 82) 94),Z2043,Z3331⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z4145,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,Z1259,Z2269,Z3616⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 (R u94 Z1533 94) 126),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3805⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3945,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R Z1900 u97 97),(R Z2991 u62 62)⟩,⟨⟨(R Z404 u71 71),(R Z4040 u91 91),(R Z404 u71 71),(R Z404 u71 71)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2089,Z3458⟩,⟨Z622,(R u94 (R u82 Z1325 82) 94),(R (R Z2325 u111 111) u125 125),Z3682⟩,⟨Z783,(R (R Z1630 u30 30) u31 31),(R (R Z2722 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨Z194,Z3967,Z194,Z194⟩,Z1037,(R u98 Z1943 98),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z449 65),Z4063,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1205,(R u98 Z2148 98),Z3517⟩,⟨Z650,Z1399,(R u126 Z2374 126),Z3733⟩,⟨Z806,(R u98 Z1739 98),(R Z2779 u62 62),Z3875⟩⟩,⟨⟨⟨Z275,Z3988,Z275,Z275⟩,Z1070,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,Z1227,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3572⟩,⟨Z671,Z1439,(R (R Z2537 u97 97) u115 115),Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),(R Z2881 u55 55),Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3930,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u51 Z935 51),Z1868,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z353,Z4022,Z353,Z353⟩,Z1130,Z2056,Z3339⟩,⟨⟨Z588,Z4149,Z588,Z588⟩,Z1280,Z2281,Z3620⟩,⟨Z751,(R u94 Z1538 94),(R u51 Z2654 51),Z3810⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3953,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z999 82),(R u34 Z1906 34),(R u126 Z3004 126)⟩,⟨⟨(R u1 Z420 1),(R Z4046 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1186,(R (R Z2112 u97 97) u107 107),Z3464⟩,⟨Z630,Z1343,Z2329,Z3688⟩,⟨Z789,(R u94 Z1646 94),Z2736,Z3847⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3974,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1044,Z1958,(R u123 Z3099 123)⟩,⟨⟨Z460,Z4071,Z460,Z460⟩,Z1212,(R u98 Z2157 98),Z3536⟩,⟨Z656,Z1403,(R u48 Z2448 48),Z3741⟩,⟨Z814,Z1746,(R u126 Z2787 126),Z3883⟩⟩,⟨⟨⟨Z302,Z3997,Z302,Z302⟩,Z1076,Z2014,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u43 Z525 43),Z4109,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1234,(R u43 Z2226 43),Z3578⟩,⟨(R u94 Z700 94),Z1464,(R u34 (R u18 Z2560 18) 34),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),Z1824,Z2898,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3936,(R u1 Z100 1),(R u1 Z100 1)⟩,Z949,Z1877,(R u123 Z2952 123)⟩,⟨⟨Z372,Z4029,Z372,Z372⟩,(R (R Z1153 u31 31) u55 55),(R u43 Z2065 43),Z3384⟩,⟨⟨Z614,Z4160,Z614,Z614⟩,Z1288,(R (R Z2297 u47 47) u61 61),Z3637⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u126 (R u94 Z1542 94) 126),Z2673,Z3823⟩⟩,⟨⟨⟨Z176,Z3958,Z176,Z176⟩,(R u82 Z1009 82),(R u34 Z1917 34),Z3071⟩,⟨⟨(R u1 Z426 1),Z4051,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1190,(R u34 Z2119 34),Z3488⟩,⟨Z634,(R (R Z1363 u31 31) u59 59),(R u48 Z2342 48),Z3703⟩,⟨(R u48 Z793 48),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3858⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3979,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1052,Z1971,(R u123 Z3106 123)⟩,⟨⟨Z489,Z4076,Z489,Z489⟩,Z1216,(R u98 Z2163 98),Z3542⟩,⟨Z660,Z1412,(R u48 (R Z2456 u47 47) 48),Z3749⟩,⟨(R Z825 u112 112),(R u43 Z1764 43),Z2795,Z3895⟩⟩,⟨⟨⟨Z308,Z4007,Z308,Z308⟩,(R u18 Z1088 18),Z2021,Z3318⟩,⟨⟨(R u43 Z531 43),Z4125,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1241,(R u43 Z2231 43),Z3589⟩,⟨(R u94 Z709 94),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3791⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3941,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z972 18),Z1892,Z2968⟩,⟨⟨(R Z400 u71 71),(R Z4034 u91 91),(R Z400 u71 71),(R Z400 u71 71)⟩,(R (R Z1177 u95 95) u119 119),(R u43 Z2076 43),Z3437⟩,⟨Z618,(R u18 Z1303 18),Z2307,Z3661⟩,⟨Z778,Z1606,Z2693,Z3830⟩⟩,⟨⟨⟨Z187,Z3963,Z187,Z187⟩,Z1023,(R u98 Z1936 98),Z3087⟩,⟨⟨(R u65 Z441 65),Z4058,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1197,(R u34 Z2131 34),Z3495⟩,⟨Z645,Z1394,Z2362,Z3719⟩,⟨(R u48 Z797 48),(R u34 (R Z1729 u2 2) 34),Z2756,Z3863⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3984 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,(R (R Z1984 u47 47) u55 55),(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨(R Z510 u66 66),Z4088,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1223,(R u43 Z2179 43),Z3553⟩,⟨Z666,Z1433,(R u48 (R Z2460 u47 47) 48),Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1796 u97 97) u107 107) u115 115),Z2872,Z3899⟩⟩,⟨⟨⟨Z315,Z4011,Z315,Z315⟩,(R u82 Z1109 82),(R u48 Z2031 48),Z3324⟩,⟨⟨Z543,Z4130,Z543,Z543⟩,Z1248,(R u48 Z2240 48),Z3595⟩,⟨Z725,(R (R Z1499 u95 95) u125 125),(R u51 Z2604 51),Z3797⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2912,Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
