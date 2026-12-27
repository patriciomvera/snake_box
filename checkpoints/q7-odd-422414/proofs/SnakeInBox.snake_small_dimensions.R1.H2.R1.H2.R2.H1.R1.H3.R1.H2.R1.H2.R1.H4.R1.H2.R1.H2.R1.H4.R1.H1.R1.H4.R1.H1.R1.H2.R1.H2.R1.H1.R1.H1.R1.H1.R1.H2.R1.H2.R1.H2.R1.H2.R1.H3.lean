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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 136349643374616) (lf 548871) (lf 548871)) (lf 88859811084653856798556166) (lf 58829979607051) (lf 1666395641519685682)) (node (node (lf 13892837511) (lf 11677769774) (lf 13892837511) (lf 13892837511)) (lf 1360113478899417126) (lf 6107586579) (lf 3547567)) (node (node (lf 48932092911641) (lf 15705350250) (lf 48932092911641) (lf 48932092911641)) (lf 1482931) (lf 120960977617050) (lf 3293509)) (node (lf 10805829783) (lf 1441222253865271328) (lf 66527500754985) (lf 3482023))) (node (node (node (lf 1237127) (lf 136349911810076) (lf 1237127) (lf 1237127)) (lf 7046766601) (lf 6241787981) (lf 16712114389)) (node (node (lf 7674638256168252833928) (lf 16107044918) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 5973385237) (lf 3359007)) (node (node (lf 50029725442059) (lf 136355683172466) (lf 50029725442059) (lf 50029725442059)) (lf 66524279136309) (lf 14832803997) (lf 3424599)) (node (lf 35736342732817) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3449251))) (node (node (node (lf 1138699) (lf 136350046027806) (lf 1138699) (lf 1138699)) (lf 58827831894059) (lf 114912858300615) (lf 13872528070710125068344)) (node (node (lf 7748434236364146507923) (lf 119859653066816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 5570617367) (lf 3408175)) (node (lf 102814874558603) (lf 136902151184553) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 106113677861009) (lf 127007486189767) (lf 16175177963) (lf 10939924496))) (node (node (node (lf 112710479126669) (lf 15435874339) (lf 112710479126669) (lf 112710479126669)) (lf 8633913990596238000266) (lf 7583965201) (lf 1056889)) (node (node (lf 3691175955) (lf 15369617486) (lf 3691175955) (lf 3691175955)) (lf 63225610002451) (lf 136903761928345) (lf 3391803)) (node (lf 51129237069845) (lf 1581243) (lf 57731273482311) (lf 3260777)) (node (lf 1417385) (lf 14027399367) (lf 132507057856721) (lf 86871619387416)))) (node (node (node (node (lf 1335431) (lf 95667980976156) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 129207314784459) (lf 134706483716307)) (node (node (lf 927828394321723526) (lf 131953073193006) (lf 927828394321723526) (lf 927828394321723526)) (lf 11879702699) (lf 133605361361107) (lf 3227913)) (node (node (lf 6789122479188201341064) (lf 16242221170) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 2007221) (lf 1810525) (lf 3162443)) (node (lf 18144022470681) (lf 12953526433) (lf 108807751456828358694338600) (lf 3391859))) (node (node (node (lf 13745036271623) (lf 10603642910) (lf 13745036271623) (lf 13745036271623)) (lf 15637749927) (lf 14027432139) (lf 2040039)) (node (node (lf 5570224147) (lf 12482797626) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645491191848) (lf 16443416787) (lf 3490079)) (node (lf 32437673615371) (lf 31339772715033) (lf 6241853473) (lf 3359067)) (node (lf 2214797329) (lf 1745101) (lf 130307900334283) (lf 3219847))) (node (node (node (lf 5033385995) (lf 1335350) (lf 5033385995) (lf 5033385995)) (lf 90068884532266470469812234) (lf 114363102478534) (lf 16712016089)) (node (node (lf 99516339658901) (lf 128655746220096) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 188021991850006) (lf 3522863)) (node (lf 120407194820755) (lf 1531963) (lf 1053968771944571042) (lf 3539297)) (node (lf 319523) (lf 1035941177416278150) (lf 16175177933) (lf 105562780467216))) (node (node (node (lf 11745239179) (lf 16107044899) (lf 11745239179) (lf 11745239179)) (lf 3288702989) (lf 132505178595529) (lf 1056833)) (node (node (lf 3691175943) (lf 133054732320846) (lf 3691175943) (lf 3691175943)) (lf 133603213615283) (lf 51133398278219) (lf 3522875)) (node (lf 121506572230805) (lf 1532061) (lf 1612345848116297766) (lf 3441003)) (node (lf 1876141) (lf 14564335817) (lf 132506990739664) (lf 10200989720)))) (node (node (node (node (lf 89070240874630) (lf 113260167282716) (lf 89070240874630) (lf 89070240874630)) (lf 1384489) (lf 129207314768011) (lf 2007157)) (node (node (lf 44533509398537) (lf 12885426230) (lf 44533509398537) (lf 44533509398537)) (lf 1450033) (lf 119860996235410) (lf 3490065)) (node (node (lf 7969822190145161576584) (lf 131956831289446) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 6241820701) (lf 3457359)) (node (lf 18144022437905) (lf 614467) (lf 132506789404841) (lf 3539315))) (node (node (node (lf 92919001391241) (lf 113260301500446) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 15906513101) (lf 70926621122617)) (node (node (lf 12013707411) (lf 15369453626) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 14564368533) (lf 3227941)) (node (lf 50031738707979) (lf 66524816023605) (lf 5973352481) (lf 3539291)) (node (lf 88521357631633) (lf 1630279) (lf 129758144512170) (lf 3408255))) (node (node (node (lf 1400971) (lf 12886237248) (lf 1400971) (lf 1400971)) (lf 129205167038635) (lf 5436465225) (lf 1121530463204868280)) (node (node (lf 1237015) (lf 13825065027) (lf 1237015) (lf 1237015)) (lf 8855301943827363070096) (lf 729161) (lf 3391797)) (node (lf 120409073868947) (lf 172627285327898) (lf 860261) (lf 3359079)) (node (lf 1368227) (lf 5436416071) (lf 1974385) (lf 9664503824))) (node (node (node (lf 13892722823) (lf 16643981347) (lf 13892722823) (lf 13892722823)) (lf 1417387) (lf 132505178546321) (lf 3227907)) (node (node (lf 86871620378770) (lf 126458467762266) (lf 86871620378770) (lf 86871620378770)) (lf 1089970077883973778) (lf 1558296054712647754) (lf 3473729)) (node (lf 8117288054694580748428) (lf 1581229) (lf 15638257831) (lf 3178861)) (node (lf 30239724216359) (lf 15638012041) (lf 1085497268139327664) (lf 113259898847256)))) (node (node (node (node (lf 4764917767) (lf 126454307012636) (lf 4764917767) (lf 4764917767)) (lf 7046766631) (lf 1679437) (lf 13724904574675183108148)) (node (node (lf 10805715081) (lf 827446) (lf 10805715081) (lf 10805715081)) (lf 35737416622097) (lf 5973385299) (lf 3490073)) (node (node (lf 32437673631771) (lf 133056611369066) (lf 32437673631771) (lf 32437673631771)) (lf 1396146124410372118) (lf 121510733455517) (lf 3211601)) (node (lf 2214846481) (lf 630851) (lf 136904835670185) (lf 3342709))) (node (node (node (lf 756688309946753158) (lf 126454441230366) (lf 756688309946753158) (lf 756688309946753158)) (lf 32438747504683) (lf 1504246261309063238) (lf 70926620893241)) (node (node (lf 14161207443) (lf 133053390143546) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 9003002018649834406036) (lf 3211559)) (node (lf 102815008792731) (lf 106115288703129) (lf 1585337443753263136) (lf 3293533)) (node (lf 106113677910161) (lf 5302181895) (lf 62129722712141) (lf 3539327))) (node (node (node (lf 13624500363) (lf 14630469667) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 62127843434513) (lf 1941725)) (node (node (lf 30238247673863) (lf 16241279043) (lf 30238247673863) (lf 30238247673863)) (lf 32439150206995) (lf 8120901717) (lf 3473719)) (node (lf 8043618172539944263826) (lf 12550758555) (lf 1908965) (lf 3506535)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 62129454063665) (lf 131951059927056))) (node (node (node (lf 11745353867) (lf 105564793733166) (lf 11745353867) (lf 11745353867)) (lf 1417357) (lf 6107603027) (lf 3350935)) (node (node (lf 1253401) (lf 136354072559706) (lf 1253401) (lf 1253401)) (lf 3825639445) (lf 121510733439179) (lf 3178821)) (node (lf 157232310509594) (lf 864793395117523100) (lf 66528037642343) (lf 3285391)) (node (lf 56628540203047) (lf 58829979623499) (lf 64329148424243) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871887822876) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218610196615) (lf 99740291179273090748661770) (lf 1666395090623021106)) (node (node (lf 13892968583) (lf 15369355310) (lf 13892968583) (lf 13892968583)) (lf 166029477404714) (lf 7718199315) (lf 3383707)) (node (node (lf 84628054252200188107210772) (lf 16107044965) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515701) (lf 120960977551514) (lf 3342661)) (node (lf 10671579287) (lf 1441222253865205792) (lf 66528037642313) (lf 3506545))) (node (node (node (lf 1368199) (lf 10603487262) (lf 1368199) (lf 1368199)) (lf 11879653543) (lf 7315529805) (lf 16712114357)) (node (node (lf 1204243) (lf 16241279030) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 7852499029) (lf 3408159)) (node (lf 50031738724379) (lf 35737953558569) (lf 14832738461) (lf 3473751)) (node (lf 2214830097) (lf 1679561) (lf 1630362445917470762) (lf 3506553))) (node (node (node (lf 1812045835) (lf 11677319203) (lf 1812045835) (lf 1812045835)) (lf 58827026554891) (lf 14027448523) (lf 13872528070709319761976)) (node (node (lf 46732801122323) (lf 12885729344) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833297) (lf 188022394601542) (lf 3440943)) (node (lf 120407060603019) (lf 136902151184537) (lf 106994141352965631956762658) (lf 3473761)) (node (lf 725166411895472272) (lf 127007083520135) (lf 132507057873101) (lf 95667175669776))) (node (node (node (lf 918828891648401546) (lf 15436374118) (lf 918828891648401546) (lf 918828891648401546)) (lf 1417261) (lf 101553901283135817486237712) (lf 8658034753)) (node (node (lf 30238650327047) (lf 126457662455886) (lf 30238650327047) (lf 30238650327047)) (lf 63225878437907) (lf 136354006204616) (lf 3440955)) (node (lf 51129237069837) (lf 1532085) (lf 57731273482279) (lf 3309929)) (node (lf 1482921) (lf 14564270279) (lf 132507057856689) (lf 10200834072)))) (node (node (node (node (lf 1204363) (lf 10469425180) (lf 1204363) (lf 1204363)) (lf 783718705347707014) (lf 129207314800843) (lf 16309313747)) (node (node (lf 927837190414745734) (lf 133052584837166) (lf 927837190414745734) (lf 927837190414745734)) (lf 11879702695) (lf 120410819158163) (lf 3326217)) (node (node (lf 7969714099905612644488) (lf 16643981413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772796967) (lf 6241869909) (lf 3359055)) (node (lf 18144022470673) (lf 12953460897) (lf 108807751488355205353373736) (lf 3424627))) (node (node (node (lf 9740205152083657170950) (lf 102265185058846) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416589993) (lf 14832738507) (lf 1990887)) (node (node (lf 5570256915) (lf 113262180548666) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 14295916693) (lf 3522847)) (node (lf 50029859659787) (lf 66524279136297) (lf 8657805393) (lf 3391835)) (node (lf 4362346521) (lf 1876173) (lf 130307900137643) (lf 3416479))) (node (node (node (lf 5033517067) (lf 12482723875) (lf 5033517067) (lf 5033517067)) (lf 102816082665643) (lf 1712209) (lf 16712016057)) (node (node (lf 117108525703317) (lf 131954281152576) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 1777753) (lf 3211569)) (node (lf 102815008776331) (lf 32439015923739) (lf 1089997568963535010) (lf 3162467)) (node (lf 352291) (lf 126457260597382) (lf 16175177901) (lf 9664225296))) (node (node (node (lf 13892722827) (lf 16107462768) (lf 13892722827) (lf 13892722827)) (lf 7315267629) (lf 114912858284177) (lf 3162371)) (node (node (lf 84022336846697872777953286) (lf 136353267253326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 133603213598867) (lf 51133398278171) (lf 3350935)) (node (lf 14832378013) (lf 12953493661) (lf 1612345848116068390) (lf 3457387)) (node (lf 1876149) (lf 15638077641) (lf 132506990739632) (lf 102264782405656)))) (node (node (node (node (lf 1105927) (lf 119857237147676) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 981897982156300426) (lf 66528306159701)) (node (node (lf 10035244966473436856328) (lf 548918) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 35737416622125) (lf 133055135768722) (lf 3522833)) (node (node (lf 7969822190145161560200) (lf 133056342933606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396146674501828646) (lf 6241755165) (lf 3490127)) (node (lf 35736342749209) (lf 680003) (lf 136905372803273) (lf 3178869))) (node (node (node (lf 110511187435657) (lf 119857371365406) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 15906611405) (lf 66528306077753)) (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 16443482325) (lf 3260709)) (node (lf 85232590831888008332066826) (lf 35737953443865) (lf 1585337443753328720) (lf 3178845)) (node (lf 106113677910173) (lf 5302198343) (lf 129758144315562) (lf 3441023))) (node (node (node (lf 1663115) (lf 1335363) (lf 1663115) (lf 1663115)) (lf 102816082649227) (lf 62127843434569) (lf 16443613405)) (node (node (lf 30238247673875) (lf 15435874371) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 991321) (lf 3359031)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 893029) (lf 3408231)) (node (lf 1400995) (lf 5973286983) (lf 62129722695761) (lf 15369109520))) (node (node (node (lf 11745353873) (lf 16644333688) (lf 11745353873) (lf 11745353873)) (lf 15906218155) (lf 941365585509941392) (lf 3285391)) (node (node (lf 83573018345606) (lf 128657491050586) (lf 83573018345606) (lf 83573018345606)) (lf 1482805) (lf 1558296054712647706) (lf 3506497)) (node (lf 1302559) (lf 1581213) (lf 15504007367) (lf 3244397)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 1990771) (lf 119856968712216)))) (node (node (node (node (lf 4765048839) (lf 128653330300956) (lf 4765048839) (lf 4765048839)) (lf 3825606697) (lf 5436448843) (lf 13724918087123332661300)) (node (node (lf 11879587985) (lf 1876022) (lf 11879587985) (lf 11879587985)) (lf 62126769446959) (lf 6241820755) (lf 3244315)) (node (node (lf 50029859676187) (lf 136355146301546) (lf 50029859676187) (lf 50029859676187)) (lf 1515577) (lf 14832853197) (lf 3277139)) (node (lf 4362346527) (lf 630857) (lf 9150634525732254580904) (lf 3252619))) (node (node (node (lf 900803498022609030) (lf 128653464518686) (lf 900803498022609030) (lf 900803498022609030)) (lf 58827026571307) (lf 183623811194954) (lf 66527500640313)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 5973368903) (lf 3244331)) (node (lf 120407194837147) (lf 136902151184565) (lf 1585337443484827680) (lf 3342685)) (node (lf 88521223381137) (lf 56630151012359) (lf 62129722712109) (lf 83572547584016))) (node (node (node (lf 9887797121271134789642) (lf 14631067738) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 6862972516324592599178) (lf 7583965261) (lf 16376496348)) (node (node (lf 3691192343) (lf 16643981379) (lf 3691192343) (lf 3691192343)) (lf 63225878454323) (lf 8120901705) (lf 3506487)) (node (lf 8043618172539944263818) (lf 102816283967642) (lf 1941733) (lf 3539303)) (node (lf 1384611) (lf 7047159881) (lf 13577380161132188991568) (lf 133050571571216))) (node (node (node (lf 13892837515) (lf 11677491246) (lf 13892837515) (lf 13892837515)) (lf 1941677) (lf 7718215763) (lf 3449251)) (node (node (lf 31338296188951) (lf 15435874405) (lf 31338296188951) (lf 31338296188951)) (lf 7852204085) (lf 121510733373595) (lf 3195205)) (node (lf 157232310509590) (lf 1581121) (lf 62129454243913) (lf 3375473)) (node (lf 56628003266567) (lf 58829979639883) (lf 63228563054643) (lf 128653061865496))))) (node (node (node (node (node (lf 1138823) (lf 10469269532) (lf 1138823) (lf 1138823)) (lf 127005338443943) (lf 120410416455883) (lf 16443662563)) (node (node (lf 13892968607) (lf 126455514972206) (lf 13892968607) (lf 13892968607)) (lf 166029477404710) (lf 63228026183699) (lf 3522823)) (node (node (lf 84628054252200188107210760) (lf 16108003440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 990912328639266970) (lf 3162439)) (node (lf 87971601793174) (lf 11806492703664302850080) (lf 66528037642281) (lf 3539313))) (node (node (node (lf 1630343) (lf 10940039198) (lf 1630343) (lf 1630343)) (lf 12416524455) (lf 5436448781) (lf 9150688575524852891828)) (node (node (lf 1812127763) (lf 16643981366) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 14564368595) (lf 3440927)) (node (lf 32437673615379) (lf 35737953558553) (lf 995415378645057692) (lf 3490135)) (node (lf 4362346525) (lf 1745097) (lf 1630362445917274154) (lf 3539321))) (node (node (node (lf 2885787659) (lf 11678277678) (lf 2885787659) (lf 2885787659)) (lf 58827831861259) (lf 14027448519) (lf 16712114409)) (node (node (lf 86321931657363) (lf 15369502784) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 188022394601494) (lf 3457327)) (node (lf 120409073885339) (lf 136901614182553) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 864779649745649808) (lf 127007486173319) (lf 132507057873069) (lf 9664118800))) (node (node (node (lf 918828892453707914) (lf 15704342563) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288703019) (lf 132505178595533) (lf 1056881)) (node (node (lf 2080563207) (lf 128656685744206) (lf 2080563207) (lf 2080563207)) (lf 92487031319405306755432466) (lf 119311240331416) (lf 3473723)) (node (lf 10478164982626875818004) (lf 12550774941) (lf 57731273252903) (lf 3342697)) (node (lf 1876137) (lf 15638012103) (lf 132507057660081) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 102265050841116) (lf 1335435) (lf 1335435)) (lf 1035920284480454790) (lf 120410416439435) (lf 16309182643)) (node (node (lf 927837191354269830) (lf 136351119769646) (lf 927837191354269830) (lf 927837191354269830)) (lf 11745452199) (lf 133605361344659) (lf 3244301)) (node (node (lf 7969822190145161576596) (lf 16644874360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772796951) (lf 6241869901) (lf 3408207)) (node (lf 35736342749213) (lf 106115221553312) (lf 136905372803303) (lf 3473779))) (node (node (node (lf 84122371432583) (lf 105563719991326) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 15906480331) (lf 16644980966)) (node (node (lf 10134659219) (lf 119859250413626) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645356941328) (lf 14832836821) (lf 3178789)) (node (lf 50031738740763) (lf 66524279136281) (lf 6241787937) (lf 3440987)) (node (lf 4362346513) (lf 1876181) (lf 129207851638955) (lf 3359103))) (node (node (node (lf 1155211) (lf 12483584058) (lf 1155211) (lf 1155211)) (lf 129204361732267) (lf 5436465229) (lf 136905641238745)) (node (node (lf 954862087519248530) (lf 133053792796736) (lf 954862087519248530) (lf 954862087519248530)) (lf 7084346957107568115856) (lf 729173) (lf 3244337)) (node (lf 120407194820747) (lf 172627285393450) (lf 1089999767986790562) (lf 3309923)) (node (lf 417827) (lf 126457663250566) (lf 132507057627309) (lf 113259361976336))) (node (node (node (lf 10671497351) (lf 16241279011) (lf 10671497351) (lf 10671497351)) (lf 7315234829) (lf 132505178595473) (lf 3187075)) (node (node (lf 87421443301523) (lf 14630559834) (lf 87421443301523) (lf 87421443301523)) (lf 837768498751226002) (lf 51133398212635) (lf 3375425)) (node (lf 121506572181645) (lf 1581237) (lf 1612345298024710182) (lf 3506539)) (node (lf 1026919682631073954) (lf 15638143177) (lf 132506990543024) (lf 105563317338136)))) (node (node (node (node (lf 2617319431) (lf 10469810204) (lf 2617319431) (lf 2617319431)) (lf 3825541159) (lf 1053955576194228362) (lf 66528306159669)) (node (node (lf 10035389090458612408332) (lf 13825065014) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 62125695688749) (lf 133055538421906) (lf 3162391)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 1396146674501828630) (lf 12839352759550854397980) (lf 3539279)) (node (lf 2214846489) (lf 811075) (lf 136905372803241) (lf 3277173))) (node (node (node (lf 110512261177481) (lf 10604027934) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 1695823) (lf 66528305946681)) (node (node (lf 10403111059) (lf 128655343566906) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 14832803989) (lf 3309861)) (node (lf 87421711769747) (lf 66524816023593) (lf 1585317652275527712) (lf 3244381)) (node (lf 88521357598865) (lf 6912811079) (lf 129207784521898) (lf 3473791))) (node (node (node (lf 11476885643) (lf 13825064995) (lf 11476885643) (lf 11476885643)) (lf 129205167055019) (lf 7583965263) (lf 2007277)) (node (node (lf 30238650343447) (lf 15704342595) (lf 30238650343447) (lf 30238650343447)) (lf 32439284441139) (lf 729113) (lf 3408183)) (node (lf 6862900449933387776138) (lf 12550824107) (lf 958565) (lf 3424615)) (node (lf 1466531) (lf 7047028807) (lf 62129722695729) (lf 126453501706256))) (node (node (node (lf 13892837521) (lf 11677384750) (lf 13892837521) (lf 13892837521)) (lf 1450157) (lf 1080978823225868432) (lf 3293443)) (node (node (lf 86871620378758) (lf 131956025983066) (lf 86871620378758) (lf 86871620378758)) (lf 3825639475) (lf 1558296054712582170) (lf 3522881)) (node (lf 18144022454295) (lf 1482909) (lf 1044962122311188646) (lf 3309933)) (node (lf 56628540153895) (lf 1663051) (lf 64329148555347) (lf 10201374744)))) (node (node (node (node (lf 9666409167489918369799) (lf 131951865233436) (lf 9666409167489918369799) (lf 9666409167489918369799)) (lf 7046832169) (lf 6241755211) (lf 16712114419)) (node (node (lf 14027071633) (lf 15435874358) (lf 14027071633) (lf 14027071633)) (lf 62125695688721) (lf 7852433491) (lf 3375389)) (node (node (lf 32437539397651) (lf 133057014022256) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558581) (lf 121510733389981) (lf 3359063)) (node (lf 35736342732825) (lf 696393) (lf 1925227) (lf 3375481))) (node (node (node (lf 900812294115631238) (lf 131951999451166) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831877675) (lf 183623811194950) (lf 13872528070710125199448)) (node (node (lf 14161240211) (lf 12885450816) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 5973368855) (lf 3309867)) (node (lf 102814874558611) (lf 136901614280857) (lf 1859683) (lf 3318163)) (node (lf 106113677893785) (lf 6912794631) (lf 13429720636300764741676) (lf 85771570872336))) (node (node (node (lf 86321394720907) (lf 1335397) (lf 86321394720907) (lf 86321394720907)) (lf 8633913991695816810658) (lf 7583965257) (lf 3129472)) (node (node (lf 30238650327059) (lf 119860592590926) (lf 30238650327059) (lf 30238650327059)) (lf 32439284424723) (lf 8120901657) (lf 3522871)) (node (lf 1286173) (lf 12953542837) (lf 2007269) (lf 3178857)) (node (lf 1417379) (lf 5973286921) (lf 13577380161132188794928) (lf 136349106503696))) (node (node (node (lf 13892968587) (lf 113261375242286) (lf 13892968587) (lf 13892968587)) (lf 1433647) (lf 63228026200147) (lf 3482023)) (node (node (lf 48929945346057) (lf 15436914790) (lf 48929945346057) (lf 48929945346057)) (lf 7852171285) (lf 120410684874907) (lf 3227973)) (node (lf 157232243359766) (lf 35737953509409) (lf 62129454243881) (lf 3441009)) (node (lf 56628540137479) (lf 50033081278475) (lf 1666395641519816786) (lf 131951596797976))))) (node (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 129206509478091) (lf 16443662547)) (node (node (lf 783713206245867654) (lf 128654538260526) (lf 783713206245867654) (lf 783713206245867654)) (lf 166029410254886) (lf 102158438020455122562727954) (lf 3211529)) (node (node (lf 88520954912905) (lf 16241279077) (lf 88520954912905) (lf 88520954912905)) (lf 1482901) (lf 120410617757850) (lf 3342663)) (node (lf 1318945) (lf 12953526449) (lf 108807456308923179341512744) (lf 3359091))) (node (node (node (lf 11208417415) (lf 95668115193886) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 7315628109) (lf 2040051)) (node (node (lf 3422740499) (lf 105565599039546) (lf 3422740499) (lf 3422740499)) (lf 62126769446929) (lf 14832804051) (lf 3473695)) (node (lf 50029859659795) (lf 66524816023607) (lf 6241853521) (lf 3539287)) (node (lf 35736342700049) (lf 1876169) (lf 1630361895557480490) (lf 3187075))) (node (node (node (lf 2885902347) (lf 442403) (lf 2885902347) (lf 2885902347)) (lf 90068884478223274941366282) (lf 13893198023) (lf 16712114393)) (node (node (lf 117108257235091) (lf 126456722931776) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607913) (lf 188022394503190) (lf 3506479)) (node (lf 102815008776339) (lf 1116994424494424216) (lf 133606435250403) (lf 3514795)) (node (lf 864779649611399312) (lf 113263121064070) (lf 15906726093) (lf 102264245534736))) (node (node (node (lf 10671497355) (lf 15704809578) (lf 10671497355) (lf 10671497355)) (lf 7315234859) (lf 114912858316945) (lf 8657969217)) (node (node (lf 3691241495) (lf 131955220676686) (lf 3691241495) (lf 3691241495)) (lf 102816485367955) (lf 1794139) (lf 3506491)) (node (lf 10478164982626875817996) (lf 1532077) (lf 1612345848116297798) (lf 3391851)) (node (lf 1482925) (lf 13490512009) (lf 132506789224625) (lf 95667712540696)))) (node (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 129206509461643) (lf 1099011914909499570)) (node (node (lf 1187857) (lf 12482723894) (lf 1187857) (lf 1187857)) (lf 96768768688294) (lf 133055538430163) (lf 3326221)) (node (node (lf 7969822186296669536392) (lf 128658296356966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772698647) (lf 6241869853) (lf 3440975)) (node (lf 2214846493) (lf 581699) (lf 132506789404873) (lf 3506547))) (node (node (node (lf 92919001325703) (lf 10603749406) (lf 92919001325703) (lf 92919001325703)) (lf 15637815465) (lf 14832771277) (lf 2039929)) (node (node (lf 10403094675) (lf 12483076154) (lf 10403094675) (lf 10403094675)) (lf 106114751783085) (lf 16443449557) (lf 3195173)) (node (lf 50031738707987) (lf 35737953542169) (lf 8657772625) (lf 3490139)) (node (lf 88521357631641) (lf 125358554317000) (lf 129758144512202) (lf 3383707))) (node (node (node (lf 1269899) (lf 12885426211) (lf 1269899) (lf 1269899)) (lf 102815948431499) (lf 62127843434573) (lf 136905641107641)) (node (node (lf 954862087519273109) (lf 136352327729216) (lf 954862087519273109) (lf 954862087519273109)) (lf 8855234388183685070992) (lf 8120901717) (lf 3277107)) (node (lf 120409073901723) (lf 172627285393434) (lf 827491) (lf 3342691)) (node (lf 811043) (lf 1646665) (lf 8855504637150434525356) (lf 119856431841296))) (node (node (node (lf 11745239175) (lf 16241680498) (lf 11745239175) (lf 11745239175)) (lf 11879686315) (lf 132505178579089) (lf 3195139)) (node (node (lf 87421443301511) (lf 15369715802) (lf 87421443301511) (lf 87421443301511)) (lf 1089973376486105250) (lf 50033349713947) (lf 3440961)) (node (lf 14832345237) (lf 12953428125) (lf 15638257891) (lf 3539307)) (node (lf 1368103) (lf 14564270217) (lf 132506722107568) (lf 10201096216)))) (node (node (node (node (lf 2617434119) (lf 15369207836) (lf 2617434119) (lf 2617434119)) (lf 2751782921) (lf 1053962173263995018) (lf 66528305913909)) (node (node (lf 10035389090458612408328) (lf 14630469686) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 35737416622121) (lf 1744981) (lf 3424537)) (node (node (lf 17044376608779) (lf 131957099724906) (lf 17044376608779) (lf 17044376608779)) (lf 1396146674501730326) (lf 14832853205) (lf 3178833)) (node (lf 35736342749201) (lf 598083) (lf 132506789159081) (lf 3309941))) (node (node (node (lf 110512261243017) (lf 15369224222) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 44535523139655) (lf 70926621024313)) (node (node (lf 12013723795) (lf 131953878499386) (lf 12013723795) (lf 12013723795)) (lf 132503030849705) (lf 16443416725) (lf 3326245)) (node (lf 87421711769739) (lf 66524816023577) (lf 1585337443753328672) (lf 3277149)) (node (lf 106113677910169) (lf 6912860231) (lf 1941613) (lf 3506559))) (node (node (node (lf 13624369291) (lf 13825761358) (lf 13624369291) (lf 13624369291)) (lf 129204361715851) (lf 5436465169) (lf 2007261)) (node (node (lf 2080579607) (lf 16107044931) (lf 2080579607) (lf 2080579607)) (lf 63225610018867) (lf 8120901657) (lf 3424567)) (node (lf 8043492070650799079562) (lf 12550824091) (lf 1876195) (lf 3457383)) (node (lf 1859747) (lf 5973352521) (lf 62129722499121) (lf 128652524994576))) (node (node (node (lf 13892968593) (lf 102266258800686) (lf 13892968593) (lf 13892968593)) (lf 15906250925) (lf 1728595) (lf 3326211)) (node (node (lf 86871553228934) (lf 133055537627226) (lf 86871553228934) (lf 86871553228934)) (lf 7852171315) (lf 1558295504352788506) (lf 3547567)) (node (lf 1288047087694594070) (lf 1417373) (lf 1908841) (lf 3342701)) (node (lf 30239724199943) (lf 50033081294923) (lf 64329148555315) (lf 15369175064)))) (node (node (node (node (lf 1122439) (lf 133051376877596) (lf 1122439) (lf 1122439)) (lf 7046897705) (lf 7315497035) (lf 16443662549)) (node (node (lf 14027202705) (lf 15704342582) (lf 14027202705) (lf 14027202705)) (lf 35737416605713) (lf 6241853525) (lf 3490077)) (node (node (lf 32437539397643) (lf 136355548954736) (lf 32437539397643) (lf 32437539397643)) (lf 31339772813337) (lf 14832853149) (lf 3408215)) (node (lf 2214830105) (lf 696397) (lf 59930564976683) (lf 3424633))) (node (node (node (lf 900812294652502150) (lf 133051511095326) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747488267) (lf 183623744045126) (lf 13872528070710125199416)) (node (node (lf 14161436819) (lf 113262583201856) (lf 14161436819) (lf 14161436819)) (lf 106114751766673) (lf 5973270551) (lf 3359023)) (node (lf 120407060603027) (lf 106115288604825) (lf 63229100089443) (lf 3375457)) (node (lf 106113677893777) (lf 98531217785703672605851654) (lf 13429734148748914294828) (lf 86871082516496))) (node (node (node (lf 95118293082253) (lf 1876131) (lf 95118293082253) (lf 95118293082253)) (lf 8633859947400709554314) (lf 5436416017) (lf 8658034801)) (node (node (lf 2080563219) (lf 13825253454) (lf 2080563219) (lf 2080563219)) (lf 63225878470707) (lf 136903762026649) (lf 3359035)) (node (lf 51129505521691) (lf 12953542813) (lf 1892455) (lf 3211625)) (node (lf 1482915) (lf 7047028745) (lf 13577380161131920359472) (lf 85772107743256))) (node (node (node (lf 11745353863) (lf 119858445107246) (lf 11745353863) (lf 11745353863)) (lf 26941189349415) (lf 7718264915) (lf 3514795)) (node (node (lf 48932092846103) (lf 15704342629) (lf 48932092846103) (lf 48932092846103)) (lf 11363716797751741530132) (lf 120960977617098) (lf 3260741)) (node (lf 10805829787) (lf 1441222253865271344) (lf 66527500755017) (lf 3457393)) (node (lf 88858040197222780681601030) (lf 58829174300683) (lf 1666395641519816754) (lf 133051108442136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e2491c5530b79 0x1f22492c29d054e 0x249649287c30536 0x15a2493c4550871) (w 0xeba494c1c9039e 0x1ebc3a8492b87d2 0x1a863d786a08ea3 0x1e84361492d8dda)) (q (w 0x24c63d786ec925f 0x1ff2499c92d0705 0x1bd249ac91f09ba 0x1e843cf46f58d02) (w 0x1afa49cc6ef126f 0x1e843a0493b8f5e 0x24fe29d893d8f3e 0x18f24a0c19b0a75))) (q (q (w 0x4b445949438af2 0x1a8439f494591e2 0x1a0c3d6865c928f 0x252e3d7873e9293) (w 0x1cfc4a6c7af0f59 0x254629d894f8cba 0x1f524a9c7510f39 0x1efa4aac91108c2)) (q (w 0x1ad24abc83d08c2 0x25660ec87010e7a 0x19f43ab495b8742 0x1e724aec56d0eaf) (w 0x257e32e894d929a 0x24c435f49619286 0x258e20584fe8d7f 0x1dea4b2c4291255)))) (q (q (q (w 0xeba4b3c7ad0f5e 0x1aaa233c46708d6 0x1e6c3b949698d02 0x16f61d085bd0dfa) (w 0x1e0c348c7470d21 0x25b60fc828092d7 0x25be27f86090b5d 0x20724b8c29b0709)) (q (w 0x19724b9c8f50a1e 0x1a043dc49758f6e 0x25e635589778cba 0x25ee36287810d4d) (w 0x25f623081a90a75 0x66c4bfc12d02f1 0x260e12082829303 0x14ea4c2c4d312a1))) (q (q (w 0x18ec2ef498789a6 0x1dec1c2853b1313 0x424c5c6ed0e7e 0xc4a4c6c1d505d6) (w 0x11941d7498f864e 0x5e21e4c3e10792 0x3540bd499192f6 0x17042f44993832a)) (q (w 0x265e2e085ae932b 0x229a4ccc33903d9 0x22524cdc37306d2 0x424cec875010a) (w 0x267e43a884900f2 0x1d124d0c3731059 0x269637989a38e8e 0x1e0438849a78a72))))) (q (q (q (q (w 0x26a6334882c8e23 0x1b1c389c7470e25 0x26b633d86d69357 0x26be09f81430021) (w 0x1b9a394c7af0e51 0x1eac37049b18cfe 0x1cba4dac6a31367 0x19a445349b19362)) (q (w 0x26e633488c0936f 0x26be42689af1159 0x50442dc85b0021 0x26be4d78145027a) (w 0x424d3c9a70705 0x2134008485190a2 0x26ee09a8137109b 0x1b723d9c7b30cb9))) (q (q (w 0xcfc4cc497792ee 0x146c20285029333 0x26fe4d28382937b 0x270643f808511b9) (w 0xa144e1c67d0d89 0x2c0ac46f18de2 0x217c008415982b6 0x1b4e3d786d282b7)) (q (w 0x1b6a42fc3170dda 0x1aa418b89c58cfe 0x156c2ae865a938f 0x1c863d087209393) (w 0x273626389cb8d4a 0x1a924e7c7af0e39 0x271418c49d1935a 0x2d407b49c58d52)))) (q (q (q (w 0x2756424801093a7 0x197436287810f69 0x1b224ebc2850d8b 0x1c8438746c98d02) (w 0x276e28d83ae93b3 0x1cfa4eec4d31149 0x19fc35449df939e 0xb9433986ce8cff)) (q (w 0x1be41d042e58d66 0x76433c86b68ce7 0xe8417c89588cf3 0x1aa6076818485f3) (w 0x24ec39f46b7828e 0x1adc00846cf850a 0x2142424c88f1092 0x51c42d495980f6))) (q (q (w 0xa3a4f0c14f0296 0x256445f49e384aa 0x279612a85b292b3 0xd3c4f3c9b30da9) (w 0xe0a4f5c31913d3 0x1ebc38546f18de2 0x1caa4f7c73f13db 0x27ce38f89f18f56)) (q (w 0x1a9a4fac7550ad5 0x19ec4fa49f78e22 0x27d633088408cf7 0x27e63348661119d) (w 0x1b5a4fdc6611149 0x5bc06646d7925e 0x24be0568307096a 0x23c24fec7a10e1d)))))) (q (q (q (q (q (w 0x280648989ff88fe 0x19741c189310f59 0x230423f88cc9263 0x28162bc856a9407) (w 0x21140084a07907a 0x12d40b480cc9413 0x215c0084169815e 0x282e29f883a90af)) (q (w 0x198448a4a0d907e 0xa144bd817a941f 0xf261e485ee9423 0x17b42f583eb0b35) (w 0x20e408c88189427 0x1d1c3db4a159166 0x285e4bc817a8f6f 0x28663328661123d))) (q (q (w 0x286e1f483ed0bdd 0x223233ec67d0efd 0x163c1f9477f89a6 0x9ec2d94a1d88d2) (w 0x9041a84a1f84e2 0x288e14c83849443 0x1b8c512c7a10f15 0x1e1e3d78786944f)) (q (w 0x612514c5b70bd5 0x10ac20a4a2b835e 0xb32516c5010a0e 0x7e44784a2f8456) (w 0x6b43df4a31912e 0x1b5e36b82869467 0x19aa51ac27104bd 0xc3568a378f4e)))) (q (q (q (w 0x8ec1218a3983b2 0x28f630986409477 0x20ac51fc0750f8d 0x1eac3c44a419156) (w 0x291612082869487 0x1e263c487ab0ea5 0x2322523c4b10199 0xe0a524c91b064e)) (q (w 0xa525c2830d7e 0x1d4a335c66d0cd6 0x279c18c466d9366 0x1b024f3c2df069a) (w 0x293637086c18f56 0x293e19283271001 0x294645d82411119 0x294e43a832710f1))) (q (q (w 0xeba52ac14f0a01 0x1a043744a5788d2 0x1ba60fc856c8d03 0x29660eb85570a95) (w 0x296e02a80570b69 0x11ca52ec5b70b61 0x297e2f585ed07d6 0x298602880530b69)) (q (w 0x1402531c3270709 0x1b7c1a64a658cb2 0xa742ef46838d06 0x17042d846df88c2) (w 0x29a6308865a94cf 0x196a4f4c9e90625 0xc9c4164a6b8b82 0x29be16f860294db))))) (q (q (q (q (w 0x152e31486270a95 0x13fc4edc51713b5 0x29ce05c818494e3 0x29d62fe85b714d1) (w 0x1daa53bc1510a01 0x1e06372876b8f02 0xd3a53cc3090cb5 0x9042d24a7b85be)) (q (w 0x16943c0835094fb 0x1eac3b34a7f8482 0xbb2541c6d51503 0x17942e742ed8602) (w 0x1e2c3d08768950b 0xd323c5c5fd0b42 0x163c2f44a878d02 0x2a2e0f785749513))) (q (q (w 0x1d9a546c6590bd1 0x53c1ad46c18d82 0x2a3e2db85a08ecf 0x17ba548c5b70bd1) (w 0x15dc2b34a938522 0x1c263d38708952b 0x2a5e04080851411 0x2a5c43e807f10ad)) (q (w 0x61402789c10292 0x2a6620585069383 0x1f6254dc2910bb9 0xa6c54ec8890532) (w 0x249454e4a9f84fa 0x2a8619688ce953b 0xeba551c7a10ea9 0x2044ac4aa5895a)))) (q (q (q (w 0x8bc2cd4959917e 0xeba553c5e90bda 0xeba554c4af07de 0x14fc4644aab894e) (w 0x1eac3864aad918e 0x29d42d046e18dc2 0x2abe3b585a494eb 0xe323f2c7e50021)) (q (w 0x28dc37c4ab18606 0x28e237cc3a10006 0x4251bc2d505ba 0x12bc32d41db83b6) (w 0x2ad625284fe9567 0xeba2a4c5570a91 0x14ea01ac1e5006a 0x1d1c3c14ab788c2))) (q (q (w 0x146c20485028f07 0x2aee20584489573 0x14da172c2e503b1 0x2afe0bb8abd928e) (w 0x2b06283842b0a01 0x1a8a561c0d702ed 0x25343204ac58f56 0x253c29b494d8cba)) (q (w 0x2b264f887b0958f 0x1be2565c65d09e2 0xd42566c3f707fa 0x4645618acf936a) (w 0x13fc02b841495a3 0x27440bd40578a02 0xd2c3014ad3862a 0x16b41ad4ad58b4e))))))) (q (q (q (q (q (q (w 0x2b6616385ea95af 0x14ea56dc58d0bdd 0x1caa56ec4c713be 0x11e437c472b958a) (w 0x15dc2f74ac58902 0xe14321829115bf 0x251c29d4ae1866e 0x2b9608c817695c7)) (q (w 0x15e426e893f0c85 0x35c26a89cc927f 0x7c01f49cd9586 0x171c2d7403f8142) (w 0x1e0e3c1874495cf 0x15ee2bd845d0bb5 0xc52574c61f075d 0x25e40bb497792ee))) (q (q (w 0x2bb62e0888895d7 0x21e24e8c9d10629 0x197c5764aef8596 0x2bce22a85da95e3) (w 0xe3257ac4510a75 0x1edc3924af7858a 0x2be626387b78cba 0x20223d8c7b10cb9)) (q (w 0x2bf62878afb86d2 0x2bfe3f380d10219 0x2b72381c7030741 0x612580c0db0356) (w 0x252c2994b03830e 0x1d1c39247ad8f5a 0x252e0738af88e4b 0xd4c582c6810f71)))) (q (q (q (w 0x26641c64b078cba 0x2c260c288269333 0x25da36ec6f70db9 0x2b1a585c0db065a) (w 0x942244b0d8356 0x176c3c18532961f 0x2c4e118838c9623 0x209a58ac2c70bde)) (q (w 0x2c663e18b1780ea 0x2c6e2248b0f0795 0x197258ec0e702ed 0x1cf43cb496792ce) (w 0xbec1d086190e02 0x176c31e864308b6 0x19943bd879d0af6 0x15e42b3457b8af2))) (q (q (w 0x1f9c1658998963f 0x6640ca88790f86 0x220c42281870336 0x1d0439084c49333) (w 0x1bf637e83a09643 0x21ec3bf89490af5 0x222457885b71102 0xebc24b8885111a)) (q (w 0x18ac2f988830b8e 0x196a2bdc5c10c4e 0xfd42d945c78c3a 0x1c2c21e4af1846e) (w 0xedc299873f0f5e 0x4b427a4b2388aa 0x131c4ef8532964b 0x1c0638083a0964f))))) (q (q (q (q (w 0x16f2594c5090cb5 0x8642c54b2b84d6 0x2c62596c5670ada 0x1972597c19b035a) (w 0x2bec43b47ad8f5a 0x2b32598c12d0236 0x15fc00b848108f2 0x159c2b684390986)) (q (w 0x1ebc3ac870b0e3a 0x2c9c3a2873f0e8e 0x15fe1db86610a66 0x1f0a385c38310f1) (w 0x66c0cc88790596 0x1cbe3a3872e8e3b 0x19723d7c1530a0d 0x39c18a4b05960a))) (q (q (w 0x22144b08888964f 0x2cd628b865a9667 0x1d423a4b3790fe 0x16420944759636) (w 0xd3a59cc5b10b5e 0x24e41c04b05960a 0x27f43aa4b3b8c86 0x21ec594857e8eab)) (q (w 0x16ba2bfc8811086 0x78450949fd87ea 0x1c7644189990e3a 0x13ca4ccc94f0a71) (w 0x15fa59ec65d1592 0x2ce422a8b3f8a7a 0x2afa5a0c4e710fa 0x2cc42848809031e)))) (q (q (q (w 0x21d4073865b0a42 0x2afe2bd86270efe 0x2d0e138835504b5 0x21e452981a51675) (w 0x197456484f49677 0x2cec1b088770246 0x1424404847507ea 0x2afc413865b0a42)) (q (w 0x15ec44485791682 0x1dfc1d4888d110a 0x2cfc59c44758c4e 0x5ea55fc4e710fa) (w 0x17aa38ec0e70e3a 0xe1432182910aee 0x2b2643c8a53035a 0x190c0db832d0fcd))) (q (q (w 0xb1c2bb8231071a 0xdb441381ed15b2 0x1aac564871d06e2 0x1d1c37b86f30f46) (w 0x142429987450e92 0x2afc23687c30cb6 0x211423a8aa70896 0x21d4442857b1106)) (q (w 0x189c3bf83a9111a 0x196a23ac57b166e 0x21f42038b1b085e 0x22144448b291646) (w 0x14f42bf887e8d57 0x10bc43e85af09fe 0x2a9c22584650852 0x11d41d7877f0d56)))))) (q (q (q (q (q (w 0x2234442857b1106 0xedc21c44758c4e 0x1aae1db89268aff 0x1aac43e840715d1) (w 0x250c3cf87a10e1e 0x1c761fa86111106 0x2224553842915d1 0x18142d7877f0e3a)) (q (w 0x22142bd888308ea 0x22343308627111a 0x17a223ac62b0c4e 0x75c2a4471d8b1a) (w 0x82e0e8820a8a93 0x1892107c1d1041d 0x75c2a646258aba 0xbc60ea82f08a9b))) (q (q (w 0x97212dc1d304b5 0x74c130425d83a6 0x97e0e9825e84c3 0xbba106c1d10419) (w 0x156c2e742ef83aa 0x166e2ac859a8b9f 0x2a5a3a2c37b1539 0x1574554479f80f6)) (q (w 0x152e0eb854a8f47 0x91a422c1d51685 0x197c4a142478396 0x161e2a88586924f) (w 0x250230cc5550c31 0xe4420149418cd2 0x9260e582488807 0x162a2c4c5510b11)))) (q (q (q (w 0x155430d458b8aa2 0x7fe0e481fe8c37 0x121a2dfc5530b7d 0x72410044878726) (w 0xefe1c783be8403 0x15022a1c1cf0a85 0x73c2a24541839e 0x250e1e08a1c8a8b)) (q (w 0x25f250ec55b1509 0x754176497d8cca 0x2a163328ab685db 0x2b3251dc1cb1475) (w 0xe4c5624a978722 0x2aa63328b10953b 0x24fa51ac1d31469 0x1354580493f8cc2))) (q (q (w 0x262e331898a956f 0xa33ac6750005 0x19bc00146778cee 0xe33880028cdf) (w 0x76200ec6850039 0x1abc0ec46718d5a 0x1ab635881d88d0b 0x762357c6b303b1)) (q (w 0x1b4417f41d98d6a 0x1ac637d83a085ff 0x19721d0c6ff0741 0x1ed432e46b38f72) (w 0xbfe3d582fe8cbb 0x1a6234bc7a10d2d 0x1d1c34f46998e8e 0x1a4e37b86928d3f))))) (q (q (q (q (w 0x1d2a00ec6f70039 0x1e9c38246b58f4e 0x1a563d386948da3 0x1a12337c7a90cdd) (w 0x1ea435846858f52 0x1a263cd86888d63 0x1ab2001c79b0005 0x1e6c37e46ad8f36)) (q (w 0x1bee3bc87608def 0xe82357c7790d5d 0x1cf439c43a18ef2 0x19d639e86748dfb) (w 0x1a2a37fc73d0e01 0x1bac347468b8dd6 0x19de37586768d1f 0x420e8c1d10021))) (q (q (w 0x75c00841df83be 0x74e0e9801083af 0x420eac1d50021 0x214c00841dd83ba) (w 0x1c0642e80108dd7 0x42382c8250021 0x21bc008473990c6 0x1d1e43580108e7b)) (q (w 0x423a5c8070021 0x219c008476190e6 0x463e080108ef3 0x7b2004c00903d9) (w 0x3c0f6400d801a 0x7b61ca8542801f 0x15122a0c3950a81 0x153c0f64543872a)))) (q (q (q (w 0x15062a7854083db 0x15322a1c54f0a85 0x10c450e45458aae 0x1e6e0c48ad08a9b) (w 0x11223d0c1951399 0xfec2bf47a78762 0x1ea64f8870c8aff 0x1eae006800903a9)) (q (w 0xd6a3dac4330bd9 0x2c05e87b9946a 0x201e4a486ec8f83 0x2c72412c4051635) (w 0x172455348538236 0x218e4f984f690bb 0x105a433c179104d 0x21be224886b80a6))) (q (q (w 0x19da439c27b0b9d 0x27360bd80e501be 0x28761dc83b30df1 0x97a51ac6770e9d) (w 0x201c1c24abf80a2 0xe1449c8642958b 0x17a414885771273 0x245044ac98bda)) (q (w 0x2532566c00d001e 0x46c5614ad1865a 0x45423b85009587 0x17f4512870e95d3) (w 0x1ea63d484f09603 0x220c19d83411599 0x2c8e40383809623 0x2c6a59bc5b70bd9)))))))) (q (q (q (q (q (q (q (w 0x16dc54d4b3b90d6 0x2cfe06d84c49537 0x17f25a0c02303a1 0x1bfc3b14b438c22) (w 0x2d1e2e08b38968b 0x2d26342875f0b0d 0x1c8a51aca350a81 0x14fc26185a10ed6)) (q (w 0x2d2e23f83fb076e 0x21d25a6c14f0a05 0x2c3c5044b4f85be 0x177a5a8c4fd009e) (w 0xc6c319838d0522 0x18f43bd879d0c86 0x5245044b538f3a 0x21cc32d4b55829a))) (q (q (w 0x140a5acc62116af 0x2d761fa8b5b822a 0x13fa5afc6210cb5 0x45458e4b6187ea) (w 0x2d961ac825a96c7 0x17a2312c3090c49 0x189432d4b678aee 0x2ca42bd88728c4b)) (q (w 0x21ce44183af0c3e 0x1be25b4c42b0b5d 0x99c2df4b6b8772 0x2dbe2d38b6d8b42) (w 0x10fa566c8831599 0x3a42288b71952e 0x131c21e848108f2 0x25d439087130986)))) (q (q (q (w 0x2dce42188810f66 0x18ac43a8885076e 0x21fc43e888b16eb 0x11c052867696ef) (w 0x2de61fd85a509ee 0x1c0a5bdca970875 0xecc1dc850d16f2 0x2a0426184c509e2)) (q (w 0x1ecc3d8872113e2 0xebc443849707f6 0x220c2db85c90b82 0x2df6421887b1102) (w 0xc6c19b8aff0989 0x21e43d9894d0e42 0x29a440484b706e6 0x14242878b290c4a))) (q (q (w 0x223423f8b7d0be6 0xfec56544b790fa 0x13c421b853294d3 0x1c844f889a30986) (w 0x2b2e3d987b112ea 0x1eb257fc37314a5 0x87c2c34b7f88aa 0x17d42c3c94d0c7a)) (q (w 0x2dbc3d989370a7e 0x1ac437b875f0ee6 0x2a041fd8a6908fa 0x3845bd47738f62) (w 0x13141d983b910ea 0x220422a847f0986 0x1ecc390850b1086 0x22225b7c9750e26))))) (q (q (q (q (w 0x12de43e8b6f096e 0xb2c2bb8a530c85 0x221c2e085ed0bd2 0x113422b87730f86) (w 0x268c299844b08a2 0x22043d98975126e 0x22345bf888910f6 0x2dee23f8aca96df)) (q (w 0x21f45bb84b716dd 0xe0443c44b790fe 0x2024446837314a6 0x14a435986f50a1e) (w 0x148429183ae96ef 0x2e0e1b988789703 0x63c0cd8b859012 0xe3419f8acc970f))) (q (q (w 0x1dfc25b4b8986da 0x22242658b7e896f 0x2e3633c87769717 0x21d42a08a6f10ed) (w 0x1c0c5bc874d15fa 0x15e42c183b90dfe 0x176c23f84c3098a 0x132c421887b1102)) (q (w 0x1c94285850d08aa 0x1ecc51289750e5e 0x197433e87b11502 0x2e3e43e8889111a) (w 0x16dc59484af0c49 0x2ca628485f3171e 0x21cc5c7c3a909c5 0x21f45c58b291116)))) (q (q (q (w 0x2ca62658b6e90e7 0x21e40d283751011 0xb2416182cb159a 0x112c22b87c30bda) (w 0x25d456389a30a66 0x2ace2568ab296df 0x19dc43a83b916e5 0x11c228844d0e06)) (q (w 0x13d42d285330156 0x29a44f88a811346 0x21ec44087b112ea 0xebc24b83fb1086) (w 0x16dc2bd85c9110e 0x2b325b9c4cb1106 0x138a5c5c2c90586 0x222c5b98b919566))) (q (q (w 0x12dc439887d1652 0x11fc5be4b2990fe 0x2df6559862496e7 0x2dce26585f316e6) (w 0x132c43f8b7510f9 0x2ca42848b731116 0x21fc43e84b710e6 0x21ce56a84f6896f)) (q (w 0x14cc228844d0ee5 0x2ca60d583808ee7 0x18545b9c47f0bf9 0x1bfc3a681d90a82) (w 0x15e42c285830542 0x289422a85db0bba 0x143432e867d0f66 0x10d425b4b758a16)))))) (q (q (q (q (q (w 0x24944c54b9389ce 0x1f9c0de81bb10f2 0x14ec28784dd1012 0x2dfa5cac1870a72) (w 0x2dd45c14b978efe 0xe942f986250b6e 0x25d44d18b951726 0x202428484551292)) (q (w 0x210c4468b970a1e 0x10ea5bac88110f6 0x1c4c5ba8b9387f6 0x2dba5bac45512ea) (w 0x15dc5484b6f8b82 0x2dbc3b988869523 0x22044ba89a30efe 0x2dd4444888d10f6))) (q (q (w 0x2dbe1b988088ee7 0x2e560d5819f1709 0x18925bbcb770ee5 0x2b845774b99874a) (w 0x2de44434aef8bda 0x210c43d85b70b82 0x6ec57787e696f3 0x14ec22584570f86)) (q (w 0x2de45cc84b7030e 0x130c1dc83b30e06 0x24dc540847f098a 0x1c9439789a30dea) (w 0x25d435987b30f62 0x139c21a887b1102 0x1434284888d0be6 0x1dcc28788090a16)))) (q (q (q (w 0x12de5bb8b751112 0x1dce19f83391599 0x2bbe1f283e10bd1 0xfae2f683eb0bd5) (w 0x17ba5bac38510f1 0x5c5b84b778596 0x1d342a184c70ada 0x268c299844d0dfe)) (q (w 0x25d43908aa30e26 0x2b2c23c84810f66 0x2e5c5764b71876e 0x2de61dc843e95db) (w 0x11c228844d153a 0x268c27a85a50a66 0x25d44f88a810e26 0x2bb444383fb0f62))) (q (q (w 0x2b2c42188810b6e 0x151c4424aed8efe 0xe8c1e78b3916e2 0x21ec440859d08ea) (w 0x222c27384351086 0x7b25b8cacb08ee 0x11c21f85a7076e 0x19cc3a68b790cd6)) (q (w 0x14cc228844d0dfe 0x2a0438989a309ea 0xfec3d8897513e2 0x11e45768b71110e) (w 0x21ec4408acb0902 0x12063bf84b71086 0x18f432182fb0c31 0x222c31588849597))))) (q (q (q (q (w 0x2dc6315888a95db 0x221a25bc4b715d9 0x2e5e2db85c10b4a 0x2e6626184e9087d) (w 0x1ecc4ba87210e26 0x1dfc24084b7076e 0x17042e480568903 0x10f25cdc435096f)) (q (w 0x21ec44083a108a2 0x14245cd887e973b 0x1ecc39084c308ee 0x107421c4b9b876e) (w 0x2e2c2394b9f8842 0xe941d485e90bd6 0xc2431e85770c4a 0x2e2e446865b0c22))) (q (q (w 0x1c6c2438ba18be6 0x2a45cd8b9f173a 0x1c4c26184c70936 0x1ecc4ba8721126e) (w 0x14242408435076e 0xb2c38544878efe 0x17dc2d1471b8522 0xcd41558265069a)) (q (w 0xdb443b88790706 0x18f43218acd06c6 0x1c6c2f785770b22 0x21ec44086b10d96) (w 0x21d2155c7c30ba2 0x1804262871b861a 0x2e6e309849b147a 0x17044438aed0556)))) (q (q (q (w 0x1a0437a88850b96 0x24dc51287210d66 0x16dc3d88a810f66 0x113422b852d0896) (w 0x121c3bf888d08a2 0x2e7607088748557 0x21e43e182cb1711 0x1f9c0c381a50346)) (q (w 0xecc21e4b89972a 0x2e5628a87350dee 0x21ec4408aed1736 0x1ecc49b8a250e42) (w 0x14ec2e58b890e26 0x10ea5cdc9751346 0x1c4c5cd8ba3883a 0x120444682ab12ea))) (q (q (w 0x2bb2155c4870efe 0x1dfc28484351742 0xaac3d98937090e 0x1b405c8a088557) (w 0x1404281818500a6 0xdb41628acc890f 0x1f0c5cdc371071a 0x61c0d281a310f2)) (q (w 0x17741be8b829743 0x2e844048b95084e 0x115443d88810636 0x1f9c1318772974b) (w 0x67c5d081d910f2 0x22045ca86ff034a 0x2e8c2c1884310f6 0x253432186150b0a))))))) (q (q (q (q (q (q (w 0x1c4c3d98937174a 0x268c29d865d0cfa 0x22245b8845512ea 0x1204446877f0556) (w 0x1bdc39a8514972b 0x1cd65ca88848def 0x1cd45cac3b70879 0x22244ba871308aa)) (q (w 0x1c6c30047358556 0x2ccc4a68b710e37 0x1cd424d84a3098a 0xaac3d98721144a) (w 0x16ba155c88d0efe 0x1f9a39ac5c30812 0x67c5d088790ee6 0x109c5954b71834a))) (q (q (w 0x15e4595c5db0bbe 0x109c20e85a09743 0x9141b488769747 0x21ec44087030cee) (w 0x1c6c51e4ba59086 0x16945ce8ba50c26 0x130c26283b9086e 0x2e2402b880908ee)) (q (w 0x17042e585c9110e 0x11442268b8b0b6e 0x24dc54089a30a66 0x25d45638721144a) (w 0x223421a87b30f62 0x2dfc444848110fe 0x21e238dc5f30556 0x2e245c5c1a506e2)))) (q (q (q (w 0x2b1c5c4c51f1012 0x2224240887f0e36 0x1d9238dc2ab16fe 0x2d8421f4b9d8cf2) (w 0xedc2618b6188ee 0x1c4c3d9872115da 0x1c6c5638b8912ea 0x120443f8b7f1112)) (q (w 0x140a155c77f0556 0x17044fe44818822 0x27f659085368e37 0x17a2576cb670acd) (w 0xc041784b218896 0x2b2a5c4c35b16cf 0x1ddc3cc8923073e 0x9ac10d82fb0cf2))) (q (q (w 0x24dc2ef89270c86 0x2aa43a187410cfa 0x26521cfc5790a66 0x2b2a3a1c3e907da) (w 0x1bfc3be8797126e 0xe7c286850b1742 0x2f4249439f8af2 0xedc261477d8a06)) (q (w 0x1f0605f87c09553 0xedc2634ba58926 0x4444978112974f 0x2ea61fa8502925f) (w 0x2f45d5c4150a05 0x2eb602b84930016 0x3325d3c0d1174d 0x2b60888113015a))))) (q (q (q (q (w 0x2ebe28183f50875 0x2ec60d288090276 0xeba5d9c31b0701 0xe3228ec51d0a32) (w 0x1f9c1a18bb58596 0x68c0cf88790f86 0x91a5dbc187034a 0xaaa123c6ad0d76)) (q (w 0xa4438546bb8c52 0x2b342c983eb15b2 0x188c2048271075e 0x29ac2d785b10c42) (w 0x2e525dcc8830b82 0x2ee44448bbb88aa 0x197435987110dea 0x21fc35d888514b2))) (q (q (w 0x2bec12d4bbd8556 0x16c4208827116e2 0x2dba57dc5c10b5e 0x2ec443c837116e2) (w 0x1c4457d888908aa 0x2ef435d8a590cba 0x26525b7c87f104e 0x112c22a88890b26)) (q (w 0x2ef61a1892e9763 0x21e43e187e70066 0x68c0cf8bbf8996 0x14e42998187034a) (w 0x20244ba89a31762 0x2dbc28489db0a3e 0x2dbe43f82ab1106 0x121e09d81b1090d)))) (q (q (q (w 0x29d25d8c5c90cb5 0x1404281847707ea 0x21dc5a7834e94eb 0x2a0453a8115029e) (w 0x1ecc3d88a251366 0x222c35d88850a7e 0x2dc25a7c87f110e 0x2d3c4134b719716)) (q (w 0x2e9c0c24b4f96de 0x22245db88090276 0x61c413853108aa 0x21e41a187e696df) (w 0x194418d83849717 0x17bc43c86530522 0x1f0c2c98b770bd2 0x115422b84cb1112))) (q (q (w 0x142429c8ac70896 0x1bd44ba89a30556 0x2efc2994ba78d66 0x2dbc0d281a3033e) (w 0x1c844d18ba7030e 0x1aec44287b312ea 0x14244ed851f1012 0x21fc1558883169e)) (q (w 0x2dbe2e185ae969f 0x2e525dfc593075d 0x115432e8bc18e22 0x138426f83ae9787) (w 0x2f1e1a1838c978b 0x2dd618d8b1116e9 0x24ae256842f1255 0x2ee23bec77d09fd)))))) (q (q (q (q (q (w 0x2f0c4444afb95f6 0x21fc35986f515f6 0x1aec4428a590556 0x20240c78ba695f7) (w 0x2bec5d3c9db0a3e 0x2bee5a7887f1106 0x2ee604b80fd02f5 0x21d25e1c2910719)) (q (w 0x25d433f8a7516c6 0x1ec454087b3144a 0x18a44428b870a7e 0x221c5a7888b0556) (w 0x220c5d3887f15f6 0x2b9a57dcb4f10fe 0x28942fe4ae78812 0x149c21e4b4f8f66))) (q (q (w 0x1c4c23f83b70986 0x222c57d89750e4a 0x26525c3c6bb110a 0x15ac4448ba78aee) (w 0x10f400b844b08aa 0x134426680a5152e 0x2dec27984f10992 0x210c440847f076e)) (q (w 0x25d439787250e26 0x222c57d87b31546 0x1aee35d8885170e 0x2dee1ba83771599) (w 0x21cc12284850ced 0x142c57e870310ee 0x210c43d88810a1a 0x11fc53448738b4e)))) (q (q (q (w 0x1aec443888b170e 0x2dec40446bb95f6 0xddc4044afb8a1e 0x11fc5544b878a1e) (w 0x1eca5e5c7b71793 0xb0c2f84bcd944a 0x2f4606a8176979f 0x2f4e219842d09fd)) (q (w 0x130a5eac42f075d 0x10a42f44bd78f6e 0xebc2e485c697b3 0x2f7624489db17b7) (w 0xaae15586270d75 0x2c5a35dc3f50f4d 0x6a458c47a7825a 0xf8c58d4b19832a))) (q (q (w 0x12944b14bdf8892 0x2c260ba8b0897c3 0x131427980d1022a 0x2b1c392872f030e) (w 0x222c5f1c47f12ea 0x1e7c4334be58996 0x2fa6202877c97cf 0x138426f89db075e)) (q (w 0x21f458c8ac689bf 0x137c3f384cb0556 0x21f44418be510fe 0x2d5443344df8556) (w 0x130c23b8507022a 0x219e2248b0f0762 0x100a5f2c27304b5 0x2c22201c6730e12))))) (q (q (q (q (w 0x11241d884c901a2 0x186a384c187022a 0x2c262fe860305ee 0x2fae25984a912c5) (w 0xeba59fc4d5167d 0xea45f44b5996b2 0x276c5af83ae97d3 0x13541c28b8a96bf)) (q (w 0x1bb429c8ac70bb2 0x2e2e18d89490e7e 0x12429c845b0805 0x100e1fa84f30e12) (w 0x252439f8b2f0a71 0x209a384c2ab10fa 0x12f4283817b16aa 0x100c2784b5588ee))) (q (q (w 0x27c426884cd0e7e 0x1ec45f189490e42 0x21ec44088890f66 0x100e23f82ab10fa) (w 0x2b325f6c6110ca1 0x103c138825b06c6 0x26542d785b10b2a 0xaac43e84030b82)) (q (w 0x100e2ce88830a96 0x61c2d78a9b0719 0x1f9c29c83f50686 0x135439f887909e2) (w 0x252438489f10cfa 0x22243d8865d17c6 0x1c6c278470988fe 0x1c6e29c873f0e52)))) (q (q (q (w 0x44c1c6822d0079 0x1f9c06580810686 0x6640d48809104e 0x152c38d8187176e) (w 0x1c6a54dc7c31106 0xebc54d8879035a 0x11b423284690f86 0x21f4201844b0e12)) (q (w 0x11fc441854b0556 0xef407484c88807 0xfe420086730cd6 0x133430184f105c2) (w 0x1c8451289f109a2 0x14fc3d987b117c6 0x220423f8403110e 0x18a4442884310f6))) (q (q (w 0x19643be43f990ea 0x102c2d78b1b074a 0x1c2659788788807 0x13540c387e7178e) (w 0x177429985390522 0x19744a4867d0e7e 0x222422582ab10fa 0x102c2d785b70e37)) (q (w 0x220c2a582ab10fa 0x102c2d784030b82 0x152c31482ab10fa 0x137c1fc887f1106) (w 0x2d0c32844039116 0x1c844338b8b16aa 0x1acc4b487b3144a 0x219e155887d161e))))))))) (q (q (q (q (q (q (q (q (w 0x61c58c8bbd0fcd 0xec43be856710ce 0x11241d283e507ce 0x222c155887d1636) (w 0x2a6e3d98aa3110a 0xe8425d87951611 0x14dc2e984cd0ace 0x8b405645d38a72)) (q (w 0xdcc1b68371159a 0x2c643f38bc70686 0xe941e785d3030e 0x16842db85b916be) (w 0x220c54d83f5080a 0xaac43e887b1102 0x2894551853f0c5e 0x1cfc3d88a810f66))) (q (q (w 0x222c44388851292 0x219c2b34a9b9112 0x11241d883e5165e 0x2214155887d1636) (w 0x121a433c7b31546 0x1f0c40488270a3e 0x174c0d681a50336 0x16dc2dc8b5f079e)) (q (w 0x219c1fa84050b42 0x220c4448a9b10f2 0xaac43e887b1102 0x2894551853f0c5e) (w 0x1cfc3d88a810f66 0x222c44388851292 0x19445db8b748ba7 0x194c14882771012)))) (q (q (q (w 0x2bbc3be83c90a3e 0x112458783a50b26 0x2d7a1e4c8831636 0x16842db85e90b26) (w 0x174c1e483f5080a 0x14fc155887d1106 0x1acc37a87b11502 0xf264458887110a)) (q (w 0x11ac40481a30f85 0x11dc27f89db0a3e 0x16e437f87971612 0x21ec44088830e36) (w 0x14fc31782ab10fa 0x134429c87b3144a 0x1cfc2258533099a 0x222431488851292))) (q (q (w 0x221c155887d0886 0x1c6e076879e8ba7 0x1f0c0cc88271382 0x61c3f385d308da) (w 0x112c299853909aa 0x100c4a4873f0792 0x137c31483f910fe 0xf2644582ab10fa)) (q (w 0x13142618019077d 0x17043a18b9087f3 0x137e2568be08807 0x174e5f589db14d5) (w 0x2d42433c40716dd 0x102c4b18503017a 0x45405e8be69537 0x2d0e20589630a06))))) (q (q (q (q (w 0x2b3249ec93d0a6d 0x2c545a8c37106da 0x2dbe1d2852496ab 0x2d425bac1c11735) (w 0x19e25c5cb75067e 0x15a25c8c2a1054a 0xc520fac58103ea 0x39c0bd4b9b8bf2)) (q (w 0x2e9e2258ba6976f 0x2ef618d8b7514a5 0x21e23b9c77316e9 0x764131877306fe) (w 0x1bfc2c285d90c2a 0x2ef451e86430c82 0x118422d845d0f86 0x1e7458c85330fce))) (q (q (w 0x252456386ed0e7e 0x210c43d88811112 0x294a3b9c2ab10fa 0x2d543844a3d96aa) (w 0x14cc0c3844b0e13 0x21f43b9894f0a6e 0x1dfc446888b0556 0x10ac55243c98792)) (q (w 0x253e1d88bd68ee7 0x141a5aac1b7104d 0x295a5bac48d02a2 0x101c58d4a5788ca) (w 0x2acc1d74bd78746 0x2e3a5f0c5c10e86 0xfb42714b8f8746 0x2f8e2c88ad889c7)))) (q (q (q (w 0x2aaa5f5c2eb06b5 0x182c32d85af0856 0x220c23a857b0c0e 0xcb45de87e68af7) (w 0x257c3214aab90ea 0x11843e18aab12bf 0x221444485790efe 0x1eb4313888d0c56)) (q (w 0x2b1a5dec6270efe 0x2e125f7c6270efe 0x1c225c2c1ad0346 0x61c5c287c308da) (w 0x21f41e48bbd17de 0x1bfc3cb43c98556 0x1d244b48b428e13 0x142454d844b0a76))) (q (q (w 0x2a6e155887d0792 0x169a5a1c48b0a01 0x2cc40bc4bbd848a 0x96a598c075104e) (w 0x2bf42d785b1081e 0x24925c3c5c1170e 0x1ca41c184f70f4e 0x21e43a4873f0dea)) (q (w 0x1b443db83f88e53 0xaac43d88810ce6 0x117429d47a788fe 0xdcc43b87290f4e) (w 0x1434155887d15fa 0xf2428788090a16 0x222c22483f508fe 0x157c155887d10fe)))))) (q (q (q (q (q (w 0x1b441fc47299112 0x2bfc40447a78ce6 0x1e9c2c186430a1e 0x1434285855f139e) (w 0x220443d82ab0792 0x1cfc314888d1112 0x24dc445887f08fe 0x1ca4225853b0e82)) (q (w 0x1c2e1b9870a8b07 0x222c23f894f0b05 0xa44385458390fe 0x16443c885eb0dea) (w 0x14f43088b7b0bfa 0x160c5c385c114d6 0xf2428788090a12 0x21f443f888b08fe))) (q (q (w 0x2cc43e145838556 0x25d439f867f150a 0x29645c388891292 0xf24155887d0b06) (w 0x11743d3458390fe 0x25d439f87250a76 0x21ec44088891292 0x172431247298556)) (q (w 0x164454947b78752 0x1c9c37a8afb0e16 0x1edc43783b10986 0x18a428788090a12) (w 0x1434285855f0e52 0x21fc23f85830792 0x1c2e155887d1116 0x1e9c1ea8aff0c85)))) (q (q (q (w 0x1d044e789370986 0x2204225853b0e7e 0x18a4446855f10f6 0x142c28682ab0e16) (w 0x11fc1e4850f1012 0x19da385c87f1116 0x29c38188730802 0x130c3018019076a)) (q (w 0x1cbc5408a43098a 0x14fc4ba87b10e4a 0x160c443870b110a 0x1434421887b1102) (w 0x222c23f83c90a16 0x314504458390fe 0x6bc020810d0102 0x34407488270cee))) (q (q (w 0x21d426480e101ce 0x290c5958b090ac2 0x25d43d8877b0e4a 0x2e1c1a288891292) (w 0x21f4421859d15f6 0x11fc28788090556 0x220437f87970e06 0xf24286850b10f6)) (q (w 0x290c5844561910a 0x1584443853f0f62 0x1e5c314888514b2 0x134426a86ff0fce) (w 0x132c29384d30efe 0x1434285847f0b06 0xf2443d888110fe 0x18a43bf45619116))))) (q (q (q (q (w 0x1c2e2b08a9b0b07 0x2f9c0bc8149104d 0x112c4a84729822a 0x14044bc87288f4f) (w 0x21f41e4850908ee 0x2c5a439c5610556 0x2a1426287c301ce 0x25244ba873f0e4a)) (q (w 0x2826155887d1112 0x17bc105c2230415 0x122c1d7858f0aea 0x2edc413879f0102) (w 0x101444187290a02 0x28244bc88750892 0x15841e4850910ea 0x1c2c2a282ab10fa))) (q (q (w 0x1e9c439894f10e6 0x296c5b242238b06 0x102c50f85030b6a 0x1584155887d0a12) (w 0x160e1e4822314b2 0x2a04521872914e9 0x14fc4ba87b10cfe 0x21f42848583110e)) (q (w 0x88c44285610556 0x2652111c3c91116 0x2dec23a859708d2 0x14245c38a6b0c12) (w 0x2cc223ac50f1012 0x1f0c56587a512d2 0xe7c37f84610f2e 0x221444683cf0af2)))) (q (q (q (w 0x222431586270af6 0x21ec440859d08ea 0x17cc155887d1086 0x21fc285850d0446) (w 0x171c553439f8792 0x105a23ac3af0b92 0x2c6c23a80530752 0x1874599888c88eb)) (q (w 0x2aac32145618c22 0x15ee54285790f86 0x2a7401580450125 0x3a41488581172e) (w 0x2b2c23184e901b6 0x1c6426184c70bde 0x2bbc1f2868b0f2e 0x1c0c37f86b10762))) (q (q (w 0x11d41d183cf10de 0x14ec225857b1112 0x1c944d189371502 0x25d43d987b10d22) (w 0x189c43a8885111a 0x2204441839f0c56 0xaac43e884310f6 0x143411185f30a12)) (q (w 0x1161e4887f0a16 0x114049c6270efd 0x17641c240458446 0x24dc376853b0c86) (w 0x25d43d989491346 0x11d63158222873f 0x183c05d835705d9 0x19fc5db40bb8a02))))))) (q (q (q (q (q (q (w 0x12343cf8975104e 0xaac43e88750176 0x2a6c2a483c90a12 0x2ee23a80450446) (w 0x88c05d84750ac1 0x1f9c58e8b5485db 0x2b4433f8a3d14a6 0x45443a8975129a)) (q (w 0xf2428486070a02 0x18744468611008a 0x295c17682230176 0x220c05d861f05da) (w 0x11611182ab10fa 0x11205dc7830bbd 0x612022c2230126 0x664413813b0e36))) (q (q (w 0x24e58c87e7030e 0x2e0a111c47f0989 0x11fc26142ed965e 0x2024176804486af) (w 0x21f41e4887f0a1e 0x2e2c43c42ed8556 0x1f9c24388270336 0x2024155887d1632)) (q (w 0x142402282ed16e2 0x24c3e143c98792 0xbb45b888090792 0x11602282ab10fa) (w 0xc5a049c9b106a1 0x1d0c43742ab81b6 0x2d42176c3a307c6 0xb1c5a843c98b2a)))) (q (q (q (w 0x21e423ac3c90bde 0x2224330888d0cd2 0x188c32844878cca 0x172c1638b11159a) (w 0x15861e485e90bde 0x222a2bdcad916a1 0x18a444286271696 0x15ec2db85c1110e)) (q (w 0x19a443c84cb0792 0x19944448661111a 0x1a2e32a86508b07 0xf242bd85cb1622) (w 0x19a443c887d0b06 0x19944448661111a 0x354569458390fe 0xfec3d4857e8e17))) (q (q (w 0x194c58886508e33 0x1ca6389876c8e37 0x1123bfc68106a1 0x10cc2f445838b06) (w 0x273c59f4783875e 0x222c43a873f08fe 0x202428786270a6a 0x2f145c287e706e6)) (q (w 0x112c23684650f86 0x21fc44184cb090e 0x1984446866910f2 0x2d423d2c6651112) (w 0x1e9e1e486510682 0x119423483af0c42 0x22243d285610f53 0x19843328879111a))))) (q (q (q (q (w 0x160c02288830cd2 0xebc25280568b07 0x15ec2e485c10f4b 0x121c1f4892b0792) (w 0x199443c888d1112 0x11444186690cc2 0x11d444444878b06 0x114334866510f2)) (q (w 0x16843c0834e88eb 0x222c43a853f05be 0x454313888510ee 0x1404314836107ea) (w 0x16dc44384a509fe 0x11945af8be1075e 0x19a433288791112 0x220c23a83e91256))) (q (q (w 0x11d62438583008a 0x11d4243c6611119 0x15844444475808a 0x19843328879111a) (w 0x17045d645618cd2 0x1874310857b0b92 0x1c6a3c0c3c90f4e 0xf243c0857b0b96)) (q (w 0x19a433288791112 0xf262c18475008a 0x121a2bdc6750f2d 0x22221e4c0450792) (w 0x19942b088790f52 0xf2424388830cd2 0x17a2022c04508ea 0xf262e4865b0c9a)))) (q (q (q (w 0x13ca23ac3f50d55 0xda440544878246 0x128417c45618a1e 0x59410d8269084a) (w 0x4d44ea416582ce 0x9a619b88a482cf 0x59a17cc25506b5 0x9641ad4167826e)) (q (w 0x4940948676884b 0xa4c14b86708943 0x49c09586748b07 0x1e0621185be8e37) (w 0x1e9e149829703b1 0xd6a3d4c14f0a0d 0x344ea47c38602 0x1f12404c89b001e))) (q (q (w 0xa2c105484388ae 0xaec147420b8046 0x2026004880890e7 0x13fa2b8c571051d) (w 0xa3a05ec503017a 0x1294280487784c2 0x95420a487d895a 0x21fe1ad8ac10a0e)) (q (w 0x22062a4860f0c59 0x218e23f88631791 0x220e0a5814713a9 0x16d42d8842d0825) (w 0x1c263848aca910b 0x2022443c2bd1435 0xcfc1c648099136 0x2772446c2c51113)))))) (q (q (q (q (q (w 0x19a44ba494f8c52 0xa6c2bc89389413 0x190c4a9856a9273 0x8cc1f8803e92a7) (w 0x8a4106403f8142 0x294e0dc838c947b 0x17b254dc205051d 0x1cc4214aab84ea)) (q (w 0x2252421c875133a 0x118422a87c500ea 0x5c413c806290eb 0xce419f880880c7) (w 0x2bee08d8178933b 0x2bf64de83c1075d 0x113c21c841f0bb5 0x1d443bd87590e26))) (q (q (w 0x2bfe0d188028ea3 0x1402576c75715d9 0x11a42244b1193b6 0x2c662db85a2962f) (w 0x19e2595c7890bf9 0xac45094b2f8476 0x1b241414b3183c2 0x2d5621484729667)) (q (w 0x75242fc85f0709 0x129c5ea40b7816e 0x2e225b2c5070a06 0xc9442f4b7184a6) (w 0x2dee0d0838290bf 0x16ba526ca4d0699 0x16925c1c5b517ca 0xec42b64b858d82)))) (q (q (q (w 0x2e2e20585b4970f 0x2e5e0fd81f31471 0x1f1a5eaca270c01 0xb7c3004be5853a) (w 0x2fbe2db85b297cf 0xa025f8ca430c01 0xb7c1894bf38d92 0x1afe35f828097eb)) (q (w 0xa1a5fbc2df0699 0x8b40874a4d949a 0x2fee326865a97f3 0x180a5fec4611239) (w 0x147c2814bff9486 0x129c2814c018276 0x124a601c7af0926 0x12245884c05894e))) (q (q (w 0x112c56f4c07875e 0x302629f85a295bf 0xf2a605c53f11e5 0xf8c1e543e587ca) (w 0x303629f85fe8797 0x16d2607c5930bd1 0x177a608c5b1085a 0x39c5084c1388b2)) (q (w 0x305607384c49423 0x305e41681990f91 0x22dc41e81191039 0x2840cd8c169833) (w 0x39c5694c1b830e 0x307622a843a95a7 0x244460fc3b7087d 0x19945794c2191ce))))) (q (q (q (q (w 0x308e54386b295e7 0x30963ed82b91199 0x242400680090e79 0xacc1578008984f) (w 0xacc15787aa9853 0x34004884c9857 0x5243544c2d9162 0x74c0e8828e985f)) (q (w 0x2d02618c00d0012 0x30b25a0c28f009e 0x3c6184c2d801e 0x2400687049863) (w 0x30ce41b800f106e 0x24006800f10a1 0x1fc4284c35918a 0x1e403f81de986f))) (q (q (w 0x30de03c8c369873 0x214249ec93d0c81 0x231a61dc1470296 0x8941474c3d876e) (w 0x9ec32d4c3f8456 0x310e2e58b309883 0x311622b846111cd 0x24fe0d48461127d)) (q (w 0x17aa623c50f1019 0x8941064c498b82 0x7b2112c28f00fe 0xfec21c41ed8e9e) (w 0x1cc03c80109897 0x3643354c4d80fe 0xbc41ad4c4f8ce2 0x314e1db889498a3)))) (q (q (q (w 0x42262ac53f1139 0x3bc0178111148e 0xff41fb8a9c805f 0xacc1ae800e87fb) (w 0x9544424a47855e 0x316612a85b498af 0x28b262dc62b1101 0xe32539c00b14e6)) (q (w 0x1a43824c5d8682 0xac46194c5f80de 0x50c2814c61856e 0x5401541438822) (w 0xea4239401587ba 0x319611585ea98c7 0x1c12633c3b71659 0x14e2634c06b00e2))) (q (q (w 0x1441304c6b88aa 0x30ca636c1e1187e 0x29aa637c2c30592 0x16342f54c718612) (w 0x25d4389843a98e7 0x19a45864c7587f6 0x194c1158650961b 0x31de2ca85e90bde)) (q (w 0x2f144168b0d0fc1 0x17a42f785c9058e 0x165441b84cb1256 0x1b3c29c4c798a12) (w 0x20b40d681f90cd2 0x318416387bf104e 0x112c414829118de 0x1f8426a8b0c98f7)))))))) (q (q (q (q (q (q (q (w 0x19441a08345105a 0x31dc63d85eb0ca6 0x1424314883918f2 0xda44014b0d8b2a) (w 0x12ec5964c77834a 0x1bfc3ca87631612 0x107424f84d10742 0x168463b853912a2)) (q (w 0x1d5c3b58a430e7e 0x19a432e87b11292 0x174441a882f105a 0x17ac2db844b0c5e) (w 0x189c41f8a0d0bde 0x20e42ca8c491076 0x2e1a1d0c3610c52 0xebc32e83f30eae))) (q (q (w 0x26542f48a0d0b92 0x2adc3f04b87906e 0x20c40e280ad076e 0x2e1c2258a5706d2) (w 0x19440fc86210cd2 0x8ac1168827105a 0xe846378c61058e 0x20a43138595106e)) (q (w 0x2c8a1d0c6291072 0x2e1e1928ab78cd2 0x200c41687e1034a 0x17241b48361178a) (w 0x20a41d086470cb6 0x20ca1d0cb0d106e 0x2f342ff4b0d9696 0x30ca63bca0d179b)))) (q (q (q (w 0x20fa1d0c3630742 0x318412d4c7798ee 0x16c42d78c4900b2 0x20e416f8c770b82) (w 0x20dc2a586291052 0x20fc308859503c6 0x31de1d0882b0c3a 0x20b463cc65515b1)) (q (w 0x31de2ca8c770cd2 0xb7c33480db12ed 0xd1441f882d0fc2 0x1944313831b0682) (w 0x1654414882b18ee 0xc0c3284c778742 0xd3a63ec62318f7 0x48c24387310d02))) (q (q (w 0x2e04419880308fe 0x20fc41b850913b6 0x1ec423b8bfe98ff 0x20b41d786690972) (w 0x2834183836d0b92 0x20dc63f8a6b0cb6 0x178432d4bff907e 0x20fc16f8bfe98ff)) (q (w 0x31f42c986271052 0x30cc31186291072 0x2ffe1d0882b18ee 0x24ac5464c778c92) (w 0x2a3663b8bff106e 0x6b40fc866910bd 0x36c3df8827105a 0xa446378c61058e))))) (q (q (q (q (w 0x18a441c85ef1052 0x196c2e48bc50fc2 0x14ea413c647106e 0x132c0d68669137e) (w 0xb1c3df882d0896 0x217e413829118de 0x1bd41c083251051 0x19a40d5853b0e92)) (q (w 0x20c402b8b0c937f 0x317441f81c308da 0x268431486271072 0x1f8425289bf105a) (w 0x172441d8bc5075e 0x217c2f58c490b6e 0xfa422584cb106e 0x31dc5ff8c33104e))) (q (q (w 0x188c32d4827951a 0xb7c192897690bf 0x19a4414883f01b6 0x1f841b6882d0c4e) (w 0x209c42f85c9178a 0xe844158bff151a 0x11b40e143a1906e 0x26fe1fd8832904f)) (q (w 0xeba546c3fb09e9 0x2cac2b34b0d88e2 0x2ffe12085a29657 0x14d263bc9ab0509) (w 0x2b0e2878ac3128e 0x257432e4c8189aa 0xa2c1c6495d8a7e 0x134c26a88008517)))) (q (q (q (w 0x321626e87e09907 0x1e262b387890c05 0x1fea643c4d50fe1 0x13543ff4c8989aa) (w 0x3236028828e9917 0x323e16382c11865 0x32461a0833b1865 0x2f42649c62b107d)) (q (w 0x8146184bd18312 0x28ca64ac5570a92 0xb044044a338336 0xb144044c97858e) (w 0x3240894c99857e 0x32760d289a69937 0x327e5e2833d1935 0x328607680ef13a9))) (q (q (w 0x15322a5c5570a95 0x28cc60b454d84ee 0x22360e0888c9467 0x31a200ac2170029) (w 0x187c59a421780ea 0x1eae00787aa966b 0x310a60bc469181d 0xfa41764c4383d2)) (q (w 0x31a63328c6a85db 0x306a594c6691651 0x6246404c1b82e6 0xbe0f1802e8313) (w 0x2582539c14914e5 0x7ac64f49618cbe 0x20961d1882498d7 0x2e5a5bfc66516fd)))))) (q (q (q (q (q (w 0x197c5a94b978392 0x2b263318ac896a7 0x3d2570c66315c1 0x2cc2078c0f1000e) (w 0x2c5b840f583d2 0xbe003802e9663 0x2e8249cc6671271 0x7040784b718cbe)) (q (w 0x115c21e40f18372 0x30b2640c3b71743 0x1c0aa4c2d9162 0x14242804c9f800a) (w 0x17ac21884729947 0x14fc2b44ca58bde 0x1ef422b8810994f 0x32ae13982609953))) (q (q (w 0x32aa656c5ab00b2 0x15aa655c28f191a 0x17042f64caf876e 0x32ce21484129963) (w 0x32d62ac855b0bd5 0x2d0265bc19f101d 0xdb4619405580aa 0x16bc02c825a9973)) (q (w 0x29cc61c4cbb8b62 0x340078760997b 0x13da65fc90d0012 0xfec2d34cc187f6) (w 0x33161b68c2c9987 0x25a663c04f0111 0x3c0eb496b92d6 0x33262ab8009001a)))) (q (q (q (w 0x30ca665c1450a05 0x10443d74ccd858a 0x333e5c887028f5f 0x17fa668c4d70445) (w 0xa743df4cd39486 0x328e23b8ca299ab 0x2a6a413c8270bdd 0x5445a04cd78566)) (q (w 0x336e1db883099b3 0xc5266ec25519ad 0x1c4c21f4cdf85be 0x3c3f24ce192ea) (w 0x1fdc00487f7001a 0x11dc5ea83528fef 0x2f5628184ff022a 0x3c00680090ef1))) (q (q (w 0x240e94ce39202 0x2442b4ce5801e 0x339e470800f001a 0x33a647181f91129) (w 0x25fc675c1191025 0x2e144c14ced82f2 0x1b041424b858482 0x22cc29f81f90b42)) (q (w 0x2e165c288b9111e 0x15b418c84c10c05 0x1b8c3ab89ad144a 0x9040fc834d0dca) (w 0x338c29f8873159a 0x7440e9873914ce 0xdc461682df1992 0xe82439c36d06c2))))) (q (q (q (q (w 0x68c0408a119422 0x11cc3e98b5103f2 0x17a414882cb0576 0x156c65a88fd102e) (w 0x241d383ab0ab2 0xdb4404862906e6 0x3dc0844acd86e2 0x11cc01e84e500f6)) (q (w 0x19442f482cb0716 0x15642ad8cb5019a 0xe9c2ae83ab075a 0xdcc6138873001a) (w 0xdb440486290c4e 0x2842566cacd06e2 0x13940fc81a3185e 0xaec3e98b510a4a))) (q (q (w 0x194414882cb0716 0x32d44e488fd102e 0x15741d583ad0ab2 0x2024566800f074e) (w 0xdb41b983710c52 0x8d4042820e9423 0x1c65281c30076 0x15c0ac80c0959b)) (q (w 0x2b3423681b901e2 0x2f141d784b1094a 0x172432c86511436 0x17ac2f782ef0caa) (w 0xdcc1b086270c52 0x317462481e506da 0x3c650882c70b2a 0x31e432884e11949)))) (q (q (q (w 0xb1c2ca8c5d0386 0x19420acc3731422 0x11942f58655178a 0xdcc0e181590bde) (w 0x16541638c5d03ca 0x2040ed41599422 0x2d142c544b180f6 0x56407884b0959b)) (q (w 0x286c65240f19422 0xb1c0788c790ca2 0x31e2078ca110b2a 0x1e820acca110b2a) (w 0x209c47284b1876e 0x1fec08c8629121e 0xdcc1b088b51036 0x6e41d081c11892))) (q (q (w 0xb1c2ca8c5d01e2 0x218a3d0c3711422 0x12c43f987ff07f6 0x204456187f08963) (w 0x23c2258c4b111ba 0x12c440c87f90312 0x12c60968cea8313 0x2d2c45541898312)) (q (w 0x62445c88b3115a 0x112c27284a500ae 0x209c2db85c90cb2 0x132c2f585ef1436) (w 0xdcc1b086290ca2 0x70431381871892 0x317407881b90742 0xdc450882c70b2a))))))) (q (q (q (q (q (q (w 0x309a078c1590f42 0x3c004880910e6 0xcec2ad85cb001a 0x18a431380f10682) (w 0x5641c385ea82b3 0xc4a078c0f10c96 0x14fc0fc8bff1506 0x12745a2415985be)) (q (w 0xf5410e858b083e 0x15b42d386030bfe 0x9040ac82810ad2 0x1dac3ab89c30a7e) (w 0xc4c36a8a430db2 0x14d20acc1f905be 0x36c26a822313be 0x223c120889e8313))) (q (q (w 0x14d63308998870f 0x192e3a5850f10b5 0x1e86006800f0012 0x209e3a581a30021) (w 0x218e006800f0012 0x21ce0d1819f0f75 0x200a508c66112a1 0x1fa2541c123025a)) (q (w 0x42561c0e701ae 0x26b43874b45801a 0x3c00487388e1f 0x309a47ec8fd001a) (w 0x26ac21d4b51801e 0xfd42d249ab8506 0x2fce5f986b2984f 0x31e645281f91229)))) (q (q (q (w 0xc5a652c46d0bdd 0x4645e84ceb81ce 0x33be0c68b1c97a3 0xe0a678c0210309) (w 0xb7418c4cf38536 0x85417d81d885bb 0x188c4fc4cf58aaa 0x33e62848c7099ef)) (q (w 0x243a5f3c47f17cd 0x10f421d83b707f6 0x2a7c49288ca99f7 0x227c0fc890e953f) (w 0x2b1267ec2851306 0xd146734cff864e 0xb2c2f64d01867a 0x24c27a4d038b82))) (q (q (w 0x341634b87408127 0x2bd2683c4110b69 0xc8433c4af589b6 0x4d43544d098656) (w 0x34362468a769a17 0x168a213c4270b79 0x102c05e45bd8ed6 0x34462058b0e9a1f)) (q (w 0x1aca689c1290cd5 0x66c591477f8efe 0x28a62bb8a289a2b 0x345e2e184070b65) (w 0x19aa68cc1ef051d 0x16446244d1b81c6 0x347e06280f69a3b 0x24c2690c45b199d))))) (q (q (q (q (w 0x34961488d238cd2 0x28f2693c3eb13b5 0x8dc68c4d298046 0x34ae28784869a33) (w 0x1942696c49d0c35 0x2c12697c3450b2a 0x8dc5fb4d3185be 0x8c46248c6c97ef)) (q (w 0x34d60db88889a67 0x266269bc97902f1 0x16643284d398a1e 0x15b41ea858a9a77) (w 0xb2c6524d3d8ad2 0xcac0f883129a7f 0x344e0928d129a83 0x15a268dc0dd1a35))) (q (q (w 0x7c451b4d438a86 0x351611c823f03ee 0x295a611c2411845 0x34b43014d478c42) (w 0x1e642a08d2d8bfe 0x352633886790d6a 0x7642a086150bfd 0x8e41404d4b8e9a)) (q (w 0x9bc13b85b29a9b 0x17bc2e68bbe84ef 0x11bc58645cd8bda 0xd322e6c5cd161b) (w 0xadc6994bbf8482 0x353e29f86029a67 0x29aa43bcc8d10ed 0x11c45444c8d8a12)))) (q (q (q (w 0x2e365c685be9513 0x35462c784710bdd 0x15e44b3c9670bbd 0x1ec454085a69aa7) (w 0x29f26abc53f1aab 0xc9c4054a7d87f6 0x356e14c8a629ab3 0x247a6aec5911949)) (q (w 0x25ec1434b37966e 0xe4c264497b82f6 0xa8c1c24d5f871e 0x274458e4d618646) (w 0x1ba26b1c0e713a3 0xc743384d65876e 0x9ec13a8c729acf 0x13442288adc9ad3))) (q (q (w 0xfc401e4d6b8766 0x1f3422a87d887e3 0x134c48f4c45988a 0x14e429b84611adb) (w 0x35c622b88dc9adf 0x11b42ca82c90bdd 0x293c13487e89ae7 0x293c55087ec84d3)) (q (w 0x2b0c06d87e0949f 0x35d614d89309543 0x2af2672c00d19c9 0x55a55ec8530a1e) (w 0x275a6bbc00f001a 0xec41ab49d783f2 0x1c9427584c49af3 0x35ee4ba8ac715d6)))))) (q (q (q (q (q (w 0x35f60fc83b712b9 0x256a5a8c90916a1 0x35fe26884cd0a26 0x36063ee83270f89) (w 0x360e1c183810532 0x17ba6c2c3271645 0x10442d94d878b2e 0x362e1648d1c9b13)) (q (w 0x363663489a512e1 0x35de6728d7706b5 0x363e28985110e05 0x36164148d851081) (w 0x2e5213bc2771961 0x2f9a63bc1f918ee 0x18f26c8ca7b144e 0x2fea6c9c5550aa2))) (q (q (w 0xfac5aa4bfb8b92 0x1a26344868c9b2b 0xa1a346c0e7112d 0x106c27a4d97846e) (w 0x14343d8899913e2 0x1400381569b33 0x35de3d58d7682af 0x2d126cdccb51209)) (q (w 0x223a5a2c009001e 0xf40894d9d825a 0x14640658170807b 0x5c6528891a8197) (w 0xa1a28cc6b51a85 0xa6c67f46c58d8a 0xb246ae4a518cc6 0x1b5e36b83189a87)))) (q (q (q (w 0x1ef26aec6671ae9 0x2e526bac1a5035a 0x7e46574d9f93da 0xc9c2698642995f) (w 0x12d40854da18cd2 0xedc2b64da3895a 0x35666ac88209b4b 0x369e44a832711d5)) (q (w 0x36a64048327197d 0x1d2a6d5c31d0cf1 0x36b60068009001e 0x36be1bb83751859) (w 0x1d1a6d8c1a51261 0x36ce0068009001e 0x180a6dac1a51021 0x36c26dbc2df08fe))) (q (q (w 0x235c4ad4db18cd2 0x19d24adc8691206 0x2a726dcc12f0262 0x11dc2824a9d889a) (w 0x36f623d86f89b77 0xd4a6dfc18f101d 0x203a513c603144e 0x5d42794dc18a1e)) (q (w 0x21426e1c47f0446 0x9bc6724dc58282 0x20326e4c22f1b8f 0x7e46534dcb831e) (w 0x245c078891a9b9b 0x37462bc8cae9b9f 0x374e1b8836d1991 0x6643de4dd5858e))))) (q (q (q (q (w 0xdb465f4dd7831e 0x335441e4dd986e2 0x22dc120891699ab 0x2ed60e08bb49bb7) (w 0x2bfe6eb8aff0f7d 0x22da526c2411499 0xa743e64be597ca 0x63c5724dd791ce)) (q (w 0x377e2ad8cba9bbb 0x2ffa6f0c41103b5 0x63c55e4de38a7e 0x1ff40d588ca957b) (w 0x66c0ca87ec9bcb 0x66c0d587e09bcf 0x135406b8d7a9bd3 0x35ee1ba8c3481af))) (q (q (w 0x3c006800910b5 0x6540c787de90b7 0x1f840cf88029bd7 0x17045f14deb9bd6) (w 0x36ce4828db29bdb 0x23aa6f7c3b71221 0x25426f8c7f109ba 0x23bc42d4df388aa)) (q (w 0x37d626e88ba90b7 0x115c3ee84dd0f75 0x37de29b85391be2 0x2ee64b486931771) (w 0x1ef25a2c7d31689 0x21ce43987df0352 0x37e63fb819f1b59 0x36ca6facdf50fd5)))) (q (q (q (w 0x31726fdc2bf0596 0x1f826fec2c5037e 0x1eea6ffc1990352 0x37fe6ff87bf032a) (w 0x2042700c4d50ff1 0x2072701c7f1033e 0x205a702c7fd033e 0x37e66fc87f7033e)) (q (w 0x1f34473893f11c5 0x2e0a703c7f111d6 0x128c3844e098816 0x258422e8421126e) (w 0x284456387b30af2 0x32ee2e08cba9c17 0x383647484570fb5 0x257a12cc2590b69))) (q (w 0x311c4564e0f8af2 0x384e08d88ac9c23 0x29d236fc5790dbd 0xdb46664e158a7e) (w 0x33360e0838d06e2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1188999232510689289),(14,15975195640698585022471),(23,55616823422433217888854151),(26,954875282531164297),(30,4381495706021261492624337325392006),(31,70427603630808318149271692),(34,1425454),(42,792729752087707787),(43,8634067138824709456076),(49,544755278406032920444406988938),(73,3394610777814538207258),(86,534854176828936409132123234440),(91,98416425255046),(93,13023977838920633810992),(94,120960977551507),(101,66196547657538609962229900),(107,576510782230224921),(120,16712081601),(122,9150670557827942441133),(161,1058466873409249419),(171,981871590655615111),(172,163354646046384696539016463816118745096239),(173,125903880405126),(178,25942769225122153660684405521057138665577108447258),(179,716158662817660982),(180,121508115734677),(184,9150639005139001606187),(196,34760011924701701577375769),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(246,224308023312483),(250,13208413748962376736809),(255,10846928735012546469894),(256,10847144907794660253702),(261,1450151),(262,126455112851590),(263,126455515504774),(267,113809252556830),(273,1540294300586934294),(274,8486335536606225973407),(291,2150183021712667094620374800023562),(292,10994736881380184383498),(300,1058470170803527819),(301,837765199746654346),(302,1053944579064430763),(303,1053937981860438154),(304,1053944578930204810),(308,136349642924089),(315,1085496716772851885),(325,869295894897680544),(341,1396146674501730329),(366,11437247068317056942099),(370,2312442300355490579888528234397714),(374,1085487371528036553),(375,133053390684339),(376,133052988022930),(380,1058448728716075162),(383,15385107005820423782420),(427,1540294300586934342),(451,1053944571010342955),(463,38690090848689112069111840),(464,1121528809910419486),(479,12027736546106405347334),(484,9187564037178396377293),(485,126458401448070),(498,128108541304966),(501,132506990485680),(504,1049431081818857606),(508,103375185313602399072010312),(510,247615513981987629636415406086),(513,136355617005785),(530,1058448728715903115),(531,269902968788200383292715319340),(563,1026937277300465809),(570,1504313883556110415),(576,1058466873409224843),(579,12765561280206010277917),(592,123615100291544634567647238),(600,981870484633411611),(603,8892398117600668303566),(623,1058466323519676623),(625,136355079987412),(652,117581244339748101895807014),(654,1026942225773822109),(666,66526628151328),(672,194620672491619),(673,194621209395299),(674,16242262243),(676,15705358563),(677,2040035),(678,130307833077937),(688,102810579066934),(696,1049465718582927530),(701,13761568335255637671942),(703,12322906983029065515087),(705,117269494144196338226946082),(707,7627077366491404415415201427030088),(708,13282196222757367775272),(709,13282196226605859799080),(717,1117020816129196200),(734,1914089222441812010),(735,1639371844329504812),(739,136905507045596),(742,75264524628591469214933137),(743,1080994218401956012),(745,72846451628437177124905160),(780,1675403390463148084),(781,1675405039931916340),(786,1117025764334338260),(805,8043483057952845250653),(814,3473536),(821,14351864145614343323654),(822,2941243),(823,14499438098204019736582),(824,14315123789751604543522),(825,14315123807345938333762),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1896072624640409638),(830,3481969),(831,3514655),(832,3547451),(833,227053110968362),(834,14499591230488700059682),(836,2203913),(837,1121526614914171064),(838,119852807479319),(839,3350797),(840,3514641),(841,3547409),(842,3186967),(843,3449113),(844,3514649),(847,3514653),(848,3383583),(852,720663361889706131),(853,1504264404861575242),(854,14647165183078376472610),(855,14794739135668052885538),(856,14499591248083033849922),(857,3539072),(858,3187043),(859,842261101920067731),(861,114363101438023),(863,1445681871819456550),(864,2973999),(866,70371898638374),(868,3547439),(871,194067023912998),(872,3187015),(873,3383607),(875,2029367053930761338902),(878,3547447),(879,111225898316026437949579281),(880,2744635),(884,13208332681418425950255),(885,80273610948675),(888,4722659243236857790496),(890,3547457),(891,247616118703174372530829410332),(892,2028448957264014187361744988487686),(893,3285353),(894,3318109),(895,14942313105852063088706),(896,80273610948709),(897,15052993570294320398402),(898,711649014735487006),(900,511805949951477851509452113648690531991618),(901,2066283061724913590297),(903,2744631),(904,3481935),(905,3514703),(908,32342566118351713591754831),(909,122407096840658888262115334),(910,1121528814205984976),(912,3449175),(914,3514711),(916,2974031),(917,2842911),(919,3514715),(922,1085496717980950733),(924,1035908187906162790),(926,1089951383434608754),(929,132506923507913),(930,1080959577744744497),(931,1080944184179867760),(933,702641815480746012),(936,108505815185859775874834502),(938,2941263),(939,3481959),(944,1116972981198831736),(947,986391134678106271),(949,3481963),(953,1026942225639629000),(956,1053922586415644778),(958,1089992070801293514),(959,70372703944730),(960,1639371844329545772),(961,72846340947973834312122568),(963,3383667),(964,34760454700612563551961138),(965,35063092006408789468790858),(973,265735469839654937),(975,113810124980270),(976,68916815309192502525001821),(977,134704738697353),(978,579424855274829802577182949576),(979,122105197422654854925770786),(980,986403780672577695),(981,1026919683100868776),(982,70374918914128),(983,1058466323049701515),(984,3408000),(985,3440768),(986,1085489020191482032),(987,1117025764669882573),(988,8633918497494601515146),(992,1053958323832209555),(993,102816485294234),(1010,684627416971264024),(1019,810742502202212376),(1027,2629760),(1028,98967590600758),(1042,1035948324778795213),(1043,5756041755717075517473),(1057,87416610668590),(1058,98417969029258),(1060,48362899538327224908726326),(1062,837749804301860922),(1064,864771402066083904),(1065,10551947467966671740957),(1067,927821796849270862),(1069,981883686357368922),(1070,74962293182703809416765640),(1071,136905037152437),(1073,68915413320611903751454753),(1075,1085496717980852429),(1077,128657491853515),(1079,8634058125577939419334),(1081,85772108693537),(1082,87418758373430),(1083,8633913992795529773222),(1086,120411087610010),(1087,542281213413427157804422217866),(1088,9150684067527313211570),(1089,842260551895662646),(1090,8670987648019868237962),(1091,1085486820698218641),(1092,869291496448458905),(1094,106114214731921),(1150,1035926881885814886),(1169,1639370194860736556),(1170,864786795631353905),(1171,13872496542763753201752),(1172,196819561537571),(1173,125359158403281),(1174,2629919),(1175,8154433759264942268552),(1176,70373106647072),(1177,1292603466161979424),(1178,1117024659184681049),(1179,3449209),(1180,299615645461891771489036132384),(1181,3383599),(1182,38690090862202111517982752),(1183,4464621029224211488785),(1184,1585315452715278367),(1185,8892371093803075444872),(1186,8486484160886587252763),(1187,2892063),(1188,3383424),(1189,576509135513116703),(1190,576527280542253112),(1191,15502876726),(1192,70374650413088),(1193,316949223900487379383126261798),(1194,1080990364070625361),(1195,1080950781651853342),(1196,864778549428076608),(1197,594245071879327059109264850984),(1198,4722884455657577693222),(1199,576527279736946744),(1200,544999334170386520),(1201,1058466873409683663),(1202,1026940026280878283),(1203,576522881690370096),(1204,3547423),(1205,13614057440758265421832),(1206,11142297321521979711530),(1207,74055672631994579234283722),(1208,96718788444595699400957984),(1209,1080983767806247005),(1210,3506304),(1211,576491542320398358),(1212,2351232),(1213,1734183115005916078102),(1214,1585329197147168785),(1215,1288079525166710815),(1216,1288079525569585183),(1217,1360145915297792047),(1218,70376865005600),(1219,1585337445699420192),(1220,911162559004888571988586995760),(1221,124523824041323385426673696),(1222,1094477525801844870),(1223,11437526296992653131814),(1224,166578159345690),(1225,157233854013465),(1226,132506923630800),(1227,132506923581642),(1228,70374918848544),(1229,10536615994),(1230,869296444452053046),(1231,716152614093766702),(1232,86871955210270),(1233,3514721),(1234,2892097),(1235,4722780858020190879776),(1236,105563720523806),(1237,2951834876849242365994),(1238,3449143),(1239,707150362641645626),(1240,2842939),(1241,3416379),(1242,2580767),(1243,105565599572026),(1244,119859653386330),(1245,6862904954082770862138),(1246,120410416455834),(1247,8043492043707663343646),(1248,5903674258397220945966),(1249,3481903),(1250,1292563332980850710),(1251,1292563883072208918),(1252,1876188),(1253,2810143),(1254,123623216890462264229093386),(1255,3383639),(1256,16926990841650492131721238),(1257,86871821705350),(1258,80273610948662),(1259,576517380843634735),(1260,2810191),(1261,125359158419656),(1262,16643727414),(1263,2892119),(1264,842260551895662682),(1265,1058448728581857446),(1266,1062978718233223343),(1267,4243016879570600378390),(1268,2176968032516785356826),(1269,2176963526167573512214),(1270,3383631),(1271,2892111),(1272,3416411),(1273,2842967),(1274,136350046101534),(1275,2744607),(1276,16644571265),(1277,16644055094),(1278,4722780862419378110486),(1279,1035947768780996691),(1280,1089997568291422291),(1281,1089990969476669504),(1282,13208413754460270542886),(1283,886437609507225274054932217886),(1284,3506241),(1285,8633787858466026315806),(1286,8929278060856559296542),(1287,136354877939814),(1288,66526359715872),(1289,74962293209726508034556072),(1290,8486340030308973068315),(1291,70370891915286),(1292,16644964481),(1293,132505715417264),(1294,2028448958170856148560897942634506),(1295,15772237997),(1296,1414189110826229786),(1297,96718788228417968880746513),(1298,3449203),(1299,34760233245086644238106650),(1300,132502963200105),(1301,716158662750707862),(1302,8634062630277010899082),(1303,7084382987553988771984),(1304,1035947767102824487),(1305,105563720646689),(1306,262474119589653374185372729350),(1307,16616688732438838669006218255830958086),(1308,2028404384168011861222355525255174),(1309,2170465435547780508135207559380998),(1310,128108541042822),(1311,932347388117860368),(1312,837712415536955408),(1313,3416435),(1314,1360145915297783846),(1315,8412584595155854942355),(1316,9150639008432972570679),(1317,4722659243236857823264),(1318,481917599077490726),(1319,1116998270905163831),(1320,4464621008333423632416),(1321,869295894964723857),(1322,990912328639144095),(1323,1085492868750647503),(1324,16242229475),(1325,129207784136843),(1326,129207784259693),(1327,8892393606303452627088),(1328,15772434571),(1329,96718788480624496352821280),(1330,130306826453146),(1331,132506923581610),(1332,4722848418613416312911),(1333,134156593750236),(1334,7084261359569871495198),(1335,13651108582383788974135),(1336,1026941125658230984),(1337,8634062628074900676755),(1338,916185044975410292786373419106),(1339,990912328639144083),(1340,15839494325),(1341,1414193508872806426),(1342,109411771653779054783848495),(1343,3984978645767281827866),(1344,3416427),(1345,711654509138894875),(1346,1585329197147226129),(1347,238048227246122),(1348,1085497268072161425),(1349,1044962122311188519),(1350,12765628834750780792858),(1351,1630433364417462346),(1352,132505110683753),(1353,132506722107441),(1354,1612416766616289350),(1355,2028466290842674116885172300431366),(1356,1058466323049865370),(1357,1040428282691272873),(1358,2028466290540516466972208354377734),(1359,8855301942176215605295),(1360,86871619592215),(1361,3449191),(1362,1026942225639637192),(1363,74962293209726508034818248),(1364,1540287703315791951),(1365,132506990543021),(1366,8634112159971199967296),(1367,1914089222441615402),(1368,106115020226720),(1369,15839469781),(1370,990912329109119178),(1371,4362534944),(1372,129207314784410),(1373,1058466322915647686),(1374,4722776358817938792477),(1375,128654538801323),(1376,120410617782426),(1377,10200801303),(1378,576496490189815840),(1379,70374918914080),(1380,596758433233301074223644999712),(1381,931043344366741608341088960596),(1382,2434166482744992868098160277864488),(1383,157783878352922),(1384,4722911482202137485337),(1385,252231819058216991),(1386,7505387856700126030729720984199195),(1387,8670992143371883397274),(1388,1085497268139204777),(1389,1121528813870252208),(1390,4722762843622016811030),(1391,132502963167313),(1392,7626978365443625745080110658355225),(1393,1292603467705745440),(1394,10551803340134145040406),(1395,129207784661197),(1396,120960976576539),(1397,576478346570055702),(1398,128457260727661745998151750),(1399,132506990485703),(1400,129758143275051),(1401,1657386792527921231),(1402,12987084355169583439904),(1403,869295894494970001),(1404,70374650331158),(1405,1288079523354763293),(1406,69823878784447326914666650),(1407,86871888756769),(1408,1508769654561849426),(1409,87421510402081),(1410,70372704010266),(1411,576493191252230170),(1412,112443752355270242096283730),(1413,576527276448301081),(1414,1085492868750647441),(1415,114363102478471),(1416,1026941125658214554),(1417,1049444827861950624),(1418,1085481872358973600),(1419,1085481323207401670),(1420,1630433364417462314),(1421,1035942277397692616),(1422,1288059732145463322),(1423,13208413754460270772294),(1424,132506990739537),(1425,70373106712608),(1426,12765561280205473407007),(1427,1396146674501828639),(1428,175926222979097),(1429,35063091988392191936053318),(1430,7302553858654636807934968194465862),(1431,1012667294590698783961849856034),(1432,1089973925906169995),(1433,238047489024042),(1434,133606502260949),(1435,9150521906047507890285),(1436,8707921672962785788108),(1437,70730646931628794983317704),(1438,576511335945879578),(1439,188021991727129),(1440,792729753094414482),(1441,990912328840200339),(1442,810742502202146832),(1443,8892389113699881304268),(1444,2271889873848535090615370251567138),(1445,34760602292582301121052751),(1446,990912328102273183),(1447,576524531696156754),(1448,1089970077414260850),(1449,1020120928945452853645913292880),(1450,941365585442832528),(1451,1099010266179010764),(1452,75264487762133718606119112),(1453,120960977551387),(1454,120960976511003),(1455,9187541523578440220872),(1456,12323415953558095913030),(1457,1288114709270364191),(1458,8412701700842472407194),(1459,16241811602),(1460,1062978719844114637),(1461,16617053865335653605926899684877680650),(1462,901329760518984575619112189995),(1463,995415378108162204),(1464,500915750973232424705161973518060919259202),(1465,1666395641519816795),(1466,1094495119531794579),(1467,1085495067505336465),(1468,183623744045063),(1469,11806492703663765823505),(1470,1117025764334338265),(1471,62128581705807),(1472,125359158263965),(1473,8670987639222433071242),(1474,599232499111427137237269479471),(1475,35737819152409),(1476,1089973925570625682),(1477,1058470171944542378),(1478,277331515718200797126260490274),(1479,16644776141),(1480,123616834470152191827386402),(1481,1504261105521393743),(1482,183625354707023),(1483,2089335797133173826439968242941962),(1484,103375480420976831448604742),(1485,93696068076206599713513494),(1486,13318999609771288756258),(1487,1504253408134668358),(1488,183623744012305),(1489,1630361895557636173),(1490,8929278090550621724846),(1491,132506922590289),(1492,120960977158219),(1493,70730278001249820706291850),(1494,73148646153823889913397452),(1495,12323415953562860650575),(1496,134156593627341),(1497,1441253594174595104),(1498,1085473625417654417),(1499,157233854021663),(1500,1072082975572320985731687456785),(1501,183626025984079),(1502,13355924648406880313355),(1503,1414189110826254383),(1504,233653133770831),(1505,106115221422129),(1506,1121521666105114777),(1507,1121502421899804825),(1508,12618090917005437370447),(1509,4722884453457749278799),(1510,576524531696156722),(1511,8892393620597372199057),(1512,10551803352778528759833),(1513,130306826453197),(1514,544759813427198308464242081834),(1515,1058472370229600461),(1516,1085497268139303115),(1517,75264598474123358255087816),(1518,75264598474123358187970760),(1519,1035947225267167434),(1520,1085496718115152076),(1521,1085497268072095913),(1522,8855274904080005603375),(1523,13651113095329869160503),(1524,1089992070801252557),(1525,1094477525197996179),(1526,1121523865061097589),(1527,129206173646957),(1528,1878064824006098994),(1529,576487143736950822),(1530,11437499272096421175334),(1531,1414224298956513335),(1532,65288783458239153595138196),(1533,9187564044325423358157),(1534,1090003058870067217),(1535,13355929156955920621615),(1536,120410080534685),(1537,73148092670419289255329931),(1538,133055739748498),(1539,8966144560948097646746),(1540,13355960682703672369194),(1541,8634058074443668545626),(1542,13651113095330943262770),(1543,1121528814205796553),(1544,129207784546474),(1545,111225898279992691517685777),(1546,1540279456575709215),(1547,1121528814205788361),(1548,8855274911783164182555),(1549,62871226962395530910769183),(1550,183626025787466),(1551,183625354698826),(1552,12323506031606211936330),(1553,576519580135342127),(1554,8929021365024385925136),(1555,1630414672786972714),(1556,8412584591307564245127),(1557,68915892971992665942253714),(1558,837768498281513018),(1559,986376289995923603),(1560,8412526042313250930856),(1561,810742502202261534),(1562,864790096045736000),(1563,864787346394071104),(1564,99517547667602),(1565,7084391984856363483200),(1566,1035933472713662528),(1567,101716571013289),(1568,16376365229),(1569,1117025214175502509),(1570,131955220938833),(1571,837755298839748666),(1572,132506923630768),(1573,12322906976431257542726),(1574,96217938935824),(1575,136123914015001898205888760669593382567946),(1576,8929066403773197533330),(1577,113256610455606),(1578,1035891143395270710),(1579,71032730812578761746538634),(1580,1058470170803527855),(1581,9150684072475383972018),(1582,1121502421899878560),(1583,788216806007513118),(1584,8892141388779454971934),(1585,959381633421082768),(1586,1085497268139139241),(1587,7302553858654636807934968194523208),(1588,1585329197416046624),(1589,75263159357832243644145800),(1590,1053944579802652841),(1591,8892141388778314014750),(1592,132506923532469),(1593,1121528814205984944),(1594,576519582283071567),(1595,3800389610588757950511),(1596,1117019159478525991),(1597,1121530463204868277),(1598,136904768684213),(1599,1099010815867715793),(1600,183625354698769),(1601,16644243545),(1602,711652312129151006),(1603,113259898937422),(1604,128653061865561),(1605,133051108442201),(1606,134156593750109),(1607,8892199937224012447774),(1608,9187347845151808798750),(1609,127004197142558),(1610,70730536080009972552138919),(1611,1085473625149415478),(1612,869293696008462390),(1613,65288783476248604570755208),(1614,4722780858020190879773),(1615,837756402579759239),(1616,716156463526002742),(1617,120406858768467),(1618,1085495067438088337),(1619,13208386729564038815782),(1620,927827294809628700),(1621,8744810635517526139046),(1622,130305752514731),(1623,13208337187767436369967),(1624,132506923434160),(1625,981899631557959818),(1626,16175112368),(1627,864776894657339417),(1628,869289297358077982),(1629,8892389113697733558444),(1630,70730241049201132289917087),(1631,1116991675178483832),(1632,12765628834200420999194),(1633,13355924648408021327914),(1634,869296994207989818),(1635,927828395059970182),(1636,124806650757288),(1637,990912328102273181),(1638,7121271961655010533406),(1639,18777373889419200718953653516160606242),(1640,12618117945200270843926),(1641,1878064824006230066),(1642,8855148803289835233310),(1643,1040437628540108969),(1644,8080516174183870578843),(1645,927828391569711134),(1646,8671010152272834715817),(1647,11437499272096421175318),(1648,70374046384198),(1649,1053941280395296874),(1650,1026919682631098536),(1651,927840490828922958),(1652,1035941169227751463),(1653,1396146674501730335),(1654,10552519480646496944159),(1655,10551830374376292982810),(1656,87971601793159),(1657,11806492730053185888288),(1658,14905496164052754554914),(1659,134703060787329),(1660,132506923212893),(1661,12323479010000729931855),(1662,11142887389281170882607),(1663,4722911454162376327200),(1664,9187406391946964574286),(1665,1085496716772778129),(1666,2892057),(1667,1058470171944239243),(1668,123617129618052973334986786),(1669,720663362091032723),(1670,1094495670428459155),(1671,1058466873409659027),(1672,1058466322915647623),(1673,117570471193471488694116358),(1674,70373106712607),(1675,1085496716705767594),(1676,96768767647783),(1677,117570471175457090184601610),(1678,1085496718316142761),(1679,5829878276556489662598),(1680,18777373889420711876228171802628988962),(1681,4362469408),(1682,11878801440),(1683,8892393618399221735600),(1684,15638249639),(1685,1558295504352665629),(1686,112443752355270242096021554),(1687,9187577559522083152025),(1688,576523978181894170),(1689,1085469777194246313),(1690,869291496448450713),(1691,70370891915290),(1692,576510785451458589),(1693,9187577545777181294761),(1694,891425031574052344718489354278),(1695,1085495067438227601),(1696,11437526291494759424041),(1697,1085494517682217105),(1698,2028404386284037923464322595741730),(1699,9187582063122516156623),(1700,503637843795665278203456558679590902759458),(1701,549957784193497929607120731413282958934050),(1702,11142099159290017587238),(1703,13651108587333000773682),(1704,1085494517279621265),(1705,4722911480553876881456),(1706,576519582752784426),(1707,4722884455657577725994),(1708,1116978473857392668),(1709,792320315233275874122244816913),(1710,62126769430560),(1711,22951780374),(1712,96718788228417418722279441),(1713,2066283061724913590298),(1714,13208332681419029930031),(1715,960671696029278924051612762146),(1716,136905372786861),(1717,576504187911929878),(1718,136355548889177),(1719,106394622792082212799119377),(1720,981897974504890385),(1721,1121528812259319953),(1722,85771571175457),(1723,564566551271195428713596698780),(1724,1540340481685938264),(1725,864785697730699328),(1726,38689869460746877066993711),(1727,2028471244113508813980457727442973),(1728,1116971876787626000),(1729,96723215802819613362085920),(1730,9150296699674168655902),(1731,1085481872895901865),(1732,1062978719373934731),(1733,1085496718316085393),(1734,316946805606018193319367401504),(1735,15052993575241854238749),(1736,4280162589089502519322),(1737,1693423836756484184),(1738,72846488436349784127045776),(1739,166037731794982),(1740,576510785250131994),(1741,15369371760),(1742,837719562094108699),(1743,227056064004175),(1744,1693419987324641335),(1745,8154420235271450837128),(1746,1612345298024783910),(1747,1117005962520567865),(1748,9150395803062139101241),(1749,1012665177679264895597375979554),(1750,8412526040113757782044),(1751,102265856958522),(1752,4362469405),(1753,1080962878159519856),(1754,927827290380312609),(1755,13651108582384392953911),(1756,122407096840672632358789126),(1757,990912328102002771),(1758,19109680885889549608608827686720192518),(1759,864776894657339423),(1760,864776896603971648),(1761,856757874586225719177231212575),(1762,58035339130936131205513280),(1763,1026919682966642856),(1764,1049464069583937707),(1765,837755296490463263),(1766,108203104088588605979025455),(1767,1053948423730757738),(1768,108203325476538536891441199),(1769,15235293352),(1770,132506386440369),(1771,8855364976073895190575),(1772,136352395231352),(1773,8855491099955487432747),(1774,1288061931101593622),(1775,8671001163215454716076),(1776,8670956114573656211590),(1777,109412029912708484048576559),(1778,1080969473886650401),(1779,105563317084191),(1780,86871619674145),(1781,86871888822305),(1782,1085496718316282025),(1783,1080990361922953287),(1784,1117005967486820430),(1785,576522880616620064),(1786,1116994972370542650),(1787,871584748658467005222938705952),(1788,6641602578040793268257),(1789,7121253957702868148336),(1790,1121502421430018193),(1791,86871620321313),(1792,126454038577241),(1793,927827295346475041),(1794,1080949682677350433),(1795,614090803521155593102628077624),(1796,71032730817082911062605962),(1797,2596448045215476163395106697134112),(1798,1089984369185931345),(1799,4722911480553876947000),(1800,981886983817895994),(1801,8043618117555973234715),(1802,916185044975410292786373419111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d257bc1c115ed 0x26441414e1783a6 0x36b640b8dac9323 0x207270cc4d50ff9) (w 0x1faa70dc7bd08c2 0x13543ef4e1d89aa 0x3886028825a9c3f 0x388e7028b7f1c05)) (q (w 0x1ce43b08e0f0e8d 0x2a7e13e8a9e9c4b 0x37ea67ac1c919e9 0xda46d74dfb858a) (w 0x25c633389709c4f 0x284a36fc65f0dbd 0x154c2134a13996a 0x35160e68d44884f))) (q (q (w 0x32725c6c5531719 0x19a468a4c9d8cd2 0x28de0e68a369a2b 0x36322e6c1e90b99) (w 0x6445dc4d8d8cd2 0x1c266c987089773 0x356a57ac66115e9 0x198c67f4d5b8cc6)) (q (w 0x173616185cc99ff 0x300a714c4570875 0xe946314c0380a6 0x129c1d48baa98c7) (w 0x23625d5ca2d0926 0x1ef2715c38f06ae 0x3392716c7cf0a1e 0x6a43f54e2f84e6)))) (q (q (q (w 0x48c40d4e318f8e 0x300e0058c029c67 0x20e271ac5770be1 0xa743eb4cdb99b6) (w 0x23c271bc2411bb6 0x131c1118e39876e 0x38f622c8b949c77 0x38fe40c812311e1)) (q (w 0x1f52720c0bd0e79 0x16ca721c911053a 0x4641a74e458512 0x392611b834c9c8f) (w 0x22ea725c4d3197d 0xacc1c64e4d89a6 0x394622a8b529c9f 0x20ca729c50f11f1))) (q (q (w 0x1d8272aca830962 0x37a44164e5789a6 0x6a43e44e599bce 0x30dc0d68c4c9cb7) (w 0x229c0d587ea9cbb 0x39860da86b69cbf 0x63c407813d1b89 0x1d2a6e2cc3b105a)) (q (w 0xe0a731c1470272 0x14244fe46bf8d7e 0x27f6283850308ee 0x20b272dce5b0fd9) (w 0xc40064dbf9b7e 0x341e12b8d069ccb 0x200a6e0cdc11181 0x36fc733c1a50336))))) (q (q (q (q (w 0x22fc0cd88309b7f 0x39ae28f85009cd3 0x66c41c4e6d88ee 0x330445f4e6f918e) (w 0x1c12738c8c91182 0x371409e8e738336 0x39cc4284e759b7e 0x126417a8cce9ce7)) (q (w 0x2b1c6cc8b0508ba 0x48c69c8d2b0702 0x2524376850f1b62 0x208217ac9750e5e) (w 0x52c3b04ccf8a3e 0x201c5114d99828e 0x7340e78602900f 0x353e23f8d4e9cef))) (q (q (w 0x299a42ec85d075d 0x39ee65d8e7984e2 0x232207ac5c501e9 0x7543dc45c59c2a) (w 0x349e32c8d269c2b 0x17144664e7d996a 0x30f445f45c5918e 0x3a0652b84489cff)) (q (w 0x1f3a741c31b1a29 0x378c4664d719ae2 0x378e46488c7114e 0x104a742c30306f1) (w 0x6ac3dd4e878886 0x6947314e89835a 0x39d26e2cdc50296 0x330a0a0cdbf0282)))) (q (q (q (w 0x39d645f8e638a7e 0x35d440781a30f91 0x20dc0cd88c49d17 0x36f62418dbc9d1b) (w 0x3a3e2058b651575 0x377e2ab81e91bbd 0x2d0a748c03907e5 0x10b43be4b438292)) (q (w 0x156c2f44e938752 0x13c2814e958ab2 0x7e44c74e97881a 0xea424480569d33) (w 0x3a7600284169d37 0x120274fc6f50701 0x8b401c4481829a 0x1d1a750c5ef07e6))) (q (q (w 0x892751c1470296 0x156c2d74ea584e2 0xc140664ea78aae 0x28d2066c10b0222) (w 0x293c4484305872a 0x293e65585ec946b 0x3aa60cb818d0f79 0x20cc4188a691075)) (q (w 0x3ab609684f29d57 0x2302757c19b1191 0x6b43e64eb18336 0x6b44604eb3917e) (w 0x6b43eb4eb58f9e 0x3ac675888329d6f 0x1f2275cceaf1075 0x2a344604ebb857a)))))) (q (q (q (q (q (w 0x23240d587fa9d7b 0x3b063958a8c9d7f 0x1ed2761c1f90d89 0x2c4c2f5442f885e) (w 0x3b161a18dfe8f6b 0x3882763c0670ef1 0x6b43ea4e2184e2 0x3b2e1598c5c9d93)) (q (w 0x3b3646e845511e9 0xdac6fe836f11f9 0x393e19f8e4e9bfb 0x3b3e51a89771121) (w 0xfaa4e3c9c702ed 0xe8c5b74ed18b82 0x20c422a883c96df 0x3b5619886709da7))) (q (q (w 0x39ca76bc29b06fd 0x19a44654ed980d2 0x3a2472d4edb8cca 0x3b7633088ea9cb7) (w 0x20f276fc661197d 0x5c2770c8410cbe 0x198447c4ee38cc2 0x3b9e65585ea9dcb)) (q (w 0xdb41b8888d1b59 0x3bae541834e9dd3 0x20726dacdb5117d 0x2dfc4658eed834a) (w 0x3792777cac71b6a 0xb1462e4ef188aa 0x1f540fc87c49de7 0x231c76188909deb)))) (q (q (q (w 0x3b0676081789def 0x31a277cc98d0f71 0x94c0e94efb9346 0x24440fc88a09dfb) (w 0x200c0d087be9dff 0x3c0e0cd88409e03 0x20ea782c19b1051 0x16542f449bf937e)) (q (w 0x3aa67548f009e0f 0x2472780c72f12e9 0x2332784c66501e2 0x3c367848f0b8cd2) (w 0x20a25edc9c917b5 0x24a561cac31542 0x272c2644f0f8246 0x3c4e1db84c89e23))) (q (q (w 0xfca1e6c3cd1d21 0x83200fc025003e 0xcec6184e918046 0x34a41474f158682) (w 0x113428685389a53 0x3c664fb843c9e2f 0x1be278dc11902f1 0x2aaa055c49b0156)) (q (w 0x6c40c24f1d8b96 0x1bd41c141b18272 0x61409a873c9e3f 0x3c8e033806d1e43) (w 0x19d40ec831d06fd 0x7c40fb8239047e 0x1bd436482850506 0x3c9e033873c9e4b))))) (q (q (q (q (w 0x3c8c3ed4f2980da 0x20fc0d2881f035a 0x3c9a795c1870336 0x3cac793c0ed01de) (w 0x6b441f87ff0fb6 0x1eb2795c19b0356 0x23323d6c66109a6 0x1cf2796cf2b06e6)) (q (w 0x2d42797c0ef01da 0x3c9c3ed4f3186da 0x207c0cf81a30ffe 0xce45a84f279e5a) (w 0xdcc40f4f2d867e 0x3cd622488e89e67 0x20fc79bc18f1e65 0x3cac4668f271e73))) (q (q (w 0x61c0c28f389e4f 0x3ce67938f2b119a 0x3cde7958f371199 0x43448e84cb16fd) (w 0x143c1b88f2d176a 0x23a4057814911ee 0x68c3ed80751e52 0x3cdc41f8373103e)) (q (w 0x3cac46681871e72 0x3c8c40f4f2b9e4e 0x6a40cf883f0fb6 0x3c9c79587ff032a) (w 0x25e40be4f23830e 0x1b246a282849e4f 0x3cae3598b050efe 0x109279bc8d9120e)))) (q (q (q (w 0x2c02a44258296 0x3ce6148893080ab 0x61279dc241160d 0x10a47434f3d836e) (w 0x19940d282f49d0f 0xfa41f18aba85eb 0x3d0614e82829e7f 0x3c263308f091241)) (q (w 0x23027a1c0db1121 0x1e1c3014f458446 0x3d264f884f69e8f 0x2f227a3cf470e7d) (w 0x2cf24eccb9513b2 0x11bc5af4f4b88fe 0xb7c6b14f4d88e2 0x3d4639283569e9f))) (q (q (w 0x13da7a9c44b0871 0x3aec43c4f5588fe 0x9d413c80a09d77 0x3d661d088409eaf) (w 0x13da7adc2b70089 0x2e9452a472b8e56 0x3d7e21584129ebb 0x5ea7b0c2850089)) (q (w 0x19a461a4f199e32 0x3d964f88d2a9ec7 0x22427b3c2751ec5 0x231c46488cd02b2) (w 0x56633488c3117a 0x7a47b14f69808a 0x3d8a7b5c1eb03ca 0x97a7b6c36306ce))))))) (q (q (q (q (q (q (w 0x9be13780510512 0x9827b7c6451761 0x3db212ec25d00fa 0x231a7b8c5eb0b2a) (w 0x30246444f738cd2 0x189c7864c098446 0x1a9454087211812 0x3d64561817b0d46)) (q (w 0x194404283451466 0x3dc461885b70bc2 0x9c412e8abf06c6 0x295c31086291ee6) (w 0x18bc76d8cb51372 0x3026137823713f2 0x17242c984171635 0x2b6c2f685ef00a2))) (q (q (w 0x27e41378c091db6 0xd1419e8ce484df 0x3db478789b69813 0x1fb460486510b2a) (w 0x13c43968721167e 0x16bc46683f508fe 0x203c2a586271122 0x9c453585091702)) (q (w 0x3c3e46285c1046e 0x295c1d7871d17ad 0x23144608f0f0c42 0x27e433485c1182e) (w 0x3d9a137c26f1db6 0x179c328822b0606 0x3c3e33488c897af 0x203c16f8123144d)))) (q (q (q (w 0x11412086691122 0x3c3423f853f1a52 0x3c3c7b989b90c4e 0x2242513cf6b1702) (w 0x3d3e33488cd1e9e 0x26dc2f58a270cb5 0x18a413786211ee2 0x11941d7862117ae)) (q (w 0x289e4fc8f6b08d2 0x1fb4439850f0311 0xda4334880f1122 0x1140ac89b70313) (w 0xc0c7b18c3f068a 0x189c3288f0d0636 0x18bc51385cb0bc2 0x26e422585d104de))) (q (q (w 0x11941d786290c42 0x5664fc8f6b08d2 0x299a513ce91051d 0x9bc4fc81590a96) (w 0x165411585ee82b3 0x17242c98b3a97af 0x32c42f68adb0bde 0x3c741818f629677)) (q (w 0x564786cbd71d23 0x19a46f14f7193f2 0x3dde33488909eeb 0x3d8a7bcc5e30d15) (w 0x10ac7bdca791e3a 0x16540298a67082e 0x1c742f48b1b14b2 0x3dc43138f79182e))))) (q (q (q (q (w 0x9bc4fc81591676 0x9be16f88b682b3 0x214e08d872b10a5 0x2cba0acc1591db5) (w 0x155417b8799039a 0x17f458486030b46 0x1c842628c8b0a7e 0x1a8c3528a811486)) (q (w 0x26a4561804502ee 0xd645a68cd91466 0x31b47b44b2f822a 0x2cba7b4c31b136e) (w 0x110c5388b6508ee 0x3d8c10883451ed2 0x17842f286510606 0x3dcc2e886270c5e))) (q (q (w 0x16dc62084970c52 0x3dac1d483a516be 0x27e43108a6b1e1e 0x1942597c1591db6) (w 0x5ea7b8c59517ae 0x3df651989a91586 0x7140864f7f8102 0x25a47bf80810042)) (q (w 0x1140ef8f750ede 0x97425c8d290916 0xd8c18383750bc6 0x3dc47488f630ca2) (w 0x29ac2db8b2f1d2e 0xea43108b5f1882 0x27e43138629074a 0x2cbe0ac8edb1ed6)))) (q (q (q (w 0x33dc19ec33d0ca1 0x3d8c5eb8bf89d23 0x3a825ebc5ef1d22 0x1c05c8bd7088e) (w 0x295c28084930166 0xebc60b85cb0b26 0x3dac313877d080a 0x3b6c4fc8159165e)) (q (w 0x3de418d8f4e97af 0x5244db8a331352 0x3d8a5fcc11514ee 0x2fe400f81df03b6) (w 0x172c2f78bd709fa 0x10341d78c170b26 0x2cbc3be8a57080a 0x3b6c7b589f90c4e))) (q (q (w 0x196460b4b2f82b2 0x2cbc5ebc9db13f2 0x56676d8f6b02b2 0x2e12597cf0d13f1) (w 0x3df404280451eba 0x14fc2d0876f12d2 0x189c3148f0b1ee6 0x27e478784e10cb2)) (q (w 0x16dc50d829107ea 0xe9476d83ed0bd2 0x5641f183e91576 0xf8c76d8e8105da) (w 0xe9e0ac83a5074e 0x20404281db0599 0x10342f78f7d1686 0xebc55985cb13b6)))))) (q (q (q (q (q (w 0x3dac2028bc5074e 0x2d040224b8582b2 0x26dc12e8a7f17f3 0x4541fa8b4314aa) (w 0x5da750c40b1e1e 0x3a8451989a91586 0x172c2db8b850bca 0x2f1458881151566)) (q (w 0x3dac1d789db094a 0x2e160ac83a7080a 0x3a8651981791351 0x2e160ac86491709) (w 0x14fc786c6271e15 0x2e143518a810b42 0xfd43148f0f1ee6 0xebc55985b70816))) (q (q (w 0x5641d384051ed6 0x124a5c2cedb13f2 0x29c405e84a517ba 0x2e141d3815913b6) (w 0x2e164fc8edb1ed6 0xe9c4fc86291635 0x73400c857a9e9f 0x38ac584812f0262)) (q (w 0xd445df822306ae 0x1da43408721144a 0x26dc7ba82410ede 0x3c3c785853f08fe) (w 0x56426581891ee6 0x2e144dc8f0b0896 0x3df44e584c48313 0x62402280851586)))) (q (q (q (w 0x18bc2658ab30b6e 0x125c2328bc517c2 0x11fc7a7862914ae 0x3dac4fc89b91e16) (w 0x27e43138b8502b2 0x2f8476d41899db6 0x15ee0c48159080e 0x2e1402983c9082d)) (q (w 0xe9c0ac81890ee6 0x110c76d88c50af6 0x56633489f90312 0x38ca0c4c62913f1) (w 0x1121d3c8f3177e 0xfd453f857b80ee 0x140408a85b709fe 0x131403a8ac28ee7))) (q (q (w 0x21aa4e5c4cb08ee 0x1da439089cb0ee6 0x2f145ef83f50b42 0x26dc2e485b71392) (w 0x189c785853f06c6 0x18a47b985c11e1e 0x35cc7bd85cb1ec6 0x1dce4fc81591db6)) (q (w 0x14c245807103bd 0xebc58d8b3b0972 0x1dcc32885930bc6 0x33dc59783070c52) (w 0x3dec2e585c91ec6 0x5644fc8edb1ae6 0x11b476d47739392 0x3dac5eb486b82b2))))) (q (q (q (q (w 0x96c53349cb9db6 0x14c2158a59082e 0x305c1b18b1b0c4e 0xaf47b186290cb2) (w 0x1dcc4e58b3b0586 0x56476d8d7310d6 0x3a745ef415993f2 0x22fa3b9c86f0796)) (q (w 0x1c8a435c1590cd2 0x2d2c5e485b715da 0x16fa4e5c53f076e 0x128c3c54a7f8ee2) (w 0x1da451284eb1612 0x19a446144eb8b42 0x3b6c26589ca8f17 0x27e44dc8f0d10d6))) (q (q (w 0x276c1e487a49397 0x1dbc36489828f4b 0xadc0228aed9eea 0xa4478783491db6) (w 0x3c3c1a48aec965f 0x2e1665e8ac295db 0x8643af823d0d09 0x15b459685a30392)) (q (w 0x1c8c3ab876b0ace 0x221c0e38b85098e 0x18bc5978f6305e6 0x14fc3c58edb0ba2) (w 0xedc2708f0f1e16 0x2eb428f886b1ee6 0x1141d283a302b2 0xf3c14889f915da)))) (q (q (q (w 0x303c2db85cb0996 0x272c31387a51436 0x3b6c4fc81591e1e 0x265210ccf731ed6) (w 0x3b6c4fc82190c92 0x221e7838f6c8433 0x272e76d89f90b82 0x221e76d888713f1)) (q (w 0x132c4dc8b4b1e19 0x2eb2576c86b13f2 0x5643138b2f8cb2 0xe944fc8edb0b92) (w 0x18743298bac970b 0x2bb45c287a48c3b 0x272c78788870b6e 0x5647b98219136e))) (q (q (w 0x18a47b58edb13f2 0x191c32d421993f2 0x3b6c7b5892b0bca 0x26e22f2c21913f2) (w 0x3d347b98f0b13b2 0x3b6c4fc8c730b8e 0x171e225886b1ed6 0x3c3c57686291ee5)) (q (w 0x171c2db846f17c2 0x3dac49585e513f2 0x15c10c8edb0996 0x2c3423784a517c2) (w 0x8644958edb02b2 0x28844db45c79ed6 0x25a43408ea1169a 0x184429f85fd0f22)))))))) (q (q (q (q (q (q (q (w 0x196c7878477022a 0x3dac39a84ff16ca 0x3c2c239843116aa 0x3b6c0ac8c6317b6) (w 0x1ca42d347a593f2 0x14fc1fd82410876 0x3b6c4db8e7b1e1e 0x3dda394c27d10d6)) (q (w 0x72c11d8b8d05ae 0x290c2d385a10bfe 0xfec21d870d1502 0x8446248f0f0a7e) (w 0x196c7b186110c9a 0x26e4394836306ce 0x31cc7b98a590f4a 0x2f6c20c84311e16))) (q (q (w 0x17942e38c6308e6 0x3b6c2e889f902b2 0x3dac495844b10d6 0x3d8a2f2c21907d2) (w 0x27e415882b710be 0x2fec2f5464d9db6 0x171c23984310c9a 0x24ac1f485e5008a)) (q (w 0x27e476d8f6b0432 0x3d0c3f6421982b2 0x171e133835087d3 0xc622f2c2691469) (w 0x14fc580470d85be 0x3c62394c47f0afe 0x3c344fc47a581ce 0x17346ca488788fe)))) (q (q (q (w 0x18841bc8f1d04ea 0x12dc0ac865b14f2 0x13fc2808a550276 0x33dc63d49cb82b2) (w 0x31dc7b949d98432 0xadc51ac0450c52 0x112c7b382911db6 0x276460783eb1eee)) (q (w 0x272c4ed859307d7 0x221c4fc89b91ed6 0x3142576cedb08ee 0x2bb2580c00b00b2) (w 0x27e44dc89cb0cb2 0x221e76d8477110e 0x276c2c9865907d5 0x27e476d8f6b1396))) (q (q (w 0x272e2a585ae87d7 0x27e431383a50925 0x17042e484150016 0x2c047b44aed82b2) (w 0x18a432883031ec6 0x105457683af0c42 0x3dac2e8815909fa 0x17042e485cb0c5e)) (q (w 0x2bb64fc82190c4e 0x18845a68e850ca1 0x27e410c83af13b6 0x2cba580cc011ed6) (w 0x27e431385c102b2 0x172c2e48b01074a 0xb7c3c44aed95da 0x14fc7bb89b7076e))))) (q (q (q (q (w 0x3d8c7b98f0b06c6 0x164c2ca858d17ba 0x17047878aed0aee 0x27e44438edb0b96) (w 0x3dba2c6c3eb1ed6 0x27e42c98b5f13b6 0x9d42f547899ed6 0x2bb428f837895db)) (q (w 0x10ea580c9f913b2 0xfd438885e90896 0xde43008c010f1a 0xb7c580865b0c22) (w 0x27644db8aed1eee 0x16343c486271e16 0x26de4fc8edb110e 0x112c148864d1469))) (q (q (w 0x27e476d85e90bd6 0x163476d87891eee 0x2fc144835a8c9b 0x152c2d78493174a) (w 0x193427c85170bd6 0x1e2431389b7029e 0x27e476d83eb0b1a 0x1bec1eb8b2c87d7)) (q (w 0x1e545a583b70afe 0x1cbc27b84f109d6 0x1da43b68aa30e26 0x3b6c2e8853f0b42) (w 0x3c2c1fd862f0f16 0x3dea275c9f90c4e 0x2d1c214842b1e0e 0x13e64fc81590b5e)))) (q (q (q (w 0xedc13a8e351655 0x196c53c86111ec6 0x13e4787853f110e 0x6247b985f314b2) (w 0x3b6c1f589f91e1a 0x196c30887288b1b 0x26e42c6844b0c9b 0x296427c8f0f1ee6)) (q (w 0x27e478685f30312 0x26e22c6cedb07d6 0x13e47878f730c9a 0x3c342f9818914b2) (w 0x2c8476d83eb13f2 0x3b6c4fc858d0b2a 0x1c8429783568b1b 0x13c439683b70e32))) (q (q (w 0x3c3c1fd858d0a12 0x3dcc4dc888709f2 0x3c342f9818914b2 0x13e676d83eb13f2) (w 0x16dc2e084eb1e1d 0x26e40c48f7309f2 0x6264438edb07d6 0x17ba1f5c3b11515)) (q (w 0x27647b144eb8b26 0x164c2f782c30592 0x3dac28d8517075e 0x2bba27ccedb13f2) (w 0x8b432883f30c3a 0x26540ac82cd145e 0x145c1d785930bde 0x3b6c4fc8f6b0a36)))))) (q (q (q (q (q (w 0x303a1f9c4f90432 0x145c1d783f30b96 0x3b6c4fc8f6b0a36 0x18a400f83cc87e7) (w 0xadc1588f631d22 0x5642f784f907e6 0x146c28b83af0b26 0x27e410c8edb1ed6)) (q (w 0x3dcc1db87a4803f 0x26a44fc86291eee 0x36fc00f844b0312 0x132200fc1890a3e) (w 0x1a9c390871116c2 0x3ddc5db80e70d4a 0x27e43148f73076e 0x7e0c489a9003e))) (q (q (w 0x44c08880271a3d 0xb241a28031046a 0xdd47b140278b2a 0xddc72c80270223) (w 0x7c0c38a331b7e 0x27e40c48edb0432 0xe845db8f76803f 0x27e476d818903c2)) (q (w 0x26e41fd8f0e82b3 0x2e5421f844b132a 0xedc0ac86a70e22 0x27e476d8595003e) (w 0x5664fc86291ee6 0x28cc6df80271cb1 0x27e40c48edb0432 0x442013c159030e)))) (q (q (q (w 0x9c0c48dbf06ee 0x11fc1db8f10804f 0x3c2c7bb8bb701ce 0x6244d480270c4e) (w 0x18a47b9801f1372 0x1cac4bf401f93f2 0x31fc3284027825a 0x7e00f886a8223)) (q (w 0x33f445989d7111d 0x62623f84f282b3 0x33941b182891cf5 0x10ac78e841714ce) (w 0x178c58d865b00a6 0x3a542c985950c8a 0x31f410ccb3b0a96 0x1d4517868a879b))) (q (q (w 0x11fc26443f3810a 0x202442d80e709e7 0x19547b844f996a2 0x189c3d9872109f2) (w 0x172443783b10b96 0xfcc2e5801f0742 0x26542f485cb079a 0x8663148b3b0432)) (q (w 0x2754008829913ad 0xf3600f873910a2 0x3c2ca83f30bdd 0x20403a8045079a) (w 0x18a474a808500f6 0xebc4ed8b4287e7 0x13e42c98c7a89f3 0x8644128e9503be))))) (q (q (q (q (w 0x2041f986230c52 0x305c5af43f380f6 0x1c45db87c48a5f 0x19fc2e289310532) (w 0x1ec44ba8a251502 0x178c69480450f66 0x9843288dbf193e 0x241b1830306ea)) (q (w 0xe842e08e95003e 0x16362e586211ee2 0xc1c0ef848b0971 0x39c7398a168973) (w 0x163425c8809001e 0x276c20686211ee2 0x189c00f8b1b075e 0x209429785cb0742))) (q (q (w 0x3a0c61a458d9d2a 0x172c32a8f710ca2 0x164c63e85cb0742 0x14bc2e583f30b1a) (w 0x3a543148219104a 0x28cc22589988433 0xfce10c801f08da 0x112c297c01f1331)) (q (w 0x17162ae8d468b1b 0x30d426a83450fd9 0xc6c00f8d1512a2 0x28cc2258c410742) (w 0x1714088830308da 0xfce10c83f30a12 0x14240d68291134d 0x23144e487d3196a)))) (q (q (q (w 0x319432845c9803e 0x218c4cc45e38b2a 0xf230ec01f1702 0x16340c388730102) (w 0xdd4183846908da 0x1724234861d0606 0x195c2f1844b08da 0x3a2c4cc403d8cb2)) (q (w 0x11b400f803d06ee 0xd1472d403d8896 0x14bc04083cd001e 0xf3604083cc8a5f) (w 0xc0c22585c90a5d 0x171432d85cb0222 0x11403d803d08da 0x6b4403403d810a))) (q (q (w 0x3c0048c350022 0xda46f1452f803e 0x3a241c0458d9b82 0x1ec43768a810b1a) (w 0xd141e684f91292 0x16dc2e586270a5e 0x44432d831b0606 0x21402285c514d6)) (q (w 0x172401e850900f6 0x11a4236844b003e 0x18a410c83f308ca 0x16bc2148b38807b) (w 0x8660918a208223 0x19421e6c4b70cb5 0x147c2c98db51766 0x11fc46e83cd13b6))))))) (q (q (q (q (q (q (w 0x17fc301861108ee 0x1ecc51288e105be 0x22fc44a89490dda 0x2b12297c01f007a) (w 0x266418d844b1526 0x276c2c98db50ca2 0x22fc470801f0a12 0x33bc418458d807a)) (q (w 0x163453a8115029e 0x1ecc51283691022 0x25d433f87b11502 0x22ac45f8895003e) (w 0x171601e88e90a5e 0x34041c0819d0fe1 0x20442ca86510636 0xd8c1b3836919ce))) (q (q (w 0x22fc4a486ed0c22 0x23a429788ab003e 0x2c844cc419d807a 0x15a2e4c5090ca6) (w 0x172425b84ff17b2 0xda42e286451b6a 0x2d3c23b847f11ba 0x22ac2ce801f033a)) (q (w 0x14fc01e88e90a5e 0xf4471862711d2 0x147c2c6419d8c52 0x16bc02c8a6b1ebe) (w 0x6744728a670b82 0x3acc498452f807a 0x3c1c6248b0d0522 0x18841388ce70b2a)))) (q (q (q (w 0x2384533852f0c46 0x23942e0801f117e 0xf62a5803d033a 0x22fa0cec3b50acd) (w 0x19f44c4452f9b4e 0x13222c6c65d158a 0x39c57545c58e4a 0x5f4260843e8b93)) (q (w 0xa6c56245e38e26 0x188e5f887b08c3b 0x19160e581cf0b4d 0x1972326c46d0bd9) (w 0xcfc0174653955e 0x1a2e14c8f1e8cfb 0x19fc37dc01f12e9 0x1ca6010810a8e33))) (q (q (w 0x282395c5910bdd 0xf1a030c06108de 0x8c10743c7804a 0x1da605f82f088df) (w 0x18723b6c4610a71 0x14244cc461d8cce 0x1e2e22a853a8f13 0x13da3d2c50f09e9)) (q (w 0x11142ba45fb8bf6 0x95453344458bde 0x21be10e8b4890d7 0x1cac2ba83e1078d) (w 0x34f21e3c591040a 0x1c4c4ba43e18616 0x82e1058574910f 0x2c8a329c3fb0ca5))))) (q (q (q (q (w 0x280c7384989803e 0x227c23f8cc0934f 0x2f9a4d4c897112a 0x39c60a8cdf0c6a) (w 0x289439087310dba 0x612396c47f0e5a 0x38dc5f247319942 0x34da4dbc285050e)) (q (w 0x2c7c46349b98232 0x2a9c2d48b1a93b3 0x27e62a585570a92 0x280e26684d10e05) (w 0x2b822bfc8870afd 0x2292510c6ed0f3a 0x2282517c89d0c52 0x25f451ac9fb01e2))) (q (q (w 0x5e2545c4d50a6e 0x2abe1c68187159e 0x2b8631585450ae9 0x135429d89df0445) (w 0x1e9609187a493bf 0xe343148ea51e29 0x2bb644d801f13f6 0x28b2580c3b715f1)) (q (w 0xedc5174b1b891a 0x28be23f84c919a2 0x199457682bb1141 0x28bc3928975003e) (w 0x28be04288950fd2 0x28d600f86651469 0x115c4ba87130879 0x1fa41db81b50f8a)))) (q (q (q (w 0x22544a784d5113a 0x61c4a88a35010a 0x21444a8a3508ae 0x2cae2e0862495db) (w 0x2bb657680730f89 0x1f1422b8a3512a1 0x2cb6042889500e6 0x1fa4617807f133d)) (q (w 0x2cbe13e81a9133f 0x2cbc59684d5133d 0x2bb413e80730f8a 0x202c2878f4a933f) (w 0x1cc2596c11502ce 0x28d403f8b2d00f2 0x2cbe576899f112e 0x3440c2807f1659))) (q (q (w 0x267c44b8b2f145e 0x22524cfcaed146a 0x227451a80851602 0x228c31389dd0c56) (w 0x9f44214a2f933e 0x202c03f81669087 0x25440c381a3030a 0x34442180730f8a)) (q (w 0x228c31389dd145e 0x2792421ca35133e 0xa8c76a499f8b82 0xa8e1c18381053e) (w 0x27962a181fb0ad9 0x24c2517c18d0701 0x7c3d84aed832e 0x131c3468832965b)))))) (q (q (q (q (q (w 0xc9c453468d86ae 0x2b144164b2f9176 0x6344104b3b803e 0x3c8c5db418d919e) (w 0x22da5a1c8a3107e 0x10925a4c8f5025a 0x195c280442596ce 0x3b9a303c6071697)) (q (w 0x284a5a6c57703de 0x2c1a5b0c1e10b96 0xa6c1404b6585be 0xf0e1e18574970b) (w 0xf25d2c2b71535 0x168446a4bb397c2 0x295a5ebc391072a 0x1922e9c4690ba6))) (q (q (w 0x2f66050804d809a 0x2c0a887c11459 0xb041638b5097b7 0x2f7e28f8cca97bb) (w 0x26525f8c51f0285 0x43a117ccb1045e 0xd1424980b90166 0xe941d18037178a)) (q (w 0xd162a585b0806f 0x1c2a5fdc4cb0ca1 0x2a920c9c3250326 0xfbe084810d07de) (w 0x3472385c0531d0d 0x8bc47a4aa58522 0x28260bc44b08c2 0x3c445db4c518382)))) (q (q (q (w 0xac43d54c6381ce 0x2f3629f8bcc98cb 0x1efa639c6651079 0x238a609c83d1826) (w 0x237447488e51a9e 0x20e40ca87f898f7 0x2b1c65184c498fb 0x13ca63fc7b30e42)) (q (w 0x303447944f3876e 0x2d62650c8f7181b 0x11fc6504ca38752 0x334c5964ca18c02) (w 0x283641f8839141a 0x24f265ec2550b61 0x6dc1c6493d8cc2 0x332e4bc897e9983))) (q (q (w 0x10f2668c0f11db9 0x1b2c1544cd388b2 0x36c26342a98d0a 0x15cc4fc46cb89aa) (w 0x219c20384651d02 0x239a4fcc3a30752 0x19843ee4cef8cca 0x33f623b84c299ef)) (q (w 0x231c4668d4f1181 0x2f344664d019192 0x2f3600f88c9118e 0x336268fc51b17d1) (w 0x146c3db4d4786b2 0x249e26989268f6f 0x14da6b9c36716a1 0xedc67e4d9589a6))))) (q (q (q (q (w 0x369e2ca85ee99fb 0x38ba6dac4d31235 0x147c6df4de38ab6 0x4547358dbe9c57) (w 0x38ce5ae843e9c5f 0x203c416818b0f91 0x1b47634e359d52 0x3c2400f4e37985e)) (q (w 0xf6078803c9ce3 0x33ca668ccd1003d 0x6bc68546678cce 0x1db6332876c99e7) (w 0x3a4a3c5c6650f15 0x2c58d44338866 0x2a9e74a8aa69637 0x21ba123c1cb048d))) (q (q (w 0x3c45d9486f8aa2 0xde0f280369767 0x35a4fcc3ab13f1 0x197c6a940d7832a) (w 0x12e618484b89aa7 0x2a2a055c3930155 0xadc1e34a8b8352 0x36f61c98dbc878f)) (q (w 0xe7a212c00b0849 0x7c767439f8cd2 0x3a1600f8eee9d07 0xe0a331c6631645) (w 0x1bb41c1c37b003e 0x3a460bd86a11d0f 0x300a707c65f1c1d 0x19946f94c0382a6)))) (q (q (q (w 0x3a4e00f8ef69be7 0x22499c93302f1 0x183a74ec33f0672 0x4ec51546078c0e) (w 0x24f6269893c9457 0x3a861b383631991 0x21ba536ca6d1051 0x39c7894ea58526)) (q (w 0x169436082869d53 0x21045418ec08d83 0x1f7429581b9037e 0x19840c38e290876) (w 0x1b841a6452b87f6 0x1ab436682ac8dc3 0x9ce1398a12855b 0x1ab63ee865f0fb1))) (q (q (w 0x1b3667d8e390879 0x20f441c8cdb1409 0x197c40e4cfb9082 0x12c47094e399042) (w 0x22dc32f88ba9c27 0x38f64438e3c8cbf 0x188c5218ca11401 0x328618087aa9403)) (q (w 0x31f2760ca6118ad 0x3b3e0c38e6f1c9e 0x4442f68dc90bd1 0x2d1c088cc110b86) (w 0x12c45678cec9b93 0x9361268a26959f 0x33b660e89ef18d1 0x3b56003800b0111))))))))) (q (q (q (q (q (q (q (q (w 0x3b6e0cc84571331 0x210276ecf03119d 0x2cbc4474ee794da 0x232c193891e965f) (w 0xcb449f4eef9142 0x21043f0883d0f7e 0x247a49fc8391052 0x1efa77bc8eb1be6)) (q (w 0x20b4781c83d054e 0x2b8e57181789e13 0x141a632c2b718c9 0x2bfa602c503180a) (w 0x1b443ae4f0b86d6 0x378c2da4f0d87f2 0x1d545024de38b5e 0x5244284755887a))) (q (q (w 0x26c41a94f0f829a 0x3c4623f82df09ee 0x239a789c1a912a1 0x39c41c4def9bde) (w 0x24ac3c14f19913a 0x3bc42994783895a 0x36c3fc492b8a6e 0x3bc655484c5113a)) (q (w 0x3d0e4658455117d 0x28ca7a7c455116d 0x369a7aec1871c9e 0x39c5724da7856e) (w 0x239c63b89109ec7 0x30546298f189ecf 0x130c66d84c50986 0x3da63a2893098a7)))) (q (q (q (w 0xd340238265048d 0xf5c0b24247869e 0x37fe7ae8dfe82cb 0x3d761b083691b7d) (w 0x1f8456184d71601 0x3db678189309ed7 0x1f324d8c9b114f5 0x3dbe3e287d518ee)) (q (w 0x246a7b8c29d18ed 0x298e464889f14c6 0x20327afc0531ebd 0x12c4456811b1506) (w 0xb1401a8bd88963 0x7c78089a69507 0x178e33f85e2934f 0x1caa5ecc2410efd))) (q (q (w 0x26cc53d4f01858e 0x23027bac6a31ee7 0x225a7bbc7f3064a 0xadc68e4d9d9b3a) (w 0x7c7b6882c9ef3 0x1bec2f18f489edb 0x24422f1c3fb165a 0x3d2647a89171a9e)) (q (w 0x3dee1de81fd0ad9 0x11fc11189f3090d 0x27ce0d687dc890f 0x143c6b84f7d80e6) (w 0x35c656389511952 0x32a60d981b91951 0xc8c2c18d4d0ce1 0x8fc7614583863a))))) (q (q (q (q (w 0xb7607082dc9a9b 0x273c3698b9b0989 0x106c21185a0939f 0x87c10a85688837) (w 0xebc52b84ea842b 0xf744b585de8847 0x58c04a43dd87b6 0x118434889a30eda)) (q (w 0x44639a811089d7 0x25ae3ef81a50fd9 0x3dfe45a853f1165 0x1a9a62acc55113d) (w 0x1a9e0bd84571782 0x22425e0c24112d9 0x1edc5f04f8181ce 0x137c79f83ae9f07))) (q (q (w 0x1acc4b4899289bf 0x1fb4448801f1e7f 0x32c411782cc9f0b 0x12340a48a989f0f) (w 0x33827c4c8bf12b2 0x18ac61ec01f187a 0x3c3c246850707ea 0x3e2e036806710a2)) (q (w 0x32027c6c627119d 0x3e3e00f89750e26 0x3e3c7c8c62b118d 0x3e267c48f8b0f92) (w 0x1b44ac8f8f0f91 0x3e2e31588c7000e 0x4b4124c6bd0491 0x3c9c132812b0e36)))) (q (q (q (w 0x22f44488ec313ae 0x1147c0801f109e 0x3e2c41680130b3a 0x1af631588c71182) (w 0x1f240cc8f810d4d 0x1af40378083117e 0x3e2c416862b118e 0x102c3c485028d4f)) (q (w 0x1af600f8abb0896 0x45438cc71902f1 0x947c5882d0d7a 0x1c64416471b8d4e) (w 0x318c44847199f16 0x5ec25e85368f13 0x1c544f689690e7e 0x14041fa8509087e))) (q (q (w 0x4543c484770a0e 0x3e2c416801f0e32 0x18ac3538e7f117e 0x38cc0be47158e36) (w 0x1c9c39189690e22 0x3e342698f81098e 0x28cc0388e7f117e 0x3e2c31586a7105a)) (q (w 0x1c546df851f0e2a 0x2142353cf8b0d4e 0xbe238ac04f027e 0x1c547354719931a) (w 0x2fc442847158d4e 0x1c563538715091a 0x38d435e83b10f11 0x1c547c4882d00d6)))))) (q (q (q (q (q (w 0x1af6029850708ee 0x39fc4488dbf18c5 0x14c28384770d7a 0x1c542af8f89105a) (w 0x22fc1fa8c3c8d7b 0x21442468a990a0e 0x1af62af86a70d7a 0x36fc453801f1371)) (q (w 0x21440a8880f105a 0x1a9c38a86bd009e 0x30f2353cf911f12 0x1af646088c907f6) (w 0x1c562e08b69168d 0x330c02383bb0df1 0x106c1e8848508fa 0x29a429f8a8d087e))) (q (q (w 0x1dac38883fb1726 0x11f64ba872f0cba 0x34244af84bf062d 0x1d5c2b485430e9e) (w 0x121635986dd0cba 0x1be60c2813510a1 0x1dfa38dc5791b99 0xfc23c4cb051a8a)) (q (w 0x1cb475642338466 0x115c78943f188fe 0x2d1e09d8cf08e5b 0x1e6633c87990c35) (w 0x42a5b4c11518fd 0x2724650410b894a 0x23b45b9890697e3 0x1ec25b9c5550a9e)))) (q (q (q (w 0x353c41d4a019402 0x245261ec8391066 0x1d145624987930e 0x33c60cd883c9943) (w 0x13126a2c68b0d65 0x2a144654d4f8e4a 0x12ac0854e338f92 0x103c02885b28217)) (q (w 0x2e405a8a989c6b 0x7c3308dce816b 0xa6c2c68a109d5b 0x3e261d88c629e27) (w 0x3e2e09b81350ec1 0x3e363eb82a71191 0x9dc2f68e4504b5 0x119468b84070b86))) (q (q (w 0xdac1b7800e84b7 0x2a462258a90880f 0x25a119c2330ca1 0x9cc69440298052) (w 0x2ee05d853884e7 0x76433a80191741 0x242c46d8871063a 0x3fc3964d17914a)) (q (w 0x233c14581b71002 0xc6c10d80a51a2e 0xa3c0f783130632 0x2294148808511d6) (w 0x197438886b30dba 0xe346368dd881ff 0x28b423b8b3e9a2f 0x6dc400852b11f2))))) (q (q (q (q (w 0x1c4439286b31a2e 0x22ec36c86db0dba 0x23ac45281151236 0xca4627452b80f2) (w 0xa2c0db8801063e 0x14ac18983190636 0x91448588db10e2 0x22941a5891b047a)) (q (w 0x28c0f788bb010a 0xa3c01180790ec2 0x3762145c171046e 0x21040b8828b0566) (w 0x1f7403988408517 0x6b4498432982e2 0x313e7be89308a57 0x233c19480ff0a55))) (q (q (w 0x8dc420828b003e 0x246c11e8171048a 0x168a07fc8bb0696 0x3cb2145c1cb039e) (w 0x1adc794432986e2 0xa74367876c8a57 0xc6c3c483168d9f 0x1b747958291071a)) (q (w 0x19bc34347898d66 0x228c79185c88d0f 0x22e441f8e71025a 0x3cca68bc8f706c2) (w 0x3ca62308e459a72 0x24846ca850f1e65 0x25d44d18f2301e2 0x3ca403a87da9e57)))) (q (q (q (w 0x39c447b8f2b123a 0x345e4748d171e46 0x25fa794cbdd0719 0x23dc1b088b91e46) (w 0x3cae73889750cfe 0x1e2421d81311539 0x32a41fe89750e26 0x25446b583b90a1e)) (q (w 0x36c3658b3f158e 0x236443687ff1916 0x1c9421a88a3120e 0x3cb45da4a9d92ea) (w 0x1154706891d06e2 0x3c8c54e8e45086a 0x39c468b8f2b107e 0xd8445c888b11ee))) (q (q (w 0x1f6c2758f36953b 0x2d445ee82c5123a 0xe3440f836d0522 0x228c1b88f2d06e6) (w 0x22e44458f231ce2 0x3c8c4a88c8b06c2 0x17c2275ce7112ea 0xfe13d8279007e)) (q (w 0xb2c529823116ed 0x9ee617873c84f3 0x2d447ab803f005a 0x19c1658ab104f2) (w 0x112c22a8e0d123a 0xfe21a8a9d09d6 0x1f6c3ff8c8b0e59 0x39c401f81b9036e))))))) (q (q (q (q (q (q (w 0x39c479f88a2807f 0x10741e9867284f3 0x3074634843d093e 0x3ca2275c4551be6) (w 0x24741b7836b1e5a 0x344c40f81bd09d6 0x268c07181791e36 0x25d450b867f0e26)) (q (w 0x20fc13c87ff1e46 0x23644368e71007e 0xd8445c88a3120e 0x13ae5308e08807f) (w 0x3a3c2348a1913f9 0x20439e814909ae 0x248403d8abb01b6 0x13ac52c854b0ae6))) (q (q (w 0xd8445189090816 0x2a7401f88e91e46 0x270c4c188b889af 0x17c648c8e710cba) (w 0x284419680910209 0x18a464580db1242 0x1ecc34b80f91226 0x28dc1a646979ce2)) (q (w 0x17c4761869697bb 0x246412088a31ce2 0x20fc26b8f231172 0x9e61b0888b04f2) (w 0x23a226bcf2302f5 0x9e43ed803f00ea 0x3544bc84d684f3 0x228c7388279107e)))) (q (q (q (w 0x2ac450f8cc884f3 0x29642b98abb013e 0x70420584eb111a 0x39c5b48aea813f) (w 0x3a5c39e8c2f107e 0x1c42698d950a12 0x268c79186291242 0x39c40e088a312ea)) (q (w 0xfc47482790ffe 0xca41c644d7953a 0x135c489896d0522 0x246435982410d92) (w 0x222c0e08e71013e 0x23a41b088b91146 0x9e43ff8a9d007e 0x24641208ec2813f))) (q (q (w 0x222c4898a5909d6 0x23a41b088b91146 0x248201fca9d007e 0xdc4798427989a6) (w 0x254448e844b1e02 0x268c49084d3150a 0x3c8c01f89750c52 0xfe738809f0fb6)) (q (w 0x27e2058d111c81 0x233419b81ab1311 0xaaa194c7ff007e 0x228c489832503f2) (w 0x222c35986dd0c52 0x1ffc01f88cd003e 0x2b12155c3291242 0x13da194c2970666))))) (q (q (q (q (w 0x1cbc0938aeb0152 0x3c8c498433392ea 0x135e01f88cd003e 0x2d0a27bc3271145) (w 0x7c4ba867f02e6 0x134c26345f1807e 0x9d47c34697876e 0xa6426b473d9962)) (q (w 0xfc466888b09af 0x287e7978f209313 0xaac03681b500ce 0x207a54ec5f1107e) (w 0x26243ed8a9d1a72 0x112c01f8f23003e 0x1b4033827a9313 0x17c441f82ab036a))) (q (q (w 0x9ec26b87da84f7 0xfc466898911ee 0x86445c44d79116 0x2a74340852b103e) (w 0x1f6c48c86b3036a 0x7c14882991962 0x135c2f8883f0556 0x3c8c6ae891d11ee)) (q (w 0x24c401f88cd1116 0xfc4668f23003e 0x9ec6a287da8433 0x3c8c00f888b0432) (w 0x2b3201fc03f119a 0x86610f83db0c76 0x287a13dc4d31be5 0xfc0d7807f00f2)))) (q (q (q (w 0x81415b84448557 0xcb418b44458b22 0x14ae1b18d7289af 0x21da2f8cd2714d5) (w 0x10e2445c1e10452 0x12fc21e44e989d2 0x309415d8bfc9313 0x262250fc03f119a)) (q (w 0x330254ecdf308aa 0x69469c4acd8576 0x20fc1558c8a96d3 0x22e47388f231996) (w 0x143c40f895106d2 0xaae7388f231332 0x3c8c738827912a1 0x2d0e0428b4297fb))) (q (q (w 0x39c44ba867f007e 0x9e63148278984b 0xfd43be83a51945 0x2ff461288e90d56) (w 0x1c4448482791226 0x266428489510cba 0x23dc2e88e711e46 0x119c04f4c258556)) (q (w 0x1944355862111d2 0x176c5018577083a 0xc7421387db0cf2 0xa8415282a70636) (w 0x236443689311646 0x25243bd8909120e 0x1424265865d0e22 0x296468389130b3a)))))) (q (q (q (q (q (w 0x248401f88a30c52 0x266424f84d109a6 0x27e7918e7112a2 0x6dc40f8f63107d) (w 0xd845e388b9037a 0x27c466481f9e46 0x134c49088a3103e 0xaac47b8c251916)) (q (w 0x39c44a889750cfe 0x2e54489409f9e46 0x1c445fe803d04f2 0x3c8c4a884cb0cba) (w 0x27e04f891d1ce2 0x2d442ee85b710bd 0xaec15782b3123a 0x14244a4877b007e))) (q (q (w 0xa447918e711332 0x233213ccbfd013e 0x27c14882791262 0x24c204fce711e46) (w 0x247213ccf231ce2 0x10dc79a42ab8bde 0x207e1fa844b0762 0x3c8c49084f71645)) (q (w 0x1dc3ed44f79ce2 0xfc22a846111d2 0x7bc2958a4e8fb7 0x8dc2d2881f0ad6) (w 0x16dc48c8913144e 0x369c2f68cb115b6 0x1dac3d98aa3007e 0x27c2258e710cba)))) (q (q (q (w 0x1f6c48e452b8522 0xaaa295c09f0a56 0x13dc29585770bb2 0x9e4148809f0896) (w 0x17b42e58f3084f3 0x112c13c88cd143e 0x23a422a891d013e 0x264c3ff42ab813e)) (q (w 0x8c40398bb5107e 0x115448e85ef0556 0x19fc01f88e91c1a 0x287c2258e7112ea) (w 0x27c13c88cd1146 0xfc4ba867f1686 0xd74168403f9ce2 0x2c5a04fc27503c6))) (q (q (w 0x18cc59142798782 0x203a155c37b003e 0xfd456a44f78246 0x147c23b85030a57) (w 0x10ea3edc1151cd6 0x221c62544ed89da 0x207e3cb8b088fff 0x2fd441fcd190699)) (q (w 0x217e16f86dd0d02 0x74a436c62b007d 0x10f2443c137026a 0x14a42788a970772) (w 0x228e2688531099a 0x22e6285850d0ce5 0x25d438985311729 0x13a62748532919b))))) (q (q (q (q (w 0x10fc1fd89e507f9 0x114422686730d6a 0x19744d1875709d2 0xedc23c847f0df6) (w 0x3a240398de891b3 0x1bec38988d891d3 0x1fbc3f188e90fce 0x23341bd86690fea)) (q (w 0x18ac3fc47e78cd2 0x1f9e23f803f0fce 0x1c9439788a30989 0x1f944ba80a30e26) (w 0x1f8c0c280d100da 0x37a433481870fea 0x1f92334cde900ce 0x19a409b813500da))) (q (q (w 0xdec4b587e71bd2 0x189c01f46699d12 0x19a403a87f08fc7 0xd32334ce891bd2) (w 0x1f9e16f8bf504fe 0x2d1c3f280b91cd5 0x61c0c28e8900ce 0xdec4b58de90276)) (q (w 0x1ff2334c6690fe6 0x1984332880101e2 0x2d9457486228fcb 0xdcc3f647ef85be) (w 0x284442047f58cd2 0x233633288a09147 0x23a650c8d6f0fb9 0x23d247bca990115)))) (q (q (q (w 0x36c45049078cca 0x198429d49098ffa 0x24664e7873e9227 0x24765428e2d0a6d) (w 0x3b8c07886651bb5 0x19947564921808a 0x9f4490801e92d7 0x273e7b388a09243)) (q (w 0x7a4f2c0f1003d 0x24864908a1f86c2 0x2b3a3f2c7e5003d 0x1ab471c865f0316) (w 0x198445d418b9dc2 0xd8431382ee8cbf 0x1ab6180801f1432 0x18ac50781f91499))) (q (q (w 0x3c417789fb0cbe 0x7c18082d306c2 0x3b7a356c96b0d5a 0x3c42e58a4f86da) (w 0x9d476f4ad5803e 0x7c07885ed14f2 0x2b6e00f8f0115aa 0x3c416382c1149d)) (q (w 0x1aec36042c1803e 0x17b42bb85b70ad6 0x1b0c55182c10bde 0x2b6c50781f9050e) (w 0x3c44fd896b1242 0x2eda160ccd1003e 0x1aee00f837315fe 0x1aea360ca791dbd)))))))) (q (q (q (q (q (q (q (w 0x7e414386c70cfe 0x27d44fd8921141e 0x1b0235dc01f01e2 0x1b0600f80f117c6) (w 0x7c361c37315fd 0x6f4281881295b7 0x4540968119071a 0x2abc22083c50076)) (q (w 0x7bc18d8575046a 0xb7c56d86d715a6 0x2b541b080e70cbe 0xdc4360854d0bc2) (w 0x27ec490803f0a8a 0x27d416086bb08d2 0x18ac668801f01e2 0xdb400f403b8d76))) (q (q (w 0x61c06a897a878b 0x7c57b838d0fca 0x350c1188a0f03f2 0x19342e583c51dbe) (w 0x27d401d82cb1a7e 0x7c07889fb1242 0x19b41a6403b99a2 0x23e21e2c2df194e)) (q (w 0x88c2fa83f517aa 0x1c942d185a5098a 0xd3437286e70ed6 0x320c06d865f05be) (w 0x18ac2db803f06c2 0x3c44fd896b17c6 0x7c1638d350fca 0x17ac3b58b188883)))) (q (q (q (w 0xf141a685770dca 0x7c163853f05be 0x20847b2871e8a9b 0x36c1b984c511f2) (w 0x316c64184770912 0x25ac2a6803f0c3e 0x7c07887e513f6 0x15341b0865e8a9b)) (q (w 0x19842208a0f18f2 0xb042328469075e 0x1ab449082c71a6a 0xec4e480f119a2) (w 0x3c46ec403b803e 0xee330803b003e 0xb0600f8371149d 0xb02220c5f30c59))) (q (q (w 0x17ba232c01f01e2 0x129c440454d8416 0x19642f68a570966 0xb1c0f280f10c56) (w 0xf1432f45e1803e 0x15dc507836103f2 0x3c44fd8ad917c6 0xfc4b58659003e)) (q (w 0x334401d84650bc2 0x2e5201dc9210d5a 0xa1c36383c58e26 0x11964fd81f90896) (w 0x2f8c50782c70bda 0x7c07889210076 0x29f42448ee48bc3 0x1d4c30f8a810c1e))))) (q (q (q (q (w 0x15dc2cb8caf10ba 0x79407889fb0bde 0x11942af801f058e 0x7c07886ad1242) (w 0x17842db896b0076 0xd8432f855f0a92 0x283a232c01f01e2 0x7c07884650c56)) (q (w 0x29341f5843c88cb 0x283c2c8872b0896 0x1c443b585a30a7e 0x197c16f834d0dca) (w 0xb1c07889fb06c2 0x119401f8545003e 0xec49085e10b6e 0x7c07882c112d6))) (q (q (w 0xfae33288b68077 0x36ca232c6651039 0xa7477f44898cca 0x248414382831dea) (w 0xb1424445918076 0x12222cbc01f057e 0x6e41b8859718ba 0xdc424445e1803e)) (q (w 0x2442336c01f18ba 0xec46646ad8cca 0x270c31485908d77 0xfac16f834d0dca) (w 0xec4908627007e 0x164635d801f06c2 0x19fc5e8888d0fc9 0x31cc16f834d0dce)))) (q (q (q (w 0xd043138a53007e 0xfac24484650b2e 0xdb41b8803b1242 0x1aec00f837306c2) (w 0xee01d8a190b22 0x3dd22c8c33b0911 0xd042c846bb8232 0x19944e74591803e)) (q (w 0xdc400f46c1988a 0x1b9c3978d2a8daf 0x48c466847f14f6 0xd841f5837308ca) (w 0x1f8c4f28907003e 0x2b941b984648e3f 0x31cc073836107d6 0x1d4e00f89e5119a))) (q (q (w 0xdcc1b6859715fd 0x19fc3a98187071a 0x31cc07383190db6 0xfc16f86d70b22) (w 0x23341b083eb0c4e 0x1b023a9c01f13ca 0xdb4148859709d6 0xd8401d827d071a)) (q (w 0x279436b8591003e 0x165e3138a590e3e 0x199436584eb1bdd 0x296438f803b04fa) (w 0x36c18c86db0e4a 0x1d4c2cb81b70fca 0xfac313803f05be 0x233435681f906c2)))))) (q (q (q (q (q (w 0x165e314801f13ca 0xec00f8ded0581 0x39ea360c5971432 0xec13e801f06c2) (w 0x208236bc5971432 0x1c7e2cb86618cc2 0x48c1a88af109e9 0x155c2848d271dca)) (q (w 0x1a041638a1f0cbe 0x15a43ac872f0eb6 0x17046e98ad90aee 0x27ec0fc8a190076) (w 0x1b0450786d70a7a 0x7c2cb83730e3e 0x2d546cb85b28e3f 0x29ac30f8b0d14ae))) (q (q (w 0x15a43ad86c90e3e 0x8bc56c8ed10aee 0xec2e08dd3058e 0x27ec50781f91432) (w 0x155c29e801f0b2e 0xee36086d714b2 0x28622cbc0f10b21 0x1964217842b1396)) (q (w 0x297c04289f48857 0x11432f8a19159e 0x7c1b083730076 0x10ac2d7854b030e) (w 0x349c50c46c18cb2 0x16bc2a586c10daf 0x62a360c6591d4e 0x1c2c7af8cb1010a)))) (q (q (q (w 0xd841b9803b008a 0x297c50c418b803e 0x62e32c818b0816 0x1ab416f86e11729) (w 0x23341f58c4519de 0x3c41b0840b0c52 0x11fc42946e1803e 0x2334483846518e6)) (q (w 0xfc3708f5f010a 0xfd40c580f10c4e 0x11400f83730d82 0x8dc21581870076) (w 0x1b5c0f28ede8317 0x10ae00f836d06e2 0x152c11485eb1431 0xdc414785b11992))) (q (q (w 0xec022865906da 0x2b3c4fa46c1803e 0xd841b9842b0cbe 0x62c5298237030e) (w 0x10ae00f83890d82 0xfac232879b18e5 0x7043f2842b01e2 0x1b0411b818b14a6)) (q (w 0x7c1b083730712 0xe341b885968317 0x28621c4c01f0316 0xe341c48edf1a66) (w 0xdc401d80450316 0x62e00f836106da 0x16bc1c4c605007d 0x3b9438581231b22))))) (q (q (q (q (w 0x7c4fd83610cbe 0x10ae3088a190b82 0x11cc5aa896f0f6d 0x29ac4e4842b0ba6) (w 0x198404e8a190b82 0x32c46998ed1071a 0x30c41b083731432 0x1141b8818b1392)) (q (w 0x27600f836d0076 0x2146228b9519dd 0x19fc5db86ad18e6 0xd3437286e70e22) (w 0x61c078828f046e 0x62c4e48c3118ba 0xdb401d804506e2 0xfc16f801f0c52))) (q (q (w 0x10ea215c09d0c4e 0x311467783190e1e 0x1f940e1808501b6 0x19541fa8651178a) (w 0x8a41a28c110b6a 0xb7c21581ef051a 0x30c462e80f106e6 0x62c4e48f1506da)) (q (w 0x152c01d804506e2 0x274313803f003e 0x7c078836107d6 0x7c07888cd013a) (w 0x1aec5e841c3813a 0xfac2328c730fca 0xdcc52981c1119a 0x1f92114c01f06c2)))) (q (q (q (w 0xd1600f8c731a6a 0x189c01f82290385 0x27246188c5d1e2a 0x3c41b683710316) (w 0xec022801f013a 0xaec1598488813b 0xec022809d0317 0x27600f836d06e2)) (q (w 0xdc401d818b0089 0x28e20c5c01f06da 0x91411e80a905f6 0x180c2ff85510032) (w 0x15b42d1828b17ae 0x1d5c3b58a25194e 0x27a44f586e50dc6 0x7bc2db821114f6))) (q (q (w 0x283c4b5853f05be 0x222c2f58cab040a 0x27400f83611432 0xb0401d80450316) (w 0x3fc08c88208387 0x329c2d186370453 0xd841b987570ed6 0xa2e29f809d003e)) (q (w 0x155431882fb0f31 0x17fc0e5823d093a 0x1b943c6834d0c06 0x3b92145c53f0516) (w 0xfd427784770a0a 0x1dbc3c885a10c06 0x70c08a828b10be 0x8444b582df0a7e))))))) (q (q (q (w 0x283c0f786590b6e 0x222c2f58cab040a 0x27400f83611432 0xb0401d80450316) (w 0x11a403c84148387 0x3b944fa8c070a06 0x32d408a81230232 0xfc2f784310cb2)) (q (w 0xb0444585eb0386 0xec022818b1432 0xdcc3308361013a 0xa451b428b803e) (w 0x91411e890b0552 0xc5c1a88bd7065a 0x1a4c36e86810ed6 0x11dc26287270e46))) (q (q (w 0x73416982d50c1e 0x320c67b80db13d6 0xdec56681b90fca 0x61c108866512d6) (w 0x17bc2258d33071a 0x32540f786550b6e 0xb0444585eb1956 0xdc40c5836d06c2)) (w 0x28640e1803f013a 0xa2c00f803b008a 0x53 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1188999232510689289),(14,15975195640698585022471),(15,1572993),(19,3357676757270472687647),(20,1116980127419818039),(23,55616823422433217888854151),(26,954875282531164297),(27,9187568535829147361433),(29,1056815),(30,136905372663886),(31,1982578),(34,1425454),(38,112161730035853),(42,96768768565387),(43,8634067138824709456076),(48,72845344589573134576918664),(49,544755278406032920444406988938),(73,3394610777814538207258),(78,1925249),(79,1080966727054270608),(85,2028471242300489109506482273075206),(86,534854176828936409132123234440),(90,1058466322848080019),(91,98416425255046),(93,38689795660253736099774496),(94,120960977551507),(101,66196547657538609962229900),(102,534854175943384603354314457224),(107,70374851338265),(120,16712081601),(122,9150670557278186627245),(127,74962034730069009176444955),(133,7859263322892843270280),(136,72846451628441024945823924),(160,7084391984306607669281),(161,1058466873409249419),(171,981871590655615111),(172,91282533493061176227397679),(173,125903880405126),(178,3166841946426044148030950625025317933238427674),(179,716158662817660982),(180,121508115734677),(184,9150639005139001606187),(196,1558308699163549722),(197,1450113),(198,9150449837458353037343),(201,292764215704543257),(206,1612345848116297801),(216,842260552030011537),(225,1116963633805877303),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(246,224308023312483),(250,13208413748962376736809),(255,10846928735012546469894),(256,10847144907794660253702),(261,1044962122311188657),(262,126455112851590),(263,126455515504774),(266,1612345298024603689),(267,113809252556830),(268,277330306792439746886575341625),(273,1540294300586934294),(274,8486335536606225973407),(276,614088988508887495093166366747),(279,132506923434153),(281,75264635254997320633229446),(291,6368939089060275454118814315561000),(292,14905446625006609326090),(294,8671005639326553186472),(300,1058470170803527819),(301,8892389103253648261258),(302,1053956124741828779),(303,1053937981860438154),(304,1053944578930204810),(308,136349642924089),(311,8855274888140710928435),(313,614091105863399060789456642216),(315,1085496716772851885),(316,1085494517682487497),(317,66528037429280),(325,1116963630047748123),(337,7870367246532081557997139387482129),(341,544999883389018144),(342,2271877482961575959455378239143952),(352,16644374657),(366,1396148323769171987),(370,2312442300355490579888528234397714),(374,1085487371528036553),(375,133053390684339),(376,133052988022930),(378,279804675381591002585202180125),(380,1058448728716075162),(383,15385107005820423782420),(386,32040297801453765893636102),(404,4722659242686699274265),(409,4722776351119813894163),(414,9187577554574280925337),(418,8855229881832391819288),(427,1540294300586934342),(449,175926222913568),(451,1053944571010342955),(452,16443531378),(463,4464621020978478514208),(464,1121528809910419486),(467,6369256037377223101650376545656859),(479,12027736546106405347334),(481,8560329705973458714759),(482,235852157026383),(483,8892371099300566261929),(484,9187564037178396377293),(485,126458401448070),(486,9003096596441435095246),(494,316946805495342236874246979601),(496,59822521210098784730594229708680224808),(498,128108541304966),(500,105563317338135),(501,131953878638650),(503,564567458592767445992035500180),(504,36574249208860683188756511),(505,9187564034978701901982),(508,103375185313602399072010312),(510,247615513981987629636415406086),(513,136355617005785),(515,1026926829188128915),(525,1630361895557537869),(529,75264524628591471295561904),(530,1090000314990583947),(531,32947139713123221101887532),(535,132505983885488),(537,133056813555917),(544,16644882547),(546,8892371099300633370793),(562,131951865372700),(563,1026937277300465809),(567,15436464295),(570,1504313883556110415),(574,21269980674613375845249318368754286626),(576,1058466873409265803),(578,1427412408315198748150302209586455565071335458),(579,34760011924706099892297750),(580,1080962878159519873),(592,123615100291544634567647238),(600,8043618172539943247899),(603,8892398117600668303566),(604,66499000725603519040667782),(619,11437526291493953937430),(623,8670996655769617293516),(625,136355079987412),(628,7140235163120614554705016107163718),(629,8670987648569691291822),(630,12322843926036474355739),(633,12618090917005437296662),(635,7084252335878412132379),(636,8412701698093558784147),(652,117581244339748101895807014),(654,1026942225773822109),(661,7505387883296789250697935456788507),(663,1117005970171084857),(666,66526628151328),(672,194620672491619),(673,194621209395299),(674,16242262243),(676,15705358563),(677,2040035),(678,8892375605650315149510),(688,102810579066934),(696,1049465718582927530),(701,13892722734),(703,4722848424660730249295),(705,64473683330876377718920003313610309666),(707,7627077366491404415415201427030088),(708,13282196222757367775272),(709,13282196226605859799080),(710,316949224232465717916732882976),(712,1121528261027135617),(717,1117020816129196200),(734,1914089222441812010),(735,1639371844329504812),(738,235850747658262),(739,1414190210337841178),(740,576490991020924954),(742,1121528812594897041),(743,1080994218401956012),(745,8892389114799460065487),(752,9187559511584643620993),(753,7084031659497677381658),(754,136352327991353),(760,9003096604688376357040),(765,104576326593708772664172570),(771,8966135553749245378714),(780,1675403390463148084),(781,1675405039931916340),(782,508942495779250208),(785,576524531696025650),(786,1117025764334338260),(802,199018785882147),(805,8043483057952845250653),(806,1085497266461343889),(809,4722852930459380867114),(814,3473536),(815,136351925149754),(817,66524816015392),(819,1441214007527989280),(820,83567246057496),(821,14351864145614343323654),(822,9187559511585784594561),(823,14499438098204019736582),(824,14315123789751604543522),(825,14315123807345938333762),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1896072624640409638),(830,58336906516566133531943047),(831,3514655),(832,3547451),(833,227053110968362),(834,14499591230488700059682),(835,9777071615334374522886),(836,2203913),(837,15975456864322057404433),(838,12618554818005236908102),(839,3350797),(840,3514641),(841,3547409),(842,3186967),(843,1540297599927050262),(844,3514649),(847,3514653),(848,3383583),(851,1094503916765708352),(852,720663361889706131),(853,1504264404861575242),(854,131956831428710),(855,14794739135668052885538),(856,14499591248083033849922),(857,3539072),(858,3187043),(859,842261101920067731),(862,8634112174270018347072),(863,38688024520596339288227872),(865,106113476460577),(866,70371898638374),(868,3547439),(869,188021186420761),(870,12323479010009252757583),(871,4169378517665150402577),(872,3187015),(873,3383607),(878,3547447),(879,13577348635934461386769),(884,13208332681418425950255),(885,80273610948675),(888,4722659243236857790496),(890,3547457),(891,247616118703174372530829410332),(892,475417337985142373782020735040),(893,3506368),(894,3318109),(895,14942313105852063088706),(896,80273610948709),(897,15052993570294320398402),(898,711649014735487006),(900,62476312249936261170533370821792563266),(901,14631444683),(902,11437499272096353927190),(904,3481935),(905,3514703),(906,8892389113700082729166),(908,73450914353572713774268550),(909,886401642377635721902182293551),(910,1121528814205984976),(912,3449175),(914,3514711),(916,7969714099905478328455),(917,1085494517749383337),(918,576509136116850705),(919,3514715),(920,5903674260600472551478),(922,1085496717980950733),(924,1035908187906162790),(926,8892389103802531561616),(929,132506923507913),(930,1080959577744744497),(931,1080944184179867760),(933,702641815480746012),(936,108505815185859775874834502),(938,36574175471417938279972902),(939,3481959),(944,1116972981198831736),(947,986391134678106271),(948,133055068405939),(949,3481963),(950,1585329197415661585),(953,70730646931633742852776140),(956,1053922586415644778),(958,1089992070801293514),(959,70372703944730),(960,1639371844329545772),(961,8892375604000712237256),(963,3383667),(964,32070870900790555338855853340412297238),(965,1585329197147611168),(975,113810124980270),(976,68916815309192502525001821),(977,134704738697353),(978,1558295503815794717),(979,122105197422654854925770786),(980,986403780672577695),(981,1026919683100868776),(982,8120926288),(983,1058466323049701515),(984,3408000),(985,3440768),(986,8892393599154747941024),(987,1117025764669874381),(988,8633918497494601515146),(992,1053958323832209555),(993,102816485294234),(1005,7505387888134042091692389652979739),(1009,2039922),(1011,777520040665255826518918438959),(1015,544759810697080185555228483626),(1018,86321863598104),(1019,810742502202212376),(1023,4722848418062922276934),(1027,4722659247634904252433),(1028,98967590600758),(1039,122115158912187275493933138),(1042,1035948324778795213),(1043,5756041755717075517473),(1055,11585348008035242885159),(1057,11745353782),(1058,98417969029258),(1060,48362899538327224908726326),(1062,837749804301860922),(1064,864771402066083904),(1067,927821796849270862),(1069,981883686357368922),(1071,130872714015390714592428087),(1073,68915413320611903751454753),(1075,1085496717980852429),(1077,1085496717980688559),(1078,1892466),(1079,277330306866150144393750085666),(1081,85772108693537),(1082,87418758373430),(1083,8633913992795529773222),(1086,120411087610010),(1087,542281213413427157804422217866),(1089,842260551895662646),(1090,8670987648019868237962),(1091,770202957992124550),(1092,869291496448458905),(1093,8634125667475641458857),(1094,106114214731921),(1105,9150296677684942733342),(1116,14315123812294747291714),(1132,3724485806282146613739749078218450471494213666),(1140,106394622792091010771681312),(1147,581898014901168852115137839238),(1150,1035926881885814886),(1155,131956026122330),(1156,131951596797975),(1161,1585333595194130464),(1164,106692020637066612120674326),(1166,871575679870109450539054596128),(1169,1639370194860736556),(1170,864786795631353905),(1171,1693419988130340967),(1172,196819561537571),(1173,871582330290318933102212874319),(1174,2629919),(1175,8154433759264942268552),(1176,70373106647072),(1177,4722659243235851100186),(1178,1117024659184681049),(1179,3449209),(1180,299615645461891771489036132384),(1181,3383599),(1182,544999332760715296),(1183,74962256289177175332093982),(1184,1585315452715278367),(1185,8892371093803075444872),(1186,8486484160886587252763),(1187,2892063),(1188,3383424),(1189,576509135513116703),(1190,576527280542253112),(1191,15502876726),(1192,70374650413088),(1193,316949223900487379383126261798),(1194,1080990364070625361),(1195,1080950781651853342),(1196,864778549428076608),(1197,594245071879327059109264850984),(1198,4722884455657577693222),(1199,576527279736946744),(1200,544999334170386520),(1201,1058466873409683663),(1202,1026940026280878283),(1203,576522881690370096),(1204,3547423),(1205,15704531050),(1206,11142297321521979711530),(1208,11806425149669892284448),(1209,1080983767806247005),(1210,3506304),(1211,576491542320398358),(1212,2351232),(1214,1585329197147168785),(1215,1288079525166710815),(1216,1288079525569585183),(1217,1360145915297792047),(1218,70376865005600),(1219,106394622747046217196896288),(1220,1504251209178538007),(1221,124523824041323385426673696),(1222,1094477525801844870),(1223,11437526296992653131814),(1224,1771099123350495289370),(1225,157233854013465),(1226,132506923630800),(1227,132506923581642),(1228,70374918848544),(1229,10536615994),(1230,869296444452053046),(1231,1085496716370075823),(1232,86871955210270),(1233,3514721),(1234,2892097),(1235,73148646144809542489735194),(1236,104580717454789895864631322),(1237,2951834876849242365994),(1238,3449143),(1239,707150362641645626),(1240,1562812296576032794),(1241,3416379),(1242,2580767),(1243,91282754872004460325232678),(1244,576493190044180509),(1245,6862904954082770862138),(1246,120410416455834),(1247,8634058098081557733406),(1248,5903674258397220945966),(1249,3481903),(1250,1292563332980850710),(1251,16926990787607296603275286),(1252,1876188),(1254,123623216890462264229093386),(1256,16926990841650492131721238),(1257,86871821705350),(1258,80273610948662),(1259,576517380843634735),(1260,886434588447054839993682411584),(1261,125359158419656),(1262,16643727414),(1263,38689869388676635490983958),(1264,842260551895662682),(1265,1058448728581857446),(1267,4243016879570600378390),(1269,2176963526167573512214),(1270,3383631),(1271,2892111),(1272,3416411),(1273,1116971880478679073),(1274,136350046101534),(1275,2744607),(1276,132506923425997),(1278,66196141802131443239092246),(1279,1035947768780996691),(1280,599233709661055637859586695218),(1281,1837523629521862722),(1282,13208413754460270542886),(1283,886437609507225274054932217886),(1284,3506241),(1285,8633787858466026315806),(1286,599233709660938560761948946462),(1287,136354877939814),(1288,66526359715872),(1289,9150670557827942449320),(1290,8486340030308973068315),(1291,70370891915286),(1292,16644964481),(1293,132505715417264),(1294,2028448958170856148560897942634506),(1296,1020135437826175646525613670425),(1297,96718788228417968880746513),(1298,3449203),(1299,1035924683063902376),(1300,132502963200105),(1301,986375740105891990),(1302,8634062630277010899082),(1303,11806492703664302710813),(1304,1035947767102824487),(1305,105563720646689),(1306,1056822),(1307,2028404386284037923462673126735878),(1309,2170465435547780508135207559380998),(1310,128108541042822),(1311,932347388117860368),(1312,837712415536955408),(1313,3416435),(1314,1360145915297783846),(1315,8412584595155854942355),(1316,9150639008432972570679),(1317,4722659243236857823264),(1320,4464621008333423632416),(1321,869295894964723857),(1322,990912328639144095),(1323,1085492868750647503),(1324,16242229475),(1325,129207784136843),(1326,129207784259693),(1327,8892393606303452627088),(1328,15772434571),(1329,792356587177400470944654688288),(1330,130306826453146),(1331,132506923581610),(1332,4722848418613416312911),(1333,134156593750236),(1334,864777997994369054),(1335,13651108582383788974135),(1336,1026941125658230984),(1337,8634062628074900676755),(1338,916185044975410292786373419106),(1339,990912328639144083),(1340,15839494325),(1341,1414193508872806426),(1343,1747458235386396716),(1344,3416427),(1345,4300385880692834866341770484220049),(1346,1585329197147226129),(1347,238048227246122),(1348,1085497268072161425),(1349,12987377073200765804561),(1350,12765628834750780792858),(1351,1630433364417462346),(1352,132498466873425),(1353,132506722107441),(1354,1612416766616289350),(1355,2028466290842674116885172300431366),(1356,1058466323049865370),(1357,1040428282691272873),(1358,1504264403250577431),(1359,1080969473349263407),(1360,86871619592215),(1361,3449191),(1362,1085496718316085297),(1363,9150670557827942711496),(1364,1540287703315791951),(1365,132506990543021),(1366,8634112159971199967296),(1368,106115020226720),(1369,15839469781),(1370,990912329109119178),(1371,4362534944),(1372,129207314784410),(1373,1058466322915647686),(1374,4722776358817938792477),(1375,128654538801323),(1376,120410617782426),(1377,10604445719),(1378,576496490189815840),(1379,70374918914080),(1380,596758433233301074223644999712),(1381,931043344366741608341088960596),(1384,4722911482202137485337),(1387,8670992143371883397274),(1390,4722762843622016811030),(1391,132502963167313),(1392,1053969871657287846),(1393,4722762843619466666010),(1394,10551803340134145040406),(1395,129207784661197),(1397,576478346570055702),(1398,576496489652805649),(1399,132506990485703),(1401,1657386792527921231),(1402,1585333594590093344),(1403,869295894494912657),(1404,70374650331158),(1405,1288079523354763293),(1406,69823878784447326914666650),(1407,86871888756769),(1408,576517383058481174),(1409,87421510402081),(1410,70372704010266),(1411,576493191252230170),(1413,576527276448301081),(1414,1085492868750647441),(1415,114363102478471),(1416,1026941125658214554),(1417,1049444827861950624),(1418,1085481872358973600),(1421,8966171582545995710611),(1422,1288059732145463322),(1423,13208413754460270772294),(1424,132506990739537),(1425,70373106712608),(1426,12765561280205473407007),(1427,1396146674501828639),(1428,175926222979097),(1429,9150675064176684794068),(1430,3408064),(1431,1116998273186873401),(1432,1089973925906169995),(1433,238047489024042),(1434,133606502260949),(1435,9150521906047507890285),(1436,8707921672962785788108),(1437,7084261323835139424286),(1438,576511335945879578),(1439,188021991727129),(1440,792729753094414482),(1442,810742502202146832),(1443,986376289995956359),(1444,8855419042361449373723),(1445,134704872964250),(1446,72846414545774203305271335),(1447,576524531696156754),(1449,1020120928945452853645913292880),(1450,941365585442832528),(1451,1099010266179010764),(1452,75264487762133718606119112),(1453,120960977551387),(1454,120960976511003),(1455,9187541523578440220872),(1456,1117025214175510701),(1457,1288114709270364191),(1458,4722884429266077171738),(1459,16241811602),(1460,576510785451728925),(1461,16617053865335653605926899684877680650),(1462,901329760518984575619112189995),(1463,121510666248348),(1464,500915750973232424705161973518060919259202),(1465,203425893269605),(1466,1094495119531794579),(1467,1085495067505336465),(1468,183623744045063),(1469,11806492703663765823505),(1470,1117025764334338265),(1471,62128581705807),(1472,125359158263965),(1473,8670987639222433071242),(1474,11142342363015744405542),(1475,35737819152409),(1476,1089973925570625682),(1477,1058470171944542378),(1478,33853944681719847509622818),(1479,16644776141),(1480,123616834470152191827386402),(1481,1504261105521393743),(1482,183625354707023),(1483,2089335797133173826439968242941962),(1484,103375480420976831448604742),(1485,93696068076206599713513494),(1486,13318999609771288756258),(1487,1504253408134668358),(1488,183623744012305),(1489,1630361895557636173),(1490,1085494515534741673),(1491,132506922590289),(1492,120960977158219),(1493,73148646149313139567640714),(1494,73148646153823889913397452),(1495,12323415953562860650575),(1496,134156593627341),(1497,9187564045425471750222),(1498,1085473625417654417),(1499,157233854021663),(1500,130869503854043089011417105),(1501,183626025984079),(1502,13355924648406880313355),(1503,1414189110826254383),(1504,91277847448039477437923375),(1505,106115221422129),(1506,1121521666105114777),(1507,1121502421899804825),(1508,12618090917005437370447),(1509,4722884453457749278799),(1510,73148646198845036336513074),(1511,8892393620597372199057),(1513,130306826453197),(1515,199027308986435),(1516,576519580135317530),(1517,8634062628076712738963),(1518,52174227238944232049366363492227039238),(1519,120410080764061),(1520,1085496718115152076),(1522,8855274904080005603375),(1523,13651113095329869160503),(1524,1089992070801252557),(1525,1094477525197996179),(1526,1121523865061097589),(1527,129206173646957),(1528,120958292951208),(1529,576487143736950822),(1530,11437499272096421175334),(1531,1414224298956513335),(1532,792727003308638254),(1533,1121530463204606041),(1535,13355929156955920621615),(1536,120410080534685),(1537,133055605334155),(1538,1089991519904153746),(1539,8966144560948097646746),(1540,9187505471138766872729),(1541,8634058074443668545626),(1542,916146359274931756155043266610),(1543,1121528814205796553),(1545,7464520993120554812133553014702110),(1546,1540279456575709215),(1547,8670951592277029036049),(1548,8855274911783164182555),(1549,62871226962395530910769183),(1550,183626025787466),(1551,183625354698826),(1552,12323506031606211936330),(1553,576519580135342127),(1555,1630414672786972714),(1556,8412584591307564245127),(1557,68915892971992665942253714),(1558,837768498281513018),(1559,986376289995923603),(1560,8412526042313250930856),(1561,810742502202261534),(1562,864790096045736000),(1563,864787346394071104),(1564,99517547667602),(1565,7084391984856363483200),(1566,916146359718113004726369271838),(1567,101716571013289),(1568,16376365229),(1569,1117025214175502509),(1570,131955220938833),(1571,837755298839748666),(1572,132506923630768),(1574,96217938935824),(1575,74959857892675524724531248),(1576,62871263855890825760309384),(1577,12618608887591930101842),(1578,1053968764360220726),(1579,71032730812578761746538634),(1580,1058470170803527855),(1581,9150684072475383972018),(1582,1121502421899878560),(1583,788216806007513118),(1584,8892141388779454971934),(1585,369333656042602527),(1586,8892357563211104788655),(1587,7302553858654636807934968194523208),(1588,1585329197416046624),(1589,75263159357832243644145800),(1590,1053944579802652841),(1591,8892141388778314014750),(1592,132506923532469),(1593,131951999590430),(1594,576519582283071567),(1595,3800389610588757950511),(1596,1117019159478525991),(1597,916148777717380262761379512370),(1598,1035914785915191329),(1599,8080367529002048684054),(1600,183625354698769),(1601,16644243545),(1602,711652312129151006),(1603,113259898937422),(1604,128653061865561),(1606,134156593750109),(1607,8892199937224012447774),(1608,9187347845151808798750),(1609,127004197142558),(1610,70730536080009972552138919),(1611,1085473625149415478),(1612,869293696008462390),(1613,65288783476248604570755208),(1614,414375150545666077),(1615,837756402579759239),(1616,72541969292404120854396960),(1618,1085495067438088337),(1619,13208386729564038815782),(1621,8744810635517526139046),(1622,130305752514731),(1623,13208337187767436369967),(1624,132506923434160),(1625,981899631557959818),(1626,16175112368),(1627,864776894657339417),(1628,869289297358077982),(1629,8892389113697733558444),(1630,1062978719843836079),(1631,1116991675178483832),(1633,13355924648408021327914),(1634,869296994207989818),(1635,927828395059970182),(1636,124806650757288),(1637,576510784042172447),(1638,7121271961655010533406),(1639,1117014218320576540),(1641,1504264403250888721),(1642,8855148803289835233310),(1643,1040437628540108969),(1644,8080516174183870578843),(1645,1035941174596657182),(1646,8671010152272834715817),(1647,11437499272096421175318),(1648,70374046384198),(1649,1053941280395296874),(1650,1026919682631098536),(1651,927840490828922958),(1652,1035941169227751463),(1653,1396146674501730335),(1654,508957340729950240),(1655,131955220815950),(1656,1080950779504238625),(1657,87421711753363),(1658,1819518574713471015),(1660,132506923212893),(1661,886440030384621480391785889822),(1662,1540347077950373967),(1663,544971292731113504),(1664,916148777717380262760439873586),(1665,1085496716772778129),(1666,2892057),(1667,1058470171944280203),(1668,123617129618052973334986786),(1669,720663362091032723),(1670,1094495670428459155),(1671,1058466873409659027),(1672,1058466322915647623),(1673,117570471193471488694116358),(1674,4362534943),(1677,117570471175457090184601610),(1678,1085496718316142761),(1679,133055605498061),(1680,18777373889420711876228171802628988962),(1681,4362469408),(1682,11878801440),(1684,1049465168827113642),(1685,1558295504352665629),(1686,112443752355270242096021554),(1687,9187577559522083152025),(1688,576523978181894170),(1689,1085469777194246313),(1690,869291496448450713),(1691,70370891915290),(1692,576510785451458589),(1693,9187577545777181294761),(1694,891425031574052344718489354278),(1695,1085495067438227601),(1696,11437526291494759424041),(1697,1085494517682217105),(1698,576496489585704977),(1699,986391134543929499),(1700,503637843795665278203456558679590902759458),(1701,549957784193497929607120731413282958934050),(1702,4722830386070548766731),(1703,235851150409750),(1704,1085494517279621265),(1705,544997684231667760),(1706,576519582752784426),(1707,4722884455657577725994),(1708,1116978473857392668),(1709,96718529974000387191210001),(1710,62126769430560),(1711,22951780374),(1712,96718788228417418722279441),(1713,2066283061724913590298),(1714,13208332681419029930031),(1715,960671696029278924051612762146),(1716,136905372786861),(1718,136355548889177),(1720,65894057930196373654405152),(1722,85771571175457),(1723,564566551271195428713596698780),(1724,1540340481685938264),(1725,864785697730699328),(1726,38689869460746877066993711),(1727,2028471244113508813980457727442973),(1728,1116971876787626000),(1729,96723215802819613362085920),(1730,9150296699674168655902),(1731,1085481872895901865),(1732,1062978719373934731),(1733,1085496718316085393),(1734,34155548960842945191600160),(1735,15052993575241854238749),(1737,1693423836756484184),(1738,1585337445699518496),(1740,9150427321111833264248),(1741,15369371760),(1742,981886976972283931),(1743,227056064004175),(1744,1693419987324641335),(1745,8154420235271450837128),(1746,1612345298024783910),(1747,1121528812326477993),(1748,9150395803062139101241),(1749,1012665177679264895597375979554),(1750,810742502202245148),(1751,102265856958522),(1752,4362469405),(1753,1080962878159519856),(1754,136355146186841),(1755,13651108582384392953911),(1756,122407096840672632358789126),(1757,990912328102002771),(1758,284756435243629658348332335110),(1759,105563720744993),(1760,981890282352779328),(1761,856757874586225719177231212575),(1762,7084391984856363483169),(1763,1026919682966642856),(1764,72846451628441025751138484),(1765,837755296490463263),(1766,108203104088588605979025455),(1767,1053948423730757738),(1768,108203325476538536891441199),(1769,15235293352),(1770,132506386440369),(1771,8855364976073895190575),(1773,8855491099955487432747),(1774,1288061931101593622),(1775,129207985717422),(1776,8670956114573656211590),(1777,1058470170803470504),(1778,1080969473886650401),(1779,105563317084191),(1781,86871888822305),(1782,1085496718316282025),(1783,1080990368231456839),(1784,1117005967486820430),(1785,62128313196576),(1786,1116994972370542650),(1787,871584748658467005222938705952),(1788,6641602578040793268257),(1789,869293696008462448),(1790,9187514482735061278822),(1791,788222854126764065),(1792,126454038577241),(1793,927827295346475041),(1794,1080949682677350433),(1795,614090803521155593102628077624),(1796,71032730817082911062605962),(1797,2596448045215476163395106697134112),(1799,544997684231733304),(1800,981886983817895994),(1801,8043618171432042995739),(1802,70729060313450381449445510),(1803,8670987639219748421766),(1804,131951596798041),(1805,1080949682140225564),(1806,102264782659642),(1807,85772108242972),(1808,12483674283),(1809,72543149938081229745881121),(1810,5030631862443092946351995080081464),(1811,11275575354),(1812,183623744045073),(1813,995415927058317345),(1814,981870490338172944),(1815,8080619765770251149339),(1816,837753103238774817),(1817,106394327428013047157358624),(1818,129758144356491),(1819,70730240842023453326450794),(1821,103371644061172647422713878),(1822,576522881623253009),(1823,8486484144393913065499),(1825,8855473062466562695215),(1827,1414162721943052317),(1828,172634801659954),(1829,1116991675178483801),(1830,136351924822074),(1831,869290946692645017),(1832,1020120928945452853645913292879),(1833,1117012562409136157),(1834,981871590654828571),(1835,1116972981198831705),(1836,105563720712225),(1837,105563317993505),(1838,864787346394071073),(1839,864793393237540897),(1840,842260551761551505),(1841,109412029908202684592807978),(1842,68915413320603656676008073),(1843,86871888109601),(1844,927847086958428193),(1845,120410617389210),(1846,120407060594771),(1847,1035933478015516705),(1849,7084261373319203307553),(1850,7342742365850772844723108072390698),(1851,203417369329699),(1852,132506923581613),(1853,1085496717980680366),(1854,132505984000176),(1855,1035941176878358592),(1856,8892357580805170086086),(1857,9150449835255571824662),(1858,8855365002467409100888),(1859,226503757791264),(1861,105563586428961),(1862,125906967576609),(1863,71032804604059206840533146),(1864,292760366205886486),(1865,1035933471706832938),(1866,16175112400),(1868,93696215596106098189680687),(1869,8966171583096624423118),(1870,8412584594056007590023),(1871,1950129011758137376),(1872,15235244200),(1873,8855279415932480438384),(1874,2271889873847502041422045460684834),(1876,12618036862264231256095),(1877,579421832443497163427190292510),(1879,1053947873034772511),(1880,981890282486972449),(1881,927847086018904097),(1882,981890281547448353),(1883,1053921484755968033),(1884,1053947876525031457),(1885,8892195431967533416464),(1886,856720400726683807567648915482),(1887,1053947876122378273),(1888,8670987648019868377263),(1889,576517380843626538),(1890,9187347845150869159969),(1891,8633792379110902775914),(1892,1035907085978050593),(1893,1121502421832769696),(1894,1080983771161509969),(1895,8486290496760520163361),(1896,132506923376816),(1897,1080977170870444062),(1898,113260302065808),(1899,11806492730053185962031),(1900,58034896413577013934211105),(1901,576511335140155409),(1902,1116998271308333089),(1907,1116998271307816990),(1908,869280500258316316),(1909,11585266932798737309746),(1910,1080949679992610849),(1911,1117024661869035577),(1912,12618608857900418482255),(1913,1121502421430042769),(1914,1035907082286850064),(1915,9150666037728257966112),(1916,73450877460084016599351430),(1917,1932106368723574816),(1918,842269349062525062),(1919,1080990361922691111),(1920,1085494517749522601),(1921,8855148803290908991518),(1922,86865781112865),(1923,1121528814205796521),(1924,8855301933380122583070),(1925,869294244489199649),(1926,109118173252582246357516360),(1927,8080538682834816122944),(1928,34759974954640815620964378),(1929,38690090848684714022527008),(1931,12987084338676909056032),(1932,126454441230359),(1933,1288061931168718877),(1934,16174940333),(1935,1950129011758071840),(1938,589390329183402365470105525838591595659282),(1939,70370824765462),(1948,97315369525280),(1949,4722848400468722704410),(1950,869282149592932502),(1952,1360149213027319825),(1953,1080977173152145472),(1954,103371201222221288081719318),(1955,1589833896957722674),(1956,916148173254470455440685531186),(1957,576523980396781594),(1958,75264524664629065212895377),(1959,1080966170586767418),(1960,1932107468168167494),(1961,1504317179809054790),(1962,1558308699096301594),(1964,1085462078800461854),(1965,132503030800430),(1966,12550651937),(1967,121510666289355),(1968,166037933129766),(1969,10551803352778595885085),(1972,8855220860889174908960),(1973,47758178261503539774349342),(1974,8855301933380122443806),(1975,69520835334961875908943888),(1976,34155954793723862943391761),(1977,1878064270491967514),(1979,8043645190834743615543),(1980,1085496718316134569),(1981,1612345298024587271),(1983,8634112156672665083962),(1984,105557411487767),(1985,74962330125735402369933529),(1986,105563317338143),(1988,896261409514717215),(1989,9150301219222755262584),(1990,8633940996796946661425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e41de890b146d 0x91411e8c150992 0x183c1a88bd708ee 0xb4c4d98a810e42) (w 0x27ac4e386a30d4a 0xa44fa80e7163a 0x283c0e1803f0516 0x32ac0f78c95040a)) (q (w 0x17ac0c385b70caa 0x34cc108888b071a 0xec0228a190582 0x7c1b0836d06e2) (w 0xa604e896b0316 0x169c04283ff19dd 0x34b43c9866b048a 0x27ac66f81c9063e))) (q (q (w 0xd147bd848301b6 0x180c1c98b1d18e6 0x1dac33f89ad144a 0x1b9437386e30eae) (w 0x19b40c3862f14f6 0x1ab429f82df0316 0x25ac01d80450c52 0xdc42448627007e)) (q (w 0x2741b6802901e2 0x2a1c3c841c3803e 0x1e4c3388d2d047a 0x18bc0e481fd0cd6) (w 0x1ab429f82df0422 0x189c01f896b0c52 0x2741b683710912 0x11940e1811d023e)))) (q (q (q (w 0x7c1b9802901e2 0x19c47bd866a848b 0x1b740e5823d0eb6 0x844122831913ce) (w 0x18a4356853f05be 0x274313803f12d6 0xd1406d811d023e 0xdcc23281c30232)) (q (w 0xdc401480f10912 0x9160c5801f06da 0x34ea145c66511ad 0x29d408189db0996) (w 0x1b543b586991486 0xbf466f86d90db6 0x16442aa824505f6 0x1ab429f866d030e))) (q (q (w 0x189c01f896b0c52 0x241c08a809d03ca 0xd1406d828b0246 0xdcc23281c30232) (w 0xdc401480f10912 0xaa60c5801f06da 0x237c160cc451729 0x337c18f8245010a)) (q (w 0x1e443c686dd0e22 0x189c31486ad007e 0xec0228c730bc2 0x4641a280db0516) (w 0x12241b984650386 0xdb41b8802901e2 0xaa201dc18b003e 0xb7c01d85ff0c22))))) (q (q (q (q (w 0x25ac31486ad0a7e 0xa40788627007e 0xa651a801f013a 0xd8401480f107d5) (w 0xd84014865f003e 0x11647b8401f803e 0xee00f89788053 0x229204ec18f1041)) (q (w 0x4f4420809d0b92 0x62e00f8115028e 0x1d820e1c03b1639 0x2102122c07d0106) (w 0xaa6042828b82f6 0x7c0428a171081 0xc7e00f86b285fb 0x65c79c43458dba))) (q (q (w 0x24341478a47119e 0x210403e80830ec2 0x7c03b87dd010a 0x644084880087d7) (w 0x1b6c33f82a9030e 0x2dc05880e70632 0x210461f835b05a6 0x7bc03b87dd010a)) (q (w 0x20c3b0818b044e 0x6461f588a500fa 0x210404e80e705f9 0x32fc452808506ca) (w 0x9140c8818b0f86 0x62e1b38cbe813b 0x30ac3ee8aed119d 0x2fac14780690522)))) (q (q (q (w 0x1f0c03c884106b6 0x359a0c8c01f121a 0x346c4988b23053e 0x104438890b11b6) (w 0x10600f81970422 0x65c02089c502f5 0x1e4420835b05a6 0x1a43ee81ef114a)) (q (w 0x1060c88005041a 0x1060208361119d 0x7c48d8c7511f1 0x64600f8a1680d3) (w 0x2294420820d81ce 0x65c03787dc848b 0xd8442088cf048a 0xd6c020898d00fe))) (q (q (w 0x9160038b670083 0x16dc32d850908f9 0x242c46d83fb0b42 0x19743b588eb10e2) (w 0x245429f85ff0c22 0x1ecc5128041007e 0xaa600f82d3013a 0x246c1548a2d11f1)) (q (w 0x2741228761017e 0x31641fa8c1e848b 0x23ac4ba8713048a 0x10452c809d122a) (w 0xd6c0208b31003e 0x62e3e1818a8083 0x21040c681151a6d 0x32cc117418d803e)))))) (q (q (q (q (q (w 0x632122c99f1d42 0x9540c5418d86c2 0x313c76a8b668317 0xa4466e88cf06b6) (w 0x10454d82b50c56 0x7c12a809d0316 0x233c0cb89328317 0xa4404f8c29032f)) (q (w 0x21040448ed51682 0x13c08a809d121a 0x7c3ee82550316 0x27e03f8d988113) (w 0x1bc3b0813d0319 0x62c04f804f0112 0x33641228c568113 0x95404e804f057a))) (q (q (w 0x65a09ec0890316 0x3b545a082910576 0x274044813d0fba 0x27c4208255022a) (w 0x2cda044c01f0316 0x1a4329844b08b2 0x4f600f891b11f2 0x15141e3836319c9)) (q (w 0x4f4516848d0c5a 0xa2462782a7123e 0x27c48682370496 0x1d84044808511d6) (w 0x1cc3ee807900fe 0x1d9a09ec01f119e 0x1a20c5ca2d017e 0x27c09e818b08ae)))) (q (q (q (w 0x1d84044808511d6 0x1cc3ee807900fe 0x63c50b406986c2 0x22941af80e71042) (w 0x2edc452409f803e 0x27c4ba867f1dba 0x1a600f80691082 0x2cea04fcc031755)) (q (w 0x4f6773882d1e06 0x34da0c6c2310225 0xdbc6f54197803e 0xfa2122c1731bce) (w 0x1fb2154c0db0cd2 0x7c76b42fd8cd2 0xfae00f896686cb 0x91a20ac9d91195))) (q (q (w 0x91e10d82df063a 0x2102215c36b1c05 0xba401f4431990a 0x11962a3803e85d3) (w 0x151223ec98d007d 0x182c01f44898be6 0x1416304803e89df 0xdfa1c2c01f0709)) (q (w 0x17cc178437f803e 0x14ee00f853a85e3 0xfa29bc01f0a6d 0x7c32045458c3e) (w 0x164600f86428a8f 0x18fa2cbc01f0c79 0x17cc24745c9803e 0x124e2f98492891f))))) (q (q (q (q (w 0xfa24ac5f30929 0x183401f448d891a 0x177600f85dc8bc3 0x14e22edc01f0bb5) (w 0x7c2994539803e 0xbbe2f982ee8a67 0xe02175c2eb007d 0x7c2ef4381803e)) (q (w 0x18162f98a588bbf 0x2b1a304c01f15b9 0x7c4bb460b803e 0x183e00f8b0a8c1b) (w 0x189230fc01f1295 0x7c4a446258be6 0x18ae00f894c8c4f 0x1eca2c3c01f0b0d))) (q (q (w 0x7c3d8462d803e 0x18de00f89748c63 0x29a231cc01f0cb9 0x7c565463d803e) (w 0x190600f8b068c7f 0x2baa321cb35007d 0x17cc5d64655803e 0x197e2f9877c8cbb)) (q (w 0x2f2a330cb75007d 0x17cc5be4665803e 0x1a8e00f8a4a8cdb 0xfa356c01f12a1) (w 0x17cc59846b3980e 0x1b0600f87088d77 0x1d4236bc01f16f5 0x7c63a46d9803e)))) (q (q (q (w 0x1b8e00f895c8dc3 0x2662372c01f169d 0x7c58246e7803e 0x1c3e00f8ce08e13) (w 0x34e238fc01f1845 0x343401f4751803e 0x1d6600f8d568ea7 0x36123adc01f17e5)) (q (w 0x7c55e476f803e 0x1e3600f8d928efb 0x275a3c8c01f1445 0x7c3bf4799803e) (w 0x1e6e00f8d608eff 0x37da3d8c01f1af9 0x7c37847b3803e 0x35e00f80d68de3))) (q (q (w 0x34c23f2c01f12a5 0x7c7054853803e 0x220600f8e2490bb 0x201a466c01f12bd) (w 0x7c35f4807803e 0x241e00f89fc8d7f 0x1eda219c5f30865 0x7c76147b78be6)) (q (w 0x248674d803e921b 0x2cf2498c5f316cd 0x7c7554933803e 0x252e77c803e9293) (w 0x3c7a4a6c01f1e2d 0x7c7a54951803e 0x25762f98baa92a7 0x3c924afc01f1589))))))) (q (q (q (q (q (q (w 0x7c0ac4967803e 0x25ae62d803e82b3 0x2caa4b7c01f145d 0x7c5b249758be6) (w 0x25e600f8d8292ef 0x16324bdc01f13bd 0x7c151458d803e 0x263658d803e8547)) (q (w 0x35524ccc01f1601 0x7c32949c5803e 0x26e600f89b88ca7 0x2fa2212c5f30849) (w 0x17cc01b49c78be6 0x15fe00f857e806f 0x31fa4e5c01f1b29 0x7c79349cf803e))) (q (q (w 0x276600f8af893af 0x3a7a4efc5f31a01 0x17cc63d49e5803e 0x27a62f98bcc93cf) (w 0x347a4f5c01f1825 0x17cc5c449f58be6 0x27f62f98a0c93f7 0xfa311c01f0c45)) (q (w 0x7c71e46078c0e 0x283e2f98c04941b 0x35c250bc01f15c5 0x17cc4d34a19803e) (w 0x24ae00f892a934f 0x3daa50fc01f1ed1 0x7c79d4a23803e 0x28d600f8ad0945f)))) (q (q (q (w 0xf7251cc01f1995 0x7c53143dd803e 0x292e00f8d4c948f 0x3512194c01f0651) (w 0x7c5ec4a4d803e 0x1a9e353803e949f 0x32824c3c01f130d 0x7c05d4a59803e)) (q (w 0x298e00f8eda8177 0x2802534c01f1e25 0x2dca500c5f3003e 0x1c6401f4a758be6) (w 0x1a2e00f868a807f 0x1da238cc01f0f11 0x7c39647698be6 0x1e262f98f828e5b))) (q (q (w 0x1212199c01f0665 0x7c5b44485803e 0x261600f898494fb 0x1ffa362c01f0d89) (w 0x7c27447ff803e 0x236600f88d889d3 0x24723f7c01f0fdd 0x17cc04f401f803e)) (q (w 0x17ce4928f60813f 0x3a2a48ecd810f91 0x39d44604925826a 0x394c4104a87918e) (w 0x2af66e08a8c955f 0x18c2562c08508e5 0x68467f4ac793e2 0x115c1488c9c9597))))) (q (q (q (q (w 0x18e429f85bc959b 0x2b3e26988f88b7b 0x2b4645a86e31165 0xc7c34082db177d) (w 0x2b562bc8ca695a7 0x22d44598dcd111d 0x2b6e22e8d2095b3 0x27a256ec5090c15)) (q (w 0x2242571c89105be 0x38443054ae99b9a 0x231c57488c895d7 0x22dc6f988aa95d3) (w 0xc9416f860c95db 0x2bc646587fd1142 0x2be640d818f1075 0x18aa580c2df145d))) (q (q (w 0x254a582c96b0c22 0xd844484b078246 0x35744504b09834a 0x2c5e0d28ab69617) (w 0x2c6644a8df31141 0x326411a807708dd 0x29e4314864f1012 0xfb43d185cf0c4a)) (q (w 0x226c5ab84af075e 0x1f144e384df06e2 0x17446f98a85112a 0x143c44b85091136) (w 0x17ba1f6c4cb1016 0x315402282bb0ae2 0x32b42d285a1070e 0x11be2db889f07ea)))) (q (q (q (w 0x1dac2378ab50cbd 0x3c433683610c72 0xfb445080f10806 0x202c28788970a12) (w 0xfb6265853b0896 0x11be02b84a50cb9 0x165c1e885f50985 0x17bc33c85771b1e)) (q (w 0x16942d0829104ca 0x129453883f50706 0x189c3ce844b074a 0x18e43b586370e4a) (w 0x132c3318331066a 0x16841058c54895f 0x138c1fa83e31436 0x1dac257865f075e))) (q (q (w 0x122418f86390dea 0x19b420185b7113e 0x211c44c88a5171e 0x225c284889b1126) (w 0x132c29d880b0a1e 0x2a3a105c3ed1122 0xfd43148c0f18aa 0x271c44d865f075e)) (q (w 0x18a462a43e3913e 0x29c42db83f50b42 0xf8c1d284a51566 0x137c44f86390ed6) (w 0x319a1f1c89b138e 0x2a8c38e889d18aa 0x2264237862d0866 0x100e44a862f1142)))))) (q (q (q (q (q (w 0x100a219c3c917c1 0x225422886ff0ec6 0x144c449889907c6 0x228410584330a22) (w 0x225c265853b0896 0x226c284880b0a1e 0x16842eb8d228417 0x18a432f8c5507ea)) (q (w 0x174444d8b59074a 0x18e43b5889f138e 0xcc456d8d2287c7 0x137c1f188a5073e) (w 0x82c3c58895138e 0x226429d83ed1122 0x132c44d8893108e 0x143c44b85110a12))) (q (q (w 0x189c39f420b9016 0x2752105c20b07c7 0x1f140368c2f00ce 0x67c0d188290fd2) (w 0x82c1f6c187031e 0x82e405850f112e 0x202c26583ed0c15 0x2c2444743ed8416)) (q (w 0xfb444b8b070c16 0x82e40584cb0416 0x88c1f6c7210c59 0x10ce1b4820a8807) (w 0x19ac257c12b02f1 0x284430583d11172 0x19fc20180df01ca 0x370c44b40df8c6e)))) (q (q (q (w 0x182c392872f0a3e 0x82c26585090c6e 0xdcc44844e39052 0xe0a2fac20b0b9f) (w 0x189c37688a10bb2 0x19b656d83828c9f 0x4b42fb87db112d 0x1c7611e877f069a)) (q (w 0x14541e884e70d19 0x1abc33c87370e06 0x2284535889f0e3a 0xcd430886130cda) (w 0x22642c885970662 0x82c0ae8893108e 0x1e7437688a5111e 0x18b451286370e4a))) (q (q (w 0x18e43b5831f0d02 0x132c4a0860b0842 0x20a40cd86270e7e 0x193c54983828c27) (w 0x250422586130aee 0x1bb439f85f50336 0x10cc41484cb0c4e 0xdcc40544e389c6)) (q (w 0x6ac0cf88910beb 0xdb464c46138fd2 0x1c761b8899d14a6 0x184c38e81a30f89) (w 0x694448818f1052 0x202c0d685ce8e3b 0x19c39847378e3a 0x173a0b3c06d02ce))))) (q (q (q (q (w 0x1cdc3e281671e0a 0x61c309871d1016 0x173e1ba880882cf 0x2752309c73f0a65) (w 0xd3238ec06700da 0x134c305473181fe 0x1e8e3ab86388e6f 0x2d823edc44b0f59)) (q (w 0x1f8c13a894190da 0x1b9c2258c0e933b 0x172c0f4850913b6 0x11c62388bce938f) (w 0x164c2388e8b138d 0x147c2e581e913b6 0xc2c2ff447186e2 0x22d47bf8ca7156e))) (q (q (w 0x289455188b3114e 0x4546dd430b8c5a 0x180616f88530c02 0x10a43008e8b0615) (w 0x18441bb8f1d0b9a 0x15dc1b8862d144a 0x1814533859316be 0xd9c2e58d6904e2)) (q (w 0x31040f48621133a 0x172c13a85eb08e2 0x20345978b168617 0x3a644874429914e) (w 0xd3438f81711192 0x1b74340842905be 0x310c73d8045063e 0xddc1b383710c0a)))) (q (q (q (w 0xdfa238c99d0616 0x1140b883270fce 0x1a041a686dd0dea 0x9d442f459385be) (w 0x3fa2e6c99d063e 0x17341938d590232 0x214c340834d0b26 0xc2c1bb8367063e)) (q (w 0x11207fc99d05be 0x3fc464871f0ae2 0x17ac138837105be 0x267413a85cb08e2) (w 0xddc1b383710852 0x15bc2d840ff8616 0x9c423885eb01fe 0x18aa07fc5cb04ea))) (q (q (w 0x694410430b89a6 0xddc1858429919e 0x14243d6430b86e2 0xb0c2f6844b1882) (w 0x172c1bb8e8b0852 0xc2e185861106e2 0x1f6a238c9f3119d 0x10a41938aab1b82)) (q (w 0xdc41bb80ff0b96 0x694406430b8616 0x1c7c1d34593914e 0x181416f88531cf6) (w 0xc7c34085930fc6 0x3fc7458073008a 0xd9c1bb8d6901e2 0x3c41bb8dbf0616)))))))) (q (q (q (q (q (q (q (w 0x1fc02243a78616 0x180628486e68b9b 0x188645d8bc11229 0x20aa3f3c7a30ad1) (w 0x203445684d30efa 0x22ec2698aea8efb 0x33ac5fa882a90bf 0x1b9c4c28aae933b)) (q (w 0x1d941f08d2c938f 0xc8c35786790f2a 0x1d9655b83e1863a 0x98c2e888af1096) (w 0x18b45128aa3074e 0x7841258a2693e7 0x27ce1b389f294e3 0x18bc4f983671efd))) (q (q (w 0x229a4f9c6051cf2 0x27ce1b889f306ce 0x2cbc547cab7114d 0xd9c4594a9386ce) (w 0xdc41d38a9313e6 0x2a4e71f885293e7 0x23b45338c0b07c1 0xc9c09181cb046e)) (q (w 0x17441c08a7b069a 0xb7c30283a704c6 0x2a8c18f86810dea 0x27cc549862d144a) (w 0x214a476c0ff06ee 0xdc447688c10246 0x206a476c9f301fe 0x299c19383e10a7e)))) (q (q (q (w 0x203c40a8271156e 0x289454988ed100a 0x18144f9862d1546 0xddc1d382630ba2) (w 0x196a131c0ff06e2 0x14f42ff86110c02 0x2016225862d144a 0x172419384f71181)) (q (w 0x8a43008c410c22 0x112c2bb880514ce 0x3c7453d834d0bd6 0xb7c6b4827504e2) (w 0xddc1d385cb0692 0x24dc18f868104c6 0x3fe1b880ff0c5a 0x184432d85090a71))) (q (q (w 0x1bcc49b89a30b92 0x2cbc45383810dde 0x8a62f585771176 0x8a227bc12311f1) (w 0x9d478e844b01fe 0x172c131862906ce 0x208207fc371074e 0x3fc4a0422989ee)) (q (w 0x3fe13a80ff0fc6 0x22fa131c73f0a71 0x116c29942758d7a 0x31246ea8cba874f) (w 0x225c51c882889ef 0x3c2c51945c9911e 0x23b60688402900b 0x39a44a4863d1d5d))))) (q (q (q (q (w 0xb0c02f80a09283 0x3c1648d868587 0x2c3401983750586 0x28cc7468e591702) (w 0x3a4f9c521030e 0x2a4e1f78339067e 0x205a4f9c37313e5 0x3142555c837031e)) (q (w 0xb2c58683af0066 0x21b42e08a129567 0x20341f8896b111a 0x1c05b80b906c2) (w 0x3c441082cb0016 0xfc40638a9287e3 0x2acc25985171026 0xfc6005850900ca))) (q (q (w 0xfc2217c2cb085d 0x10bc5558deb031e 0x3c4185818715fe 0xfc64f98dbf02ce) (w 0x324c446859b1891 0x1df4269848712d6 0x20cc06880b706c2 0x129c25985171526)) (q (w 0x37ac55983a5018e 0x1941f88f591006 0x59c1858aab085e 0x36fc57f80f10596) (w 0x61c003800b13e6 0xb408940c78a12 0xcfc00643f19d3a 0xdb473244878672)))) (q (q (q (w 0xfc438284870226 0x2aca256c4ad096a 0x31c6f584ad009a 0x61c57f842f1556) (w 0x36fc0b380f10616 0x12b6243838c809b 0x368a259c18f0e95 0x12cc0168ab30042)) (q (w 0x1346f584ad00ca 0xb2c21781670616 0x36fc57f8aab01e2 0x42026c0c7030e) (w 0xdcc026430b8332 0x1c435e8e68885f 0x3b4460d805d1ce6 0x13428f80c71aa2))) (q (q (w 0x66c5198e590066 0x1c0c5bc8676895b 0x1c4c093812b08f2 0x1bec2f18941089a) (w 0x3abc73487ad07f6 0x213c1e7874305da 0x49e0cd88bd1186 0x3b7409383030225)) (q (w 0xb2461a80c918d6 0x148c284819b095a 0xcc161851f1d62 0x61c0268a331cb2) (w 0x10bc51983af161a 0x32602685230a42 0x1d7c3cb86190b0d 0x11e446c86b10dfe)))))) (q (q (q (q (q (w 0x25243ce844d08fe 0x189c3d687131cd2 0x11417986fb05da 0x20d42e882bd18de) (w 0xf3c4198823105e 0x286c3a184cb1466 0xb0c7ac851f0a12 0x148c1d78e590066)) (q (w 0x1345198521161a 0x232093c0c9030e 0x17410b8c5f0e52 0x326a02ec0a102da) (w 0x49c02e8c6f0606 0x28cc72c8b0d0066 0x3241d780c7030e 0xdcc02685210a46))) (q (q (w 0xdcc7464033809a 0x2aaa019c04d0066 0x134c707404d86e6 0x236068818480bb) (w 0x337c7bb81010805 0x397c0b382a9068a 0xda41b9851f0fea 0xbf40d58cb6818f)) (q (w 0x388a080c0c70193 0x37e45418467161a 0x205c0c38e1f06da 0x14241d283a3033e) (w 0x49e08080c706e2 0xb7c0b6c1150e11 0x294a176c1850587 0x37e466f82c50636)))) (q (q (q (w 0x88c393836d0dba 0xd8470f80db101a 0x205c09389db1026 0x37ac1b88167033e) (w 0x2002093c101018e 0xb1462e8a830fb6 0x145c28d836d1bf2 0xd843f58b070fe6)) (q (w 0x61c1b881270fbe 0x21cc08080c70a12 0x68c6d640c7818e 0x60c0844101968a) (w 0x14ca093c18702d2 0x209c03d8c4507c6 0x132c0938f3d01da 0xbc11682c7125e))) (q (q (w 0xe341b8836d0202 0x2bfc0638509030e 0x7dc51d41279d16 0x20340d187c682d3) (w 0xc0e1b8810085fb 0x3a2c093833f0672 0x33d42ff4127818e 0x1c7c11c842f8a82)) (q (w 0x7dc33a874d069a 0xc64094812503f2 0x1b7416f89d70c1a 0x18b4512831f0d02) (w 0x11e40ba885288f3 0x11e60c78ee882eb 0x12b61b88e4f1971 0x16cc05689651505))))) (q (q (q (q (w 0xcfc01885170a36 0x30cc41982371076 0xdb4775834d0e3e 0xd8441583710cb2) (w 0x12b4022831f0d02 0xd8423c882b05be 0x61c6df8aab02ce 0x231a056c127018e)) (q (w 0x16cc57040c790da 0x10ec11b85b707ea 0x1c4c2bb82830bba 0x18dc1f586c90ef6) (w 0x1e64463831f0c4e 0x2a7c01180251122 0x116461b88790ba2 0x49e4ac806d0f92))) (q (q (w 0x232223ccbef0bb9 0x10ec2db859f0b66 0x1dec38982830bba 0xc7c31386370d92) (w 0x116443c85d1153e 0x14c02880670f92 0x256461b812710a2 0x49e32c8a7680a3)) (q (w 0x114c22784a316d5 0x2e4c31e8121087e 0x221446489a707f6 0x11fc31186030a7a) (w 0xda41ad880f05a6 0x2c45e88c3109e 0x10d402881470146 0x18b451286370e26)))) (q (q (q (w 0x142467641219182 0x12ce22a8d9e88a7 0x132c0b3844b0d59 0x2f2423d86f68a37) (w 0x224c44c889d1de2 0x57426584510c52 0x226c5e284210416 0x35c03a88288a43)) (q (w 0x2f143f484df112e 0x1c8429088951136 0x132c30586ad0c5a 0x139c3b940d782ce) (w 0x11ec25186e48a47 0x1bfc23f881e88f7 0x35c62a847b0dee 0x226422e84610f8a))) (q (q (w 0x1084105815d1126 0x132c0b386ad0c16 0x18a4317862d144a 0x1bdc1ec819c81af) (w 0x148c0cecc5508f6 0x227406b88a117c2 0x226429088950c52 0x82c0ae889b1126)) (q (w 0x1ab430584210a36 0x2a8c39084cb02ce 0x67444e40d78c5a 0x82c0ae88931132) (w 0x59c356860b0842 0x6763168aa30996 0x157c1fcc47f07f1 0x14241e487b68a37))))))) (q (q (q (q (q (q (w 0x2284356844b0c16 0xf2626581671be6 0x142444b843508de 0x11be26581670c16) (w 0x128c24d8f0d0b0d 0x19cc368851a8a43 0x1c8421085210dee 0x182c31686ad126e)) (q (w 0x224c44c855f0996 0x1744105815d02ce 0x193c2cb451b914a 0x224c44c86f70946) (w 0x1084316893702ba 0x1ab41b9889108ba 0x2284452860b0416 0xfe2290c4cb02ce))) (q (q (w 0x226429088b90da2 0x18b4390860b1126 0x132c0b386ad08ba 0x14862af80d71142) (w 0xddc3e28d430b9d 0x35c290851b08be 0x59c26588950d5a 0x2f84237851b8416)) (q (w 0xd4a237c89b09ce 0x3ac11e82e3025e 0x22e437f869503b2 0x2f8400c83d1113e) (w 0x19b4450840306ae 0x226419b83350662 0x1ab444d8893108e 0x18b4390850d0a16)))) (q (q (q (w 0x189c37686311366 0x15844478173114a 0x59c265860b01ae 0x18aa19bc891112e) (w 0x224419b88cd0556 0x59c26580d7114a 0x1a32155c20b06e6 0x2294155882901be)) (q (w 0x225c31680d70e42 0x224c42388990996 0x35c27142ab82ce 0x146c26f819c81af) (w 0xaac273889b086a 0x227467e8500833b 0x22546f988a108de 0x132c3058509033a))) (q (q (w 0x4ec316872102ce 0x35e15580d70416 0x676171812f0e11 0x1a540ce897f01d5) (w 0x142c00c83d10ce6 0x1ab4305840306ae 0x18dc33f862d0e42 0x27d41e488948033)) (q (w 0x223c00c8897033b 0x132c27280f90866 0xe8c0b388931132 0x6606b84190752) (w 0x225a06bc19d01ad 0x59c06b80f99472 0x35e219888f1052 0xbba0cec13112ed))))) (q (q (q (q (w 0x59c58c42ab8602 0x30b43d08b0685df 0x2c1a180cdad10b6 0x1fcc3f583378a1e) (w 0x289431643538fbe 0x10660a586ba8793 0x10ce00881ad10a1 0x311c2878f731015)) (q (w 0x2cfa237c63112a6 0x263a26fcf7708fe 0xa341ad82d3068a 0x51c1b18c35197e) (w 0x8240f7841903a2 0x7464218629040a 0x8161688ea114cd 0xb4676081271979))) (q (q (w 0x237447a8cd30f9d 0xc54301847f0982 0xc5636989ed0f0e 0x48645f81211195) (w 0xc9c1bf83150dd9 0x189218ac7a90242 0xd162098f5f0752 0x104e37989a30a6d)) (q (w 0xe0c45f84531195 0x71c08784cb0826 0x16a41a28a770a12 0xb4429e831507ea) (w 0x81411582b7045a 0x2c405f8185030e 0x51c17c82d3016e 0x9541b482910832)))) (q (q (q (w 0x2260448073010a 0x7540eb876718ad 0x95403f80850112 0x210c314841913c6) (w 0x2b2c3a5408983a2 0x75603f8851189a 0x33fc4628c650241 0xd6c05b8185030e)) (q (w 0xda40ea81470f86 0x1fc20c82910512 0x17b44654121810a 0x1b842db844b08b2) (w 0x22fc3e488c90ca6 0xfec42b41d59182 0x51c4f08f550ef2 0x3bf2102cac7022a))) (q (q (w 0x17b4622422b80fe 0x194c37085b70896 0x6841b4881285a3 0xc5603987cf156e) (w 0x69c1b486b70fbd 0x68655b81870342 0x1f321a2c0730fae 0xc541a282d10342)) (q (w 0x8dc0ea83270456 0x1a40398121051e 0x2ada090c361010a 0xd840d0c8bf0a5e) (w 0xc9c1c041d5810a 0x232c22c89848457 0xc7c37a822b0f92 0x32d41e38c3085a3)))))) (q (q (q (q (q (w 0xa240c381d505a2 0x27c0c58a7306c6 0x1cc03482050242 0xd8420c807f010a) (w 0x210c0e880890912 0x2261b080450c52 0x27e18f86f506fd 0x4860a4814d1099)) (q (w 0x56a0c5c085106d 0x404617806700da 0x7ac0c38df9009a 0xdcc29281e903ca) (w 0x1361d583ad1392 0x7ac3f18e4b0c15 0x1120adc1e903ca 0x75638f81d1810a))) (q (q (w 0x16c4634890111c2 0x20dc74a8237120a 0x1a0408c844b069a 0xc7c42986e70e7e) (w 0x272428485570c4e 0x1342ad8373102e 0x1340ad889b05be 0x13645889c90a12)) (q (w 0x24c096818b1bbd 0x16c459c83f5046e 0x7942ab81eb1bc6 0x2724284855b0756) (w 0x30ca049c8ef1162 0x79461a80851302 0x22c4477831f12d2 0x7ac02683790a3e)))) (q (q (q (w 0x1f4a0adc9c903d2 0x2c9441b80731c52 0x27c40ad88e107f6 0x240431c87110c62) (w 0x142445888ef0126 0x7ac02683790a3e 0x366a0adc9c903d2 0x1144c182910536)) (q (w 0x240418f86c902b6 0x30d41bc851f0126 0x7940f588b1009a 0x272a026c9c903d2) (w 0x2fea049c22b134a 0x156455b860b0636 0x205c0d289c90a12 0xd8461a855d06d2))) (q (q (w 0x7a40f581e5009a 0x6946d48ab682b7 0xd8461a8369102e 0x7a40f581e5009a) (w 0x134c1cf404d82b6 0xa9c2ee415b864e 0x24344ea418b88c2 0x7963cf807b0042)) (q (w 0x79447e8a0f10d9 0x30b427587790482 0x77c0ed81d706b6 0x1e7c05b81d303ba) (w 0x2e4010808500f6 0x28cc0358e7283cb 0x7ae1f684c483d3 0xe0a102c5c50c6d))))) (q (q (q (q (w 0x261446742d18e8a 0xd161538d22862b 0xc541bfc6ed12f1 0x8407b43ab8c4e) (w 0x129c03143ad8172 0xc2c38240638752 0x138e7c2882c88a7 0x139641581950fd5)) (q (w 0x143641981950fe5 0x20f44168ee70c39 0x2e401080f28a37 0xea4202849081e7) (w 0x1f8c72581ea8923 0x12540ee81db03be 0x11dc068840b081e 0xeb407980ef0172))) (q (q (w 0x103e22589c683d7 0xeb4248807b082d 0x256220bc1eb0172 0x441488299178e) (w 0x1d9c03a884d1306 0x124621a8085008a 0x6d44288a4d0021 0x1140e98491036e)) (q (w 0x13f406889cf1c96 0x1b240ed81df03ba 0x2dc0428779063e 0x3bc20b840d03d6) (w 0x461d680f30172 0x3ce00881e50759 0x3ce07981830759 0x21340f2c2411219)))) (q (q (q (w 0x60c2da835b0ef2 0x27540e981d7016e 0x11405c886d0e72 0x461d68011010a) (w 0x420f5c07b0759 0x12541d681eb0102 0x18a008c0b901e6 0x60c43184930956)) (q (w 0x440c383ad00ea 0x2e40ef81db03ba 0xd846e24063809a 0xef451b40f386b6) (w 0x99411f821b040a 0xc5c18c890d0f32 0x3cc426862d135a 0x59c23b80d103f2))) (q (q (w 0x74c37580b70022 0x2e404280450e02 0x18c4364011875a 0x20405c80110e72) (w 0x461d6807b075a 0x3d02031c76f1059 0x442079ceff04fe 0xc7a088c867009a)) (q (w 0x102432f41839666 0x1341d741df8752 0xeb602689da83d7 0x32007c04d001d) (w 0x134004400d809a 0xebe0268b5e8013 0x2f8220bc04d16b1 0x13428e4491809a))))))))) (q (q (q (q (q (q (q (q (w 0x12560268bc48927 0x1aca27ec04d0f55 0x134588451d809a 0x148e0268afc8a43) (w 0x30c2292c04d14ad 0x1343d04533809a 0x15660268d768aaf 0x3a022adc04d19c9)) (q (w 0x134747455d809a 0x166e0268f4c8b0f 0x2c322cfc04d1811 0x13427c45a9809a) (w 0x17160268dc689f3 0x119a1f7c04d07dd 0x1342e94467809a 0x174e0268bb28b9f))) (q (q (w 0x1e0a211c04d0845 0x13463245e3809a 0x193e0268dc88c7b 0x17c2203c04d080d) (w 0x1343c445f1809a 0x1a360268a928cdb 0x121a1f8c04d07e1 0x1341804487809a)) (q (w 0xc0616f871e809b 0x14ca26bc0db09ad 0x1ace558838d18da 0xff421b80e9098d) (w 0x14b4228893309ea 0xff631b872f0e4a 0x32c2263caff1395 0x255c2848c7118c2)))) (q (q (q (w 0x134c29d85370896 0x1f84561897a89eb 0x1af63f188408a5b 0x1c064ab86eb930a) (w 0x16a394c3611055 0x19fc04a817902c6 0x1a3c31b805b8d22 0x154c2dd85b90e06)) (q (w 0xa741ee849f0bba 0x294343801482c7 0x5e404b81c9002e 0x1a4c5dc828502f6) (w 0x58c3c286c912d2 0xf8c14e8a850a72 0x1b1c3488094802f 0x90c4c88f410086))) (q (q (w 0x1a240154043853a 0x9b411080fd00b6 0x2a1429c85dd0bbe 0x1dec04a809702f6) (w 0x24ec348867f1346 0x16a015c29d0d8e 0x14e407e80150d12 0x19fc4d1817b150a)) (q (w 0x8ec31b8691012e 0xe5c01582851e82 0xa7400b83990002 0x134c26140018086) (w 0x236c301878f0e4a 0xe3c436862905be 0xd844548393072a 0x18a426988da802b))))) (q (q (q (q (w 0xe3c37d87250986 0x236a00ac0150726 0xe5453740178fc6 0x318a015c3c90726) (w 0x1f2a021c393071e 0x20bc02180770332 0x2e9c2b34043810a 0x1c8c38887570872)) (q (w 0x16e1ca8391071e 0x16c26184d3002d 0x10c468838f0726 0xac00bc01511a6) (w 0xac43588a88057 0x5e00a80170c0a 0x21ec0fc87a30ad9 0xe541c780170057))) (q (q (w 0x357a00bc01511a6 0x18b4551856d061e 0x544698395071e 0x10e454885a08087) (w 0x2a8c388876b0ace 0xe441c7862d0c72 0x235400a88d3072a 0x6b41c2405b802e)) (q (w 0xc7c37a87210086 0x11b43e585eb0522 0x2a8c2b385770bd2 0x16842db838f0c5a) (w 0x23541ca86390ed6 0xe4400a88d3002e 0x22f2021c05b11a2 0x16dc2f580430576)))) (q (q (q (w 0x1dac2b385a10aee 0xe3c31686391546 0x5c46a83950722 0x234c015801511a6) (w 0x5e1ca838f002a 0x1f8c4698b1f11b5 0x1e8c1ca838f10da 0x357a00bc01711ae)) (q (w 0x28942b686030622 0xe3c31687211546 0x234c00b8393072a 0xae1e48602802f) (w 0x105a00ac015002d 0x5444940178a2e 0x10e0e08bc6802b 0x16e2ce8aad1389))) (q (q (w 0x1dda04ac5a90bd9 0x55204bc9231a12 0x182a07ec503017a 0x9c42ad415589ba) (w 0x5ee0f0824c82c7 0x22843ec81ad19fd 0x187a0f0c91f1196 0xa5c5c642218762)) (q (w 0x1e42126c26b0536 0x143c76641a7834e 0x2ada136c60b0d5a 0x1bb4333830f9dde) (w 0xe461bd838f8c4e 0x16421c9c71518e1 0x369443043958af2 0x244a1cbc1c9039e)))))) (q (q (q (q (q (w 0x2614475439989a6 0xf7626a853a8793 0x28721c9c3930c9d 0xadc2f743e3802a) (w 0x242470c89068873 0x164616088e68adb 0x17a61b082d11195 0x232a327c5091395)) (q (w 0x63c41e468799e2 0x2adc4654689903a 0x1a46314891e8d1f 0x52441e81150385) (w 0x4fc0a486891142 0x1b1e2468e6b0d27 0x1a2457289471395 0x140428486c7103a))) (q (q (w 0x247c45b848d0d26 0x1cda363c83d01ce 0x123434985010a12 0x381238ac7e3123e) (w 0x12343498c2f1cd6 0x1f8c38a81870d8e 0x35b430546c79142 0x2b5c30347158fc6)) (q (w 0x141c363800708fa 0x1c8e0058693091a 0x181c391886d0a91 0x2c00386c708fa) (w 0x24aa363c48d0d26 0xaac36347239c32 0x33d40fe86748557 0x540738b270632)))) (q (q (q (w 0x1d161b082aa8e87 0x1ff41f7816b0389 0x228461f80770326 0x36cc042883d1196) (w 0x29dc05882d306aa 0x2dc3498ac105ce 0xaac3a280070016 0x2c61558367017e)) (q (w 0xa0c142831d02d1 0x1f6454f88070f36 0x240c5db883d00ea 0x1bb437d867f1196) (w 0x5431c89c30c4e 0x61c0c28cf082d3 0x232c058804502d2 0x28c54c89170e8a))) (q (q (w 0x2284003800b016e 0x20f2058c693017e 0x6d470c4169841a 0x5a474288f7030a) (w 0x29dc2848007016e 0x2fc0058a2d1142 0x207446581a50d26 0x16c42a5891e82d7)) (q (w 0x5ac12a86590126 0xd8440e88cb034a 0x228453b85091cd6 0x2fc00580b1145a) (w 0x232a049c2ab0d26 0x20f4344819b06be 0x244448688a08163 0x8dc17c8629008a))))) (q (q (q (q (w 0x5ae349809306b6 0x64e37183110991 0x21441e80b1176d 0x11dc30181931bde) (w 0x1c9452183f50a0e 0x18dc31889c50cfe 0x228431489110a7e 0x2c0b589170f72)) (q (w 0x24c1ad82370d8e 0x18a46b6416b8d26 0xaae22585388327 0x21a188c0850f81) (w 0x2aec23582ab1606 0x1a4c00580070782 0xaae05c8509075a 0x22dc16f871f122d))) (q (q (w 0x3d1a1f7c0450d8e 0x382423b82ab0a7a 0x2c1f78d0f1532 0x1b1c45b82df0d26) (w 0x1f640cc81908557 0x20f445080e700ee 0x1c04343ef810a 0x287a264c3ef0016)) (q (w 0x3cf42b6465987de 0xc4420586591196 0xc4605c86930992 0x1f042b6cf891575) (w 0x1d441e80b108ee 0x22841f7848b08ce 0x1324581831088cf 0xc4605c869308ce)))) (q (q (q (w 0x2c70482ab0c09 0x119e18883ef0d8e 0x376c48682ab1221 0xfbc02288a108ce) (w 0x1a4c73582ab8622 0x11418088a08623 0xaac54c89170d8e 0xfbe04288b70d26)) (q (w 0x119e0de8e4f080d 0x1a2440e89b9116d 0xc461f7883d0622 0x1a4c0428e6b0d11) (w 0xd8418843ef8556 0x232c1f78ab68993 0x5ac77743ef8992 0x5ae264831107de))) (q (q (w 0xc4400580930f71 0x1a4c1558a9902d6 0x64407388a082d7 0x398406742ab907a) (w 0xc1c25a816f0116 0x295400580070182 0x112c14880a0819f 0xd40c0843b0506)) (q (w 0x8dc13e88e70bd2 0x189c37685170ece 0x18e44e186370e26 0xd741af8db300ca) (w 0x22843fe8b871196 0xfd413880cf01da 0x1ea452a87671582 0x1a4c0b5800b0556))))))) (q (q (q (q (q (q (w 0xd7c702403584fa 0x1adc05840659bca 0xd601a818700ca 0x2c01a887f0089) (w 0x5a201ac69302d6 0x1cb2032c8a10162 0x1f643fe80a19c32 0x33e0d88a2b0163)) (q (w 0x9f404485911221 0x1b1c00580070116 0x9c40b586370e26 0x256a0b4c0650ece) (w 0xa4c19783d10652 0xf7422684c30a22 0x1c8c46582831652 0x6e402287fd1c32))) (q (q (w 0x20740b480731cc2 0x61411b8187019e 0x1c944e180650ece 0x18dc31c86ed0e7e) (w 0xd423b80b90c4e 0x24c0b588e70d26 0x19629f8916806b 0x228401dc03b1325)) (q (w 0x1312049c83d0ffa 0x64c31b87251cda 0x232c23380451dfe 0xc6440e81910336) (w 0x18b433f89ad1bba 0xb7c04986930c6e 0x39c3638035116e 0x122c0f54093907a)))) (q (q (q (w 0x33e249850103be 0x5a66ee89b51c8d 0x5be19f83391b65 0x1a3a049c0931141) (w 0x1a4c04980ed1e7a 0x1ab46bf85388303 0x21a46228db1053e 0x207400a87d91206)) (q (w 0xc8c0c281af036a 0x60479e88cb063a 0x189c39f816b1606 0x2284349809301da) (w 0x64e4848af08303 0x1ff40b580a111cd 0x1cc050c7d90302 0x1a4477f41b18126))) (q (q (w 0x61406883190c1e 0x26b404986930372 0xb7c0c087fd0c5a 0x1b1c01a88b71142) (w 0x64c05081b1008a 0x1b1c01a88b70302 0x28634e81648127 0xc5c1fb84cd0431)) (q (w 0x3bfc6108caf1332 0x1c4c47389031222 0x26b431c87570c6e 0x60600a88a10c5a) (w 0x232c0c381b505a1 0x3cf431386ed030a 0x25cc373419381da 0x6140c381af188a))))) (q (q (q (q (w 0x24c0c9808500e6 0x24c4b9419381da 0x1f620d8c193026a 0xaae40e81a300ea) (w 0x23d415589530e29 0x64c09a8093022a 0xd0c08642ab8362 0x184a168c4cb1ada)) (q (w 0x9b4183c62707fa 0x23d4481886905a2 0x6dc473881d022a 0x4d404980af01da) (w 0xaac0d888a10326 0x36c40508a7c84db 0x3bb474286270d1e 0x6c4155826d1196))) (q (q (w 0x64c08a8135103a 0x24c47a890310d2 0x381429b40a1802a 0xc940d3419392e6) (w 0x1ff403a87d903a2 0x69c1b988ca834f 0x28445086270dda 0x69c70c8192834f)) (q (w 0x24c313873f0142 0x604111886c834f 0x242431b87251c32 0x23d40d38073008a) (w 0x28405880a10126 0x135a058c1a711ce 0x24b45db418183f2 0x2db466141a78456)))) (q (q (q (w 0x5451d41b187f6 0xe00a800284db 0x19da155c0150ce9 0x544e642d1802a) (w 0xca600a8b708623 0x1bfa197c0150ded 0x543394339802a 0xfbe00a870286bb)) (q (w 0x19aa1fbc0150d61 0x5433743fd802a 0x128600a84a088cf 0x2e5a25ac0150d81) (w 0x5468d44c9802a 0x164600a8a368a2f 0x109a2f4c0151a25 0x546c74427802a))) (q (q (w 0x196600a8db88c27 0xbd2335c01510b9 0x544b342f5802a 0x19ce00a8a028cdf) (w 0x8620b2c01502c9 0x5438c4219802a 0x19de00a8bdc8ceb 0x37a348c0151171)) (q (w 0x540ba40df802a 0xc7c36e8316802b 0x5d645080451dfe 0x1d1a349c0d50ca9) (w 0x574709469d80fa 0x12c60b984b08d63 0x50210cc5510431 0x8c43b41419b8a)))))) (q (q (q (q (q (w 0x1b060c789b88047 0x1dfa171c2e3145d 0x1ac4db46c78232 0x229c42988908def) (w 0x22843b687c48dff 0x20e436f88408e07 0x7a236fc83d0f7e 0x1ac00580050d86)) (q (w 0x3cc77a41e980f6 0x2079c06b0dee 0x1f14450889f08c2 0x15741f285ee8003) (w 0x56414880f30a4a 0x114002831f0d92 0x141c28184a700fa 0x2c507886d081a))) (q (q (w 0x320c48340f3881a 0xf9c3f180cd1586 0x3dc0f485230796 0x2c507807b000a) (w 0x147c1d68507094e 0x1b3a066c40d0a06 0x20f43df883903f2 0x83400043cb9052)) (q (w 0x3342ae886d0796 0x11428f8361038a 0x7a403d806b00fa 0x129c284800b141e) (w 0x3cc20685070a06 0x42778a608003 0x10340058a0f0a0e 0x112c35082628003)))) (q (q (q (w 0x20aa066c56d176e 0x13c00040f3949e 0x46878e168003 0x7a605e800103ae) (w 0xd72131c4cd065d 0x38d412d43cb87fa 0xce43b1425b8b86 0x177410f85b90b12)) (q (w 0x17e46a7421f8bbe 0x36c51a860d0c6e 0x2e6c2a343e5865a 0xffc5de43e7864e) (w 0x30c16c82fe87ff 0xfdc34283310c2e 0x30e0ff86b908ce 0x7fe1a68047069d))) (q (q (w 0xb66384830d0ca9 0xbfe5a48853116d 0x6a63ea81a90ff1 0xc36475832d0fe1) (w 0x2ac42f78231068d 0x102c0f44231871a 0xaec11843479a22 0x1cc04287cc8463)) (q (w 0x1036163888887ef 0x3b62253c07f0df1 0x66c415454780de 0x151c519455d914e) (w 0x15b66648de28a8f 0x314248818d1891 0x36fc01880610a8e 0x61c15b8a331cb2))))) (q (q (q (q (w 0x18608a81788063 0x3622062c3b70e1d 0x9bc450418d84ae 0xcb406a89d084af) (w 0x31c4404426f85be 0x348c34f81648923 0x282430586e71a2a 0x107437341658236)) (q (w 0x18dc389844d0876 0x1626164872a8a8f 0x170e460812d114d 0x21022fccdcb1055) (w 0xbb230bc801032a 0x34fc41e42ed81a2 0x1a164668e0f0aee 0xb7c5fa80fb0631))) (q (q (w 0x5600a816681f7 0x17fc1fe85550ce1 0x72c16f8239047e 0x8e411f85908d3f) (w 0xc7c340834f0efe 0x32ec6f68604869f 0x2400684528b23 0xbe1b9802e88a7)) (q (w 0x231a367c373104d 0x74c44246f79d92 0x1cc02246f983ae 0x1c5608a89768e1f) (w 0x1fea38cc2bd0089 0x275a391c7eb1602 0x1c8c580883b01aa 0x354349882a81ab)))) (q (q (q (w 0x18b206ac0450e46 0x3b1a242c4850cf6 0x1de233dc18501da 0x1b433d8137026a) (w 0x4de1be866e826b 0x3adc0d281351035 0x61c4648eb91d7e 0x338a0d2c373026b)) (q (w 0xdb41b8848715ee 0x1f5c0cf87fb090f 0x69440d81350346 0x239408a83068cdf) (w 0x1de40768075030a 0x23fc432806d0cde 0x38dc479850f113e 0x68c3eb819f0ff6))) (q (q (w 0x69440d818715f2 0x15dc184833c860f 0xafc48b83eb19c6 0x10c7798bb50522) (w 0x14c4269891b0686 0x1f5c3fd83070996 0x69440d81a3033e 0x1b9c021c187026a)) (q (w 0x3b1a09ac8f30a1e 0x19d20d2c06d0d6e 0x23940228a9701d2 0x1de4051807500e6) (w 0x1e946958499090e 0x4d41eb86370e5e 0x1b444f88ff10ca 0x23cc0d288b50246)))))))) (q (q (q (q (q (q (w 0x28e40d81b71c6e 0x48e0368cf31d8d 0x206c287860b0146 0x10c71b88f30246) (w 0x3fc67140a3836e 0x6dc206889f06da 0x1ab423089170247 0x4d605187d70086)) (q (w 0x243c2ff85630631 0x1f8c314861105be 0xa442ef85770ca2 0x12f448d8343178e) (w 0x6dc44f8043130a 0x245c23081350996 0x1dec05187d70246 0x1b743188a430c4e))) (q (q (w 0x18a46da41a5863e 0xc1e26d8328857f 0x245c48788ff1236 0x15dc5f64309893e) (w 0xa4416f85df0c46 0xc241a18bc70fc6 0x48c48b84610eda 0x1cfc3bd84cb057e)) (q (w 0x10c0d28627026a 0x28c3eb81b7113e 0x48e1b088b48147 0x10c32a40a38146) (w 0x227c051883b01ce 0x6961b9881a826b 0x28c41d81350232 0x273a051c361116a)))) (q (q (q (w 0x28c6444135822a 0x37cc0788916857f 0xc2647282bf0086 0x21b402a8053141d) (w 0x266448b890f0576 0x2c15f80431be6 0x1fec06d800111ca 0x20ea02ac89f0146)) (q (w 0xcf60218191010a 0x245c3eb84610d59 0x121e02182bb0572 0x28c3fd80db0679) (w 0x243c4cc88e5113e 0x1fec44f80db0c52 0x233219ec2bf0146 0x245c24cc6ad15be))) (q (q (w 0x22d4137883a8a63 0x140453b81150292 0x1b7466f88b48ac7 0xcb459f872706c2) (w 0x227c05187fb01b6 0x9bc03f883a8cdf 0x1de41b08115116a 0x19bc23b85010ac6)) (q (w 0x246c43680550086 0x227c05187fb067a 0x14dc48c893c80ab 0x10c43680550a12) (w 0xcf448d832d057e 0x227c05187fb01b6 0x222c139825c80ab 0x174298425d9a52))))) (q (q (q (q (w 0x10c02a890f090e 0xcf448d832d057e 0x15644f80a30ff6 0x10c305850f0349) (w 0x28c644805511e6 0x1f5c2308dce80ab 0x1ab401d883b00ea 0x18bc3fd889f0086)) (q (w 0x109a01dc0a31912 0xec184426f8472 0x47c11f83508077 0x26cc1688361116a) (w 0x182c31883d90c26 0x23fc4328a11119a 0xcb402a80450086 0x69401d891b09ba))) (q (q (w 0x1fec44f80d301b2 0xbdc30640558146 0x34e19c87970c32 0xf7c29d8d050209) (w 0xcb446680d307b2 0xec48d805509ba 0x10c44f80a30ff6 0x694289851111fe)) (q (w 0xec48d84dd146a 0x182c44f80a30ff6 0x1fec01d891b09ba 0x246a06cc0430146) (w 0x28c3fd803b02aa 0x58453d41058086 0x1b5434c89b30206 0x4140918cdf0db6)))) (q (q (q (w 0x13740d2805501b2 0x1fec01d891b065a 0xee021889f0146 0x15602380491389) (w 0x2a52051c24b0089 0x254c46040d98a7a 0x15dc4f541038b86 0x48e11188f8820b)) (q (w 0x225444b86651139 0x5862258ac882ab 0x26b439083e70989 0x3a942cb41a5926e) (w 0x92e3d18d648447 0x37e50480df1ea1 0x1a42139c8670ba5 0xd5c1e883f90da2))) (q (q (w 0x18dc30586ad0e4a 0x64466d89d8857f 0x100c71d88dc8613 0x55431680db0e42) (w 0x5ee157817a82ab 0x31219ecda70089 0x2aa46de81790092 0x1c843888b9f08a2)) (q (w 0x182c35680e512d2 0x266418f862d0c72 0x31640224351876e 0x119c09489d687b3) (w 0xc6419582010d72 0xc7c36e82df19be 0x1c840d281228657 0xf7e6388c328247)))))) (q (q (q (q (q (w 0x22721f3c0e70e19 0x32043e243f9976e 0x1c4c1fc820d090f 0x22aa298c6370cfe) (w 0x14de45b88b31776 0x2104773839f1079 0x54c0204563905a 0x225230cc76104a6)) (q (w 0x2264073884706a2 0xac4538466f81ce 0x238c6f989108563 0x246c1fd86aa8ceb) (w 0x134c6b68acf11d6 0x1a4e33783088cf7 0x18c452182571e91 0x117622e86ac8d33))) (q (q (w 0x19d2368c3fd0eb9 0x13ca184c3090cde 0x28e4447466f81ce 0x277417746d5841a) (w 0x1c367268aec8db7 0x1c8e55883710a65 0x1c8a229c00f08a5 0x26a2391ce4f0572)) (q (w 0x9c42994727963a 0x1d2e269866a8e8b 0x14923a6c955130d 0x19ac452475f8a8a) (w 0x1b9a3b1c89d1132 0x189c376477392ae 0x246c22a857e8eef 0x23ac47c891f122a)))) (q (q (q (w 0x2aa41db84e88efb 0x247c48a845509d3 0x3ad23c1c8eb11f2 0x1ab437b8eb309d2) (w 0x1c4c313873f188a 0x252274c6370e4a 0x19fc1454785857a 0x23aa145c637130a)) (q (w 0x261438984bf087a 0xa2e31b828b0d5a 0x10f663489cb11d5 0x210425fcee70cc5) (w 0x150c168874e8f0f 0x1e263c6890a8a87 0x1b0644786c11015 0x230447c86f50455))) (q (q (w 0x2a9465f478d863e 0x1e3e1ba83770706 0x43401680b901ed 0x35e422440f78226) (w 0x1a941fa844b0e42 0x4b44bf8027142e 0x3934091402788fe 0x223c11580e70dde)) (q (w 0x9a086c8a71176 0x1bb4115402789a6 0x23e41938b270da6 0x22b444b82df1182) (w 0x44e0cd886d0daa 0x2292091cb2f156d 0x2252352c12d10a6 0x1b4e47388eb02b6))))) (q (q (q (q (w 0x1bbe15384611315 0x393445d8b2f073d 0x1b5636a88c0873f 0x59c07384d30805) (w 0x44c46088cf0daa 0x20c34e411390da 0x17c425485208d3b 0x1e463db8ed103d6)) (q (w 0x297a3cdc3ad18e1 0x44c3db85c11a4a 0x36a467c8a628f3f 0x1e864af852f123a) (w 0x12a42808115032d 0x2a241d681eb14d6 0x44c3cf87b70b82 0x1e8e1238ab68f3f))) (q (q (w 0x348c18f829b0d02 0x1eae48588a5123e 0x12843a785410055 0x50c23b87470026) (w 0x45460c8e6b0a3e 0x24c434859d02e6 0x95c4508eef1ac6 0x2ada015c55f0226)) (q (w 0xa842138af30c76 0x136c26c858d0ef6 0x11546f986e70c4e 0x1e7c2ce87ab0056) (w 0x21b43cf86d30246 0x16366ae80448057 0x18ee2e783ad068d 0xac089840b04f2)))) (q (q (q (w 0x141c23b80cc84f3 0x39c0b48821027e 0x20c3b081e90a12 0x229448f82df0b1a) (w 0x336000840b1176 0x202a0b4c0e70349 0x223c28f86d39e36 0x1d243a0896902d2)) (q (w 0x1d0628484d31396 0x7a404183910089 0x9e4066840b0e82 0xae43681130056) (w 0xac066c20d1121 0x9e67a183148057 0x81426284cf07c5 0x4a4092850108ee))) (w 0x1c9433f817d022a 0x113c5d744cf8c6e 0x19fc0be84cf022a 0x227c6370e26)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14698537099),(1,1787947744971800582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14161666199),(10,4243016875172016955423),(11,75264487762128770334032072),(12,14563565622),(14,15975195640698585022471),(15,106393515609144219029667872),(17,8633913992795529773191),(19,62566375795086886388891679),(20,4169428074854378496017),(21,74962071826258731842404383),(23,58337459959421291421966471),(24,72846451466283398330564641),(25,132505983500321),(26,1080984319642722416),(27,9187428918740993122419),(29,15705055338),(30,136905372663886),(31,71031291772857637833588850),(32,74961887160650264221007992),(33,15704342561),(34,1425454),(38,65893320168535212176932979),(40,864778549428363328),(42,58830448975883),(43,8634067138824709456076),(45,69520318695538267999698986),(46,66528037625912),(48,157240564908063),(49,1116998271307612190),(50,8855491060922825105507),(52,136351992635512),(68,8523238029752802369582),(70,87971601793047),(73,131956093378672),(74,1085497266796888209),(75,2454441465010640245104871907622946),(78,9150517408498885935224),(79,4362534960),(80,1080951332012187760),(81,102815948431406),(85,2028471242300489109506482273075206),(86,995382389537398817),(88,131952066846832),(90,1058466322848080019),(91,98416425255046),(93,4169432585602509176864),(94,120960977551507),(97,2556293114248971299487121645913788682093845758162713526278),(98,6912860234),(99,105560767512640),(100,105563586494497),(101,66196547657538609962229900),(102,105557411495967),(103,71032472477069996270444659),(105,2373324204182447391987775830417430),(106,4746544413543208049639949563330586),(107,119307615756342),(108,1612416774937829446),(111,2454456318477390952900492328697887),(120,16712081601),(121,6862900422988104187930),(122,9150670557278186627245),(123,534853874597391432382569152657),(124,981817157983928351),(125,93695994037013331371630617),(126,66499000662538279307149450),(127,16174653495),(128,6641602578040793202721),(129,65893541556454353273356319),(130,911196413060111146336152584222),(133,7859263322892843270280),(134,614084153027105070700957007903),(136,1085496717980836020),(137,9150625511933514039327),(144,8080511661237051899962),(145,9150449853947336671264),(147,1067473522304442515),(154,986336699053465622),(155,71946493673768975654076251603214802962),(158,74962256118040388954226718),(160,864793943195303969),(161,1058466873409249419),(170,8486484171882576412697),(171,981871590655615111),(172,11142887389289693708335),(173,544997681681326112),(176,596758430023418982762189094944),(177,12080996520),(178,247615816508527365535605973021),(179,442401),(180,127243907144467898371072031),(181,1080984320984899696),(182,10402357298),(183,8855306451825036828784),(184,9150639005139001606187),(186,8855473078959908257814),(189,1058472369222705325),(192,11437526317883374034969),(193,3221610538),(196,1558308699163549722),(197,1657386792527601681),(198,1062978719373975691),(200,2147737622),(201,106394327545113238834118744),(203,2147737626),(206,4243160996958571937803),(208,1117005970171084832),(210,127243907144467898371072022),(211,544971292730982431),(212,1035911486843437089),(216,901329760518984575620118863948),(225,30238717501466),(232,13892837422),(233,94018043199622),(234,932332541221232690),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,1058466873409642611),(240,9150666030033287381040),(242,481941788937347119),(244,8670960626971927199878),(245,14228750536),(246,224308023312483),(250,13208413748962376736809),(255,172627285393419),(256,10847144907794660253702),(258,5503500310),(261,119307481538614),(262,3691249695),(263,126455515504774),(266,1612345298024603689),(267,113809252556830),(268,4132543599405718667321),(271,500915584819735427168524935864474682204208),(272,109407312994335),(273,4192704813265424706148287491633580506958127138),(274,8486335536606225973407),(276,9150566931048664883227),(277,1441218405574565920),(279,132506923434153),(280,74962293083605373946167448),(281,75264635254997320633229446),(290,95117956620319),(291,52174531574135881825906638357912756270),(292,14905446625006609326090),(293,463924642990972975),(294,32946032782360415232712738),(299,1080966172868739123),(300,1058470170803527819),(301,1085496716705767610),(302,5030634339535307484567301300551855),(303,1053937981860438154),(304,1053944578930204810),(305,30226576990136339175899164),(308,136349642924089),(310,264949393471234821048244518918),(311,269902968529905427266192924715),(313,9187564045425337557070),(314,8634112174270958796864),(315,1085496716772851885),(316,9150666037733089607712),(317,66528037429280),(325,1117005967889399840),(337,960738189015586725192555298833),(340,864774695030104087),(341,1823976541990764550),(342,2271877482961575959455378239143952),(344,1085493966584275117),(351,34760380900121621943664672),(352,12323506018407911579727),(353,85219869155383),(360,1841990940500246534),(364,2176972536115204710426),(366,1396148323769171987),(369,4243233054552072863763),(370,2312442300355490579888528234397714),(372,102816485367922),(373,102816350888050),(374,5903674239153686896663),(375,131955220480054),(376,98968060182643),(378,34155844162791320274092061),(380,1058448728716075162),(382,837755302262030369),(383,72543592795026647973027871),(384,517972784979566639),(385,7121253952754260508705),(386,32040297801453765893636102),(387,61146942257474661218891842470801997904),(388,594280739692380563466409476127),(389,5387097863744825597983),(390,9150512885651294593079),(391,9150666030031139512352),(392,15090724700481686593546),(394,1116998266073382944),(399,432),(404,61146942257474661218891842470466420808),(405,164715775311125497603479633633888740458502),(407,30226576990133590396829724),(409,409868250168680467),(411,63228025987101),(412,1824012830304206920),(414,1121528812326428718),(418,62126769307665),(419,1058466873409667279),(423,30225322453890247807942662),(424,284757342565237714870157443103),(425,8043618171440163872792),(427,1540294300586934342),(430,1747451636638908488),(434,1441214007528063023),(447,15201234088613458075680),(448,175926222979104),(449,175926222913568),(450,1441187618644951072),(451,1053944571010342955),(452,16443531378),(455,9150666030027985248288),(456,1117024653345677344),(457,1085496717980942542),(458,13872496541113814548536),(459,196828017057827),(460,193522167316512),(463,74960485203562970760036384),(464,1121528809910419486),(467,1585329197416120397),(469,9150449830858599030816),(470,14832853192),(471,1121526064285843656),(479,12027736546106405347334),(481,8560329705973458714759),(482,235852157026383),(483,8892371099300566261929),(484,1117005962654892064),(485,247613398103517339262421909510),(486,9003096596441435095246),(492,1058470170803527726),(494,193519415459865),(495,72846451592382538562387998),(496,33801217360022313011377338762068873468206637219874),(497,247613398214215838445227622410),(498,544998782736457753),(499,11437499272096353927199),(500,105563317338135),(501,62129386946608),(502,343),(503,1837523629186318408),(504,534848433988481306033139097735),(505,9187564034978701901982),(507,96217938378768),(508,1288155944110522399),(510,1751918947952836614),(511,13355924648407215857675),(513,63228026224662),(515,106114147655827),(518,1085473624411078809),(519,1117012568382341152),(521,176477790994464),(522,886437612163876186140134916160),(523,9187559541275551695048),(524,842269348257161331),(525,1630361895557537869),(529,9187564032779678744752),(530,1058448727440711795),(531,4021867640762111950892),(532,1116998271174115361),(533,7600927852612421271585),(535,67133519155187911042231414372339908647),(536,1116979579207753758),(537,7084207329024163233825),(540,1085495067505189033),(542,12987624833856393936928),(544,16644882547),(546,8892371099300633370793),(551,36558212031404031571848309955862192150),(553,6641602578040927420449),(558,62128313147424),(562,129208120270962),(563,1769933346462318598),(567,837755300316143642),(568,1116998270368808993),(570,1504313883556110415),(572,111229846284081118363385904),(573,63228496027733),(574,842271545871089778),(576,1058466873409265803),(578,20106885893416393068388679796971061282),(579,1504281447291805750),(580,15705333875),(582,120410684416114),(583,119860996235379),(584,8892389110398259101750),(585,121510733349021),(586,136903761952921),(588,8892123343588780605472),(592,15089702383366206349318),(595,475421871493868427837195763776),(598,7121231430358211436574),(599,1288079523354763275),(600,981886983817388059),(601,227056735281231),(602,930967483754975380807849967688),(603,8892398117600668303566),(604,66499000725603519040667782),(607,74960485077466579239960606),(611,12987219482404220510300),(612,255045873156951779398740230154),(619,1396182408629633049),(623,846816880412603439994594844697),(625,105563720712256),(626,837756402310529057),(628,72544035661049638226624600),(629,8670987648569691291822),(630,12322843926036474355739),(631,15235440754),(633,12618090917005437296662),(634,871580818505882146705422680094),(635,72846451646437280171016364),(636,986400482003247251),(638,98968060395688),(642,134705409843314),(646,981871590386647073),(651,14351814606019314769930),(652,117581244339748101895807014),(653,74962256118040382444666910),(654,986400482003206258),(656,120410617741466),(657,8523382166934332694682),(658,132505379938511),(661,7505387883296789250697935456788507),(662,47758178202940250400227358),(663,1117005970171084857),(664,1035907084434276383),(665,810744701695393960),(666,66526628151328),(667,12323506031606212542522),(668,193520221159456),(669,193519952724000),(672,194620672491619),(673,34458297014635613919461382),(674,16443416690),(675,5302231072),(676,15705358563),(677,2040035),(678,8892375605650315149510),(683,8043591158639566749789),(684,65893357062023359596052636),(685,98967590625448),(686,864793393640194081),(688,102810579066934),(689,74962256118040385196130334),(694,1058456975187476648),(696,1049465718582927530),(701,13892722734),(703,481941791085035599),(705,64473683330876377718920003313610309666),(707,8670956116774760267930),(708,1085494517749325969),(709,13282196226605859799080),(710,95665095450656),(712,596758130448736629617025425523),(713,864793393505976353),(715,1693419988130267224),(717,9187564045974623625361),(719,1121498023584948377),(724,132505379938449),(734,517973337956999210),(735,1639371844329504812),(737,8043645209524696244251),(738,98967926169768),(739,1414190210337841178),(740,981886983951794208),(742,10671415342),(743,1085496717511106767),(745,1121528814138654798),(749,1657386792527921232),(750,1657386792527724592),(751,1657386792259289136),(752,14161436786),(753,1085495068377948360),(754,136352327991353),(756,14351832620417824284678),(760,1099010816001925296),(761,11142698207316200529958),(762,12952453148),(764,837756402578964513),(765,104576326593708772664172570),(768,14831714336),(770,15436898419),(771,8338914725095779025010),(772,396360752371597334),(773,6174736416),(774,30790016974870),(775,66524144877593),(777,1837523629790265373),(779,1116979579208007713),(780,614087780800692631159679533176),(781,1675405039931916340),(782,508942495779250208),(783,48383209693215),(784,6125901788082387373775800200724527),(785,63779392602162),(786,1117022464725647475),(787,413),(789,66528238829624),(790,420),(792,416),(795,428),(796,424),(797,1085496717511090376),(798,1085466478256726191),(799,113652751966364216383438932),(800,32438948806682),(801,129757070663794),(802,199018785882147),(805,8043483057952845250653),(806,1085497266461343889),(807,193528878538784),(809,486447589735653418),(810,17594266632214),(812,14942272559708702466054),(814,70730278001253119375802483),(815,990912328773484659),(816,986399381619105906),(817,66524816015392),(818,517970588104065103),(819,1441214007527989280),(820,83567246057496),(821,36574212409954727765934112),(822,9150670557277448773747),(823,103367400792108542334525471),(824,14315123789751604543522),(825,224307083681868),(826,8855473096551423475744),(827,6368924221388166768519781139169286),(828,15089887040847405711394),(829,827018908498941248195428933721),(830,58336906516566133531943047),(831,3514655),(832,3547451),(833,227053110968362),(834,4198936680568979910094605915717662),(835,1080969474289303585),(836,1080950782457413665),(837,1950094375933706257),(838,4482917660280064795871778228568211),(839,1080969471201837088),(840,1747451637243011144),(841,569514683580674177736215101471),(842,3186967),(843,1540297599927050262),(844,72544183289052020098359408),(846,1080977721767641200),(847,503637012683250568798615480422418822086662),(848,3383583),(849,292760367212609568),(850,9150125555743248048159),(851,1058466321841143872),(852,720663361889706131),(853,1504264404861575242),(854,5906235424),(855,14794739135668052885538),(856,981886975428763675),(857,70729281728434558066852000),(858,3187043),(859,842261101920067731),(861,842269347921617011),(862,86869472591902),(863,2398292928205697630240),(864,102265050808351),(865,106113476460577),(866,3154460710),(867,32438411845661),(868,3547439),(869,188021186420761),(870,12323479010009252757583),(871,7121100817171582337057),(872,1625818158386462726),(873,10552240204142950481951),(874,8043645209524696252447),(875,1441187618107924497),(876,13245271208861257801798),(877,136355549659190),(878,3547447),(879,911198831170329059500549857310),(880,58829979648079),(881,517972787932479526),(882,63779392733266),(883,6174670880),(884,13208332681418425950255),(885,711631418656292894),(887,15200662114418351669265),(888,292760367212576800),(890,3547457),(891,1035933477075992609),(892,8670951612621752713350),(893,3506368),(894,3318109),(895,864793390754562074),(896,8855148803294197186590),(897,12987588770973104914464),(898,711649014735487006),(900,3959832602),(901,14631444683),(902,9150666037732686905376),(903,10671497262),(904,3481935),(905,3514703),(906,698121168120897578),(908,132503030603822),(909,886401642377635721902182293551),(910,87420973490230),(911,58827831918639),(912,3449175),(913,869290946088607889),(914,3514711),(915,7018421895296153359879682633490458),(916,106113475756062),(917,1085494517749383337),(918,48383813427217),(919,3514715),(920,6369290704535133238451407776104475),(922,1085496717980950733),(923,8120926240),(924,1035908187906162790),(926,8892389103802531561616),(929,51509958133621389988142747642973274122),(930,810744701695385768),(931,1080944184179867760),(933,4464625538324551729184),(934,106394622792138291382370336),(936,50033148035101),(937,990912327095312498),(938,36574175471417938279972902),(939,3481959),(940,517972787932512298),(941,26391433527334),(943,1103514413884366962),(944,1116972981198831736),(945,74961886831853401058754592),(946,33801217360022313011377338762068873467106387312672),(947,986391134678106271),(948,116010557792371),(949,3481963),(950,1585329197415661585),(951,1116979573368815646),(953,8855148803292720791582),(955,321),(956,1053922586415644778),(958,74962256307231160689868920),(959,3959767066),(960,1639371844329545772),(961,58492969225639655777975734409194569816),(962,1085497266796880017),(963,9150449838554173669406),(964,206724829847640),(965,1585329197147611168),(966,9150566950837860884512),(967,6490985164274471726193355281408032),(968,74962293205216857603391603),(972,56628540211247),(973,1085496717511033013),(976,2765620475869760082210428864170644046673608735),(977,52174531574135881825906637257998450720),(978,1558295503815794717),(979,122105197422654854925770786),(980,986403780672577695),(982,8120926288),(983,1058466323049701515),(984,4243233078743476396079),(985,106394622638973023098208288),(986,8892393599154747941024),(987,1117025213437550707),(988,8633918497494601515146),(992,1053958323832209555),(993,102816485294234),(1005,14026743900),(1009,2039922),(1010,36573843430029008950460454),(1011,57181517660198),(1015,66499000275189672045895722),(1019,810742502202212376),(1023,481935193277063238),(1026,99516406693921),(1028,98967590600758),(1042,1035948324778795213),(1043,5756041755717075517473),(1055,11585348008035242885159),(1057,11745353782),(1058,98417969029258),(1060,48362899538327224908726326),(1062,837749804301860922),(1064,864771402066083904),(1065,63225878470682),(1067,927821796849270862),(1069,981883686357368922),(1071,9150566947543755210784),(1077,1085496717980688559),(1078,1892466),(1079,277330306866150144393750085666),(1081,85772108693537),(1082,87418758373430),(1083,8633913992795529773222),(1086,120411087610010),(1088,614090803520885369427733446712),(1089,842260551895662646),(1090,8670987648019868237962),(1091,770202957992124550),(1094,106114214731921),(1105,9150296677684942733342),(1126,66527433523256),(1140,106394622792091010771681312),(1142,83020846162008),(1150,1035926881885814886),(1158,56628540203050),(1166,1116998270368292880),(1168,8634067138824910782578),(1170,7084265881867237064737),(1171,1693419988130340967),(1172,196819561537571),(1176,12013682803),(1178,1117024659184681049),(1180,299615645461891771489036132384),(1183,74962256289177175332093982),(1185,8892371093803075444872),(1186,8486484160886587252763),(1189,70729060313450380912541810),(1190,1585317101915709472),(1191,15502876726),(1192,238048629882912),(1193,63228093358106),(1194,1080990364070625361),(1195,1080950781651853342),(1197,594245071879327059109264850984),(1198,70730241049186286936604787),(1199,35737886392352),(1200,544999334170386520),(1201,1058466873409683663),(1204,3547423),(1205,9150684067525970772082),(1206,11142297321521979711530),(1207,1441187618644811805),(1208,11806425149669892284448),(1209,1080983767806247005),(1210,9150670557277515841651),(1211,517946396431958042),(1212,11807033179050900578336),(1214,1585329197147168785),(1217,1360145915297792047),(1218,8120827936),(1219,12987624847049795174432),(1220,1504251209178538007),(1222,8634062628074497925234),(1223,11437526296992653131814),(1226,132506923630800),(1227,132506923581642),(1228,56630755057686),(1229,10536615994),(1230,93698613920561147794612262),(1231,1085496716370075823),(1232,86871955210270),(1233,3514721),(1234,2892097),(1235,70730204155719028157448218),(1237,2951834876849242365994),(1238,3449143),(1239,707150362641645626),(1240,1562812296576032794),(1241,3416379),(1243,91282754872004460325232678),(1245,6862904954082770862138),(1246,120410416455834),(1247,8634058098081557733406),(1248,5903674258397220945966),(1249,3481903),(1250,58830449360938),(1251,1117012564824948768),(1253,193522167414816),(1255,986372986695319574),(1257,86871821705350),(1258,80273610948662),(1259,2080587798),(1262,16643727414),(1263,916146359718113023418067058738),(1264,842260551895662682),(1266,238048629948448),(1267,916146359718113031114648567858),(1268,70730646814484620961644594),(1270,3383631),(1271,2892111),(1272,3416411),(1274,120410416455795),(1275,2744607),(1276,132506923425997),(1277,842266599142604915),(1278,579425458704447166655320440862),(1279,1035947768780996691),(1280,8634112174264918368306),(1282,13208413754460270542886),(1283,886437609507225274054932217886),(1284,3506241),(1285,8633787858466026315806),(1286,62129319829521),(1287,986399379404505203),(1288,66526359715872),(1290,8486340030308973068315),(1292,8043708243432174190624),(1295,1080959577744744480),(1296,1020135437826175646525613670425),(1297,5829855740962944966686),(1298,3449203),(1299,1035924683063902376),(1300,132502963200105),(1301,986375740105891990),(1302,8634062630277010899082),(1304,1035947767102824487),(1305,105563720646689),(1306,544999332492271641),(1308,50031738748959),(1310,128108541042822),(1311,932347388117860368),(1312,837712415536955408),(1313,3416435),(1314,1360145915297783846),(1315,96723216208178766948991008),(1316,9150639008432972570679),(1317,463903200903553035),(1318,35737282281489),(1319,58827831894042),(1320,4464621008333423632416),(1322,990912328639144095),(1324,8855220860884946976800),(1325,129207784136843),(1326,129207784259693),(1327,8892393606303452627088),(1328,15772434571),(1330,130306826453146),(1331,132506923581610),(1332,4464621016580431929376),(1333,134156593750236),(1334,864777997994369054),(1337,8634062628074900676755),(1338,203424281813093),(1340,15839494325),(1341,1414193508872806426),(1342,50033148305437),(1343,1747458235386396716),(1344,3416427),(1346,1585329197147226129),(1347,7342801794834034060705374474338346),(1348,1085497268072161425),(1349,12987377073200765804561),(1350,12765628834750780792858),(1351,864793386929291296),(1356,1058466323049865370),(1357,1040428282691272873),(1358,1504264403250577431),(1359,1080969473349263407),(1360,86871619592215),(1361,3449191),(1363,9150670557827942711496),(1364,1540287703315791951),(1366,8634112159971199967296),(1367,1117012564825276509),(1368,106115020226720),(1371,4362534944),(1372,129207314784410),(1373,1058466322915647686),(1374,7018253522754801600073995938955290),(1375,128654538801323),(1377,10604445719),(1378,7711657867097484288144),(1382,6530561776693970968593),(1383,136354072313945),(1384,70730646787462470421659686),(1385,517972784979550255),(1386,108203325485551235583762470),(1388,886435798775119739300476305455),(1390,14831779872),(1392,1053969871657287846),(1393,70730646814484620961644603),(1395,129207784661197),(1396,886435798775146760898240577583),(1397,8043618171435868438560),(1399,132506990485703),(1401,1657386792527921231),(1402,1585333594590093344),(1404,1053929184693141537),(1405,1288079523354763293),(1407,86871888756769),(1408,4243233054552609906714),(1409,87421510402081),(1410,614088989394430290376474165304),(1411,517964540789874717),(1413,1080899648321085472),(1415,114363102478471),(1417,1049444827861950624),(1418,1085481872358973600),(1422,1288059732145463322),(1423,13208413754460270772294),(1424,132506990739537),(1427,1396146674501828639),(1430,3408064),(1431,1116998273186873401),(1439,188021991727129),(1442,810742502202146832),(1443,986376289995956359),(1445,134704872964250),(1446,72846414545774203305271335),(1449,1020120928945452853645913292880),(1450,941365585442832528),(1451,1099010266179010764),(1453,120960977551387),(1454,120960976511003),(1457,1288114709270364191),(1463,121510666248348),(1467,1085495067505336465),(1471,62128581705807),(1473,8670987639222433071242),(1474,11142342363015744405542),(1475,35737819152409),(1477,1058470171944542378),(1478,33853944681719847509622818),(1480,123616834470152191827386402),(1481,1504261105521393743),(1482,183625354707023),(1484,103375480420976831448604742),(1486,13318999609771288756258),(1488,183623744012305),(1489,1630361895557636173),(1490,1085494515534741673),(1492,120960977158219),(1496,134156593627341),(1498,1085473625417654417),(1499,157233854021663),(1501,183626025984079),(1503,1414189110826254383),(1504,91277847448039477437923375),(1505,106115221422129),(1513,130306826453197),(1517,8634062628076712738963),(1519,120410080764061),(1522,8855274904080005603375),(1523,13651113095329869160503),(1528,120958292951208),(1530,11437499272096421175334),(1531,1414224298956513335),(1532,792727003308638254),(1535,13355929156955920621615),(1536,120410080534685),(1542,916146359274931756155043266610),(1543,1121528814205796553),(1546,1540279456575709215),(1547,8670951592277029036049),(1550,183626025787466),(1555,1630414672786972714),(1558,837768498281513018),(1559,986376289995923603),(1561,810742502202261534),(1562,864790096045736000),(1563,864787346394071104),(1564,99517547667602),(1565,7084391984856363483200),(1566,916146359718113004726369271838),(1567,101716571013289),(1570,131955220938833),(1572,132506923630768),(1574,96217938935824),(1577,12618608887591930101842),(1578,1053968764360220726),(1579,71032730812578761746538634),(1588,1585329197416046624),(1590,1053944579802652841),(1591,8892141388778314014750),(1592,132506923532469),(1595,3800389610588757950511),(1596,1117019159478525991),(1598,1035914785915191329),(1600,183625354698769),(1601,16644243545),(1603,113259898937422),(1604,128653061865561),(1606,134156593750109),(1607,8892199937224012447774),(1608,9187347845151808798750),(1609,127004197142558),(1611,1085473625149415478),(1615,837756402579759239),(1618,1085495067438088337),(1619,13208386729564038815782),(1623,13208337187767436369967),(1624,132506923434160),(1628,869289297358077982),(1630,1062978719843836079),(1631,1116991675178483832),(1634,869296994207989818),(1635,927828395059970182),(1636,124806650757288),(1638,7121271961655010533406),(1639,1117014218320576540),(1642,8855148803289835233310),(1643,1040437628540108969),(1644,8080516174183870578843),(1645,1035941174596657182),(1647,11437499272096421175318),(1649,1053941280395296874),(1651,927840490828922958),(1652,1035941169227751463),(1653,1396146674501730335),(1657,87421711753363),(1661,886440030384621480391785889822),(1663,544971292731113504),(1665,1085496716772778129),(1667,1058470171944280203),(1669,720663362091032723),(1671,1058466873409659027),(1672,1058466322915647623),(1674,4362534943),(1678,1085496718316142761),(1681,4362469408),(1682,11878801440),(1684,1049465168827113642),(1685,1558295504352665629),(1686,112443752355270242096021554),(1687,9187577559522083152025),(1689,1085469777194246313),(1690,869291496448450713),(1694,891425031574052344718489354278),(1696,11437526291494759424041),(1697,1085494517682217105),(1699,986391134543929499),(1700,503637843795665278203456558679590902759458),(1701,549957784193497929607120731413282958934050),(1704,1085494517279621265),(1705,544997684231667760),(1708,1116978473857392668),(1709,96718529974000387191210001),(1710,62126769430560),(1714,13208332681419029930031),(1718,136355548889177),(1722,85771571175457),(1725,864785697730699328),(1728,1116971876787626000),(1733,1085496718316085393),(1734,34155548960842945191600160),(1740,9150427321111833264248),(1742,981886976972283931),(1744,1693419987324641335),(1748,9150395803062139101241),(1749,1012665177679264895597375979554),(1751,102265856958522),(1752,4362469405),(1753,1080962878159519856),(1755,13651108582384392953911),(1759,105563720744993),(1760,981890282352779328),(1766,108203104088588605979025455),(1768,108203325476538536891441199),(1769,15235293352),(1770,132506386440369),(1771,8855364976073895190575),(1776,8670956114573656211590),(1781,86871888822305),(1782,1085496718316282025),(1783,1080990368231456839),(1784,1117005967486820430),(1785,62128313196576),(1786,1116994972370542650),(1789,869293696008462448),(1790,9187514482735061278822),(1791,788222854126764065),(1792,126454038577241),(1795,614090803521155593102628077624),(1800,981886983817895994),(1802,70729060313450381449445510),(1804,131951596798041),(1805,1080949682140225564),(1806,102264782659642),(1808,12483674283),(1811,11275575354),(1813,995415927058317345),(1814,981870490338172944),(1815,8080619765770251149339),(1816,837753103238774817),(1817,106394327428013047157358624),(1823,8486484144393913065499),(1825,8855473062466562695215),(1827,1414162721943052317),(1828,172634801659954),(1829,1116991675178483801),(1830,136351924822074),(1831,869290946692645017),(1832,1020120928945452853645913292879),(1833,1117012562409136157),(1834,981871590654828571),(1835,1116972981198831705),(1836,105563720712225),(1837,105563317993505),(1838,864787346394071073),(1840,842260551761551505),(1841,109412029908202684592807978),(1843,86871888109601),(1844,927847086958428193),(1845,120410617389210),(1847,1035933478015516705),(1849,7084261373319203307553),(1851,203417369329699),(1852,132506923581613),(1853,1085496717980680366),(1854,132505984000176),(1855,1035941176878358592),(1857,9150449835255571824662),(1858,8855365002467409100888),(1859,226503757791264),(1861,105563586428961),(1864,292760366205886486),(1865,1035933471706832938),(1872,15235244200),(1873,8855279415932480438384),(1876,12618036862264231256095),(1880,981890282486972449),(1881,927847086018904097),(1884,1053947876525031457),(1885,8892195431967533416464),(1886,856720400726683807567648915482),(1890,9187347845150869159969),(1893,1121502421832769696),(1894,1080983771161509969),(1895,8486290496760520163361),(1896,132506923376816),(1897,1080977170870444062),(1902,1116998271308333089),(1907,1116998271307816990),(1911,1117024661869035577),(1912,12618608857900418482255),(1913,1121502421430042769),(1915,9150666037728257966112),(1917,1932106368723574816),(1918,842269349062525062),(1919,1080990361922691111),(1920,1085494517749522601),(1923,1121528814205796521),(1924,8855301933380122583070),(1927,8080538682834816122944),(1928,34759974954640815620964378),(1932,126454441230359),(1933,1288061931168718877),(1953,1080977173152145472),(1954,103371201222221288081719318),(1959,1080966170586767418),(1961,1504317179809054790),(1962,1558308699096301594),(1964,1085462078800461854),(1965,132503030800430),(1966,12550651937),(1969,10551803352778595885085),(1974,8855301933380122443806),(1975,69520835334961875908943888),(1977,1878064270491967514),(1980,1085496718316134569),(1983,8634112156672665083962),(1984,105557411487767),(1989,9150301219222755262584),(1990,8633940996796946661425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1122267c19b0055 0x42a1e0c3c108d6 0x197c008802d805a 0xf04249896303d2) (w 0x362c61a410b8816 0x147c5198c7106ee 0xac26781731b7e 0xb473941e98226)) (q (w 0xfd432f80bd09fe 0x61c227843b01a2 0x28cc72c88c3109e 0x22fc31b871302e6) (w 0x50c0f488cb1e86 0x36fc45381130a3e 0xac0b984cf119e 0x36fc0c381130216))) (q (q (w 0x5cc0158a331cb2 0x3934305402b90da 0x115429a402d8a12 0x42e45588bb116e) (w 0x272c4ee8f631041 0x18dc39f867f0c16 0xb6284802d0c4e 0x7a64e5843d123d)) (q (w 0x38ac089851f0059 0x391a016c11302e6 0x22ec452882105be 0x2cbc78d8d58887b) (w 0x18dc33f843d0cc6 0x3da227c31f0d02 0xa4439584730376 0x348c18d82691b52)))) (q (q (q (w 0x12ac2528375156e 0xddc02b865d074a 0x44c0b9844f0f6e 0x2292016c02d0056) (w 0x8ac45040f7841a 0x2bca0ddc6270dda 0x6ea134c5510aa6 0x14bc68a427b84f6)) (q (w 0x66c01680f704f6 0x11dc2698c14805b 0x193c13dc7b700ae 0x224431b87250226) (w 0xac46786270e7e 0x2c021bbc02d04f2 0x120c1dc832b1c5e 0x39c60a861f08ee))) (q (q (w 0x59c31b872502e6 0x232445f837709a6 0xb442788a7119e 0xb601581130abe) (w 0x223a195c23d0699 0x9842b843778456 0xa442f685ef0b96 0x1692227c0011a46)) (q (w 0x2f469183f5049a 0x1a2c3e2807113aa 0xcc42278045070e 0x108418f80010cc6) (w 0x189c39f89cb0a12 0x227c42389850896 0x2a0431684d302d2 0xac08980f7165a))))) (q (q (q (q (w 0x1dc2c6444f805a 0x5a445086ef0f8a 0x3dc313862d09a6 0x15320b4c02d089e) (w 0x7ac291844f8b1e 0x4fc735848b0a4a 0x5a60cd8168827f 0x1edc09f446b819a)) (q (w 0x36fc51980711ce6 0x4244817308d6 0x4fe0158113005a 0x18444fa851f16ad) (w 0x7bc2ba85770b2e 0x11ac11083e71b7e 0x134c36e879d1122 0x233c09f831f0c4e))) (q (q (w 0x12240168169114e 0x21b4015811302e6 0x46416c896e805b 0x1952089c6270dda) (w 0x3741684135826a 0xc6209fc19101c6 0x357448f41698696 0x11ae6ce819685b3)) (q (w 0x12a473581150efd 0x202c28f897514d6 0x299c11b888f0d8e 0x133e235802d0c0a) (w 0x148e31b867f0da5 0x16dc2de834b032d 0x180c2fe86110cb6 0x148c28f805708ee)))) (q (q (q (w 0x223c44e889f18aa 0x1edc267862d144a 0xde2267c02d08d6 0x16a427d8c9f0972) (w 0x1704658879114be 0x1ddc11543798cda 0x133c27dc8bb0973 0xadc15e87a08a47)) (q (w 0x2b9c0b983790522 0x39ec0c684cf01fe 0x18142e085af0726 0x18443f7418d805a) (w 0x148c0c6851f14d6 0x18145338393046e 0x23e20c6c4cf005a 0x189c3768a390456))) (q (q (w 0x10f2291c4fb06f3 0x1a0431386ed0456 0x14fc48a454d863e 0x180c55b822b1492) (w 0x189c376805708ee 0x15322a8c62d144a 0x13ec16f85510a3e 0x133c0c685230f6e)) (q (w 0x102c086418d805a 0x6340168605132e 0x22940138896821b 0x9e30289970816) (w 0x299c11b812d1e21 0x133e302899707ea 0x148e11586830dd9 0x9c16f84cf11f2)))))) (q (q (q (q (q (w 0x265c11b840b021a 0x634016860514ce 0xc7c37a8376804f 0xde4235410d9176) (w 0x333c2814377821a 0xfd40bc81150232 0x22921bcc6370cfe 0xde44e2823d0eca)) (q (w 0x14fc3168aa3144a 0x242c43889151236 0xefa1bcc5d1005a 0x8f4261839d0eb2) (w 0x19c438384770a2a 0x17a425085010e66 0x142427381150232 0xcc419a80e5032e))) (q (q (w 0x10843c48663026a 0x19144c284d31396 0x189c3ce873f086a 0xcd644f86370e4a) (w 0x142458780bd13a9 0xfd44c289cb0896 0x189c39f8001066a 0x2cb43768a810456)) (q (w 0x4341bb83790c4e 0x14aa013c18d004e 0x1a9447c418d88ee 0xcd411580f8866b) (w 0x3e608686270dda 0xb6445287a31a45 0xc7c34088bb1216 0x136418343358b3a)))) (q (q (q (w 0x42c6f983078ef6 0x22ac22a88af0c4e 0x9c19a859d116e 0x1f1a085c02d1166) (w 0x189c377837980ee 0x181445b810b09d6 0xb401380f9066a 0x1bb4115889c8217)) (q (w 0x1364194439d8c4e 0x11546f98c6915ea 0x8ac44a43bf84d2 0x16740dd839d077e) (w 0x1cfc3768027066a 0x6ee01686270ef6 0x1f52235c16b0d39 0x147c70d44cf80ee))) (q (q (w 0x176c225834700ee 0x11ac37784cf0af2 0x16d42db82370d8e 0x6ec275840b0b5e) (w 0x181408586270ef6 0xb401380f9066a 0x145409f873a81f3 0x127c08983ff1746)) (q (w 0x3bdc452853f18d2 0x245448d891f11d6 0x42e313873f10e2 0xa84152801b0185) (w 0xfac58f83ff1746 0x2b5457a845518d2 0x227c44a889918aa 0x24a454086270e7e))))) (q (q (q (q (w 0x56c3168aa30af2 0x434085830f073a 0x3e45968a810722 0xddc273802d004e) (w 0x13fc2028b568037 0x17fc301861108ee 0x10f429f82df0a3e 0x289448a891b114a)) (q (w 0x30e18f86810c5a 0x1d1c085c0830089 0x44e000816b0722 0x1f1403b838f0089) (w 0x44c25c86270dde 0x3e400d810d0186 0x6e1bb802d004e 0x348c3b882930b7d))) (q (q (w 0x168a013c1970bd2 0xfba061c23d04d6 0xadc6bd40f987a6 0x170c08c8791101e) (w 0x3d411b877f022a 0x229c3028e7b14ce 0x170a07ac02d0036 0x16e02d81151752)) (q (w 0x229c305863515c5 0x45428185c2821b 0x5ae28486ff0227 0x2a042d083f5021a) (w 0x6ee4648aad165a 0x229c133805b0b8d 0x185416d89e880b7 0x14245d1805b171a)))) (q (q (q (w 0x232410a81bb021a 0x229c42780f5155a 0x2a8c2e888c7119e 0x2a0418f86810c5a) (w 0x436016801b165a 0x1e0426c83390ee9 0x1b9c305841b07ae 0x224428b8cde8377)) (q (w 0x106c1eb84d906ba 0x230c42786e70c16 0x12c453862d135a 0x16f45968a810b42) (w 0x16841fa816b118e 0x23245568b2d1502 0x46428f880e8097 0x229c2e3805b0b86))) (q (q (w 0x145424b862480b7 0x1424453812d0232 0x16fc3ba86fd02f2 0x16dc02d81bb1746) (w 0x174446788c30096 0xc7c34086370cfe 0x2ab40868b2d1502 0x6c07a88c9005a)) (q (w 0x2aec51c88c08097 0x16c225831480b7 0x2a8c46784150762 0x13aa02dc8bf0c5a) (w 0x190207ac5c300ee 0x8dc46085c30bf6 0x16bc2d883f50816 0x43631b872f114e))))))) (q (q (q (q (q (q (w 0x11843e480f502f1 0x16c08685b70bb6 0x229c30283bf117e 0x231c46788cb0af2) (w 0x19fc313877b0e7e 0x1674016804b0c6e 0x634089404b8036 0x464407851f1cd6)) (q (w 0x289445381150b86 0x16e5968a810c5a 0x19fc55688c902f2 0xb400d804b0c6e) (w 0x11542768c688037 0x23e425c8d9c8097 0x118a086c123025a 0x2aa426183b50546))) (q (q (w 0x211c2f484770e2e 0x108407380e50a02 0x272c4e787890a12 0x4541ce84d3130a) (w 0x189c3ce873f0dda 0xb42e886370e4a 0x44e086812301ee 0x128c31587631ddd)) (q (w 0x11dc26183d1065e 0x142421080e70a02 0x26144e58789139e 0x1cfc08c84e709a6) (w 0x18dc39286270f3a 0x43408a812301ee 0x6e089802d0036 0x3de55c8ed10a39)))) (q (q (q (w 0x43653585051cf5 0x2282089cb1d0db5 0x65a091c4d30ec6 0x3644ca401b8036) (w 0x43427f40d98726 0x32c404a83ad16aa 0x4362e086431da2 0x24420b5c7850089)) (q (w 0x63626986970f16 0x6ee284844b068d 0x11211ec9cb0732 0x1514535406f80de) (w 0xa8e15e864c8543 0x14d215bc01b0da9 0xc1e3138df3060e 0x39ac23b84d31551))) (q (q (w 0x134c7c08134861f 0x6e00d82b7119e 0xade1cd84210651 0xca62dc84210bb5) (w 0x275a197c19b0035 0x170c448833581ce 0x187c0b34347865e 0xdde73f88cf09a6)) (q (w 0xdda1cdc4b30ef5 0xdde00d832f005a 0x229c1f381f90af5 0x22440b98a33118e) (w 0xf46197802d0036 0x1141e9c1f91489 0x11b455d80771192 0xe9c19488c887df))))) (q (q (q (q (w 0x127428f84b512c6 0xfbc465857912c2 0xed460a847707a2 0x1c944d686c90762) (w 0x187c39f877b0f3a 0x189c31b862d063e 0x28cc4638dbf114e 0xd1c46784d302e6)) (q (w 0xb400d83771122 0x152c1c9401b865e 0xcbe314801a8653 0x127c39d85470a29) (w 0x216435686e7027e 0x1ac46ce8129025a 0xa961528384827f 0xa921a3cf4f1155))) (q (q (w 0xeec21f42a58646 0x12bc0d8877107fa 0x19fc3898a81129a 0xfec59683330e7e) (w 0x3dfc45a86270c6e 0x6c642588b31156 0x2c72199c6050725 0x22ac45b888f0096)) (q (w 0x19fc313873f115a 0x5e21bbc6370e26 0x19fc76688dd027e 0xddc51c813f8c6e) (w 0x6c3f1832f0666 0x17440d888ac8667 0x19fc09687268363 0x6c41c2c6370e5e)))) (q (q (q (w 0x180c2418742874f 0x14fc1ff80c3181a 0x225c4798d2305be 0xe9c478885911ba) (w 0x18b451289ad0362 0x4fa0d8cb2d1502 0xcbc0d88377070a 0x4fe00d87e30666)) (q (w 0x6420d8c67306a1 0xcce31b8713153a 0x39425089030361 0x151c0c881790666) (w 0x32c20d8c6370cfe 0x297a199c5c10b36 0xf821a8c5c115ce 0xdde29f8ab70186))) (q (q (w 0x18dc33f8bb7111d 0x1b8c5a68566870b 0x227444f8c55076e 0x14c415e8333041a) (w 0x1a4a15ec62d1546 0x5cc471803d0996 0x2ffc0728026874f 0x227c62a81910a8e)) (q (w 0xaf410680451cf6 0x17441c283a7072e 0x2cb4540862d1546 0x6c09f832f0c0a) (w 0x4fe1bb8d22804f 0x11dc5ab8bd30cb5 0xaf62ff86030c22 0x227444a88470361)))))) (q (q (q (q (q (w 0x18dc33f8385176e 0x1c8a013c027065e 0xdcc36041b18382 0x134c09a432f841a) (w 0x271416881ec86ef 0x18c454082410c8a 0xe16138887683db 0xb7c1b98bbf15f1)) (q (w 0x59c18f868102e6 0xe9c4cd85f8874f 0xe9e197817306f6 0xed64568e4d0805) (w 0x1c521d3c3a70089 0x120c17d8a990d3e 0x17fc0fb81f108ee 0x26b451283e70c06))) (q (q (w 0x39c16f862d0c1a 0x161c03889ae87a3 0x6643e382210782 0x59c0b98e4d0bf2) (w 0x59c1e8840b09ce 0x11419784eb0a7a 0x72400a4221874e 0x18b44d6801587ce)) (q (w 0xf0619783a782ce 0xcbc0b380e7076a 0x88631480450442 0xae4157880508a5) (w 0xabe0c3838d0566 0x5cc16f860d0636 0xcbc1dac16701ce 0x6641bc43d18442)))) (q (q (q (w 0x886110832f07a2 0x14ca056c51f0159 0xdac72784530572 0x2aa15cc18706de) (w 0xecc1dc8c15083a 0x18dc392861f16fe 0x18a472640498092 0x1c4c60e80490157)) (q (w 0x22ac45b89d70c6e 0x39c1e088af1096 0x886110832f02ce 0x66427281b10f8d) (w 0x1141978173076a 0xf943f541b18442 0xaac3a7842e8443 0xd3409284a10472))) (q (q (w 0xb7c4298bbf03fe 0xc7c340862d144a 0xabc02281f70392 0x18344d6831b07ce) (w 0xb7c07381730c5a 0xde62af832f02ce 0x350c03884071099 0x9ec45d43c18002)) (q (w 0x354424987250c52 0x6643e383c10596 0xde42fc81670c6e 0x9ee0b9832f0362) (w 0x12ac065805f07e1 0x14040f5884d094a 0x9ec0a181df019e 0x61c249817d022a))))) (q (q (q (q (w 0xb2c6a884e501ce 0x19fc0d881990f8e 0x5cc1bc85f90c6e 0x22b202fc32f02ce) (w 0x59c073805f0806 0x17e19783790156 0x84c14a81f70ced 0x4a41418a45102a)) (q (w 0xc7c34086c90232 0x17c43640cb8482 0x147c065868880bf 0x7dc0f683f50a06) (w 0x4540948125148a 0x32e18f86c902e6 0xc62067c3730961 0x1a0431689ad107e))) (q (q (w 0xdcc3694125863e 0x2062094c6370cfe 0x4640fc814386e6 0x9040948b01050e) (w 0xec02f831f0d92 0x46400a81668233 0x229200ac62d135a 0x2264450874b0fc6)) (q (w 0x11400a8119913a 0x18dc33f8bb700be 0x90448680ca82fb 0xec0be8167149e) (w 0x293a00ac045002a 0xec0228015019e 0x32e1b98a14802b 0x6f4067ce4f11f9)))) (q (q (q (w 0x5f640c836b06de 0x4a20d8ce4f19cd 0xfd43ac4129841a 0x5cc0be8c7c83bf) (w 0xcec12287f682fb 0x5cc15783430682 0x1ff41b7816e83db 0x32fa0b7c2af0d12)) (q (w 0xc6c02e86171c9e 0xdc415781ed02de 0x63c0ca817d06da 0x5cc00a8129030e) (w 0xadc373401580be 0x27743b1412988b6 0x5f60e7854282df 0x1c0a0e7c4db08b9))) (q (q (w 0xe9c02242138a12 0x307213dc3b5048b 0x245447184d30092 0x12647d88611222) (w 0x2eec3f882b91021 0x239a141c6370e26 0x1241418d6d1332 0x63c0b380e702e6)) (q (w 0x63e31b8713032a 0x20c03b848d0615 0x4540c780011532 0x59c07389d70fc6) (w 0x5402f832f04f6 0x7e40b4890c8107 0x59c3f1804882d3 0x12602f86370e26)))))))) (q (q (q (q (q (q (q (w 0x2a64038848d03ad 0x1f5402484eb0002 0x59c073811502d2 0x11400a827b0332) (w 0xcbc041862d135a 0x59c07389d700be 0x39c0b44015865e 0x143415c80448093)) (q (w 0x4b4258894502d2 0x540b380e702e6 0x17c197862d135a 0xcbc0b380e713ae) (w 0x39c15d8124802b 0x59c16f824502ce 0x289a041c32f002a 0xabc5588c6d0e8a))) (q (q (w 0x61c02f81730576 0x5cc02480ca825b 0x17c31689ad02ce 0xec0968045149e) (w 0x1fc2065c32f002a 0xcfc03b8c831332 0x2ac42998ecf1bfe 0xaec15781ed02f6)) (q (w 0x59c073818702e6 0x1f5416580f6825b 0x18b44d68049128a 0x4b4022819902ce) (w 0x20c065805f032a 0x561978115002a 0xcbc00a833502cd 0x17c41c48350802b)))) (q (q (q (w 0x170432182bb0f0a 0x17e41bd899a8093 0x5600a832f02e6 0xb5c36283bd04d9) (w 0xc64568857d05c2 0x22cc45781f915b2 0x2a8c4d688b5111e 0xaac124405f8c5a)) (q (w 0x24343cc804704ca 0x4a2023c0dd01c6 0x5e2041c6270ef6 0x37c41ca40cb822e) (w 0x239c47188eb061a 0x1fac26b88ba81bb 0x18145c140e383f2 0x2a6410b8077091a))) (q (q (w 0x395207bc0010816 0x54520411786e6 0x5407b81168253 0x1d421a808f0252) (w 0x14f427540f7822a 0x2a6423b80770c06 0x3a41828db6825b 0xb7c0968116831f)) (q (w 0x18b451280f71926 0x1d421a808f0252 0x11207bc015022a 0x4a403b811783ca) (w 0x20e441d8435011e 0x4b607b8075002a 0x21b20ccc681177d 0x1dc022819905be))))) (q (q (q (q (w 0x10d40478129063e 0x4b403a80151076 0x180468740f781ee 0x4a655d82170896) (w 0x14f437485731071 0x18b4551804509d6 0x4a403b83b1002a 0x4b603a80150253)) (q (w 0x34ac28784bd0c15 0x18dc39783731006 0x4b441980151056 0x281c4204199802a) (w 0x11243f18d030762 0x1e943a883f50896 0x18dc39783731006 0xc6416f862d1546))) (q (q (w 0x1b7441c81f90332 0x4b4419882b063e 0x4b600a8077008a 0x20ac09688531925) (w 0x4b603a80f7002a 0xec07b801501e5 0x1d40968077008a 0x4943468aa081e7)) (q (w 0x2cc15d82df13f2 0x9dc3828087091a 0x1b9c22589571a22 0x2a6428180110a12) (w 0x102c00a882b0002 0x1b9c2e08956810f 0x180c23b89630a12 0x8dc2da85b30a7a)))) (q (q (q (w 0x18b451282df12ee 0x1af207bc40b1056 0x49631b89a3047a 0x54043811501ee) (w 0x255c15d85ec810f 0x168437385b70896 0x141c28083f50a12 0x18b4512860308ee)) (q (w 0x32e2096c6311502 0x4b4505883919ae 0x4022837104c2 0x2efc00a882b05be) (w 0xb7c08a831f0d02 0x4b601d80151056 0x47c08e80e905a1 0x134c4018613139e))) (q (q (w 0x1f8c42083731396 0x208c41a86371346 0x47e08a80151056 0x666120890d1071) (w 0x21b410bc0151056 0x14741e7811e848b 0x21c0968115137a 0x9742f7411f81e6)) (q (w 0x20f4096c44b0576 0x20e4420874b130a 0x20d4022886d0fc6 0x47c4298245002a) (w 0x5441580870076 0x2d40c2408781e6 0x2040eb40b58292 0x74413e84eb016a)))))) (q (q (q (q (q (w 0x337c5f240b58002 0xa441c68e7d0636 0x260c0558158823f 0x1404284860b023e) (w 0x1b240c280d10022 0xec079831f0dba 0x21c05a8085008a 0x5660408120823f)) (q (w 0xec08f81151602 0x21c05a8085008a 0x1f8c32b896a823f 0x440408501016e) (w 0x4600080b5030a 0x2140228a4f02b1 0xec08f8011022a 0x2efa008c087016a))) (q (q (w 0xdcc401408785be 0x5664ab8751023f 0x2612122c5911ba5 0x1f8c3808841025a) (w 0x4b6022801510da 0x210439b850f023d 0x54419815901e2 0x177208fc01101e6)) (q (w 0x25b4230823714ba 0x22cc73d8be5116e 0x5663e380450c0a 0x157c3148e4d057d) (w 0x1b2445788ad02b2 0x566313877b063e 0x25b42ee84d104dd 0x1db414e8a85093e)))) (q (q (q (w 0x23c43e788f508c2 0x3440b48e3e8493 0x3d5408a818506e6 0x29845c183f50492) (w 0x268c39786051cf6 0xc7c36e86c90c6e 0x167402286270ef6 0x23d4638885a82d3)) (q (w 0x26145428509182e 0x23e43e78acf0e6e 0x23a2124c6371346 0x134c73d86b50d22) (w 0xafc29e854109a2 0x29d41b882491b6e 0x5640b4855f0c52 0x289431b89a3086a))) (q (q (w 0x5662ce80850c5a 0x5a616f82ed0631 0x4408f80f302b1 0x110407889b682b3) (w 0x2b6445986e90aca 0x18b455186c91efe 0xc7c3408045010e 0x22bc21a82be8493)) (q (w 0x924055855f115a 0x214022803b010e 0x3cc0ac831f0d02 0x271a055c11f0022) (w 0xdcc4b9415986e6 0x134c4e587890cd6 0x189c3ce86371346 0x1f74230891e8493))))) (q (q (q (q (w 0x92643689550492 0x92458a8dd31cf5 0x2143f181590896 0x2ac08f801101e6) (w 0x26dc0fc874c8493 0x155c0f28dae84bb 0x2614225836d162a 0x22ea130c0ff1396)) (q (w 0x268c0fc8261148a 0x11418f86c90c6e 0x2c541b688fc84c3 0x3fc13089870896) (w 0x1b2431b89a304ba 0x214022803b063e 0x92408f801101e6 0x46055886d0fc6))) (q (q (w 0x2ae18f86c91489 0x2aea079cc2f0ec1 0x173c31d85c115de 0x2ac46998532823f) (w 0x92673d82bb071a 0x84e05e80750425 0x20a4109808113a9 0x462109c001002a)) (q (w 0x84c1fa89c518aa 0xe1c01d86371346 0x20a405a8085008a 0x21d43564213802a) (w 0x544148213129e 0x3444e742139142 0x2044ea8149030a 0x410980f113ba)))) (q (q (q (w 0x52600880151052 0xfd4109c7a50be9 0x20a4421888f1706 0x225c302807b002a) (w 0x1cbc08c80151052 0x1964171425d8c6e 0x100456981d90992 0x31542de85a70b76)) (q (w 0x18c454088471132 0x46444e81fb03e6 0x21402283870156 0x20a4447825d0076) (w 0x4664508897002a 0x157c44c894f057d 0x46444b843510da 0xdb458a88088233))) (q (q (w 0xdc445283990896 0x46431b89a301e2 0x109a008c0110292 0xfac2ee826707b6) (w 0x32441c68291069a 0x20d41b883071082 0x1b9c24f831f0d02 0x189c769877b1be6)) (q (w 0x20c441c883d05be 0x4662ce80151056 0x52631b87130a6d 0x3bc42b8c2f190d) (w 0x7ce27389c1190e 0x976049807f0e8d 0x1fe4617807f0e71 0x13540f9825d1776))))))) (q (q (q (q (q (q (w 0x1cc62241f384fa 0x341c0f986ad04c3 0x4431b87130c0a 0x1ce401788fc83e7) (w 0x3804617836d0686 0x14242408371130e 0x7e46f9845518d2 0x7cc0228ce91dfe)) (q (w 0x268c36e814902d2 0x4408c8637063e 0x12046228600805f 0x3fc124411980ce) (w 0xbe302802f03e7 0xdb41b98ecb0099 0x5a2026c3710882 0xc7c36e88ad1462))) (q (q (w 0x4541b9846e8493 0x388444242678492 0x18145308605009a 0x38fa017c011005e) (w 0x3b4c4c2426f83f2 0x9ee00a82779082 0x8405c8e57139d 0x4540c2850101a2)) (q (w 0x7a4284870d10a6 0x46608c86371346 0x1fe0c2807f0241 0x10ec5f283f508f1) (w 0x4860c2812100da 0xbc314811904f5 0x374c0f941198022 0x134c07941f39bda)))) (q (q (q (w 0x104450740f39906 0x4620a6c00b029a 0xf8a08cc02f03e6 0x3dcc1ab8131025e) (w 0x1084293850b057e 0x18dc39286311d9a 0x5a453a81c902b2 0x268c36e8a2503d2)) (q (w 0x1c3431b831f0c5a 0x18a42af801504ee 0x7cc08c802f0022 0x2eec41e402f805e) (w 0x1c4c08cc8311072 0xb0c4ae412f8c6e 0x566022807914e6 0x22ac16f808713ce))) (q (q (w 0x18b4512831f0d02 0x22cc5dd88b684f7 0x87a141c6370e26 0xc6c1c68291172a) (w 0x127c268898919be 0x37cc22a826918d2 0x1b7431b89a30e26 0x87e313877b063e)) (q (w 0x87c34c807904b9 0x9ec1418087008a 0x54220862f025e 0x4418f86810076) (w 0x87c6b6427b805e 0x31141e486ad130a 0x1a04043804500e6 0x9dc01d870d063e))))) (q (q (q (q (w 0x18a40178011002a 0xaec359421f84f6 0x664141c04504f7 0xec00a882b01fe) (w 0xaec112838c856f 0x34403f88ac844b 0x1ec434b8665008a 0x22ac45988bb1c9a)) (q (w 0xadc31b87250076 0xaec1c2822480ff 0x21c0b4804503de 0x1b7401d82b700fe) (w 0x58a03fc31f0d02 0x58e15d82251562 0x11203fc0f100fd 0x3fc340827b177e))) (q (q (w 0x5441582df063e 0x3c0466242258076 0x18a445d89850896 0xa3a03fc07f01fe) (w 0x7bc15d827b04e2 0x1fc0438169008a 0xec18f86dd0d02 0x87c0178011044a)) (q (w 0x20e441a8306805f 0x20c403fc59d1926 0x1af400a8ed3107a 0x87e00a802f0022) (w 0xb2c5da831b0931 0x228c51184570f7e 0x1f8c42084d31082 0x20c46498839043e)))) (q (q (q (w 0x87e0178011002a 0x237c471802f0e95 0x89600888eb11ce 0x19ac26c808306b9) (w 0x9844c24083839e 0xf2a130c011039f 0x384074849b1496 0x1e245548347089a)) (q (w 0x7a40c683970cea 0x1e7439284d3130a 0x2bd43168aa30c4e 0x63602286371346) (w 0x89410f801104c2 0x18dc3898bba843f 0x87c130c915123e 0xdb40d8421f844a))) (q (q (w 0xc340398e068363 0x33a039c17b0362 0x1f8c10f40cf86da 0x87e017886d005e) (w 0x1240868dd51cf5 0x374c16387b48093 0x1262e080490726 0x4360178011043e)) (q (w 0x87e00a8ed30dd5 0x237c473874b11d5 0x73c0c6422591c6 0x5c41488182831b) (w 0x320c7278d35008a 0x8940c68ef7197e 0x1f8c436837106da 0xbc0868011043e)))))) (q (q (q (q (q (w 0x288c2068cb882e3 0x5441888411072 0x604022418d81e2 0x339c20682310fe2) (w 0x238c1e4844b06da 0x3fc18f86dd11d6 0x23f20e7c0f110da 0xdb40b18c2d022e)) (q (w 0x2a9a08bc0ff081a 0x87e25b80570746 0x182c23b844b0a12 0x45c6418ef10d5a) (w 0x63431b8725039e 0x21b407880ff0076 0x636436818c839f 0x8964558ce90155))) (q (q (w 0x217c055826f149d 0x112c1188373008a 0x63408b8c830d5a 0x3c407f803b039e) (w 0x44086817110da 0x18a444e402f805e 0x18dc38989dd1776 0x44450889505de)) (q (w 0x91473d410d805e 0x20a41b880491086 0xbc008810d002a 0x20247798486821b) (w 0x225444e86db06da 0x5c61b886370e26 0x5c60b886290db5 0x1f120c6c9dd0d59)))) (q (q (q (w 0x29cc0c684570e3a 0x84a0c6c0f1112a 0x1cbc0c6889707f6 0x225444781710c6e) (w 0x43401d80151052 0x3da008c011005e 0x140c07e8115037e 0xbe2058001002a)) (q (w 0x14243b681290f7d 0x5431b89a3005e 0xbe00a883d0022 0x20ac1b983371005) (w 0xbc00a8833002a 0x118470e86ac805f 0x1f7207bc8b70f8e 0x436641823d150a))) (q (q (w 0x4a62a5808509d5 0x5c605880810e8d 0x189c39f8129021a 0x4401781b9036e) (w 0x7c0c9410d8002 0x7c26a8352803f 0x6dc31b89a30253 0x43400881b30372)) (q (w 0x255c1cc402f805e 0x5431b89a30382 0x43430787e0821b 0x5441582df1082) (w 0x17fc5058838821b 0x10145ab86110c52 0x1efc3b6850901fa 0x268c41e81c1037a))))) (q (q (q (q (w 0x543168a250c6e 0x1dc06a40fd8002 0x273c4ab811500ef 0x1f8456184d507ba) (w 0x268c41582df01fa 0xbc00a810d0c6e 0x395403b40d58022 0x5441581c1037e)) (q (w 0x200c0de852c80ef 0x20cc03b89570ea2 0x44017801501aa 0x1f1c6fa8a8480ef) (w 0x17545e040d5916e 0x2140228bff1b9a 0x2a8c18f86c90a7e 0x3f63188a810c5a))) (q (q (w 0x1402086c9550d59 0x1844311847702fe 0x320c305850916ae 0x6dc06a82df13ea) (w 0x268c00880770372 0x43206ac02f0c6e 0x14245ab410d9c02 0x17fc70c86110c16)) (q (w 0x18a4086853f01fa 0x35407b82df13ea 0x1dc0dc81b70076 0xbc3168a250022) (w 0x6dc31b89a30252 0x4403b81b30372 0x4bc3148276805f 0x1ab203bc015005e)))) (q (q (q (w 0xa1206acc451906 0x1ef440c829d03f2 0x2eec08640f7903a 0x3543148c871c32) (w 0x311435686370e26 0x1dc00881b70372 0x6dc641402f805e 0x1de0dc8c450d5a)) (q (w 0x49440187511065 0x7040db81bd12ae 0xcb434240d5802a 0x1f8441c893f01fb) (w 0x43664988410862 0x1ab430581bb003d 0x4340dc81b31906 0x5431b89a301aa))) (q (q (w 0xbc3f1802f0022 0x3b4c03f8840803f 0x7c00a8831107a 0x7c0088077005e) (w 0x1d2a00fc02f0fc6 0x210441e8835005e 0x1f7203bc0151072 0x2a143c489550cd6)) (q (w 0x268c3ce8c830d5a 0x6e40db86370c4e 0x1fe017801100ee 0x14244b9882516ad) (w 0x182c47386110896 0x247c3968a350d5a 0x1fc3fe87d9126a 0x6cc0dc81b7003e))))))))) (q (q (q (q (q (q (q (q (w 0xbc436801100ee 0x1ab200fc02f0fc6 0x340c0e0844b0862 0x39242d8402f81e2) (w 0x1de2e082df0c0a 0x142473d838914d5 0x1dc1b984c709ea 0xc7c01789a30d02)) (q (w 0x3fc7ac882b0c6e 0xbe00f8011002a 0x1fe2698add18e1 0x3d640178ded1866) (w 0xbe00a801f01fe 0x32c476881111589 0x35673d82bb06da 0xe2c65885f1081d))) (q (q (w 0x3c406a86050712 0xbc0d981b9003e 0x374c06a410d8022 0x43400881b91bda) (w 0x2fd2017c02f003e 0x21dc0f78ca70c66 0xb7c02285ff0576 0x20e441581991416)) (q (w 0x2894551831f0dba 0x5407f8f590c5a 0x35410b812c81ab 0x35600f802f0076) (w 0x7043f0843101f9 0x3fc0788f5901aa 0x5441c801f0022 0xcb41c5849881ab)))) (q (q (q (w 0x443f588bb1bea 0x75207ec01f01e2 0x6dc01d80fd05be 0x436017801101aa) (w 0x28d406d832d01a5 0x1fe448a851108be 0x1e240f288190faa 0x182c356879d0842)) (q (w 0x21402280fd0c4e 0xec078810d1906 0x6e40db801f005e 0x21600880d50366) (w 0x7043df84570515 0x3c404288310022 0x2dda069c01f002a 0x233422587bf0aee))) (q (q (w 0x10c419688a30e5a 0x3c47ac80d30fc2 0x54418801f01fe 0x3bc43f840d3810a) (w 0x11dc10f40d5967e 0x1ab450c844b01aa 0x268c3d985091906 0xbc04286370e4a)) (q (w 0x34c0d981b9036e 0x21600f80f10022 0x228c2258f011971 0x547ac80f109a6) (w 0x34e00f80ff010a 0xb7c01781d50075 0x21b400881b701fa 0x1eea06ac08501a6))))) (q (q (q (q (w 0x11dc59f87f108ae 0x286435687b700ae 0x3543d985091906 0xbc31b87251346) (w 0x6cc0dc81b701e2 0x214069886d0022 0xdc4067401f803e 0x216c22c857e805f)) (q (w 0x6c46718db3168a 0x15e1b88e4f005e 0xaf2042ccd50f31 0x374445540d385be) (w 0x35645b88b31176 0x375c0be823f0305 0x281465787e7077a 0xb743168aa30af2))) (q (q (w 0x3f618f86dd03f2 0x5f404880e90039 0x292c6b28b950f32 0xb744738def0fb2) (w 0x1f7200ec6dd03f2 0x7407e88eb0052 0x2a8c31b8713063e 0x3a40be401d8c5a)) (q (w 0x292c6b289990053 0x6042bc87fc8123 0x4365f2879881fb 0x1faa092c1f902d2) (w 0x22d44cc811701b6 0x6043fd40db9156 0x7e407180ab1236 0x22ea071c31f0dba)))) (q (q (q (w 0x83a094cdf50442 0x954022412d84fa 0x5fe104804482fb 0x22a0c6c2030089) (w 0xa3c022408b84fa 0x6ee15d80448327 0xb320dec27d04bd 0x94c02241bf84fa)) (q (w 0x73e15980448383 0x1120eac28d0089 0xad402242038512 0x83e13e82ce8413) (w 0x211203cc0790089 0x9f43e0421384fa 0x87e13e8b82842f 0x1ee2110c6bb0089))) (q (q (w 0x2a6c022423184fa 0x94e61f8044848b 0x11212acc370089 0x14cc022425f98ae) (w 0x9c6626804484df 0x11213bcc390089 0x336402240238046 0xa1613e8e7a84f7)) (q (w 0x3852144c27d09d5 0x9f44a5428b84fa 0xa3e6948044851b 0x11214ec27d157d) (w 0x393c02242b385f2 0xade4218044856b 0x11215cccbd0089 0xf1c02242bb90d6)))))) (q (q (q (q (q (w 0xb2e4cf80448587 0x112166c27d17b5 0x351c02242cf974a 0xb8613e8a1e85a3) (w 0x1cf2171c63d0089 0x111402242ed84fa 0xbe613e8a5885df 0x11201fc03f0089)) (q (w 0x104022407d80fa 0x1a603480448083 0x17ca04ec09d0089 0x3bf4022430584fa) (w 0xc3625680448617 0x112196c27d09ed 0x106402242b18562 0xcd672e8044865f))) (q (q (w 0x11219bc8770089 0x9f40ba433b8872 0xcfe253804482eb 0x1121a0c6190089) (w 0xc4022417b82f6 0xd0e1fb80448063 0x1121a8cf790089 0x9f471041b18362)) (q (w 0x1ce039804484fb 0x11212ec25d0089 0x7b4022404d809a 0xabe157804483db) (w 0x1120b1c1630089 0xa8c02240cf819e 0xbe01780448547 0x11202bc0570089)))) (q (q (q (w 0xdc42b640459d96 0x37ac57f836d111a 0xd4e00f840b06e6 0x32bc3f286d9012d) (w 0xdcc6f5830d03f2 0xe6c57985df04d6 0xd4c4188cdb1da6 0x167441a8823030e)) (q (w 0x210441e857909a6 0x25e00f80151072 0xfd43d289a11005 0x1f9c035853d043e) (w 0xabc0fc86df19f6 0x1dec55189f10636 0x189c316863100ba 0x20f42bc80971066))) (q (q (w 0x210441c882b06f6 0x2bfa035c01f002a 0xdcc2a28c8f012a 0xcc03b865b14f2) (w 0xc7c340882b0b82 0x1ae00f801500d6 0x1de1b88c91055d 0x21418d8ccd0fc1)) (q (w 0x7e44158bf501f6 0x1dc3f180151072 0x1ac00f831f0dba 0x1ae03580f1002a) (w 0xc6c1578bc31781 0x20e40c3883d00ba 0x7c18f86c91076 0x54420882b00d6))))) (q (q (q (q (w 0x61c1e9828280ef 0x1b2441d88391056 0x1dc07f8015063e 0xaba03bc01f00d6) (w 0x20ec0cc857b1d8a 0x1dc00f882b00d6 0x2eec418406b802a 0x1c4c41c883d00d6)) (q (w 0x1dc07880150c6e 0xc0a03bc1d100d7 0x1e62042c36d1a6a 0x1d41b980850522) (w 0x3ee1b98872812f 0x1ac03b8075012e 0x68c40c4077803e 0x1d404bc7d506e6))) (q (q (w 0x1de00f806b00ee 0x6a20ccc70f0581 0x664387802f805e 0x7c0c386370e26) (w 0x7c0c3807300d6 0x1d1a039c07700d6 0x223467387611ba2 0x19c617836d00da)) (q (w 0x292c014419986e2 0x24406e40299aca 0x5a416e81991906 0x1e7436e8aa301aa) (w 0x61c313831f0c5a 0x2460fc806b003e 0x43436e81690039 0x204200ec1f9063e)))) (q (q (q (w 0x1f3442b81a3168e 0x1d543b0410d830e 0xa4463b41998e8e 0xedc0cc8b47010a) (w 0x61c61781f9021a 0x3dbc0d18810821b 0x3004042829118ee 0x311407d810d0822)) (q (w 0x1674035801f0122 0x1ce2048c07300ee 0x4360338c2f00da 0x6663fc819f0285) (w 0x2440cc810d012d 0x246035801f030e 0x339c2bc86271ca1 0x22347258cbf1b66))) (q (q (w 0xdc400f818706da 0x37407e8cae812f 0x1c8455187130f06 0x18dc39f879d0dba) (w 0x320c313831f0c5a 0x37404b801c81bb 0x76035801f030e 0x134c5bf850f0285)) (q (w 0x245448888f111c6 0x16740398091003a 0xb1c589401d80ee 0x744142832d1ba6) (w 0x61c07f84410092 0x7600e806b003e 0x13c40c2852911d9 0x87c23f83f504ce))))))) (q (q (q (q (q (q (w 0x18c44f881d10492 0x1ec05a87e30a96 0x74035801f030e 0x22dc23a88aa8093) (w 0x1f8c3028169043e 0x18dc389831f0dba 0x1ac0c380f103f2 0x1ce00f801d0092)) (q (w 0x43440c819f0ff1 0x19c38780731bfa 0x74035801f030e 0x339c0d8842a8123) (w 0xbc5ca8187008a 0x3c4622818702f6 0xc7c36e8124805f 0x3761b980f6812f))) (q (q (w 0x1f8c04b87d50346 0x1ac0c38091005e 0x18dc389831f0d92 0x7400f80f10092) (w 0x61c02687e2805f 0x361b6800c8093 0x37f471f8f730fc5 0x3bcc00680731166)) (q (w 0x124318818706e2 0x13600f801d005e 0x27fc4598d2b01b9 0x1343f18249012e) (w 0x1b244f8802f0092 0x61c078831f0c62 0x7600e806b003e 0x392c5a98579019d)))) (q (q (q (w 0x311415a825d197e 0x189c1b6870f01f6 0x740e883710506 0x7c0c3806b00f2) (w 0x1262e68826805f 0x14dc0e881590fc5 0x11431b81630e26 0x61c03581d1005e)) (q (w 0x3ea017c01d003e 0x744387836d00ae 0x61c1b88283005e 0xbe035801d003e) (w 0xec0f2810d0331 0x740358187005e 0x36c4594045803e 0x2a8c02280d51c9a))) (q (q (w 0x7c0c380750c5a 0x11600e802f00d6 0x1a043d880871165 0x204367404d863e) (w 0x61c00080fb185e 0x15e022806b003e 0x1ce08b80e30331 0x9040f28e430305)) (q (w 0x1c4c07d81170a6e 0x7c0c380570c6e 0x7401d802f00d6 0xdcc17e4045808a) (w 0xfec3d2814280af 0x35405581e51462 0x18c44f8862d1546 0xec0178077044a))))) (q (q (q (q (w 0x61c039801d008a 0xec017806b003e 0x1d44db4045803a 0x13445988ab03f2) (w 0x1b2407887e3010e 0xbc022831f0d02 0x76035801d0076 0x61c306830d1541)) (q (w 0x20ac157831b05be 0x74436801f002a 0x33cc03c884c805f 0x38c417e80458b9a) (w 0x21cc6178048809b 0x1be2035c18706e6 0xad42e6836d001e 0x1ac07d837103a2))) (q (q (w 0xbc03c81870e1e 0x4ec4ae406b803e 0x1260c38a730092 0xdb40d88b9310b5) (w 0x311402480fb06e2 0xcdc0e7800d03a2 0xdc40b4828303de 0x1c4c18f86dd10da)) (q (w 0xec0c3870f0c6e 0x1ac017870f009a 0x1b0a006c01f003a 0x1f841b68c33111a) (w 0xb7c00f83710c1e 0x210400e8c931056 0xbe00e8629002a 0x72024c15f0e11)))) (q (q (q (w 0x3bc426404d8c52 0xd1c45b8c2f0242 0x1dec0a681291156 0x1ae31b87130c4e) (w 0x1404673850916fd 0xe3423b82c51bf6 0x337c079831b098a 0x4540c280d10042)) (q (w 0xc7c36e836d0e12 0x53416f862d0e42 0x7cc13e806b06e2 0xbc05a801d10da) (w 0x1ae006801f030e 0x30bc107867d104d 0xdcc0358873010a 0x61c006837103e6))) (q (q (w 0xbc00e886d029a 0x1b4426406b803e 0x30b4446805680e7 0x15e00f812906da) (w 0xaac24184d30989 0x61411c80d11a96 0x454114834d03fe 0x7dc0f8837310a6)) (q (w 0x15c16f81690392 0x61c006855f06e2 0xc7c34086dd0b3a 0x18b45128a750e42) (w 0x1ac017801d10da 0x15e00e8629003e 0x30045a380531099 0xbf4033807280d7)))))) (q (q (q (q (q (w 0x1ae0c38c2f00d6 0xfec4dd80811155 0x4544a98f551c22 0x22b420180d1030a) (w 0x3934094806b030e 0x18c434089f1010e 0x15c01d802f063e 0x74436801f001a)) (q (w 0x36dc232400d809a 0x325c2f7401d8a7a 0x110431f836d0aee 0xce40788797114a) (w 0x1444225845f1142 0x2a2c29d897d0a26 0x6cc405889909aa 0x6dc3f481b90f8a))) (q (q (w 0x5441481670022 0x34313879d0e7e 0x228407888a4803f 0x1d44305846109ba) (w 0x13e2017c50f02ce 0x3c044ea80391286 0x25f422588a10102 0x13541ee800113ea)) (q (w 0x189c017873f112e 0x202c00f886d0416 0x1fa40dc87c50366 0x20a40b38011036e) (w 0x1cb200fc00d002a 0x22540db87e909aa 0x440dc87c5003e 0x3400a882902ce)))) (q (q (q (w 0x3b9c02e883c801b 0x3400d88411072 0xa8c51985228023 0x5616f85c1105a) (w 0x8ac3c887191465 0x189c4bb86ed022a 0x16c411b80150726 0x21044158605050a)) (q (w 0x1704006801b105a 0x31bc04a40158022 0x20b47338a3306ea 0x8ac01982a10b82) (w 0x4400a86270dda 0x3400d882d1082 0x22cc02e88b68023 0x1c3c6178432802b))) (q (q (w 0x1f7200fc1870b9a 0xbe4af82a70e1e 0x22ea01cc2471a45 0x560068b2f002a) (w 0x24e201dc1d10021 0x3459788a71c9a 0x6b4520404d9176 0x22dc453803b009a)) (q (w 0x10d4006801b1166 0x20c5518518809b 0xa0202bc5790c5a 0x12143648239052a) (w 0x1ae0fc8579063e 0x231c46788cb03a2 0x1674006884f1186 0x13602680110882))))) (q (q (q (q (w 0xc9c006815b0d1d 0x34528868e80e7 0xd940b84077864e 0x1ec19386270dda) (w 0x20e02680110076 0x11c2042c00d071d 0x20c01d808500ea 0x136008800d009a)) (q (w 0x232c7a18307117d 0x167400688c3118e 0x18da039c04d00e6 0x3d0c45f8083878a) (w 0x13a2042c00d118e 0x344408c2f0e1e 0x6ac26986690b9a 0x1cc0428327030e))) (q (q (w 0x1ce0088079009a 0x134039826111d5 0x231c03588ca80e7 0x34453884f1186) (w 0x5d416e802880d7 0xd944888eff11ce 0x18b437686dd1546 0xc9c00a8627063e)) (q (w 0x1104026807300d6 0xa6c63b40158b3a 0x23ac48f891508aa 0x1340398015119e) (w 0x3aec6584015801a 0x134c356844b08ae 0xe62014c00d117e 0xa2026c4d302c2)))) (q (q (q (w 0xa600a803b0972 0xaa4225801f01b1 0x18b44cc80831546 0x231c45f8e7f09a6) (w 0x5401481d100f2 0xcd200fc00d0022 0x19a43878d751a16 0x7c01dc1870356)) (q (w 0x7e008800d0052 0x190c0b58ba10fb9 0xa631b8713076e 0xe24225860114d5) (w 0x2a8c014839301b2 0x23ac1db85c10c5a 0x233c48a803b03a2 0x1104008800d003e))) (q (q (w 0x112c1cc401f802a 0x15a42bb89950053 0x1bec31689a31546 0x231c0fc82850a7a) (w 0x7c00688cf001a 0x1ce25c806b802a 0x15a42bb8d251891 0x20e48a862d1546)) (q (w 0x20a043c24b11d5 0x14f4035807318f2 0x1ae00a801f050a 0x14943d685451919) (w 0x1f9c2bb89950896 0x22fa039c00d118e 0x233c0fc80730496 0x14f4220800d118e)))))))) (q (q (q (q (q (w 0x1ce00a801f050a 0x29ac4ca85090fb5 0x18ac46686110aee 0x54193808389a6) (w 0x1d4043407380e6 0x1ac039891508e2 0x5400f82850a7a 0x4da008c011001a)) (q (w 0xd2c486401585ba 0x263c18b80e9069e 0xa5c18f86dd03f2 0x3a2a00fc327013e) (w 0x3b4428406b9a16 0x1d1a039c5cd067e 0x2edc41640878b9a 0x3418f89690123))) (q (q (w 0x25e5dd88be812b 0x1f8c30280f50dfd 0x13fa055c011001a 0x11dc3f18103015a) (w 0x266410283f50a52 0x2ac7348e7f0d56 0x1c4c04a8a3301ce 0x20b446388cb0c6e)) (q (w 0x20aa04ac011001a 0x2ae18f8969176e 0xb7c593857b1e11 0x1b74006895f0156) (w 0x20d401c40b5863e 0x167405a80ab176e 0x3459689b3012a 0x443f1831f12d2)))) (q (q (q (w 0x33e013882a816b 0x3401340d5801a 0x18dc38980950232 0x2d600887e3016a) (w 0x1aac1fa8bf70b69 0x18140cd857b1062 0x26cc2ae8a33012a 0x1a1c31b8713165a)) (q (w 0x1f8c00680b51cde 0x74404b40958022 0x1c4c00688c71196 0x74404a40978c6e) (w 0xa9c54e8342816b 0xc7c36e895f19be 0x221206cc6370e26 0x6bc5158185110e))) (q (q (w 0x215c506873881b7 0x173406d80ed04e2 0x1a0446f803881b7 0x91c7434039863e) (w 0x167401c826901bb 0xc7c34086270ef6 0x21a01cc7e301b2 0x1e40a480390162)) (q (w 0x25404b80b50022 0x25e3878e8a8073 0x36619a80b101b6 0x2d406c870f1cb5) (w 0x2542a58079001a 0x24201cc0390022 0xbfc41e4091801a 0x1f8c14480911aba))))) (q (q (q (w 0xe418f89690a96 0x1e4c30d40918022 0x128c17d80e907fa 0xc6416e813109e2) (w 0x3dcc23f8be70626 0x231c46082df03f2 0x18c400688a7109e 0x18dc397831f0dba)) (q (w 0xff204ac62d144a 0x160c7b980130262 0x23d43a38bf505ba 0x21a405888b71dfe) (w 0x87c1fa80951aba 0x1814144807b14ea 0x1b7436486310c5e 0x443168a25063e))) (q (q (w 0x4401c80910fc6 0x37cc4c483188027 0x22fc7a182df03f2 0x3445388c71196) (w 0x18dc389831f0dba 0x15542a785fe8123 0x3666ae8090816b 0x292c16e80e907f9)) (q (w 0x95c5fa83190b06 0x240c48888b71dfe 0x1b2404880d910d2 0x4c3f1831f0dba) (w 0x9c0110072 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14698537099),(1,1787947744971800582),(4,98967590600839),(6,1581242),(7,98967590600851),(8,1117021915640709175),(9,8855495627749336735776),(10,589420569120303994612673000289874215190561),(11,75264487762128770334032072),(12,14563565622),(13,136352328269855),(14,111834309324524156749307959),(15,36573806523017417527320623),(17,8633913992795328143406),(19,62266764097610463937036319),(20,193528073232416),(21,9150643533478849101855),(22,1117019714067316767),(23,614066318714605818045731815456),(24,72846451466280099056566305),(25,132505983500321),(26,1080984319642722416),(27,9187428918740993122419),(28,8855495627749336735790),(29,864778543991996449),(30,136905372663886),(31,71031291678273249297186862),(32,74961887160647514367918126),(33,15704342561),(34,6862904954082636021806),(35,2150190451166623591223145204506647),(36,418867204294189085),(37,106397795060085396328415259),(38,106394364519646932253474848),(40,864778549428363328),(42,58830448975883),(43,299615948062362642307487154208),(45,475425194379431181811578036251),(46,66528037625912),(47,579425458482892581333736218646),(48,157240564908063),(49,1116998271307612190),(50,8855491060922825105507),(52,136351992184878),(53,58034343015762250700029985),(55,9731891246),(57,475417337985142375431287603246),(59,72542411910644463166677024),(60,10671448110),(62,13892673582),(63,1085496714960248864),(65,132506922721336),(66,1080990368232063040),(67,8855153307994947452974),(68,8523238029752802369582),(69,927820697337643055),(70,87971601793047),(73,131956093378672),(74,4665494006916490971920314103423023),(75,864778550098903073),(78,9150517408498549981230),(79,4362534960),(80,1080951332012187760),(81,102815948431406),(85,837756396002271264),(86,995415924776263713),(88,131952066846832),(90,203417369485362),(91,98416425255046),(93,4169432585602509176864),(94,120960977551507),(97,13355924648405873598509),(98,6912860234),(99,105560767512640),(100,105563586494497),(101,1288047087694618635),(102,105557411495967),(103,510089331487818602846183964704),(105,7505085835300253040592220368363575),(106,62266542610580789856256032),(107,119307615756342),(110,560837515217280723669467259685911925211168),(111,2454456318477390952900492328697887),(120,16712081601),(124,15052993573043636371527),(127,16174653495),(128,6641602578040793202721),(130,911196413060111146336152584222),(133,13892640814),(134,69521315022408824151744614),(136,1085496717980836020),(137,86447346768483708343410714),(143,132506923524303),(145,74962256289156831816106016),(147,1067473522304442515),(150,126455045472303),(151,1080990368231833630),(154,986336699053498390),(158,74962256118040388954226718),(159,276899940642507605686058340110545448410308805036097568),(160,864793943195303969),(164,1080990368232063034),(170,8486484171882576412697),(171,981871590655615111),(172,4746626127257281260156618801602606),(173,544997681681326112),(178,247615816508527365535605973021),(179,442401),(182,10402357298),(183,9150620951153979342880),(190,129205167022126),(191,127004801294382),(192,11437526317883374034969),(193,3221610538),(196,1558308699163549722),(197,1657386792527601681),(198,92919940833326),(199,503637012845616319351798053490180738924554),(200,2147737622),(201,96768433111086),(203,2147737626),(206,4243160996958571937803),(208,1117005970171084832),(210,127243907144467898371072022),(211,544971292730982431),(221,132504104607790),(222,1053936882281431087),(223,7084346956007787855919),(224,102815813951534),(225,30238717501466),(232,13892837422),(233,94018043199622),(234,11476983854),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,914293953456300074),(240,9150666030033287381040),(242,481941788937347119),(244,12987624852554332733472),(245,14228750536),(246,9187347768726421495832),(250,13208413748962376736809),(255,172627285393419),(256,10847144907794660253702),(257,11879669806),(258,5503500310),(260,97318121644078),(262,3691249695),(265,98417767432239),(266,1612345298024603689),(267,1053958323831988271),(268,4132543599405718667321),(271,8670987639222432776239),(272,842257802042695726),(273,4192704813265424706148287491633580506958127138),(276,9150566931048664883227),(277,1441218405574565920),(279,132506923434153),(280,8633918497493259206703),(281,75264635254997320633229446),(286,12987566294214372171808),(290,1040428282355720238),(294,32946032782360415232712738),(297,101716235460654),(298,864778549427961902),(300,1058470170803527819),(301,1085496716705767610),(303,71032730812578761746235438),(305,30226576990136339175899164),(310,264949393471234821048244518918),(311,810744701494034478),(313,9187564045425337557070),(314,8634112174270958796864),(315,99516473819182),(316,9150666037733089607712),(317,8080516174183534911534),(322,1085496717980680239),(324,8670987648569691291695),(325,70729060223373990318620719),(326,70729060223369592003510319),(327,1049465168827072558),(334,128654404575279),(338,11806425149669825126432),(340,864774695030104087),(341,1823976541990764550),(342,2271877482961575959455378239143952),(344,1085493966584258606),(345,1058448728715903022),(347,10670751790),(348,1062978719843835950),(349,1085496717980688430),(350,916148173254425419994167525426),(351,34760380900121621943664672),(353,8892371099300566212654),(357,1085496716370075694),(358,8634062628076712517679),(359,1085494515199189038),(360,986391134543765550),(364,9150665990445566648352),(366,1396148323769171987),(368,1080943079768580128),(369,1085466478256726062),(370,2312442300355490579888528234397714),(372,102816485367922),(373,102816350888050),(374,8892389103802531315759),(375,8892371099300633321518),(376,98968060182643),(378,34155844162791320274092061),(380,8855085709464812511264),(384,517972784979566639),(386,11142698190821445197862),(388,594280739692380563466409476127),(389,842267148361449518),(391,103371237958104891234508879),(392,15090724700481686593546),(394,1116998266073382944),(399,432),(404,1121528814138769614),(405,1414189110826254381),(407,842260550821765166),(409,9187564045424867541137),(410,864778549427814433),(411,8633913992795328397358),(412,1824012830304206920),(413,1085495067505139758),(414,1121528812326428718),(416,614087780800692615215955509294),(418,62126769307665),(424,1085496718316085294),(427,1540294300586934342),(430,1747451636638908488),(434,1441214007528063023),(443,986354840995356694),(447,15201234088613458075680),(448,175926222979104),(449,175926222913568),(451,1053944571010342955),(455,9150666030027985248288),(456,1117024653345677344),(457,1085496717980942542),(459,196828017057827),(460,193522167316512),(462,1035894441594331168),(463,74960485203562970760036384),(464,1121528809910419486),(469,9150449830858599030816),(470,14832853192),(471,1121526064285843656),(479,911230258850787000569763061792),(481,8560329705973458714759),(486,9003096596441435095246),(492,1058470170803527726),(495,72846451592382538562387998),(496,33801217360022313011377338762068873468206637219874),(500,105563317338135),(502,343),(505,9187564034978701901982),(508,1288155944110522399),(510,1751918947952836614),(511,13355924648407215857675),(513,63228026224662),(521,176477790994464),(523,9187559541275551695048),(525,1630361895557537869),(529,9187564032779678744752),(530,1058448727440711795),(532,1116998271174115361),(537,7084207329024163233825),(544,16644882547),(551,8892371099300700692678),(563,1769933346462318598),(568,1116998270368808993),(573,63228496027733),(574,842271545871089778),(580,15705333875),(582,120410684416114),(583,119860996235379),(584,8892389110398259101750),(586,136903761952921),(588,8892123343588780605472),(604,66524816007200),(607,74960485077466579239960606),(623,846816880412603439994594844697),(625,105563720712256),(631,15235440754),(633,12618090917005437296662),(636,986400482003247251),(637,9150422765828649181216),(638,98968060395688),(651,14351814606019314769930),(653,74962256118040382444666910),(656,120410617741466),(663,1117005970171084857),(666,66526628151328),(668,193520221159456),(672,194620672491619),(675,5302231072),(676,15705358563),(677,2040035),(684,65893357062023359596052636),(685,98967590625448),(686,864793393640194081),(688,102810579066934),(689,74962256118040385196130334),(701,13892722734),(703,481941791085035599),(705,64473683330876377718920003313610309666),(708,1085494517749325969),(709,13282196226605859799080),(713,864793393505976353),(719,1121498023584948377),(724,132505379938449),(734,517973337956999210),(738,98967926169768),(740,981886983951794208),(742,10671415342),(745,1121528814138654798),(751,1657386792259289136),(752,14161436786),(753,1085495068377948360),(754,136352327991353),(756,14351832620417824284678),(770,15436898419),(771,8338914725095779025010),(772,396360752371597334),(773,6174736416),(774,30790016974870),(775,66524144877593),(777,1837523629790265373),(782,508942495779250208),(784,6125901788082387373775800200724527),(787,413),(789,66528238829624),(790,420),(792,416),(795,428),(796,424),(802,199018785882147),(805,8043483057952845250653),(806,1085497266461343889),(809,486447589735653418),(810,17594266632214),(814,70730278001253119375802483),(815,990912328773484659),(816,986399381619105906),(817,66524816015392),(819,1441214007527989280),(823,103367400792108542334525471),(824,14315123789751604543522),(825,224307083681868),(826,8855473096551423475744),(828,15089887040847405711394),(829,827018908498941248195428933721),(831,3514655),(832,3547451),(840,1747451637243011144),(842,3186967),(848,3383583),(849,292760367212609568),(851,1058466321841143872),(852,720663361889706131),(853,1504264404861575242),(854,5906235424),(855,14794739135668052885538),(858,3187043),(859,842261101920067731),(863,2398292928205697630240),(866,3154460710),(868,3547439),(869,188021186420761),(870,12323479010009252757583),(872,1625818158386462726),(875,1441187618107924497),(877,136355549659190),(878,3547447),(880,58829979648079),(881,517972787932479526),(882,63779392733266),(883,6174670880),(884,13208332681418425950255),(888,292760367212576800),(890,3547457),(891,1035933477075992609),(892,8670951612621752713350),(893,3506368),(897,12987588770973104914464),(898,711649014735487006),(900,3959832602),(901,14631444683),(902,9150666037732686905376),(903,10671497262),(904,3481935),(905,3514703),(908,132503030603822),(909,886401642377635721902182293551),(911,58827831918639),(914,3514711),(915,7018421895296153359879682633490458),(916,106113475756062),(919,3514715),(920,6369290704535133238451407776104475),(922,1085496717980950733),(923,8120926240),(924,1035908187906162790),(931,1080944184179867760),(933,4464625538324551729184),(937,990912327095312498),(939,3481959),(940,517972787932512298),(941,26391433527334),(943,1103514413884366962),(944,1116972981198831736),(946,33801217360022313011377338762068873467106387312672),(947,986391134678106271),(948,116010557792371),(949,3481963),(951,1116979573368815646),(953,8855148803292720791582),(956,1053922586415644778),(958,74962256307231160689868920),(963,9150449838554173669406),(964,206724829847640),(965,1585329197147611168),(966,9150566950837860884512),(967,6490985164274471726193355281408032),(968,74962293205216857603391603),(972,56628540211247),(973,1085496717511033013),(979,122105197422654854925770786),(980,986403780672577695),(982,8120926288),(983,1058466323049701515),(984,4243233078743476396079),(987,1117025213437550707),(993,102816485294234),(1009,2039922),(1011,57181517660198),(1023,481935193277063238),(1028,98967590600758),(1060,48362899538327224908726326),(1064,864771402066083904),(1065,63225878470682),(1067,927821796849270862),(1078,1892466),(1079,277330306866150144393750085666),(1086,120411087610010),(1089,842260551895662646),(1126,66527433523256),(1158,56628540203050),(1166,1116998270368292880),(1168,8634067138824910782578),(1170,7084265881867237064737),(1171,1693419988130340967),(1176,12013682803),(1190,1585317101915709472),(1192,238048629882912),(1193,63228093358106),(1195,1080950781651853342),(1197,594245071879327059109264850984),(1198,70730241049186286936604787),(1199,35737886392352),(1204,3547423),(1206,11142297321521979711530),(1208,11806425149669892284448),(1209,1080983767806247005),(1212,11807033179050900578336),(1218,8120827936),(1220,1504251209178538007),(1222,8634062628074497925234),(1223,11437526296992653131814),(1227,132506923581642),(1230,93698613920561147794612262),(1233,3514721),(1234,2892097),(1235,70730204155719028157448218),(1237,2951834876849242365994),(1238,3449143),(1240,1562812296576032794),(1241,3416379),(1245,6862904954082770862138),(1246,120410416455834),(1247,8634058098081557733406),(1249,3481903),(1250,58830449360938),(1251,1117012564824948768),(1253,193522167414816),(1255,986372986695319574),(1257,86871821705350),(1258,80273610948662),(1262,16643727414),(1263,916146359718113023418067058738),(1264,842260551895662682),(1266,238048629948448),(1267,916146359718113031114648567858),(1268,70730646814484620961644594),(1270,3383631),(1271,2892111),(1274,120410416455795),(1275,2744607),(1276,132506923425997),(1277,842266599142604915),(1278,579425458704447166655320440862),(1280,8634112174264918368306),(1284,3506241),(1285,8633787858466026315806),(1286,62129319829521),(1287,986399379404505203),(1288,66526359715872),(1292,8043708243432174190624),(1296,1020135437826175646525613670425),(1298,3449203),(1300,132502963200105),(1302,8634062630277010899082),(1305,105563720646689),(1310,128108541042822),(1311,932347388117860368),(1313,3416435),(1314,1360145915297783846),(1315,96723216208178766948991008),(1316,9150639008432972570679),(1318,35737282281489),(1319,58827831894042),(1320,4464621008333423632416),(1322,990912328639144095),(1325,129207784136843),(1327,8892393606303452627088),(1328,15772434571),(1330,130306826453146),(1331,132506923581610),(1332,4464621016580431929376),(1333,134156593750236),(1334,864777997994369054),(1337,8634062628074900676755),(1338,203424281813093),(1341,1414193508872806426),(1342,50033148305437),(1343,1747458235386396716),(1344,3416427),(1347,7342801794834034060705374474338346),(1348,1085497268072161425),(1350,12765628834750780792858),(1351,864793386929291296),(1359,1080969473349263407),(1361,3449191),(1363,9150670557827942711496),(1366,8634112159971199967296),(1367,1117012564825276509),(1371,4362534944),(1372,129207314784410),(1374,7018253522754801600073995938955290),(1377,10604445719),(1382,6530561776693970968593),(1388,886435798775119739300476305455),(1392,1053969871657287846),(1396,886435798775146760898240577583),(1397,8043618171435868438560),(1402,1585333594590093344),(1405,1288079523354763293),(1409,87421510402081),(1410,614088989394430290376474165304),(1411,517964540789874717),(1413,1080899648321085472),(1422,1288059732145463322),(1424,132506990739537),(1427,1396146674501828639),(1430,3408064),(1431,1116998273186873401),(1439,188021991727129),(1445,134704872964250),(1453,120960977551387),(1454,120960976511003),(1457,1288114709270364191),(1463,121510666248348),(1474,11142342363015744405542),(1475,35737819152409),(1477,1058470171944542378),(1480,123616834470152191827386402),(1484,103375480420976831448604742),(1486,13318999609771288756258),(1489,1630361895557636173),(1496,134156593627341),(1499,157233854021663),(1501,183626025984079),(1503,1414189110826254383),(1504,91277847448039477437923375),(1519,120410080764061),(1528,120958292951208),(1530,11437499272096421175334),(1532,792727003308638254),(1535,13355929156955920621615),(1536,120410080534685),(1543,1121528814205796553),(1550,183626025787466),(1555,1630414672786972714),(1562,864790096045736000),(1565,7084391984856363483200),(1566,916146359718113004726369271838),(1570,131955220938833),(1577,12618608887591930101842),(1578,1053968764360220726),(1588,1585329197416046624),(1591,8892141388778314014750),(1592,132506923532469),(1595,3800389610588757950511),(1596,1117019159478525991),(1600,183625354698769),(1601,16644243545),(1604,128653061865561),(1618,1085495067438088337),(1631,1116991675178483832),(1635,927828395059970182),(1636,124806650757288),(1645,1035941174596657182),(1647,11437499272096421175318),(1652,1035941169227751463),(1653,1396146674501730335),(1657,87421711753363),(1663,544971292731113504),(1669,720663362091032723),(1678,1085496718316142761),(1681,4362469408),(1686,112443752355270242096021554),(1687,9187577559522083152025),(1694,891425031574052344718489354278),(1696,11437526291494759424041),(1697,1085494517682217105),(1700,503637843795665278203456558679590902759458),(1701,549957784193497929607120731413282958934050),(1705,544997684231667760),(1708,1116978473857392668),(1709,96718529974000387191210001),(1710,62126769430560),(1714,13208332681419029930031),(1718,136355548889177),(1728,1116971876787626000),(1734,34155548960842945191600160),(1740,9150427321111833264248),(1742,981886976972283931),(1744,1693419987324641335),(1749,1012665177679264895597375979554),(1752,4362469405),(1755,13651108582384392953911),(1759,105563720744993),(1760,981890282352779328),(1766,108203104088588605979025455),(1776,8670956114573656211590),(1785,62128313196576),(1811,11275575354),(1814,981870490338172944),(1817,106394327428013047157358624),(1828,172634801659954),(1830,136351924822074),(1833,1117012562409136157),(1837,105563317993505),(1840,842260551761551505),(1841,109412029908202684592807978),(1844,927847086958428193),(1847,1035933478015516705),(1851,203417369329699),(1852,132506923581613),(1854,132505984000176),(1855,1035941176878358592),(1857,9150449835255571824662),(1858,8855365002467409100888),(1859,226503757791264),(1861,105563586428961),(1864,292760366205886486),(1865,1035933471706832938),(1872,15235244200),(1873,8855279415932480438384),(1876,12618036862264231256095),(1880,981890282486972449),(1881,927847086018904097),(1884,1053947876525031457),(1886,856720400726683807567648915482),(1896,132506923376816),(1897,1080977170870444062),(1902,1116998271308333089),(1907,1116998271307816990),(1911,1117024661869035577),(1915,9150666037728257966112),(1917,1932106368723574816),(1919,1080990361922691111),(1923,1121528814205796521),(1927,8080538682834816122944),(1932,126454441230359),(1953,1080977173152145472),(1954,103371201222221288081719318),(1961,1504317179809054790),(1962,1558308699096301594),(1964,1085462078800461854),(1965,132503030800430),(1966,12550651937),(1974,8855301933380122443806),(1983,8634112156672665083962),(1989,9150301219222755262584),(1990,8633940996796946661425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3522048c29b0f31 0xb7c06cc34d0472 0xc7404888b310c2 0x1bb42ce83650646) (w 0x29d418f86810c4e 0xfd404a862d144a 0x18141448a61043e 0x36e008862f0072)) (q (w 0x22dc77f801517e9 0x25406d8869002b 0x298453a821f07ea 0x1b7431786050512) (w 0xe43168a25063e 0x443f180130022 0xc8c18e80d8812b 0x218447d82df06ca))) (q (q (w 0x18bc2ce80911166 0x240c00a40918022 0x1bb4042809110d2 0xc7c34086dd0c4e) (w 0x4c01c862d144a 0x4e00887e3012a 0xa9c00ac70f0f8d 0x1e646a4403992be)) (q (w 0xc741a681cb0472 0x2d414d83650646 0x11dc27f408585be 0x229c0d680148123) (w 0x3445814015801a 0x36621a8272812b 0x174a06dc23f0339 0x10d4009801104b6)))) (q (q (q (w 0x1a047248a6681c7 0x3be16f8605063e 0xebc1fa8f53181d 0x1c4c39a85c1132e) (w 0x22cc45583b70c6e 0x4c008860501c6 0x1ce2077c01301de 0x3ce0d785cd1a16)) (q (w 0x181407180ef0725 0x4600887e30026 0x4e4598d651155 0x158a071c1d11059) (w 0x744077c84109a6 0x230426982be81eb 0xac07a40f7919e 0x1ca07ac00d0022))) (q (q (w 0xba039c079035e 0x16744c2891f01ba 0x1a04313827901de 0x18b451280b5063e) (w 0xac07a870d05be 0x3d4622800d0022 0x4401580ef0e1e 0x7fc233402f801a)) (q (w 0x16144ce82010d72 0x26cc36e80e901c2 0x2cb418f860d119a 0x37626982df001a) (w 0x20f44208a6d0abe 0x4401588231056 0x1cc40740f5801a 0x183c3d687ed0092))))) (q (q (q (q (w 0x3ee46781d11e86 0x25438789250669 0x3f616f83270c1a 0x3ec07e870f08e1) (w 0x3d4006801505be 0x2694026402f805e 0x29b4026c5c10456 0xf7a07ac82d1082)) (q (w 0x3d401880ff0066 0xbc00680110056 0x229c597804c8063 0x3d6017800d1176) (w 0x3fc1a8807f1869 0x344678011001a 0xc9c026407f805e 0x32fa026c07f005e))) (q (q (w 0x3ee07f835106ea 0x17347c586a90ec1 0x297a07ec1af00f2 0x47c3db88eb159a) (w 0x622081c7dd0b82 0x40c47c82291362 0x32fc63885090e1e 0x3ec41080ff06a2)) (q (w 0x4407a807f009a 0x3a0a017c031005e 0x25c01d80730552 0x34017801505be) (w 0xa6c04f402f8062 0x29b441e882d0063 0x3da01dc00d1082 0x134c13c8df3047a)))) (q (q (q (w 0x1cfc46588cf1186 0x34008855f0c4e 0xb640178077009b 0x22fa026c02f009a) (w 0x30041fa840b183a 0x38406d818e80ef 0x1fe42788c11e8a 0x3a2c02480751d09)) (q (w 0x1fc03b84d3101e 0xb7c465859d09a6 0x289431b87250e26 0x157c45388cf0c5a) (w 0x44015802f0076 0x22da03bc04d001a 0x1dc193802f0062 0x3440b68b028063))) (q (q (w 0xc403fc2df0c1a 0x44015802f0076 0x1dc193804d001a 0xaac24186028063) (w 0xc6435a81f70a82 0x8e404a81d90ce2 0x1c241a681ff022a 0xc7436e8681144a)) (q (w 0x1fc18f862d0646 0x22ec438890b05be 0xec02680770062 0x44015855f0b3a) (w 0x30d2018c02f001a 0x142407f822f18e2 0x1cfc18a89cb0896 0x3446780310c4e)))))) (q (q (q (q (q (w 0xc741498d488077 0x20841c08db10646 0x1bb42af859d0f1e 0x18b451280b50c4e) (w 0x13ec25c887105be 0xec018802f0022 0x22ec59780828077 0x7dc18c404d801a)) (q (w 0x35046a5407781d2 0x1a6c099815d0852 0x8e403b80030556 0x1c241a681ff0396) (w 0x2d4301801d0906 0x18b436e8681144a 0xb7c2af859d063e 0x13401782850a7a))) (q (q (w 0x3401580310076 0x21b400840038022 0xe00886290006 0x4600680cf114d) (w 0x5600680150ab9 0x76006820d01c5 0x159a00bc3a5002d 0x182c25d8d230bb2)) (q (w 0x2a8c15e85090dce 0x28945058603107a 0xb7c10688390c5a 0x76001801d0156) (w 0x7600e820d025d 0x2324556805b10a5 0x30f2015c003001a 0x2ac16f801d041a)))) (q (q (q (w 0x76001862d144a 0x36dc75880ad0579 0x39bc00a853f05be 0x2894006801d1d72) (w 0x52200ec0030c5a 0xaf2017c01d03a2 0x3d0c55686e70a12 0x243a018c62d144a)) (q (w 0x245c48d88e5077e 0xee313877b0e7e 0x1363168a2501a5 0x7a202dc39d1229) (w 0x16c29f804d0a12 0xc4313873f0076 0x7401782df03a2 0x243a03bc00d0006))) (q (q (w 0x1c4c48b88e51776 0xbec66f40958c6e 0xce43cb8d2d097a 0x1b9c305841b07ae) (w 0x17fc026849d0a12 0x2a0418f86dd0c06 0x289416f80b50c62 0x432026c62f0c5a)) (q (w 0xa9c3fc87d5036a 0x244455b8e87064a 0x254313804d0a7e 0xb7c006803100ee) (w 0x7401781d10006 0x18b451289de8063 0x1de0ad877c809b 0x185457a80c312b5))))) (q (q (q (q (w 0x247c69188e703ea 0x1cfc0f48ba300ee 0x18c45408aa30c4e 0x14fc2ff8603093a) (w 0xb7c3168a2500b6 0x342c3bc403b8076 0x206c03c81af0b9a 0x23cc5c382f50ff6)) (q (w 0xb7c05a8865122e 0x279a02dc62d144a 0x1e5a03bc62d144a 0xc7469684d10672) (w 0x1e2c6348ba3156e 0x180c2ff849d00ee 0x2a04313873f0a7e 0x289416f80b50c62))) (q (q (w 0x3e203bc62f0c5a 0x2e444a687ff0a16 0x23c418e845518d2 0x2adc33a88e31d0e) (w 0x189c39f807710c2 0x18b451282df016a 0x4fc488407780b6 0x18c45408aa310d2)) (q (w 0x18b451282df016a 0xec317805b00ee 0x340e88031009a 0xbc16f801d0006) (w 0xc60c38158805f 0x279c3878c450d99 0x18b451286370e26 0x540e8803105be)))) (q (q (q (w 0x76001801d005e 0x214a017c0651221 0x189c376822b0e62 0xb7c001831f0d02) (w 0x243c50687d68077 0x17545ff404d91ca 0x23245568ae91782 0x3445388c71196)) (q (w 0x18b4551831f0d92 0x7400186311502 0x180c17b86e480b7 0x3845c284c104da) (w 0x7e4374857d01d2 0x2b6445a88b700be 0x1b2445788b31efe 0x18b45128aa3063e))) (q (q (w 0x17e02d801d0006 0x214032c32706c9 0x1a0431386ed122e 0xc3168a25063e) (w 0xc0402f805b003a 0x9e200ec01d00be 0x3400e802d01c6 0xc202dc01d0c52)) (q (w 0x12458388c101c6 0x183c3f68073101e 0xc01688cf105a 0x18a400688a705be) (w 0x20aa018c01d00b6 0x340168b2f0072 0xe645b8031003a 0x105a024c6290039))))))) (q (q (q (q (q (q (w 0xe202dc9f5075a 0xb401d40398092 0xe43148049801a 0x20f2018c01d0062) (w 0x3b74773882301ba 0x742af800d005a 0x743148031002a 0xcd40358e5a805b)) (q (w 0xb401cc70f030e 0x2cba016c031001a 0x1bb445b89710c52 0x7400688a70c4e) (w 0x1c7c4644031805a 0xc416f800d0006 0x18a41c74031805a 0xb400e800d0062))) (q (q (w 0x229c18088c88063 0x17e001802d001a 0x1bb40068b2f06c9 0x1b44dd406b8c4e) (w 0x22dc314806a80ef 0x76016805f003a 0xc16f871f0085 0x76018802d003a)) (q (w 0xb6006839f114d 0xb4018c01d0fc5 0x27a016c015116e 0x22dc016829b165e) (w 0x743f1800d114e 0x20b425c8840805b 0x231c3a588ce80bf 0x216006806b9186)))) (q (q (q (w 0x17a04bc4b91235 0x17e006801b03a2 0x26241fa80910409 0x11541db86ab0a12) (w 0x3bdc475867b03d2 0x21402f815b122a 0x1c4c313873f003a 0x247a02fc0030c6e)) (q (w 0x1bb402f88cb0456 0x188202fc00d0c4e 0x1ac52880970536 0xc18f86c9003a) (w 0x232a035c00d00be 0x17c03580858722 0x3b9c02e405f801a 0x6c01c88391dba))) (q (q (w 0x21a02ec05f001a 0x17441e80b100f2 0x231a02ec00d0036 0x1882035c241121a) (w 0x1bb4035829b00ca 0x3418f86c90c4e 0x17c021802d00ba 0x7c48f405f8006)) (q (w 0x17c48189111196 0x21b4006802d00ba 0xecc261401d803a 0xb54582886f08ee) (w 0x23341498bbf05a6 0x72016c31f0d02 0x1c3c416401d8062 0x3af2018c00d0036))))) (q (q (q (q (w 0x45478788bf1b82 0x1cc0c285cd03a2 0x22fc22b839880bb 0x174076825480bf) (w 0xc31b872f1192 0x370439b405d801a 0x17c00680e280cb 0x189c39f801b119e)) (q (w 0xe400680310f92 0xc6006801b105a 0x23240188301114d 0x31a02fc00d0006) (w 0x232401888a703ca 0xc6006805f0006 0x231a02fc06b1191 0x1ae18f86dd0302))) (q (q (w 0x345978ab70061 0x6c01d4073802a 0x32941e6403b801a 0x368461e87190aee) (w 0x11dc01d8a330066 0x20e4308853f0c06 0x189c3ce883b13fa 0xc00e862d144a)) (q (w 0xc4006801b1082 0xcda043c07305be 0x7bc0248a330e32 0x7418f86dd131e) (w 0x3400d88410006 0xc407f808705be 0xcda024c073003a 0xc2043c1ef0522)))) (q (q (q (w 0xe4039803b8076 0x1e1a024c049001a 0x1ce018800d0036 0x8c51e80290bdd) (w 0x33fc39f8291066e 0x21b407f80030c4e 0x8e018801d0092 0xedc36580fd1001)) (q (w 0x8c392891511d6 0x1cc0e8886d0c6e 0x134c24c40238092 0xc9c00e8cff0522) (w 0x144428982188053 0x115c2b586e70d5a 0xcdc3878d8103de 0x36c45518291156e))) (q (q (w 0x23ac410862d076e 0xc0118029122a 0x21b401880ff0ba2 0x12403981d1003a) (w 0x15fc4368e6e8047 0x112c2d489211d62 0x39a446685770bde 0xcc26987190af6)) (q (w 0x10c77388411466 0x6c00180230072 0x8e024801d001a 0x39a41fa8b5b137d) (w 0x16dc65285a5149e 0x18441ba865b18de 0x134c6d0862b0aee 0x1cc6df8a330066)))))) (q (q (q (q (q (w 0x9044208ee70062 0x1e745968a811056 0x74011883b0c4e 0xa6001800d0036) (w 0x2912019c4b90061 0x246c45d804998f2 0xcc18f86c90046 0xec45d40738006)) (q (w 0xce039886d0066 0x3dfc0d68a3f0025 0x1d6a009c00300fe 0x3a4172826d0526) (w 0x263c18b82f7014e 0x36840fc862b0b02 0x212c45788b31c9a 0x1b74313879d064e))) (q (q (w 0x1f4400f403b863e 0x27c14c80750dee 0xb44714073864e 0x189c3ce8789003e) (w 0x1c7c0e68327013e 0xec039804309a6 0x18b43928aa30026 0x742e8800d0df6)) (q (w 0xc01980430052 0x7e01883270046 0x21b40d280770119 0x164c72681ad0f8e) (w 0x18b40c380290062 0xb6019801f001a 0x7c016807f10d9 0xcc0148031064e)))) (q (q (q (w 0xc7c3648048803f 0xc0443640299176 0x10c00f88bb0052 0x7e01180030066) (w 0x1ab4225833d1c4d 0x7c00683f30996 0x443f14023803a 0x2a3a008c01f0046)) (q (w 0x1fac1928023801a 0x344538011008a 0xd7428b81348023 0x32c20d845f0a22) (w 0x1f1c57586ad0c16 0x3541f9857b0996 0x22d4457884b1efe 0x7400688a70006))) (q (q (w 0xc7c4b48011101a 0x20ac00f86311502 0xa65ce858a8023 0x1c3c691829f0f8d) (w 0x3dfc008802307c2 0x18b45518a250fc6 0x18bc2e880031166 0x229c457884b003e)) (q (w 0x7c314801d001a 0x8ec149896c8023 0x17447bf87648047 0x22bc425862f003a) (w 0x8c3168a251546 0x22cc00f831f0d92 0xc45a800d114e 0x44314801f0fc6))))) (q (q (q (q (w 0x1e4c6964011803e 0x30d41ff82f307fa 0xcdc0e88f5b117e 0x337c0f781fd0152) (w 0x1b7431780ff17ea 0x213c3188a81063e 0x180c00680031192 0x743168a2505be)) (q (w 0xcac357402d803e 0xbec10a8d2d0f2a 0xac1d0802d0063 0x23244f488c7155a) (w 0x3fc001800d109e 0x2a8c18f86810c5e 0x18b451282df016a 0xae00e8011003e))) (q (q (w 0x1a0429f832b07c1 0xb7c05a8aa3063e 0x3d62016c62d144a 0x7c31780ff041a) (w 0x21c4af4033803a 0x1b7407f800317ea 0x239201dc01d063e 0x1c3c3eb81d11902)) (q (w 0x18dc3898003121e 0x12603c80f2808b 0x7bc1fe80e90631 0xa7c08e83370ce2) (w 0x348c53d81ff0522 0x1c3c3ea80491032 0x1744001802d0ff2 0x1a0436e862f01fe)))) (q (q (q (w 0x289416f80b5063e 0xc7400e801f0c5a 0xee01d8323064a 0x218437184c10631) (w 0x11401d81c91cee 0x1b7416f802b0066 0x443168a25063e 0x7c314801f0fc6)) (q (w 0xac55b805e8057 0xce00680030022 0xff201dc71f121d 0x160c07482dd03fe) (w 0x7e4180831910ca 0xc7c34086dd0d92 0x18b451282df016a 0xb7c02f80330076))) (q (q (w 0xac0088003001a 0x7c314801f0fc6 0xae314801e8023 0x27a44638aad0061) (w 0xc7c340884f1192 0x18b451280b51546 0x4c01183e08063 0x542ae8f7f1166)) (q (w 0x3442588af114e 0x10c317801d0ba2 0x2a8c18f86c90006 0x4400f862d144a) (w 0xc02f805c802b 0x3430682a9030e 0x5416f8b270742 0x3fc008831f0dba)))))))) (q (q (q (q (q (q (q (w 0xe2019c01d003e 0x2c9c1d080330026 0x1b7400e80ff001a 0x7c3168aa3063e) (w 0x4e00a82df0022 0xe40e5802d1cdd 0x4c018871f069a 0xc7c340801505be)) (q (w 0x18bc00e85d1001a 0x440018043003e 0x2ec2001c01f0fc6 0xa008c3a30bc6) (w 0x6c41480038056 0xc15b4013801a 0x1f1200ec013002b 0x16bc2db818b0af6))) (q (q (w 0x5e200fc8a10816 0x19fc3bd801f1b3a 0x22444148a090c4e 0x543028003001a) (w 0x2e8c23d835c803f 0x5e438180e50bd2 0x7ac1e7857b0322 0x211c44789f5002e)) (q (w 0x19fc001889f1132 0x18c454086371346 0x7c0018c55003a 0xadc00188290b92) (w 0x7e00e87e30006 0x7600f86290039 0x7200bc3a9002d 0x59a00ec00302ce)))) (q (q (q (w 0x6401e401f8006 0x3400d80030057 0x7421a801b0fc6 0xadc414401b801a) (w 0x25e200dc0030036 0x189c376801d80ea 0xc00688910026 0xb600181670036)) (q (w 0x348a018cd5d1121 0x2244450829b02ce 0x6e00d8003001a 0xb43f184350055) (w 0x224200dc01b0006 0xae001800d1616 0x3444880271051 0x4a013c01b0006))) (q (q (w 0x197a009c0270fc6 0x54009402787ea 0x37044a9402b8056 0x59c015402d9182) (w 0x19e4309402b8006 0xc0b380128067 0x93200ac0150027 0x202c1c08db10662)) (q (w 0x107c1fa88971802 0xe1c5ff85a71cc6 0x1dac1428c55113e 0x229431386390dda) (w 0x223c4238895113a 0xac001800d1122 0xaa01dc01b0c0a 0xec00a4045850a))))) (q (q (q (q (w 0xb6c111403b8026 0x18442ff838313ba 0x14f454483ad0cb6 0x157c2e882850b82) (w 0x18b4512879d0076 0x1bb437d89a315ea 0x5400d88950c4e 0x223c423800d1122)) (q (w 0xee0158003114a 0x125c1c183390f4d 0x108428483310cba 0x1edc4c289cb0cc6) (w 0x1bb437d89a315ea 0x5400d88950c4e 0x211c44c800d1122 0xec0158003114a))) (q (q (w 0x14d457a82628077 0x1cfc2a386d71422 0x189c14c84570dda 0x226444a88a50f8a) (w 0x6c001800d1122 0xee00a84e70076 0x1a547aa80a501d5 0x1a441dc84371442)) (q (w 0x272c1ab84030896 0x224401589dd130a 0x1cbc3928899001a 0x189c39f8af50c6e) (w 0xc452801b112a 0x4c0b98003112e 0x1fe200fc01f0076 0xee3f887bb1902)))) (q (q (q (w 0x1fc43f984f30ff1 0x168c51485668093 0x11462a889f070e 0x2254302802b076e) (w 0x18e43b58757113a 0x59c00d8d230522 0x54001800d1122 0xac314801e8057)) (q (w 0xc3c39286fa803f 0x6c44a800d0276 0xdfa009c0130006 0x2e644e5402b8c4e) (w 0x1c4439289dd076e 0x189c31c86370e7e 0x229400d8895112e 0xc45280130006))) (q (q (w 0xa4c19880328027 0x36c455b860b052e 0x211c4ee86ad08a2 0x5400d88951132) (w 0x2244009880b114a 0xc44e8003001a 0x3400f886c801b 0x7c3f1800302ce)) (q (w 0x22fa006c3490007 0x5f42da840b06c2 0x18438240138006 0x31200ac00313f6) (w 0x5f430285b507ea 0x4e30280130006 0xc0098361118d 0x6e1b080028027)))))) (q (q (q (q (q (w 0x272009c0130d4e 0x7e001817d047a 0x3bbc00f8bbb0a5d 0xdec1b48dbf0702) (w 0x1c44313873f0dda 0x245200fc0030c72 0x7c6df889d0456 0x1bb4009837b06d2)) (q (w 0x75a009c0030c4e 0x102c33083d90216 0xf64302800300fa 0x1aaa00fc0030816) (w 0x20b44638bb713ee 0xce45f88911196 0x11644a8bb71061 0xc49880bf024d))) (q (q (w 0x336c78c817680bb 0x27b4022843f076e 0xa441c186ed0d42 0x1741ad82d1022a) (w 0xfd400d8dbf0066 0x181415c85b506d2 0x7e001801f02fa 0x4e00f87e30025)) (q (w 0xa00fc3690005 0x7c6df403386b2 0x1761af8002808b 0x28b202fc19503d9) (w 0x1f0c1ad82210ed2 0x2d2c32840738006 0x132c644859f006e 0x2c740738115026a)))) (q (q (q (w 0xc7c4b4889f1076 0x28c2ad85991b7e 0x2edc38140778006 0x1f628185090af6) (w 0xc7c4b4875907f1 0xfd4030807c80ff 0x25a4313873f00fe 0x1dca030cdbf063e)) (q (w 0xfd432f857b0a12 0x1dc03088390eb2 0x36fc02d8017046e 0x4c1b1801b06d2) (w 0x283a02dc0030882 0xc01a891103be 0x1861738002806b 0xa03bc2e90005))) (q (q (w 0x944001408786c6 0x2460be8002811b 0xa04bc47d0005 0x544001409f82a6) (w 0x2a60a28002814f 0xa055c14f0005 0x4e400140ad8296 0x31e0a380028187)) (q (w 0xa065c35b0005 0x70400140a38146 0x34e1758002819f 0xa06ac3550005) (w 0xd9c00140db849e 0x38e35b800281bb 0x2122074c9e10005 0x85c00140eb801a))))) (q (q (q (q (w 0x3d6330800281e7 0xa07cc8830005 0x88400140fb8ac2 0x40e118800281fb) (w 0xa086cc3b0005 0x1ebc001411784be 0x47613d80028233 0xa090c7530005)) (q (w 0x398400141258516 0x4a66cc8002824f 0xa097cea30005 0x9640014131851a) (w 0x4de2ac80028267 0xa09cc2b30005 0xae4001413b94aa 0x50e15d8002827f))) (q (q (w 0xa0a2c2cb0005 0x10940014147859a 0x52e3d480028293 0xa0a6cea10005) (w 0x27ec001414f85a2 0x54e1ec800282a3 0xa0accf5d0005 0x104001403f807e)) (q (w 0x56e3e180028083 0xa034c0690005 0x1d9c001409d813a 0x5060a0800282bb) (w 0xa0afc30b0005 0xcbc00141618562 0x226044800282c7 0xa0b4c00d0e51)))) (q (q (q (w 0xd04001416b97be 0x3600680468007 0x11e02d80130129 0x175c0ec831d12bd) (w 0xce445f889510aa 0x13442668c690dce 0x84432f83090a12 0x16ec1fa80870ab6)) (q (w 0x16f44e285530b72 0x8dc313873f0a7e 0x1424013807e812b 0x1cfc04a88e318d2) (w 0x28c11b801b0c4e 0x11040098017008e 0xcc281401780b6 0x14fc28489c507ea))) (q (q (w 0x5c418883918d2 0x16c11b86270e7e 0x2d8c01a4017808e 0xc7c4b488a1107a) (w 0x5e0238017046e 0x39bc3ac83f502d5 0x8dc00b80431b7e 0x1f1200bc01b0026)) (q (w 0x9e44888a1068a 0x15ec0138bb71ed9 0x225201ac31f12d2 0x25a458e8f191776) (w 0x195431c8711063e 0x36fc01a8073022a 0x2c744504043803e 0x45418f89690086))))))) (q (q (q (q (q (q (w 0x7c6df803500e6 0x1c140378f6c8087 0x1cc04f80a70086 0x5c00f8dbf006a) (w 0x3e3200bc0130036 0x1bb400d8a470af6 0x36ac4f240358c4e 0x4d44678673054a)) (q (w 0x1bb418f80e706ee 0x16e42dd816f0c4e 0x19144e285a50a9e 0x1cfc00d807d07ea) (w 0x1dac18f89690c4e 0x2c740b740438c72 0x8dc01a8043022a 0x279201ac31f12d2))) (q (q (w 0x6c01a88cb1dde 0x5c00d8063063e 0x4e00b87e30026 0xd636d820d01dd) (w 0x1f8c00980438036 0x2edc0914013802e 0xc7c4b4809d01de 0x4c00b801b0fc6)) (q (w 0x6c3f180348027 0x4e0ac8013002e 0x156a00bc05f02d1 0x3aa44754035810e) (w 0x27742698841122a 0x39f4281404798a6 0x42c1f6804680b7 0x181c23b848d03a6)))) (q (q (q (w 0x2442a48441019e 0x50a023c0d50066 0x299a02fc0130c0a 0x2c74416407d829a) (w 0x1bd44b483831122 0x53c7ad807c80ff 0x13bc099407d8196 0x63401f8de10232)) (q (w 0xb8c27e819317f2 0x17c03e807701a6 0x17e023801302c2 0x141c14784430675) (w 0x32c05f82e3001e 0x5840a8807302b6 0x348c0438c3480fb 0x3d6c0dd829102c2))) (q (q (w 0x11c02f807d023a 0x1fc18f405f8026 0x53c08a82910376 0x14c02d40958196) (w 0x64c5fc818d03b6 0x1dc06982e309fa 0x584023805f012a 0x50a023c1590026)) (q (w 0x14e02380130a96 0xfcc43e82030845 0x14c03e80f1137a 0x16e00980470fc6) (w 0x70c06b405f8066 0x6ec0b083a107e6 0x16c08a805f023a 0x16e02380130fc6))))) (q (q (q (q (w 0x15ec02d80171465 0x10b432e405b808e 0x165473e85eb017a 0x1f8c043800f1eb6) (w 0x2574516848b00bf 0x1de0b087e301fa 0x14c02d80470026 0x4540cb83a080fb)) (q (w 0x11c009816100fa 0x36fc054807680fb 0x14c02d807d002e 0x203a009c013008e) (w 0x25a4460882d15f6 0x3ec0b24017863e 0x211c44c88971016 0x7c00b822b0ede))) (q (q (w 0x5e00d831f0dea 0x7c410850f02c9 0x233c47c88711216 0x4c00d80171082) (w 0x2252023c159002f 0x14e44e88971cc6 0x20b202dca5b022d 0x9a03bc82919fe)) (q (w 0x29f2013c19101ce 0x20b4419880312ae 0x6c00f857b004e 0x46c00f880a80fb) (w 0x25a40bc820d112e 0x3f408b4095863e 0x1f8c2a5809d80b6 0x2fe00f88108153)))) (q (q (q (w 0x237447a8bbb11e1 0x244433788a0819f 0x33c08d80bf0096 0x1c4c392872f0e4e) (w 0x189c31b89690e7e 0x1f8c03e80a9063e 0x20ec37088328097 0x2a402588311da6)) (q (w 0x564009804700fa 0x3324385822e808f 0x2445338145010e 0x12e009804702c2) (w 0x35a03ec6050139 0xe8401e87e3041a 0x11c0b08017086a 0x27400d8a32813b))) (q (q (w 0x2edc44b409d8af6 0x19ca054c31f12d2 0x25346298e770622 0x11fc095811b017e) (w 0x1c94313873f0152 0x1c9c3168a2514ea 0x18dc397831f12d2 0x5c3f181610742)) (q (w 0x12c04e80470026 0x134c06f401382b2 0x3e06e800e802f 0xfa023c50f12a5) (w 0x4a01fc0790b9a 0x2924331404b83a2 0xa04ec91b1192 0x572001c4d30b9a)))))) (q (q (q (q (q (w 0x1e42f085cd03a6 0xc30585090a02 0xfc02580ab131a 0xe22080130156) (w 0x76c0ee805d0201 0x29cc2e6833504ee 0x61c03c81d10e1e 0x4c055803f0006)) (q (w 0x17340eb40038882 0xfc063804b00b6 0xc220801300f2 0x2c47ad85ec80bb) (w 0x112c32984550b6e 0x271c04e878d0342 0x57c00f8087001e 0x17402580030b9a))) (q (q (w 0x1e611b80130036 0x1044e5822b1b81 0x6c0018079003e 0xadc313873f0dda) (w 0x192c4e540418026 0x31c05680c30252 0x134c0368a1880f3 0x2a62878a8c813b)) (q (w 0x23e448d88eb1042 0x4540618079013a 0x18dc39f872f0082 0x17402580030c4e) (w 0x3b40af40038026 0xe600d80388083 0x2042001c0130006 0x4fa023c8dd008e)))) (q (q (q (w 0x56c302876914ca 0x2ac048803f0272 0x1d64471405d8026 0xeb405e83f50876) (w 0x31140498037009a 0xc043805f001e 0xec009870f0916 0x11dc38782b7167e)) (q (w 0x8dc051815f145a 0x1c4c055807302c6 0x17400986370e4a 0x173400187e30096) (w 0x1f401f400f8026 0x8cc087403783a2 0xfe059848f0952 0x14e454382a71c59))) (q (q (w 0x2c4622804d0bbe 0x41c11a85770b2a 0x6bc043855b0182 0x12e2cf8237030a) (w 0x1b343088d2f1889 0x279c500855b009b 0xfc02582d300c2 0x57c0ea82030b3e)) (q (w 0x1c3c001801b0146 0x134500403f8026 0x37416984fd13ce 0x132c01f80cb02b6) (w 0x1cfc00181af1432 0x18dc38986270ef6 0x18b451286390ed6 0x61400781d1006e))))) (q (q (q (q (w 0x55201bc0130e1e 0x1c3c01d403f89aa 0xfc31b8713006e 0xde009800f03a2) (w 0x2dc02480410195 0x1c940b1803701a2 0x3c0e8803f0c6e 0x173400187e30026)) (q (w 0x192c0c440378026 0x2b4061811501d2 0xd144b9403b818e 0x10662286e71c5a) (w 0x18dc39785cd0075 0x1f8c009800f006e 0xe00980390006 0x3e2bd80270279))) (q (q (w 0x227a009c0771081 0x89c0c9402780a6 0x6c0074037845a 0x6c022804302b2) (w 0x138c5618e90801f 0xe607781c50212 0x10e06e815b09f9 0x122405182ef0069)) (q (w 0xd6001800f0122 0x28c04382c30ab5 0x244244800f0006 0x10c0654035806a) (w 0xc01a82cf0087 0x3e001886d001e 0x226444b89dd057d 0x157c00d80ef0386)))) (q (q (q (w 0x18dc33f8112806b 0x12e019800e8093 0x29c04f81d702a5 0x2bc01c404d8816) (w 0x94c01b81db0522 0x4dc027857b048a 0x6c00f804d010e 0x42c00789d301ba)) (q (w 0x214201bc04b0006 0x2754382801b034e 0x3c04f80a70ec2 0x1d2462283988073) (w 0xa4408a801b00fe 0x1a4037800f023a 0xe601b80390096 0x1361228209198d))) (q (q (w 0x13401c814d00b5 0xc007804b006e 0xdc00f8156806f 0x1c1201bc00f0072) (w 0xe608589d50386 0x12457081051061 0x540bf802500de 0x18dc313867f0ef6)) (q (w 0x27c08e82910072 0x3c08a8003014e 0xd200ac0370096 0x3c08a8015086a) (w 0x45439340258006 0xd631b872f0cfe 0xd44168ee70701 0x1bd400a800f0036))))))))) (q (q (q (q (q (q (q (w 0x5601b8025063e 0x4a012c08704dd 0x3740128291032e 0xb3c00781150036) (w 0x564001804b002a 0xc314800310da 0xc06e8088801f 0xe001886d001e)) (q (w 0x4e1c7800f9d26 0x20f477f8eef19d5 0x6440068178802b 0x16744638891001b) (w 0x72c37d867f0a36 0x6c0018013071e 0x224438d88c88027 0x1d5c1c788c7119e))) (q (q (w 0xc00980850c72 0x17dc49340138036 0x7e42bc83190fce 0x20b446388cf01ce) (w 0x18b44d686270f3a 0x29b41b240258006 0x1bb4012819b1082 0x540b380030c4e)) (q (w 0x4c0b3862d135a 0x20b2009c01b0006 0xc6ae801b019a 0x1bec33f800c802b) (w 0x2444450883d10d2 0x167400d80150006 0x1d5c0118764801b 0x2cb431c8a431386)))) (q (q (q (w 0x232c006802f122e 0x21a448188a11222 0x18bc00d8003002a 0xc74189400d8026) (w 0x114006401385ae 0xa44768400d8036 0x8dc1d7800f1a46 0x299c08885c10726)) (q (w 0x145c3ae400f81b2 0x8440c882431a7a 0x7e407f8c350d8a 0x224442788c9155a) (w 0x1d5c2e8882d118e 0xff453f40158c72 0x16f44e281fb083e 0x8e31c89c3050e))) (q (q (w 0x1b8c69e83bb0da1 0xa5c149802304fe 0x64469180a500aa 0x315444f803d032e) (w 0x834423889d0032 0x18e43ab862f0ba2 0x20a407f8f588033 0x18bc00780150032)) (q (w 0x1814001801b0882 0xc84189400f801a 0x8ec014401585ae 0x663cc890d043a) (w 0x86c13288c30559 0x23c3cc890d06fa 0x1e64148838d1466 0xb5c18d81870ba2))))) (q (q (q (q (w 0x7e418b8319039a 0x18b44d6816701ce 0x6c73740238006 0x8e007800d0046) (w 0x181473c83a10881 0x38413686c4804b 0x540fa8a6d062e 0x26b431c8757106a)) (q (w 0x7e437183bd0c5a 0x540098018802b 0x1b8c1ea801b105a 0x9441d8a0b1b9a) (w 0x18e43168757135a 0x208c41a883903f2 0xc00781670046 0x26aa006c00d0ba2))) (q (q (w 0xfd4768844b0522 0xebc11b855b1e0e 0x299c2e085d3132e 0x32007ce790006) (w 0x6c018400d810e 0x560198a668027 0x4c00140198c0a 0x18a428d40139142)) (q (w 0xc106800d0036 0x3d6431484be8047 0x83400d882d01fe 0x140a011c023001a) (w 0x225c136824d184e 0x272c00b83310a12 0x64407285470cc6 0x22644a88297108e)))) (q (q (q (w 0x202200bc003063e 0x19342e58025810e 0x29400b88951a86 0x1f141488179022a) (w 0x2544540867f1346 0x1bec18f8191149a 0x6c4528891165a 0x227c414800d0c52)) (q (w 0x8c00980030046 0xa6314800c802f 0x1242012cd1d0049 0x272c2258509045e) (w 0x1d2445280dd0732 0x374012829112a2 0x5c00d88910026 0x5640118029001a))) (q (q (w 0x4e0e98150801b 0x5e00180670249 0x8e45f8dc118d1 0x1400382f10205) (w 0x51c6ae8022804b 0x268c00180170162 0x94006801f0c6e 0x1b401d40258006)) (q (w 0x3401280ab0053 0x60a012c6370e5e 0xbe54f8151046e 0x1c018c08b0005) (w 0xbe001802f0016 0xfa47a184d50c11 0x33a2019ce7f0fda 0x1afc28486f31df6)))))) (q (q (q (q (q (w 0x57409d82370706 0xc14d80b70172 0x57411b86a2806b 0xc6c6c68ce8806f) (w 0x10c2cc82350de2 0x4ec28482130536 0xa6c01b81490ed2 0x26404d803700c2)) (q (w 0xcc14d8035030a 0x4c058812709f2 0x5243148003025a 0x340368ab9001a) (w 0x3403680128067 0x2c43338022806b 0xc7c4d186f5006a 0xc0a480330c6e))) (q (q (w 0x92011c00d003e 0x1cbc0144025810e 0x8c05580298c6e 0xbc011c00d004a) (w 0x1b9c0208dc0804b 0x311401280ab0186 0x6f2011c00d0046 0x40c0a882f103ce)) (q (w 0xbe02888ca804b 0x5440a480db0539 0xce00680030026 0xc5c26a89cf09bd) (w 0x18dc39283e90fda 0xd6448831f0dba 0x7e401a81270609 0xc7c36488c71122)))) (q (q (q (w 0xc01980b11aba 0x340408629001a 0x192c4a940238046 0x30c056811501d2) (w 0x3201ac0ab018e 0xb401a82e100da 0x45400680ab0186 0x4a011c0030046)) (q (w 0x3a2c0648067024e 0x61c0c28021003e 0xd6011802d801a 0x2ac06180291d15) (w 0x8c00680350053 0xc1c882788047 0x22a01bc023006b 0x38ca01cc00b024e))) (q (q (w 0x134c31b89a300ea 0xdc011800d119e 0x8c1c78002806f 0x29440864023806e) (w 0xde09480f9025e 0x356429c8a691ca5 0x10631b89a30c3a 0x268c02089730a71)) (q (w 0xa401640418c6e 0x8e00680230053 0x5440098059141d 0x10e11b8150805b) (w 0x1f343ea87b10fad 0x10c01381830532 0x524033862904ea 0xb43188a810026))))) (q (q (q (q (w 0x1712009c00d0006 0x57419980870592 0x9e005800d016e 0x9c0c2809b0665) (w 0xc40068003028e 0x9e00980230016 0x1fa43fc87b10ff5 0x18b451289e7007e)) (q (w 0xb41698102805b 0xe401383290c52 0x3400180130016 0x2a2427c40138046) (w 0x3401885c11572 0x9e019800b0046 0x182c041801f155d 0x8c64185e5004e))) (q (q (w 0x3401980390026 0x16245f840278006 0xc4225850901ba 0x9c356860b0206) (w 0x4c0118c830016 0xc00680330072 0x3a005c0130882 0x1b452f81bf03c6)) (q (w 0xc50787350b56 0x2c0038151011a 0xe4c00680230a96 0x22007c0230a96) (w 0x261648a890f36 0x179c23982070785 0x110400482ed037e 0x23401180030f22)))) (q (q (q (w 0x283c2d585ad0812 0x3c005800702a2 0x15bc59089c68013 0x8c1c985c1003e) (w 0x241c986050027 0xc0128023001e 0x260058007000a 0x3da005c5e5156d)) (q (w 0x110453a855f003a 0x18b42e986f5144a 0x10d400189f9063e 0x340118009023e) (w 0xc05b8102801f 0x3c004800d00f6 0x9e270803c803b 0x111c013844f0881))) (q (q (w 0x14840a581c708d2 0x340118435003e 0x7c24a81c6804f 0xf432486470022) (w 0x25e407b4011886a 0x9c00884410abe 0x40c07982d3016a 0x7403d8185024a)) (q (w 0x10d4006800300ea 0x1bd424480230012 0x3c3168a25063e 0x1400380248013) (w 0x16001800f0012 0x1cbc00a8a8d0ef1 0x215c0eb864b0c6e 0x30c056811501d2))))))) (q (q (q (q (q (w 0x4a003c0ab018e 0x3431480050156 0x2600280230032 0xc7c37a806d12f1) (w 0x4540018629134e 0x8c00280070156 0x2322007c009001a 0x4645f88c1157a)) (q (w 0x202c44b80a9113d 0x151c19c4013912a 0x2adc1c1831d0f4e 0x1344266831f0dea) (w 0x11c1cb806d1432 0x29d4009862d1546 0x1cbc008862d144a 0x1c004800f0c6e))) (q (q (w 0x30c08a80230006 0x1e00680050156 0x32004c0ab0075 0x18dc39780090102) (w 0x16003800d000a 0x1600280290019 0x3a2c72d8cf30865 0x1ec0c2802100ea)) (q (w 0x6c0024007830e 0x260e980ca800b 0x1f8a006c00510d9 0x7c064400f800a) (w 0x4e00286a68023 0x1fb4006806b0005 0x5600788cf1122 0x2e00a800f0015)))) (q (q (q (w 0x2040eb81d31715 0x56002840b01ea 0x2e00d80110015 0x233c46381f900ad) (w 0x167400288c31122 0xe3c007800d0006 0x2d72008c00f0006 0x182c06281970a12)) (q (w 0x2774006889d112a 0x275200cc00f041a 0x1f14284812100e2 0x640008a4d0c16) (w 0x14106889113ba 0x18c04a800f0006 0x4c200cc045001e 0x1d1a000c0010102))) (q (q (w 0x76050806d00ce 0x1400180ab0001 0x1c04081408003 0x3ac22a8c76800f) (w 0xc033873910ae 0x2c093806d036a 0x2b405586f88043 0xbc14d80208047)) (q (w 0x9600780348043 0x2ea013c0750031 0x4c2bc84611b82 0x231c46788cb0f92) (w 0x356a009c003153e 0x247c40e850f0826 0x23d44508d6d0fb2 0x4c03d80150022))))) (q (q (q (q (w 0x340018025004e 0x4600c801f001e 0x1b40938037002d 0x4e00c800b0006) (w 0x232c3e484611aa5 0x5654f88c7119e 0x10448e846103c1 0x94000801505f2)) (q (w 0x7c0088013153e 0x340018019001e 0x8400e800a8023 0x38c003800d0006) (w 0x640058011030e 0x3acc6228c768027 0x1c00986f7153e 0x64001801102ce))) (q (q (w 0x25c0044007801a 0x1b4002802300ce 0x4c2004c00b024e 0x1400180ab00ce) (w 0x1cbc37d401180da 0x1de442b864b151a 0x5c08a80ad01d2 0x2c093806d003e)) (q (w 0x6400480190022 0xe62004c01900ea 0x233c22b8c8113de 0xac46387c9117e) (w 0x3400780030012 0x29ac3af82ec8017 0xeaa007c0050006 0x3c5b78aa70896)))) (q (q (w 0x24001811f0b82 0x1400687e3003e 0x233a003c0070016 0x1c000802b00ca) (w 0x14001801f0fc6 0x600580090032 0x24000801f1d15 0x36)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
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
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h43 h48 h55 h59 h61 h71 h91 h94 h95 h97 h107 h112 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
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
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3938,(R u1 Z11 1),(R u1 Z11 1)⟩,Z940,Z1872,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u71 Z344 71),Z4026,(R u71 Z344 71),(R u71 Z344 71)⟩,(R (R Z1151 u31 31) u55 55),(R u43 Z2077 43),Z3339⟩,⟨⟨Z584,Z4144,Z584,Z584⟩,(R u94 (R u82 Z1319 82) 94),(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨(R u71 Z755 71),(R (R Z1629 u30 30) u31 31),Z2656,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u18 Z986 18),(R u34 Z1916 34),(R u126 Z3003 126)⟩,⟨⟨Z405,(R Z4046 u91 91),Z405,Z405⟩,Z1197,(R u34 Z2132 34),Z3460⟩,⟨⟨Z627,Z4165,Z627,Z627⟩,Z1398,(R u126 Z2374 126),Z3719⟩,⟨Z791,(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨Z194,Z3979,Z194,Z194⟩,Z1038,Z1985,(R Z3094 u59 59)⟩,⟨⟨Z455,Z4069,Z455,Z455⟩,Z1223,(R u43 Z2185 43),Z3538⟩,⟨Z652,Z1438,Z2511,Z3760⟩,⟨Z820,Z1778,(R u126 Z2781 126),Z3899⟩⟩,⟨⟨⟨Z288,Z4005,Z288,Z288⟩,Z1074,(R u48 Z2031 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u43 Z528 43),Z4107,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1251,Z2269,Z3591⟩,⟨Z678,(R u126 (R u94 Z1530 94) 126),Z2597,Z3797⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2897,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,Z1886,Z2946⟩,⟨⟨(R u71 Z348 71),Z4030,(R u71 Z348 71),(R u71 Z348 71)⟩,(R u71 Z1158 71),Z2096,Z3353⟩,⟨⟨Z612,Z4148,Z612,Z612⟩,(R u94 (R u82 Z1332 82) 94),Z2329,Z3661⟩,⟨Z778,(R u94 Z1644 94),Z2671,Z3835⟩⟩,⟨⟨⟨Z146,(R Z3964 u91 91),Z146,Z146⟩,(R u82 Z1000 82),(R u98 Z1932 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u1 Z421 1),Z4051,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1204,(R u98 Z2151 98),Z3465⟩,⟨Z632,Z1402,(R u48 Z2448 48),Z3733⟩,⟨(R u48 Z795 48),(R u98 Z1739 98),Z2732,Z3868⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3984 u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1048,(R (R Z2005 u111 111) u119 119),(R u123 Z3105 123)⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,Z1227,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3543⟩,⟨Z657,Z1447,(R Z2537 u97 97),Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1795 u97 97),(R u126 Z2793 126),Z3903⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4009,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u18 Z1088 18),Z2043,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u43 Z532 43),Z4111,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1268,Z2281,Z3596⟩,⟨Z704,(R u126 (R u94 Z1536 94) 126),(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),(R Z3923 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3949,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z970,Z1898,Z2965⟩,⟨⟨Z372,(R Z4035 u91 91),Z372,Z372⟩,Z1182,(R (R Z2112 u97 97) u107 107),Z3397⟩,⟨⟨Z616,Z4154,Z616,Z616⟩,Z1355,(R u48 Z2342 48),Z3684⟩,⟨Z782,(R u34 (R u1 Z1666 1) 34),Z2680,Z3841⟩⟩,⟨⟨⟨Z184,Z3969,Z184,Z184⟩,(R u82 Z1011 82),(R u98 Z1943 98),Z3084⟩,⟨⟨(R u65 Z440 65),Z4058,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,(R u98 Z2158 98),Z3491⟩,⟨Z638,Z1407,(R u48 Z2453 48),Z3741⟩,⟨Z805,Z1746,(R (R Z2748 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3988,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1058,(R u48 Z2016 48),(R Z3123 u128 128)⟩,⟨⟨Z512,Z4079,Z512,Z512⟩,Z1234,(R u48 (R u43 Z2228 43) 48),Z3564⟩,⟨Z663,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),Z2859,Z3910⟩⟩,⟨⟨⟨(R u71 Z333 71),Z4013,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u94 (R u82 Z1107 82) 94),Z2056,Z3321⟩,⟨⟨(R (R Z561 u91 91) u107 107),Z4127,(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,(R Z1285 u91 91),(R (R Z2297 u47 47) u61 61),Z3617⟩,⟨Z719,(R u126 (R u94 Z1541 94) 126),(R u123 Z2629 123),Z3810⟩,⟨Z922,(R u98 Z1841 98),(R Z2911 u128 128),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z974 18),Z1905,(R Z2990 u62 62)⟩,⟨⟨(R u71 Z384 71),(R Z4042 u91 91),(R u71 Z384 71),(R u71 Z384 71)⟩,Z1190,(R u34 Z2119 34),Z3437⟩,⟨⟨Z621,Z4159,Z621,Z621⟩,(R (R Z1367 u31 31) u59 59),Z2362,Z3690⟩,⟨(R u48 Z786 48),(R u34 Z1715 34),Z2693,Z3849⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3975,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1025,(R (R Z1979 u47 47) u55 55),Z3090⟩,⟨⟨(R u65 Z447 65),Z4062,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,Z2166,Z3500⟩,⟨Z647,Z1432,(R u48 (R Z2459 u47 47) 48),Z3747⟩,⟨Z811,(R u43 Z1764 43),Z2756,Z3886⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3997,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,Z2021,(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨Z520,Z4097,Z520,Z520⟩,Z1241,(R u48 Z2235 48),Z3577⟩,⟨Z667,(R u94 Z1481 94),(R u98 (R u82 Z2583 82) 98),Z3791⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2878,Z3914⟩⟩,⟨⟨⟨(R u71 Z340 71),Z4019,(R u71 Z340 71),(R u71 Z340 71)⟩,(R u94 (R u82 Z1119 82) 94),(R u43 Z2065 43),Z3328⟩,⟨⟨Z565,Z4131,Z565,Z565⟩,(R u18 Z1302 18),Z2307,Z3632⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),(R u94 Z1547 94),Z2652,Z3823⟩,⟨Z935,Z1860,Z2922,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3940,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z949,Z1875,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u71 Z345 71),Z4027,(R u71 Z345 71),(R u71 Z345 71)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),(R u43 Z2080 43),Z3341⟩,⟨⟨Z588,Z4145,Z588,Z588⟩,(R u94 (R u82 Z1325 82) 94),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨(R u71 Z761 71),(R (R Z1630 u30 30) u31 31),Z2664,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3961,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u82 Z997 82),(R u34 Z1917 34),(R u126 Z3004 126)⟩,⟨⟨Z406,(R Z4047 u91 91),Z406,Z406⟩,Z1199,(R u34 Z2134 34),Z3462⟩,⟨Z628,Z1399,(R u126 Z2375 126),Z3721⟩,⟨(R u48 Z792 48),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3981,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1039,(R u71 Z1988 71),(R Z3096 u59 59)⟩,⟨⟨Z469,Z4071,Z469,Z469⟩,Z1224,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3539⟩,⟨Z653,Z1439,Z2512,Z3761⟩,⟨(R Z825 u112 112),Z1782,Z2782,Z3900⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4006,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1076,Z2034,(R u63 Z3271 63)⟩,⟨⟨Z529,Z4108,Z529,Z529⟩,Z1254,(R (R Z2270 u107 107) u112 112),Z3593⟩,⟨Z680,(R u126 (R u94 Z1533 94) 126),Z2598,Z3799⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z2898,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3944 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z964 u91 91),Z1892,(R u123 Z2952 123)⟩,⟨⟨(R u71 Z349 71),Z4031,(R u71 Z349 71),(R u71 Z349 71)⟩,(R u71 Z1161 71),Z2097,Z3359⟩,⟨⟨Z613,Z4149,Z613,Z613⟩,Z1343,(R u48 Z2330 48),Z3680⟩,⟨Z779,(R u94 Z1646 94),Z2673,Z3837⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3965,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1007 82),(R u98 Z1936 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u1 Z424 1),Z4053,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1205,(R u98 Z2152 98),Z3467⟩,⟨Z633,Z1403,(R u48 Z2449 48),Z3735⟩,⟨(R u48 Z796 48),(R u98 Z1740 98),Z2736,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3985,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1051,Z2011,(R u123 Z3106 123)⟩,⟨⟨Z498,Z4075,Z498,Z498⟩,Z1228,Z2223,Z3546⟩,⟨Z658,Z1464,(R Z2538 u97 97),Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1796 u97 97) u107 107),(R u126 Z2794 126),Z3904⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4010,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u18 Z1089 18),Z2044,Z3317⟩,⟨⟨Z533,Z4112,Z533,Z533⟩,Z1280,Z2283,Z3613⟩,⟨(R u94 Z713 94),(R u94 Z1538 94),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),Z3924⟩⟩⟩,⟨⟨⟨⟨Z88,Z3951,Z88,Z88⟩,(R u18 Z971 18),(R Z1900 u97 97),Z2968⟩,⟨⟨(R Z374 u7 7),(R Z4036 u91 91),(R Z374 u7 7),(R Z374 u7 7)⟩,Z1184,(R (R Z2114 u97 97) u107 107),Z3399⟩,⟨⟨Z617,Z4155,Z617,Z617⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2344 48),Z3686⟩,⟨Z783,(R u34 (R u1 Z1668 1) 34),Z2690,Z3842⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,(R u82 Z1012 82),(R u98 Z1948 98),Z3086⟩,⟨⟨(R u65 Z441 65),Z4059,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1213,(R u98 Z2160 98),Z3493⟩,⟨Z640,Z1411,(R u48 (R Z2456 u47 47) 48),Z3742⟩,⟨Z806,(R u43 Z1751 43),(R (R Z2750 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3991,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1063,Z2017,(R u126 Z3220 126)⟩,⟨⟨Z515,Z4091,Z515,Z515⟩,Z1235,(R u48 (R u43 Z2229 43) 48),Z3572⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3786⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2871,Z3911⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4014,(R u71 Z334 71),(R u71 Z334 71)⟩,(R u82 Z1109 82),(R Z2059 u112 112),Z3324⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z4128,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,Z1288,(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z724,(R u126 (R u94 Z1542 94) 126),(R u123 Z2634 123),Z3813⟩,⟨Z924,Z1850,Z2912,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3956,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z981 18),(R u34 Z1906 34),(R Z2991 u62 62)⟩,⟨⟨(R u71 Z387 71),(R Z4043 u91 91),(R u71 Z387 71),(R u71 Z387 71)⟩,Z1191,(R u34 Z2122 34),Z3445⟩,⟨⟨Z622,Z4160,Z622,Z622⟩,Z1394,(R u126 Z2363 126),Z3703⟩,⟨(R u48 Z787 48),(R u34 Z1719 34),Z2697,Z3854⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3976,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1027,(R (R (R Z1982 u7 7) u47 47) u55 55),Z3091⟩,⟨⟨(R u65 Z449 65),Z4063,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1217,(R u43 Z2172 43),Z3521⟩,⟨Z648,Z1433,(R u48 (R Z2460 u47 47) 48),Z3749⟩,⟨Z814,Z1765,Z2757,Z3895⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3998,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1070,(R u48 Z2025 48),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u43 Z522 43),Z4099,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1242,(R u48 Z2240 48),Z3578⟩,⟨Z668,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3792⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),(R Z2880 u55 55),Z3915⟩⟩,⟨⟨⟨(R u71 Z341 71),Z4020,(R u71 Z341 71),(R u71 Z341 71)⟩,(R u94 (R u82 Z1120 82) 94),(R u43 Z2067 43),Z3333⟩,⟨⟨Z571,Z4141,Z571,Z571⟩,(R u18 Z1303 18),Z2311,Z3633⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z1606,Z2653,Z3826⟩,⟨Z936,Z1866,Z2932,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3941,(R u65 Z24 65),(R u65 Z24 65)⟩,Z950,Z1880,(R u123 Z2940 123)⟩,⟨⟨(R u71 Z346 71),Z4028,(R u71 Z346 71),(R u71 Z346 71)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),Z2083,Z3349⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,(R u82 Z1328 82),(R Z2327 u125 125),Z3642⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1631 u31 31),Z2665,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3962,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u82 Z998 82),(R u34 Z1918 34),Z3015⟩,⟨⟨(R u1 Z417 1),(R Z4048 u91 91),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1200,(R u98 Z2145 98),Z3463⟩,⟨Z630,Z1400,(R Z2377 u112 112),Z3722⟩,⟨(R u48 Z793 48),(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3982,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1043,(R u71 Z1991 71),(R u123 Z3099 123)⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,Z1225,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3540⟩,⟨Z654,Z1440,Z2513,Z3762⟩,⟨(R Z827 u112 112),Z1791,Z2783,(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4007,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1077 18),Z2040,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u43 Z530 43),Z4109,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1260,(R (R Z2271 u107 107) u112 112),Z3594⟩,⟨(R Z694 u30 30),(R u94 Z1534 94),Z2604,Z3800⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),Z2901,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3945,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z967 u91 91),Z1893,(R u123 Z2954 123)⟩,⟨⟨(R u71 Z352 71),Z4032,(R u71 Z352 71),(R u71 Z352 71)⟩,(R u71 Z1167 71),Z2109,Z3375⟩,⟨⟨Z614,Z4150,Z614,Z614⟩,Z1344,(R u48 Z2331 48),Z3682⟩,⟨Z780,(R (R Z1657 u95 95) u128 128),Z2678,Z3839⟩⟩,⟨⟨⟨Z172,Z3966,Z172,Z172⟩,(R u82 Z1008 82),(R u98 Z1937 98),(R u123 (R (R Z3068 u91 91) u107 107) 123)⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1208,(R u98 Z2154 98),Z3488⟩,⟨Z634,Z1404,(R u48 Z2450 48),Z3737⟩,⟨(R u48 Z797 48),(R u98 Z1742 98),Z2745,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3986,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1053,(R u48 Z2013 48),Z3111⟩,⟨⟨(R Z510 u66 66),Z4076,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1229,(R u48 (R u43 Z2224 43) 48),Z3547⟩,⟨Z659,(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2539 u97 97),Z3773⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1798 u97 97) u107 107),Z2795,Z3906⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4011,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u18 Z1095 18),Z2047,Z3318⟩,⟨⟨Z539,Z4125,Z539,Z539⟩,(R Z1282 u91 91),Z2285,Z3614⟩,⟨Z715,(R u126 (R u94 Z1539 94) 126),(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3953,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z972 18),(R Z1901 u97 97),Z2969⟩,⟨⟨(R Z377 u7 7),(R Z4038 u91 91),(R Z377 u7 7),(R Z377 u7 7)⟩,Z1186,(R (R Z2116 u97 97) u107 107),Z3422⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,(R (R Z1364 u31 31) u59 59),(R Z2354 u62 62),Z3688⟩,⟨(R u48 Z784 48),(R u34 (R u1 Z1669 1) 34),Z2691,Z3847⟩⟩,⟨⟨⟨Z186,Z3973,Z186,Z186⟩,Z1021,Z1958,Z3087⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,(R u98 Z2161 98),Z3495⟩,⟨Z645,Z1412,(R u48 (R Z2457 u47 47) 48),Z3745⟩,⟨Z808,(R u43 Z1754 43),(R (R Z2752 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3993,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1064,(R u48 Z2019 48),(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨Z518,Z4093,Z518,Z518⟩,Z1236,(R u48 (R u43 Z2230 43) 48),Z3574⟩,⟨Z665,(R u94 Z1478 94),(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2872,Z3912⟩⟩,⟨⟨⟨(R u71 Z335 71),(R Z4017 u91 91),(R u71 Z335 71),(R u71 Z335 71)⟩,(R u94 (R u82 Z1113 82) 94),(R Z2063 u112 112),Z3325⟩,⟨⟨(R (R Z563 u91 91) u107 107),Z4129,(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,(R u18 Z1290 18),(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨Z725,(R u126 (R u94 Z1545 94) 126),(R Z2643 u119 119),Z3816⟩,⟨Z926,Z1852,Z2920,Z3932⟩⟩⟩,⟨⟨⟨⟨(R Z113 u7 7),Z3957,(R Z113 u7 7),(R Z113 u7 7)⟩,(R u18 Z983 18),(R u34 Z1910 34),(R u126 Z2992 126)⟩,⟨⟨(R u71 Z388 71),(R Z4044 u91 91),(R u71 Z388 71),(R u71 Z388 71)⟩,Z1192,(R u34 Z2125 34),Z3451⟩,⟨⟨Z624,Z4162,Z624,Z624⟩,Z1395,Z2364,Z3716⟩,⟨Z789,(R u34 Z1720 34),Z2700,Z3858⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3977,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1032,(R (R (R Z1983 u7 7) u47 47) u55 55),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z450 65),Z4065,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,(R u43 Z2174 43),Z3524⟩,⟨Z650,Z1436,Z2488,Z3756⟩,⟨Z815,(R u43 Z1766 43),(R Z2778 u62 62),Z3896⟩⟩,⟨⟨⟨Z275,Z4003,Z275,Z275⟩,Z1071,(R u48 Z2028 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z524,Z4104,Z524,Z524⟩,Z1247,(R u48 Z2242 48),Z3579⟩,⟨Z671,(R u94 Z1527 94),(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨(R u82 Z902 82),(R u34 Z1814 34),(R Z2883 u55 55),Z3916⟩⟩,⟨⟨⟨(R u71 Z342 71),Z4022,(R u71 Z342 71),(R u71 Z342 71)⟩,Z1129,Z2070,Z3335⟩,⟨⟨Z574,Z4142,Z574,Z574⟩,(R u18 Z1308 18),Z2320,Z3635⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1623,Z2654,Z3828⟩,⟨Z937,Z1867,(R (R Z2933 u59 59) u61 61),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,Z953,Z1881,(R u123 Z2941 123)⟩,⟨⟨(R u71 Z347 71),Z4029,(R u71 Z347 71),(R u71 Z347 71)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2089,Z3352⟩,⟨⟨Z602,Z4147,Z602,Z602⟩,(R u94 (R u82 Z1331 82) 94),(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨Z777,(R u94 Z1643 94),Z2670,Z3833⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3963,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),(R u34 Z1922 34),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u1 Z420 1),Z4050,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1202,(R u98 Z2148 98),Z3464⟩,⟨Z631,Z1401,(R u48 Z2446 48),Z3724⟩,⟨Z794,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3983 u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1046,(R u71 Z1997 71),(R u123 Z3100 123)⟩,⟨⟨Z489,Z4073,Z489,Z489⟩,Z1226,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3542⟩,⟨Z656,(R Z1444 u91 91),Z2525,Z3763⟩,⟨(R Z829 u112 112),(R (R Z1794 u97 97) u107 107),(R u126 Z2787 126),Z3902⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4008,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u18 Z1083 18),Z2041,(R u63 Z3273 63)⟩,⟨⟨(R u43 Z531 43),Z4110,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1267,Z2276,Z3595⟩,⟨(R Z695 u30 30),(R u126 (R u94 Z1535 94) 126),(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2904,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3946,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z969 u91 91),Z1894,(R Z2963 u125 125)⟩,⟨⟨Z353,(R Z4034 u91 91),Z353,Z353⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2111 u97 97) u107 107),Z3380⟩,⟨⟨Z615,Z4153,Z615,Z615⟩,Z1349,(R u48 Z2333 48),Z3683⟩,⟨(R u48 Z781 48),(R u34 (R u1 Z1663 1) 34),Z2679,Z3840⟩⟩,⟨⟨⟨Z175,Z3967,Z175,Z175⟩,(R u82 Z1009 82),(R u98 Z1942 98),Z3071⟩,⟨⟨(R u65 Z437 65),Z4057,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1210,(R u98 Z2157 98),Z3489⟩,⟨Z637,Z1406,(R u48 Z2452 48),Z3739⟩,⟨Z804,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2747 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3987,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1057,Z2014,Z3113⟩,⟨⟨(R Z511 u66 66),Z4077,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1231,(R u43 Z2226 43),Z3559⟩,⟨Z660,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2802,Z3908⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4012,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u82 Z1103 82),Z2053,Z3319⟩,⟨⟨Z543,Z4126,Z543,Z543⟩,(R Z1283 u91 91),Z2294,Z3616⟩,⟨(R u94 Z716 94),(R u94 Z1540 94),(R u123 Z2622 123),Z3809⟩,⟨Z917,(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z973 18),(R Z1903 u97 97),Z2981⟩,⟨⟨(R Z378 u7 7),(R Z4040 u91 91),(R Z378 u7 7),(R Z378 u7 7)⟩,Z1187,Z2117,Z3434⟩,⟨⟨Z620,Z4158,Z620,Z620⟩,(R (R Z1366 u31 31) u59 59),(R u126 Z2361 126),Z3689⟩,⟨Z785,(R u34 Z1714 34),Z2692,Z3848⟩⟩,⟨⟨⟨Z187,Z3974,Z187,Z187⟩,Z1023,Z1959,Z3089⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1215,(R u98 Z2163 98),Z3496⟩,⟨Z646,Z1413,(R u48 (R Z2458 u47 47) 48),Z3746⟩,⟨Z809,(R u43 Z1763 43),Z2753,Z3885⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3994,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1065,(R u48 Z2020 48),(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨(R u43 Z519 43),Z4095,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1239,(R u43 Z2233 43),Z3575⟩,⟨Z666,(R u94 Z1479 94),(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2875,Z3913⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4018,(R u71 Z336 71),(R u71 Z336 71)⟩,(R u82 Z1115 82),Z2064,Z3327⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z4130,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 (R u94 Z1546 94) 126),Z2647,Z3817⟩,⟨Z934,Z1854,Z2921,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3958,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u18 Z985 18),(R u34 Z1911 34),(R u126 Z2997 126)⟩,⟨⟨(R u71 Z389 71),(R Z4045 u91 91),(R u71 Z389 71),(R u71 Z389 71)⟩,Z1196,(R u34 Z2128 34),Z3456⟩,⟨⟨Z626,Z4163,Z626,Z626⟩,Z1397,(R u126 Z2365 126),Z3718⟩,⟨(R u48 Z790 48),(R u34 Z1723 34),Z2710,Z3860⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3978,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1037,(R (R (R Z1984 u7 7) u47 47) u55 55),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z452 65),Z4067,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1222,(R u43 Z2179 43),Z3536⟩,⟨Z651,Z1437,Z2499,Z3758⟩,⟨Z817,Z1769,(R Z2779 u62 62),Z3897⟩⟩,⟨⟨⟨Z287,Z4004,Z287,Z287⟩,Z1072,(R u48 Z2029 48),(R u63 Z3269 63)⟩,⟨⟨(R u43 Z525 43),Z4106,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1248,Z2265,Z3589⟩,⟨Z675,(R u94 Z1529 94),Z2594,Z3794⟩,⟨(R u82 Z903 82),(R u34 Z1815 34),(R Z2884 u55 55),Z3918⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4024,(R u71 Z343 71),(R u71 Z343 71)⟩,Z1130,(R u43 Z2076 43),Z3337⟩,⟨⟨Z575,Z4143,Z575,Z575⟩,(R Z1311 u30 30),(R (R Z2323 u111 111) u125 125),Z3637⟩,⟨(R u71 Z752 71),(R (R Z1628 u30 30) u31 31),Z2655,Z3829⟩,⟨Z938,Z1868,(R (R Z2934 u59 59) u61 61),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
