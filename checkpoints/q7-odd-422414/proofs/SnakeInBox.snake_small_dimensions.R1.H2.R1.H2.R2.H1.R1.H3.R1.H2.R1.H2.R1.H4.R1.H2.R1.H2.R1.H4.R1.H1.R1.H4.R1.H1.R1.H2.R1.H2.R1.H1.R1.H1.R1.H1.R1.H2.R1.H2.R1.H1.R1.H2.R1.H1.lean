import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 95667175669776) (lf 548871) (lf 548871)) (lf 106113677910161) (lf 1630279) (lf 13282160193960214593576)) (node (node (lf 25839664226311) (lf 442403) (lf 25839664226311) (lf 25839664226311)) (lf 90068884532266470469812234) (lf 15906480331) (lf 2007157)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 97318524526737) (lf 1089988771796639890) (lf 3408159)) (node (lf 32437673615371) (lf 4362543159) (lf 14765744338) (lf 3424597))) (node (node (node (lf 2617434119) (lf 10200834072) (lf 2617434119) (lf 2617434119)) (lf 1859747) (lf 1646665) (lf 130307900137643)) (node (node (lf 96216999387271) (lf 16107044899) (lf 96216999387271) (lf 96216999387271)) (lf 4094009387) (lf 114912858300615) (lf 206715971502168)) (node (node (lf 30238650343447) (lf 128657222615126) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320616) (lf 14295916693) (lf 3309867)) (node (lf 87971467526284) (lf 32439015923739) (lf 14832803997) (lf 3440993))) (node (node (node (lf 110511187435657) (lf 10940022812) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 15638143177) (lf 16175177933)) (node (node (lf 44533509398543) (lf 12482723894) (lf 44533509398543) (lf 44533509398543)) (lf 26941189349391) (lf 7583965261) (lf 3293443)) (node (node (lf 118207768879239) (lf 15705358442) (lf 118207768879239) (lf 118207768879239)) (lf 133603213598867) (lf 14430134423) (lf 3391803)) (node (lf 87971601760398) (lf 11658617006051033448476) (lf 5973352481) (lf 3285391))) (node (node (node (lf 11476787339) (lf 95668115193886) (lf 11476787339) (lf 11476787339)) (lf 15637749927) (lf 120410416439435) (lf 132506990543024)) (node (node (lf 7674638247921714299016) (lf 12483076154) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 1728595) (lf 3244303)) (node (lf 119309428007061) (lf 16443154581) (lf 119311441666201) (lf 3293509)) (node (lf 18143888220177) (lf 106115221553312) (lf 958565) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 9664225296) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 12027664485213765386246) (lf 1080992019110461608)) (node (node (lf 25840603750411) (lf 12885426211) (lf 25840603750411) (lf 25840603750411)) (lf 102815948431499) (lf 14027432077) (lf 16443662549)) (node (node (lf 46731190542357) (lf 117661569302606) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 6241820755) (lf 3522847)) (node (lf 50031738707979) (lf 4362543157) (lf 1810525) (lf 3490135))) (node (node (node (lf 10134610055) (lf 102264782405656) (lf 10134610055) (lf 10134610055)) (lf 1417385) (lf 5973352521) (lf 129758144315562)) (node (node (lf 113811198713999) (lf 11677384750) (lf 113811198713999) (lf 113811198713999)) (lf 7315267629) (lf 114363102478534) (lf 16443613405)) (node (node (lf 47830836371475) (lf 15369715802) (lf 47830836371475) (lf 47830836371475)) (lf 32439284441139) (lf 14832803989) (lf 3457327)) (node (lf 990879889489035404) (lf 1414162721943142426) (lf 778327) (lf 3162467))) (node (node (node (lf 900812294652502150) (lf 105563585773596) (lf 900812294652502150) (lf 900812294652502150)) (lf 1035920284480454790) (lf 1663051) (lf 1974385)) (node (node (lf 82209907429036952849055752) (lf 14362001462) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1360113478899417102) (lf 7583965201) (lf 3449251)) (node (node (lf 963853893275631750) (lf 133056611369066) (lf 963853893275631750) (lf 963853893275631750)) (lf 3825639475) (lf 5973401685) (lf 3277117)) (node (lf 10671538318) (lf 35738222010401) (lf 1585318751787155488) (lf 3506545))) (node (node (node (lf 9887797121271134789642) (lf 10603749406) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12416524425) (lf 1053955576194228362) (lf 64329148555315)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 63228026216531) (lf 3178773)) (node (lf 7969822186296669536392) (lf 31339772698647) (lf 119311240331416) (lf 3342663)) (node (lf 2214830097) (lf 680003) (lf 2007269) (lf 3359103)))) (node (node (node (node (lf 89070240874630) (lf 9664503824) (lf 89070240874630) (lf 89070240874630)) (lf 864779649611399312) (lf 127008023060679) (lf 59930565173291)) (node (node (lf 43432789794823) (lf 14362001443) (lf 43432789794823) (lf 43432789794823)) (lf 129204361715851) (lf 1695823) (lf 1990887)) (node (node (lf 117108257235091) (lf 15436726350) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 5973385237) (lf 3227941)) (node (lf 51129505521691) (lf 106115288703129) (lf 6241820701) (lf 3440987))) (node (node (node (lf 13355901063) (lf 119856968712216) (lf 13355901063) (lf 13355901063)) (lf 1876149) (lf 5973286921) (lf 62129722712109)) (node (node (lf 96217938911367) (lf 117659421818926) (lf 96217938911367) (lf 96217938911367)) (lf 11611234445) (lf 113813011087502) (lf 1933532)) (node (node (lf 47832447049751) (lf 133055537627226) (lf 47832447049751) (lf 47832447049751)) (lf 63225878470707) (lf 47834326425623) (lf 3162419)) (node (lf 18144022421519) (lf 12550815914) (lf 6376087631) (lf 3211625))) (node (node (node (lf 1812062219) (lf 10469810204) (lf 1812062219) (lf 1812062219)) (lf 2751782921) (lf 50033081278475) (lf 1657386792527921200)) (node (node (lf 88520417992841) (lf 1884214) (lf 88520417992841) (lf 88520417992841)) (lf 97318524510351) (lf 132505178595529) (lf 3383707)) (node (lf 48932092911641) (lf 3825639445) (lf 5973401673) (lf 3440961)) (node (lf 35736342749213) (lf 1441187618913452064) (lf 13060808269526108487714) (lf 3424627))) (node (node (node (lf 95118293082253) (lf 10604027934) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 7315497035) (lf 1666395641519685682)) (node (node (lf 3422740499) (lf 117660629778496) (lf 3422740499) (lf 3422740499)) (lf 62125695688721) (lf 102157552558725185994768402) (lf 3293463)) (node (lf 17044376608779) (lf 1396146674501828630) (lf 51133398212635) (lf 3359055)) (node (lf 4362346521) (lf 630857) (lf 15638257831) (lf 3473791)))) (node (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (lf 811043) (lf 127007486173319) (lf 1630362445917274154)) (node (node (lf 87420906365067) (lf 1884195) (lf 87420906365067) (lf 87420906365067)) (lf 8633859947400709554314) (lf 12322848423588720623686) (lf 7852597337)) (node (node (lf 954862087250813074) (lf 119861129461846) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607913) (lf 102762974726248130400632852) (lf 3162407)) (node (lf 85837127663781805736280084) (lf 1531963) (lf 121510733455517) (lf 3277149))) (node (node (node (lf 9740205152083657170950) (lf 128653061865496) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 30239724199943) (lf 15638012103) (lf 132507057873101)) (node (node (lf 6420178585566483398790) (lf 15436464174) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218125) (lf 62127843434569) (lf 3187075)) (node (node (lf 87421443301523) (lf 15705350250) (lf 87421443301523) (lf 87421443301523)) (lf 92487031319405306755432466) (lf 12617996332616565440534) (lf 3424567)) (node (lf 10551960966121102950414) (lf 33539064504349) (lf 6375989279) (lf 3178861))) (node (node (node (lf 5033385995) (lf 131951865233436) (lf 5033385995) (lf 5033385995)) (lf 7046766601) (lf 129206509478091) (lf 132507057660081)) (node (node (lf 97316510998665) (lf 105565599039546) (lf 97316510998665) (lf 97316510998665)) (lf 96768768688294) (lf 132505178546321) (lf 3178765)) (node (lf 101715094462613) (lf 12148170901) (lf 729161) (lf 3178821)) (node (lf 2214846489) (lf 106115221553312) (lf 1089999767986790562) (lf 3375481))) (node (node (node (lf 918828892453707914) (lf 131951999451166) (lf 918828892453707914) (lf 918828892453707914)) (lf 58827831894059) (lf 5436448781) (lf 134706483585203)) (node (node (lf 5570453523) (lf 15436611648) (lf 5570453523) (lf 5570453523)) (lf 62126769446953) (lf 133605361361107) (lf 3522841)) (node (lf 32437539397643) (lf 35737953558581) (lf 12765570287955624935450) (lf 3162451)) (node (lf 88521357631633) (lf 1745101) (lf 1044962122311188646) (lf 85771570872336))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9664118800) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521223381137) (lf 47834058006599) (lf 132506789404873)) (node (node (lf 25840603766799) (lf 1335350) (lf 25840603766799) (lf 25840603766799)) (lf 102816082665643) (lf 13758980237) (lf 7852679253)) (node (node (lf 14161207443) (lf 1884227) (lf 14161207443) (lf 14161207443)) (lf 132503030849709) (lf 1089990970819895442) (lf 3440927)) (node (lf 50029859659787) (lf 3825655849) (lf 14765744330) (lf 3359063))) (node (node (node (lf 4764917767) (lf 10939990040) (lf 4764917767) (lf 4764917767)) (lf 10773348927599370633250) (lf 5436416071) (lf 129207851638955)) (node (node (lf 113809185431687) (lf 16107462768) (lf 113809185431687) (lf 113809185431687)) (lf 7315234859) (lf 114912858300559) (lf 206715971502136)) (node (node (lf 47830836387863) (lf 131955757547606) (lf 47830836387863) (lf 47830836387863)) (lf 8855234388183685070992) (lf 14832836821) (lf 3359023)) (node (lf 990879889489035404) (lf 1414163272303001642) (lf 14832738461) (lf 3490145))) (node (node (node (lf 110512261177481) (lf 95667980976156) (lf 110512261177481) (lf 110512261177481)) (lf 127004935774343) (lf 14564270217) (lf 16175177901)) (node (node (lf 44533509398537) (lf 12885426230) (lf 44533509398537) (lf 44533509398537)) (lf 26941189316623) (lf 5436448785) (lf 3326211)) (node (node (lf 118208171532435) (lf 16108011632) (lf 118208171532435) (lf 118208171532435)) (lf 1089973376486105250) (lf 14430036119) (lf 3506491)) (node (lf 10738720918) (lf 11658630518499183001628) (lf 1585318752055656528) (lf 3375473))) (node (node (node (lf 13624270987) (lf 10603642910) (lf 13624270987) (lf 13624270987)) (lf 12416589993) (lf 129206509461643) (lf 132506722107568)) (node (node (lf 7674638256168252850316) (lf 15369453626) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622125) (lf 50033618231379) (lf 3375377)) (node (lf 6789122479188201341064) (lf 1098979476296319124) (lf 119311374647496) (lf 3342661)) (node (lf 35736342732825) (lf 106115221553312) (lf 1876195) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 113259361976336) (lf 1204363) (lf 1204363)) (lf 725166411895472272) (lf 118211393167559) (lf 1049465172316979368)) (node (node (lf 43432789794827) (lf 12886237248) (lf 43432789794827) (lf 43432789794827)) (lf 129205167038635) (lf 15906611405) (lf 16443662517)) (node (node (lf 46732801187861) (lf 119860592590926) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783057) (lf 7852433491) (lf 3293473)) (node (lf 85232590957988797898440714) (lf 35737953443865) (lf 6241869909) (lf 3539287))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 7047094345) (lf 129207784521898)) (node (node (lf 96217938911371) (lf 105564793733166) (lf 96217938911371) (lf 96217938911371)) (lf 7315365933) (lf 936862535504150670) (lf 16376496348)) (node (node (lf 47832446984211) (lf 15436824666) (lf 47832446984211) (lf 47832446984211)) (lf 63225610018867) (lf 16443416725) (lf 3506479)) (node (lf 1302559) (lf 12550815914) (lf 778319) (lf 3309923))) (node (node (node (lf 1138699) (lf 113260167282716) (lf 1138699) (lf 1138699)) (lf 1384489) (lf 50033081294923) (lf 62129722499121)) (node (node (lf 79724190736521) (lf 14630469686) (lf 79724190736521) (lf 79724190736521)) (lf 1360113478899384334) (lf 101553901283135817486237712) (lf 3482023)) (node (node (lf 963857191810515078) (lf 133057014022256) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094074931) (lf 5973401673) (lf 3309885)) (node (lf 1318945) (lf 35738221944865) (lf 1585317652275527712) (lf 3539313))) (node (node (node (lf 86321394720907) (lf 113260301500446) (lf 86321394720907) (lf 86321394720907)) (lf 15637881001) (lf 1053962173263995018) (lf 64329148424243)) (node (node (lf 1812111379) (lf 133053390143546) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 50033618214931) (lf 3277077)) (node (lf 7969822190145161576584) (lf 30239992635415) (lf 1794139) (lf 3162443)) (node (lf 4362346525) (lf 811075) (lf 15638257891) (lf 3383707)))) (node (node (node (node (lf 1105927) (lf 15369109520) (lf 1105927) (lf 1105927)) (lf 319523) (lf 127007083520135) (lf 59930564976683)) (node (node (lf 43433863536647) (lf 14362632278) (lf 43433863536647) (lf 43433863536647)) (lf 129205167022219) (lf 44535523139655) (lf 1990871)) (node (node (lf 117110136283283) (lf 128656685744206) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607917) (lf 7852499029) (lf 3260709)) (node (lf 51129237069837) (lf 106115288604825) (lf 6241755165) (lf 3490139))) (node (node (node (lf 13356032135) (lf 10201374744) (lf 13356032135) (lf 13356032135)) (lf 1026919682631073954) (lf 7047028745) (lf 13429720636300764741676)) (node (node (lf 113810124955783) (lf 119858445107246) (lf 113810124955783) (lf 113810124955783)) (lf 15906218155) (lf 1712209) (lf 16376496348)) (node (node (lf 47832446984199) (lf 1884261) (lf 47832446984199) (lf 47832446984199)) (lf 63225610002451) (lf 12617996333166656897094) (lf 3309875)) (node (lf 17044242358287) (lf 35738222026805) (lf 6376087583) (lf 3342697))) (node (node (node (lf 2885804043) (lf 15369207836) (lf 2885804043) (lf 2885804043)) (lf 3825606697) (lf 99739700883462732043010058) (lf 1657386792527724592)) (node (node (lf 97317584773263) (lf 15704342582) (lf 97317584773263) (lf 97317584773263)) (lf 97318524477583) (lf 114912858284177) (lf 3211529)) (node (lf 84628054252200188107210772) (lf 7852204085) (lf 5973401625) (lf 3506497)) (node (lf 2214846493) (lf 1441187618913386528) (lf 133606435250403) (lf 3277173))) (node (node (node (lf 112710479126669) (lf 15369224222) (lf 112710479126669) (lf 112710479126669)) (lf 58827026571307) (lf 5167996941) (lf 1666395090623021106)) (node (node (lf 5570224147) (lf 119859653066816) (lf 5570224147) (lf 5570224147)) (lf 35737416605713) (lf 102158438002440724053245970) (lf 3375385)) (node (lf 32437673631771) (lf 1396146674501730326) (lf 50033349713947) (lf 3457359)) (node (lf 4362346513) (lf 11953940565911115726914) (lf 128108608413863) (lf 3506559)))) (node (node (node (node (lf 1543626759) (lf 133050571571216) (lf 1543626759) (lf 1543626759)) (lf 1368227) (lf 963883583378350214) (lf 1630361895557480490)) (node (node (lf 96216999387275) (lf 1884323) (lf 96216999387275) (lf 96216999387275)) (lf 8633913990596238000266) (lf 12322848423588720623630) (lf 7852597305)) (node (node (lf 954862087519248530) (lf 14362124374) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030800529) (lf 14564368595) (lf 3211559)) (node (lf 85837127663781805736280076) (lf 33539064487979) (lf 14832853197) (lf 3342685))) (node (node (node (lf 84122371432583) (lf 131951596797976) (lf 84122371432583) (lf 84122371432583)) (lf 10846892702916925472774) (lf 13490512009) (lf 132507057873069)) (node (node (lf 7600842263877932630150) (lf 128654538260526) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1062946280693907596) (lf 7583965263) (lf 3195139)) (node (node (lf 118207768879251) (lf 16107044965) (lf 118207768879251) (lf 118207768879251)) (lf 102816485367955) (lf 14564384979) (lf 3506487)) (node (lf 10551960965571011592206) (lf 33539064438813) (lf 6241853521) (lf 3244397))) (node (node (node (lf 5033517067) (lf 133051376877596) (lf 5033517067) (lf 5033517067)) (lf 11879653543) (lf 129207314784459) (lf 132506789224625)) (node (node (lf 114910844690577) (lf 113262180548666) (lf 114910844690577) (lf 114910844690577)) (lf 96768768688270) (lf 941365585509941392) (lf 3244301)) (node (lf 119307280507029) (lf 16443154611) (lf 5973286937) (lf 3195205)) (node (lf 35736342749201) (lf 12953518256) (lf 827491) (lf 3424633))) (node (node (node (lf 1171471) (lf 133051511095326) (lf 1171471) (lf 1171471)) (lf 58827026554891) (lf 7315628109) (lf 16309313747)) (node (node (lf 10134659219) (lf 128655746220096) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 120410819158163) (lf 3244315)) (node (lf 50031738724379) (lf 3825655861) (lf 12765570287405265141786) (lf 3277139)) (node (lf 106113677910173) (lf 1876173) (lf 1908841) (lf 86871082516496))))) (node (node (node (node (node (lf 1138823) (lf 102264245534736) (lf 1138823) (lf 1138823)) (lf 106113677893785) (lf 47834057990151) (lf 132506789404841)) (node (node (lf 43432789811215) (lf 12482723875) (lf 43432789811215) (lf 43432789811215)) (lf 96218878664843) (lf 14832771277) (lf 7852679221)) (node (node (lf 14161436819) (lf 16107044931) (lf 14161436819) (lf 14161436819)) (lf 106114751783081) (lf 1744981) (lf 3473695)) (node (lf 50031738740763) (lf 3825655833) (lf 120960977617098) (lf 3408215))) (node (node (node (lf 9597689991) (lf 95667712540696) (lf 9597689991) (lf 9597689991)) (lf 1384611) (lf 5973286983) (lf 129758144512202)) (node (node (lf 96217938927759) (lf 16241279011) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 114912858267791) (lf 206715971371064)) (node (node (lf 47832447000599) (lf 133055269191766) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827363070096) (lf 16443449557) (lf 3408175)) (node (lf 120957017759892) (lf 1414163272303001626) (lf 995415378645057692) (lf 3514795))) (node (node (node (lf 756688309946753158) (lf 10469425180) (lf 756688309946753158) (lf 756688309946753158)) (lf 127005338427527) (lf 15638012041) (lf 132507057627309)) (node (node (lf 82209907429036952849072140) (lf 548918) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 25841409253391) (lf 7583965257) (lf 3350935)) (node (node (lf 118208171532423) (lf 16242229362) (lf 118208171532423) (lf 118208171532423)) (lf 1089970077883973778) (lf 972895731106496662) (lf 3522875)) (node (lf 10738720910) (lf 1581121) (lf 1585318752055656480) (lf 3457393))) (node (node (node (lf 13624500363) (lf 102265185058846) (lf 13624500363) (lf 13624500363)) (lf 11879653513) (lf 129207314768011) (lf 1990771)) (node (node (lf 7674638256168252850312) (lf 15436562490) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189365777) (lf 63227757764691) (lf 3490065)) (node (lf 7969714099905612644488) (lf 31339772796967) (lf 119311374647448) (lf 3162439)) (node (lf 2214830105) (lf 581699) (lf 1908965) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 117657408552976) (lf 1335435) (lf 1335435)) (lf 864779649745649816) (lf 127007486189767) (lf 1080992018976014504)) (node (node (lf 43433863536651) (lf 13825064995) (lf 43433863536651) (lf 43433863536651)) (lf 102816082649227) (lf 15906480269) (lf 16443416757)) (node (node (lf 10182981059645553156114) (lf 13825253454) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607919) (lf 6241853525) (lf 3178789)) (node (lf 1286173) (lf 4362543145) (lf 6241869901) (lf 3359067))) (node (node (node (lf 13355835527) (lf 113259898847256) (lf 13355835527) (lf 13355835527)) (lf 1876137) (lf 5436416009) (lf 1941613)) (node (node (lf 113810124955787) (lf 11677491246) (lf 113810124955787) (lf 113810124955787)) (lf 7315234829) (lf 114363102478478) (lf 1999084)) (node (node (lf 30238650327047) (lf 128657491050586) (lf 30238650327047) (lf 30238650327047)) (lf 63225878454323) (lf 9003002018649834406036) (lf 3522863)) (node (lf 18144022454295) (lf 1532082) (lf 778271) (lf 3342691))) (node (node (node (lf 1006739467) (lf 117658213859356) (lf 1006739467) (lf 1006739467)) (lf 3288670247) (lf 58829979623499) (lf 62129454063665)) (node (node (lf 97316511015053) (lf 827446) (lf 97316511015053) (lf 97316511015053)) (lf 1360112928808026126) (lf 132505178595533) (lf 3514795)) (node (lf 1253401) (lf 7852171315) (lf 729175) (lf 3350935)) (node (lf 18144022470681) (lf 35737953509409) (lf 1859683) (lf 3359091))) (node (node (node (lf 95118293049483) (lf 117658348077086) (lf 95118293049483) (lf 95118293049483)) (lf 8560118009301034123400) (lf 5436448843) (lf 1666395641519816786)) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (lf 35737416622097) (lf 63227757748243) (lf 3162391)) (node (lf 7969822190145161560200) (lf 11437233557518980268054) (lf 51133398278219) (lf 3244363)) (node (lf 35736342700049) (lf 598083) (lf 128108608643239) (lf 3408255)))) (node (node (node (node (lf 1006706695) (lf 15436218384) (lf 1006706695) (lf 1006706695)) (lf 352291) (lf 127008023109831) (lf 1630362445917470794)) (node (node (lf 43433863667727) (lf 14630469667) (lf 43433863667727) (lf 43433863667727)) (lf 6862972516324592599178) (lf 44535523139599) (lf 1892567)) (node (node (lf 99516339658901) (lf 131955220676686) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 6241820693) (lf 3309861)) (node (lf 51131384569883) (lf 105565532881064) (lf 12839352759550854397980) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 15369175064) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368103) (lf 14027399367) (lf 13429734148748914294828)) (node (node (lf 113811198697607) (lf 11677769774) (lf 113811198697607) (lf 113811198697607)) (lf 11879686285) (lf 5436465229) (lf 3129438)) (node (node (lf 84022336846697872777953286) (lf 1884389) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 63225878437907) (lf 12617996333166656897046) (lf 3359031)) (node (lf 10551960966121102983190) (lf 35738222026797) (lf 6376054863) (lf 3391851))) (node (node (node (lf 5033287691) (lf 15436316700) (lf 5033287691) (lf 5033287691)) (lf 7046832169) (lf 99740291179273090748661770) (lf 1657386792259289136)) (node (node (lf 114909770817679) (lf 16107044918) (lf 114909770817679) (lf 114909770817679)) (lf 96218744414351) (lf 132505178595473) (lf 3227913)) (node (lf 84628054252200188107210760) (lf 7852236853) (lf 729173) (lf 3522881)) (node (lf 18144022437905) (lf 1441187618644951072) (lf 1053968771944571042) (lf 3309941))) (node (node (node (lf 112711552966797) (lf 15436333086) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 6241787981) (lf 16443662563)) (node (node (lf 3422773267) (lf 12885729344) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 102158438020455122562727954) (lf 3424537)) (node (lf 50029859676187) (lf 1396146124410372118) (lf 12765570287955625001034) (lf 3490127)) (node (lf 87045020344130017658339344) (lf 1679561) (lf 15504007367) (lf 3539327)))) (node (node (node (node (lf 2617368583) (lf 85772107743256) (lf 2617368583) (lf 2617368583)) (lf 1400995) (lf 1035941177416278150) (lf 130307900334283)) (node (node (lf 113809185431691) (lf 15704342563) (lf 113809185431691) (lf 113809185431691)) (lf 1417261) (lf 12322848423588720590862) (lf 7852466233)) (node (node (lf 1237015) (lf 15369683030) (lf 1237015) (lf 1237015)) (lf 132504104607889) (lf 14832804051) (lf 3309863)) (node (lf 85837127663781805736230924) (lf 33539064487963) (lf 121510733389981) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 133051108442136) (lf 110511187370119) (lf 110511187370119)) (lf 10846928731713944436742) (lf 14564335817) (lf 15906726093)) (node (node (lf 7600842271574514024582) (lf 131953073193006) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1433647) (lf 5436465169) (lf 3227907)) (node (node (lf 87421443301511) (lf 16241279077) (lf 87421443301511) (lf 87421443301511)) (lf 133603213615283) (lf 14564384967) (lf 3522871)) (node (lf 88521357582479) (lf 35738221977629) (lf 6241853473) (lf 3309933))) (node (node (node (lf 9597722763) (lf 10603487262) (lf 9597722763) (lf 9597722763)) (lf 12416524455) (lf 120410282221707) (lf 132506990739664)) (node (node (lf 6493974569610265067656) (lf 117660227125306) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96768768655502) (lf 1080978823360118928) (lf 3326221)) (node (lf 101715094462601) (lf 12416622741) (lf 729113) (lf 3227973)) (node (lf 2214846481) (lf 12953518240) (lf 860261) (lf 3449251))) (node (node (node (lf 17043571204107) (lf 11677319203) (lf 17043571204107) (lf 17043571204107)) (lf 58827831861259) (lf 14027432139) (lf 16309182643)) (node (node (lf 12013707411) (lf 131954281152576) (lf 12013707411) (lf 12013707411)) (lf 91882494649641645356941328) (lf 120410953375891) (lf 3490077)) (node (lf 32437673615379) (lf 35737953558569) (lf 121510733439179) (lf 3293523)) (node (lf 88521357598865) (lf 1876181) (lf 7584161865) (lf 9663963152))))) (node (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (lf 106113677893777) (lf 12027628456416746422278) (lf 132506789159081)) (node (node (lf 43433863553039) (lf 12483584058) (lf 43433863553039) (lf 43433863553039)) (lf 129204361732267) (lf 15906513101) (lf 13724904574675183108148)) (node (node (lf 945853788350218387) (lf 16241279043) (lf 945853788350218387) (lf 945853788350218387)) (lf 97318524493969) (lf 5973385299) (lf 3490079)) (node (lf 50031738707987) (lf 35737953542169) (lf 14698561738) (lf 3424599))) (node (node (node (lf 13355786375) (lf 10200989720) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 7047028807) (lf 129758144512170)) (node (node (lf 113810124972175) (lf 16241680498) (lf 113810124972175) (lf 113810124972175)) (lf 3288702989) (lf 113813078204559) (lf 206715166064696)) (node (node (lf 30238650327059) (lf 14630559834) (lf 30238650327059) (lf 30238650327059)) (lf 1466419) (lf 16443482325) (lf 3440943)) (node (lf 120957017759884) (lf 1414163272302936090) (lf 778331) (lf 3539297))) (node (node (node (lf 900812294115631238) (lf 102265050841116) (lf 900812294115631238) (lf 900812294115631238)) (lf 783718705347707014) (lf 8560262142083443769480) (lf 8855504637150434525356)) (node (node (lf 82209907429036952849072136) (lf 13825065014) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1360113478899417126) (lf 5436416017) (lf 3416479)) (node (node (lf 711652314142883974) (lf 131957099724906) (lf 711652314142883974) (lf 711652314142883974)) (lf 1482805) (lf 1777753) (lf 3244349)) (node (lf 87971601760398) (lf 35738222010417) (lf 1585318752055590944) (lf 3482023))) (node (node (node (lf 9887797121270329483274) (lf 105563719991326) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15637815465) (lf 981897982156300426) (lf 64329148555347)) (node (node (lf 7674638256168252833928) (lf 128655343566906) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688749) (lf 63228026200147) (lf 3522833)) (node (lf 7969822190145161576596) (lf 31339772796951) (lf 119311374549144) (lf 3211591)) (node (lf 35736342732817) (lf 614467) (lf 1941733) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 119856431841296) (lf 1335443) (lf 1335443)) (lf 864779649745649808) (lf 113812943986823) (lf 1925227)) (node (node (lf 25840603750407) (lf 13825761358) (lf 25840603750407) (lf 25840603750407)) (lf 129205167055019) (lf 8707854109071898132620) (lf 1103514964915290292)) (node (node (lf 86321931657363) (lf 15369617486) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849681) (lf 7852466261) (lf 3195173)) (node (lf 33537319477275) (lf 4362543129) (lf 6241869853) (lf 3391835))) (node (node (node (lf 11208417415) (lf 117657945423896) (lf 11208417415) (lf 11208417415)) (lf 1482925) (lf 7047159881) (lf 62129722712141)) (node (node (lf 113811198697611) (lf 113261375242286) (lf 113811198697611) (lf 113811198697611)) (lf 11879686315) (lf 114363102445710) (lf 1999068)) (node (node (lf 47830836371463) (lf 131956025983066) (lf 47830836371463) (lf 47830836371463)) (lf 32439284424723) (lf 1761367) (lf 3309873)) (node (lf 18144022454287) (lf 1532074) (lf 6376087639) (lf 3178857))) (node (node (node (lf 1812045835) (lf 119857237147676) (lf 1812045835) (lf 1812045835)) (lf 3825541159) (lf 58829979639883) (lf 1657386792527921232)) (node (node (lf 114908697059469) (lf 1876022) (lf 114908697059469) (lf 114908697059469)) (lf 97318524510375) (lf 114912858316945) (lf 3547567)) (node (lf 48929945346057) (lf 4094107701) (lf 5973401625) (lf 3375425)) (node (lf 18144022470673) (lf 1441187618913452080) (lf 13060772240729089523746) (lf 3391859))) (node (node (node (lf 112710479093899) (lf 119857371365406) (lf 112710479093899) (lf 112710479093899)) (lf 1400875) (lf 6241755211) (lf 1666395641519816754)) (node (node (lf 1812127763) (lf 113262583201856) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 63228026183699) (lf 3277079)) (node (lf 17044376608787) (lf 1396146674501828646) (lf 51133398278171) (lf 3342667)) (node (lf 2214797329) (lf 630851) (lf 15638257863) (lf 3441023)))) (node (node (node (node (lf 2617319431) (lf 128652524994576) (lf 2617319431) (lf 2617319431)) (lf 417827) (lf 118211393151111) (lf 1630362445917470762)) (node (node (lf 81605370651179753903570950) (lf 14631067738) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 8633913991695816810658) (lf 44535523106831) (lf 16242229462)) (node (node (lf 117108525703317) (lf 133054732320846) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 7852433429) (lf 3326245)) (node (lf 51131384602653) (lf 101716906541208) (lf 14832853205) (lf 3244381))) (node (node (node (lf 1122313) (lf 15436283928) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 14564270279) (lf 16175177963)) (node (node (lf 113811198828687) (lf 15369355310) (lf 113811198828687) (lf 113811198828687)) (lf 15906250925) (lf 5436465225) (lf 3162371)) (node (node (lf 84023517438318590189256710) (lf 15704342629) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 92487031301390908245950482) (lf 12617996333166656798742) (lf 3408183)) (node (lf 10551960966121102983182) (lf 35738222026781) (lf 6376054815) (lf 3457387))) (node (node (node (lf 2885902347) (lf 128653330300956) (lf 2885902347) (lf 2885902347)) (lf 7046897705) (lf 120410416455883) (lf 132507057856689)) (node (node (lf 114910844559503) (lf 16241279030) (lf 114910844559503) (lf 114910844559503)) (lf 792729753094504590) (lf 132505178579089) (lf 3326217)) (node (lf 84122774184073) (lf 12416622771) (lf 5973385241) (lf 3547567)) (node (lf 35736342749209) (lf 106115288670369) (lf 1089997568963535010) (lf 3252619))) (node (node (node (lf 918828891648401546) (lf 128653464518686) (lf 918828891648401546) (lf 918828891648401546)) (lf 32438747488267) (lf 7315529805) (lf 16443662515)) (node (node (lf 5570256915) (lf 15369502784) (lf 5570256915) (lf 5570256915)) (lf 35737416572945) (lf 120410953392339) (lf 3490073)) (node (lf 32437539397651) (lf 1515577) (lf 12765570287955625000986) (lf 3211601)) (node (lf 88521357631641) (lf 1745097) (lf 15503777959) (lf 83572547584016)))) (node (node (node (node (lf 4764852231) (lf 86871619387416) (lf 4764852231) (lf 4764852231)) (lf 1466531) (lf 1035945575462789254) (lf 130307900334251)) (node (node (lf 87420906365063) (lf 15704809578) (lf 87420906365063) (lf 87420906365063)) (lf 3288703019) (lf 12322848423038629232654) (lf 7047159865)) (node (node (lf 47830433718291) (lf 15436791894) (lf 47830433718291) (lf 47830433718291)) (lf 7084346957107568115856) (lf 16443416787) (lf 3326247)) (node (lf 121506572181645) (lf 33539064422427) (lf 14832853149) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 86871887822876) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 15638077641) (lf 15906726061)) (node (node (lf 1187857) (lf 133052584837166) (lf 1187857) (lf 1187857)) (lf 26941189349415) (lf 62127843434513) (lf 3260675)) (node (node (lf 118208171548823) (lf 16242221170) (lf 118208171548823) (lf 118208171548823)) (lf 133602810945683) (lf 14430134471) (lf 3359035)) (node (lf 87971601760398) (lf 35738221912093) (lf 6241787937) (lf 3342701))) (node (node (node (lf 13624254603) (lf 10940039198) (lf 13624254603) (lf 13624254603)) (lf 11342766217) (lf 129207314800843) (lf 132506990739632)) (node (node (lf 7674566190327676371080) (lf 119859250413626) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96218677297294) (lf 1080978823225868432) (lf 3211535)) (node (lf 119307280490633) (lf 16443187381) (lf 119311441764505) (lf 3260741)) (node (lf 4362346527) (lf 12953452704) (lf 893029) (lf 3506553))) (node (node (node (lf 25839664226315) (lf 11678277678) (lf 25839664226315) (lf 25839664226315)) (lf 90068884478223274941366282) (lf 14832738507) (lf 1099011914909499570)) (node (node (lf 14161191059) (lf 133053792796736) (lf 14161191059) (lf 14161191059)) (lf 106114751783085) (lf 133605361344659) (lf 3359007)) (node (lf 50029859659795) (lf 35737953558553) (lf 120960977617098) (lf 3342675)) (node (lf 106113677910169) (lf 125358554317000) (lf 7584161833) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22aa4a6c5df0c65 0x201a4a7c2f105f6 0x253e4a7880105de 0x254625d85ab0931) (w 0x12b24a9c43d07fd 0xb224aac4b1086a 0x1fac37f49578106 0x1c9e3ee87268dff)) (q (w 0x1d3a4acc55d106d 0x157441d495b8fd6 0x257e0c281b492bb 0x12b24b0c0610171) (w 0x1b3c3aa4963899e 0x1d4a4b2c3d50eab 0x259e38383d50d9a 0x1d444b4c7dd0fb5))) (q (q (w 0x25b61ea86a312d7 0x1c2435286cf0fc1 0x25c62b083fe92df 0x1e824b9c7eb0e45) (w 0x1f6e3ed89758fba 0x17224bbc6a50b92 0x23924bcc1df0b5a 0x1e7a4bdc92b030a)) (q (w 0x25fe0dc897d8dfe 0x260636887e90d69 0x1e7a4c1c7eb0fb1 0x1fac3f449858fd6) (w 0x262635a879f130f 0x1fac39f498b8b92 0x250c26488148e7f 0x21e426487fa931b)))) (q (q (q (w 0x1d843ce8714931f 0x264e1f989918446 0x1ad44c3c9870fb1 0x265e3ec86a2932b) (w 0x15fa4c1c9830e69 0x134c1ff499988be 0x1f6c35244cf899e 0x267636787089337)) (q (w 0x18cc3ae87d70f75 0x1e94372463387e6 0xb7a4cfc7c90dcb 0x9bc1d749a1851e) (w 0x269617783d49347 0x269e497858f10b1 0x1fd24d4c7f30d69 0x1c244d5c6b50d9e))) (q (q (w 0x1ca43e387048e13 0x26be1db8858935b 0x17224d8c13d038d 0xb724d9c4c903de) (w 0x16a448c49b5816e 0x6140db49b78b4e 0x26ee13c82c89373 0x21324dec86110ca)) (q (w 0x2464417858f03ee 0x17242e3854d0aba 0x1a7c32a49bf8396 0x1f0c1ea85c91383) (w 0x424e1c74f0f3e 0x1cc24e2c21f0682 0xcdc38687318fc6 0xe041b743378446))))) (q (q (q (q (w 0x10e42f9860a938f 0x107426683fe8be7 0x26b40db49c9886a 0x76409081b89397) (w 0x273e15986ac939b 0x19724e8c73f0e9d 0x18dc31249d38c6e 0x275e1c8823293ab)) (q (w 0x7124ecc13f0385 0x224c00849db816e 0x231a4efc0ab13bb 0x424f0c8a9016e) (w 0x278e45488830156 0x1d4c4f2c7a50f45 0x1dca4f4c5c713cf 0x1e943ba47738f8e))) (q (q (w 0x1b2636487388eeb 0x21ba4f5c97d0b8d 0x1fac3c649ed8b5e 0x1d0a4f7c79f0f1b) (w 0x1f9c3a049f18d9a 0x27c64f887928e83 0xf4a44bc8970021 0x222c00849e993d2)) (q (w 0x221e44380109117 0x424f9c4150951 0x1fbc35a49f589fa 0x26ae4d5873c8fdf) (w 0x27de35882b707bd 0x160a4ebc39313ad 0x27ee2cd89f988ae 0xf4a2afc55f12e1)))) (q (q (q (w 0x2dc485497193ce 0x1b2c39449fd9166 0x242405680108e53 0x27fe2d585a91126) (w 0x7140e18139027e 0x27d42c34a0183fe 0x280e2d488f093eb 0x16a448480b71161)) (q (w 0x281e3f58734940b 0x28262f385e90d55 0x1c0c505c7dd0f0d 0x1e0a507c537141b) (w 0x1b2438147838fd6 0x220e44180109423 0xf7a396c6cf0e59 0xe044644a1385fe))) (q (q (w 0xffa50bc8f1142b 0x15344644a198b36 0x28763c1879e9437 0x712366c6cd0e0d) (w 0x224c1194707815a 0x1d641f94a1f923a 0x87410f83aa9443 0x179c2f486ac9447)) (q (w 0x275e51189d7144b 0x1b1611186c50e2d 0xd461f983511321 0x160238bc4610b05) (w 0x2ac0e249918206 0x289e09c81c29447 0x222a514c5a911b9 0x2ac4574a2b815a)))))) (q (q (q (q (q (w 0x28ac4774a2d815a 0x28be14786289457 0xf6a518c0b70391 0x174c3134a33861a) (w 0x1dc63f58770946b 0x1f9c3c74a378f3e 0x12ba51dc7851473 0x1dcc3824a3d8816)) (q (w 0x1c9e3938738947f 0x6e239cc31307bd 0x27b44364a0f941e 0x16dc2d9891893db) (w 0x256c3f449ed93da 0x21524adc6b507a6 0x23aa520c8e5076e 0x6e2521c85b076e))) (q (q (w 0x21fc008496792ce 0x223e447801090ff 0x29162d485ad10d9 0x21ca523c5ad10e9) (w 0xa3416d4a498b5a 0x27243314a4b815e 0x197c21f860a9393 0x5cc42a4a4d8cc2)) (q (w 0x1fca527c8e510ea 0x1c240dc47f38f4a 0x10f4220866294a3 0x1b2e36587c494a7) (w 0x111a3e2c54d1161 0x137a52ac4d10c06 0x12ba52bc3f707f2 0x8bc1cb4a598832)))) (q (q (q (w 0xbb41ea4a5b8452 0x1f463ee87d094bb 0x70a3f5c7eb0f99 0x298609f8a5f83ee) (w 0xe56114822f0729 0x16042c3847f08d1 0x27f4532c0b714c7 0x14fc2584a67857a)) (q (w 0x157c2a24a698b0e 0x4ec2c38457094e 0x7cc3fd4a6b89fa 0x29be3f587c294db) (w 0x29c63e787e70e6d 0x42539c7db0b95 0x118453ac1450286 0x12ba53bc5870392))) (q (q (w 0x1a4c4a24a798966 0x1a444924a7b8d2a 0x29fe53d8a7d923e 0x29da540c3570759) (w 0xe9253bc1c90a82 0xec446e4a8393a2 0xdbc1378279064e 0x2a163918735059a)) (q (w 0x1ada393c7270599 0xc3868a878fc6 0x9cc13d8a898446 0x2a3634186a49517) (w 0x236c43280a71009 0x2a462ae86a4951f 0x299a549c7e70f9d 0x22bc058888f09fa))))) (q (q (q (q (w 0x19ba4feca2d13fa 0xb323e6c6d10f9a 0x27f44354a2d84f2 0x299e221804693fb) (w 0x2a56464869311ad 0x1ade35c86b70005 0x52235cc435083d 0x71254bc0050016)) (q (w 0x1cd41b84a9983f6 0x2a5c0e44a9b8da2 0x2a7e01884ae953b 0x12b24c8c9910391) (w 0xa6a35cc4b10d72 0x2a8616f82dd055e 0x2a8e10d821d05bd 0xe044554aa19542))) (q (q (w 0x13441ff4aa59152 0x1b3e3678744954f 0x1d1622f80b313e9 0x29cc4fac3851521) (w 0x4740e44a738aba 0x8842f185d69523 0x2aae05981c69553 0x136a556c45f0961)) (q (w 0x2abe32f8661087e 0x2ac603080630c55 0x117c559c5a91211 0xf5255ac5ab136e) (w 0xbc432a4ab78702 0x1a044fa4ab98992 0x16ac4884abb8d5a 0x2ad422f8695157b)))) (q (q (q (w 0x2b0631b8626957f 0x2afc561c5a71255 0x21aa55acab50d2a 0x1aaa55fc5ab0b5a) (w 0x1a043574ac58d02 0x2b2631b86aa958f 0x1d1653b80ad0e89 0x291e5228695148d)) (q (w 0xb22565c38110cd 0x29d40e14acd80f6 0x18ac10e81c500c2 0x29d634986951552) (w 0x175a567c0610389 0x1a545614ad18442 0x137a56ac9b715a7 0x137e25884ad0816))) (q (q (w 0x1d14554821d0c55 0x19ca3a2c6950d26 0xbc4198865314de 0x203449288c91246) (w 0x17d425484b30b52 0x2aa431686371452 0x18ac31483b10b9a 0x2b5455a858709c2)) (q (w 0x2ae434c866c94df 0x1e7c3e187cf0b96 0x1c8c39286d10d8e 0x249449182f10592) (w 0x12cc26885a9101a 0x2aa41ff85f50952 0x13844fd85cd0bc6 0x160c2cb85890b0e))))))) (q (q (q (q (q (q (w 0xa523e7cad5156a 0x1f3c312863f075a 0x13fc0828a6f04de 0x1d1450289ff001e) (w 0x2cc05b80a70b0e 0x2b5455a807b015a 0x160a3e7c4910396 0x179c31e83ff0b2e)) (q (w 0x12c425684350c4a 0x28662cb8a1894df 0x1a5c33d8ab98afe 0x10d453785e30bea) (w 0x1f3c3a284b1095a 0x2b523a2cad5156a 0x7223e7cab50b0e 0x2aca3e7c7cf0a82))) (q (q (w 0x8ac1a24a6f8b56 0xa5422383ad0c12 0x27c058802509ba 0x13f427b801107fe) (w 0x18dc31e853f0a76 0x87403085e70c7e 0x2aa431586250b0e 0x29bc34a86930f9e)) (q (w 0x137656a8ab50e8a 0x291a304c4fd0b0d 0x165c1ff44dd89ba 0x14fc205863d0afe) (w 0x1a4c56884b10c4a 0x29145248abf0d2a 0x277229fcad5156a 0x15fe2a180310b52)))) (q (q (q (w 0x14fa3a2ca7514dd 0x1d1229fc4dd038a 0x70a3a2c4dd156a 0x27fc2c387cf8206) (w 0x2ad43a280b314ea 0x291c29f84dd15aa 0x14fe292868e89bb 0x1aba3a2c59f0b01)) (q (w 0x18b456249ff86b6 0x29262c48ac6948b 0x1e7c3ec85cb13ea 0x1f1c3db4a758aba) (w 0x1f1e12d82da8f6f 0xb7c12d802f0491 0xcc41d24ab385b6 0x44551887e956b))) (q (q (w 0x2b4c53b89109547 0x29de34a8a470b56 0x29da55fc7e70f69 0x161a53bc6951136) (w 0x1ab2562c1c90a82 0x7fc4174ad18d02 0x26da569ca17070a 0x247450c8a770b06)) (q (w 0x12c42568435136e 0x2b562d48a7714de 0x191a56bc4d1095d 0x2a6c53a4ad98cb2) (w 0x12bc41784b315a6 0x404008857f027a 0x72c23083ad064e 0x724464811d038a))))) (q (q (q (q (w 0x26dc5238ad51126 0x2a6e53b85a914de 0x2b6e09e81390021 0x2b761b8833114fd) (w 0x29d625784b314e9 0x2b6c41788c90afe 0x26dc53784611126 0x29dc2d48a4715aa)) (q (w 0x2aea2bfc7350da2 0x1b443ec86190c5a 0x1cdc36387b50e6a 0x2acc2068a748e6f) (w 0x1cdc13782791162 0x11242bf89911432 0x28a448e84dd1242 0x2b6c41788c91536))) (q (q (w 0x26dc53784611126 0x29dc2d48a4715aa 0x28a456e87350da2 0x72c464811d1536) (w 0x16a453b8a47038a 0x2b6c41788c9070a 0x26dc53784611126 0x29dc2d48a4715aa)) (q (w 0x1cde31686b08aff 0x15fc0e44a298c32 0x1b3c1d1457f948e 0x29de301865c94eb) (w 0x103430185d90bf1 0x2a1411a891f0d22 0x1f6426486d11246 0x1ec4fa838514e6)))) (q (q (q (w 0x137449085ab140a 0x29c40681ef1126 0x1624523857f14de 0x23244db891d1432) (w 0x191c52a891e94e7 0x1594115822f008a 0x13fc27d868f07fe 0x160435886af094e)) (q (w 0x247426e8a730b06 0x2cc00889fb014e 0x291c2bf80ad1126 0x29ce0a68a6f136e) (w 0x180c022825f0bf1 0x8e4545425f94aa 0x1c8c54282c9046e 0xbc42e5879f0da2))) (q (q (w 0x159412f89230992 0x1abc2c485971432 0x24842d58a0500f6 0x3a444889011236) (w 0x26dc05680b30022 0x29c40681ef029a 0x1a04523857f14de 0x15745398a7f0d0a)) (q (w 0x137448e86910bb2 0x247c46483851126 0x103450c858284bf 0x247448f825f094e) (w 0x97e4db857f14de 0x9bc13c83af11b9 0x1d3c50a83d49127 0x1ec16487230da2)))))) (q (q (q (q (q (w 0x280450182ed03e6 0x29c40685ab140a 0x291c2bf8a6f0166 0x2484449825f105e) (w 0x291c26e85ab140a 0xebc472425f8afe 0x9bc13c825f0d2a 0x97c34a84dd1282)) (q (w 0x280634a89409127 0x18b432e4a0389ba 0x1ed42e58619131a 0x1c9436886c70f3e) (w 0x198c4a145cb8e46 0x172c16482e105e2 0x24d440a8a190882 0x151c2c4857f00f6))) (q (q (w 0x1b1e17086628b97 0x72c44986950b95 0x128c05384490386 0x11fc23484a70a8a) (w 0x15fc00584dd0b02 0x13f452381430b0e 0x2b0c12f8a0304be 0x1ac22e5c25f0d2a)) (q (w 0x2cc55e46d18a4e 0x291c2bf86950022 0x291c0568abc8e47 0x1c8a392c6950afe) (w 0x1a542e587251136 0x1f8c3bc45cb84be 0x2dc45c47238eb2 0x172c2d385ab13fa)))) (q (q (q (w 0x6ac26e825f0d2a 0x1daa12fc57f148e 0x16a412f44dd8fc6 0x2cc05b887e84bf) (w 0x172e22f85868aff 0x194a392c0b31361 0xbb440c476b85c2 0xaf41778779917a)) (q (w 0x1de64a787788f6b 0x224e059802f0391 0x12b24d8c52307fd 0x102c25449fd816e) (w 0x23bc0598a2a9407 0x1984133860a940b 0xa4416f4a158cba 0x291e3db86189457))) (q (q (w 0x42537c0b70961 0x2a1c3ac48239046 0x2a223acc3f30006 0x682539c329065e) (w 0x894008406d80da 0xf741318396844b 0x10fc1ff4a8587be 0x2a6e04c81c4950f)) (q (w 0x1752559c5250d55 0x10c1ff45d58bc6 0x25c42e24043845a 0x25c626485c8845b) (w 0x160a3e4c7a50f91 0x12a255dc59b08b6 0x20c4014abd88be 0x171256ac8a91587))))) (q (q (q (q (w 0x11fc2c04adb92fa 0x1f9c3804add8b0e 0x1ad44c386a48fcf 0x2b7e4c485c4930f) (w 0x15d4570ca390fd9 0x1a542eb4ae38d6a 0x11443ac45d78d26 0x28440dc444b8896)) (q (w 0x19e4347445186e2 0xe843394ae586b6 0x188c1d843a18c36 0x2ba618c865e95cf) (w 0x9a4013843b0091 0x2bae10283dc8093 0x257c3c7c7e70f1d 0x1d623f3c1850af2))) (q (q (w 0x198a576c4eb09c6 0x1a9c1708aef8bf6 0xeaa578c38f07aa 0x5cc0da4af386b6) (w 0x1f1e3e382de95eb 0x27be2bb89ef0b89 0x1154361874d0edd 0x18f4312476f8006)) (q (w 0x7f40e34af788b2 0x1e8e3e487a295f3 0x6d23e4c9ab06e1 0x28441b84afb8e12) (w 0x1e1c4ba85c495fb 0x25d625d864e8f0f 0xf8257fc4b70b91 0x1fcc3c44b01862e)))) (q (q (q (w 0x2c0e29b87f38d6a 0x1ad2582c70912bd 0x162435747ed8fda 0x1d8e3b183f2960f) (w 0x70a39ac9850e69 0x26142e14b098396 0x1e943c447e98fd2 0x26160988b028f13)) (q (w 0xea4581c6cf0fe9 0x72c0e24b0b8d6a 0x1cf63ab873c961b 0x2c3e09283850f91) (w 0x2c46256802d0951 0xf82589c3770d45 0x9ac1f04b1586ee 0xdd258bc3190cc6))) (q (q (w 0x29c4304b198e7a 0x107a58ec8011637 0x194a58fc4a91622 0x4c40da4b218976) (w 0x1e8450585349647 0x1d763ae83f2964b 0x15e2593c1850751 0x28742e14b29830a)) (q (w 0x1d841f94b2b8a6e 0x2cb62c486aa8ec3 0x2c760ef81f31639 0xfca3f4c7e90d69) (w 0x1e943c947238e46 0x2c0e58186b48f27 0x119a597c13106e1 0x2cc6313862500ca)))))))) (q (q (q (q (q (q (q (w 0x22a2581cb030749 0x26242e34b338262 0x1ad45708576966b 0x1ad45708578966f) (w 0x1a4445c4ae182f6 0x2cee04281b69673 0x175259ec37f07a9 0x86c12345d58442)) (q (w 0x1a3e2f4868e848f 0xd122ecc2210bb1 0x87414a4345843e 0xa5e10e8296852b) (w 0xa6214dc21d0535 0x86c1244299843a 0x17ce2f285f28493 0x191a1a1c21f0685))) (q (q (w 0x179430646478bce 0x182e2f2860a8c1b 0x15fa3bcc3c50ef1 0x17a429f457f815a) (w 0x17a62f48ae48a7f 0x9fa2ebc2210bad 0x1774300427f842a 0x1a1e2f086868c03)) (q (w 0x1152204c3e50811 0xf9c229445587ce 0xa0610a828088a7 0x18d219cc2170671) (w 0xfa427a46358bbe 0x13c61f484f089eb 0x8f2279c3e909e5 0x84c11d423d8426)))) (q (q (q (w 0x101e1f284068477 0x173a2e8c2190ba1 0x16b44e645cf8432 0x29562068a54939b) (w 0x257a56cc5e715b1 0x2ac515495f8b66 0xcde10b83369457 0x26fa3b7c3e70edd)) (q (w 0x85454549b7936e 0x112e1f3844a937f 0x2caa545c3e915d9 0x169c4f74ae58b52) (w 0x1b06360800293df 0xa361c6c30005 0x1af400146bb8d76 0xe35f80028d7b))) (q (q (w 0x88a35fc70d0445 0x1c44111470d8e1e 0x1c4638982228e1f 0xfca111c7150445) (w 0x1d7c1f947138eb6 0x14663c0851887e7 0x1ad238ac7f50d69 0x1f7437a46b58fe2)) (q (w 0x14663ee85188deb 0x1bf237bc7a50ded 0x1d5c37346fd8f4a 0x1be63ab86f88dcf) (w 0x1d923abc7e30f51 0x1f8c376475b8fc6 0x1c663f187188ddb 0x1c3235dc7e50d75))))) (q (q (q (q (w 0x1f94389470d8fca 0x1b563eb86d48e27 0x1c3a35ec7d70d79 0x1f5c3ae470f8fae) (w 0xe3e080028ebb 0xfca388c7c10e21 0x1e7437843f38f82 0x1c2e3ce870a8de3)) (q (w 0x1b023afc79d0ef9 0x1e743b046c18f3a 0x1b5e3a686d68ec3 0x1c7a36ec74d0db9) (w 0x1d34361471f8e9a 0x86e10d80108d87 0x42110c2210021 0x87c008421d843a))) (q (q (w 0x89e1138010843f 0x423a6c85f0021 0x229c00847659136 0x1e0645180108efb) (w 0x423cec8410021 0x1ffc00847a5913e 0x2600482328023 0x8ca006c00d0465)) (q (w 0xfac2e8400f801e 0x173e1f585ce8467 0x173a119c5db0465 0x178c2ec45cf8bb6) (w 0x176613085f28ba3 0x2b622f4c51f0bd1 0x16dc5914487890e 0x1ea62d987e68be7)))) (q (q (q (w 0xe923e0c5b71309 0x2410f47d78e82 0xedc1e847dd801a 0x1f9624586608fc7) (w 0x1cca3f3c9810e9d 0x1f5c38047338d82 0x1fc60ba85f28faf 0x11aa3faca3f036d)) (q (w 0x12bc25487ff80c6 0x217e36187ac9083 0x1b1244dc0610531 0x1f9c1ea489f84aa) (w 0xf544b586a69147 0x198432e82e10bf6 0x3c004887e914f 0xe44189896b801a))) (q (q (w 0x22dc1ee83df0726 0x12fc3fa849a930b 0x13842c047f5810a 0x2b6617083de947f) (w 0xf42576c37707b9 0x18b43b54b238fce 0x2cae28f86ae8ed7 0x15ea59fc1250a69)) (q (w 0x112a5a0c49b00a2 0x1eca5a1c4050806 0x18dc59847b38d86 0x2d1634a88b89663) (w 0x2d1e38687b10c01 0x71a42fc85f0b9d 0x4740e34b49813e 0x22c25a6c07b1697)))))) (q (q (q (q (q (w 0x1da42034b4f89d2 0x11242c14b518d86 0x2d5631d865e96a7 0x18925abc3270759) (w 0xa8c31a4b5988fe 0x2d7630d8b5b8c2a 0x8b24b5c8b712d5 0x1c8c279422d83d6)) (q (w 0x1c8e2c486b089e7 0x1b0a5afcb39117d 0x15ec02b8b6181de 0x1b0a5b1c44f0c32) (w 0x1d8a5a0c44b1682 0x100c202858d16c6 0x2afc29985350aea 0x1fbc3f68a0b1472))) (q (q (w 0xffc45d8505089e 0x22dc31686410c6e 0x1c8c43e88ad116a 0x2b8a5b2c8af09d2) (w 0x7c2044ae3889e 0x12ec24d895116cf 0x29242b6866c96d3 0x1eac5b4844f0b9e)) (q (w 0x17f438987610ece 0x163445688b50c9e 0x1fbc3e884bb0b16 0x26043e189a90eea) (w 0x1624297873716d7 0x1fa625d87e896db 0x1a845b7c2570c01 0x1fbc4b48667130e)))) (q (q (q (w 0x1ec43dd8b5d16e3 0x2b8c27387130eba 0x139e3f68abf089e 0x1d8c454812b1681) (w 0x14cc29a8403080a 0x12ec5b688b109d2 0x163443e88ad116a 0x28e43f78a0b0b16)) (q (w 0x1eee4d487750fda 0x2d945a0cb451161 0x1eee45787bb117a 0xc742fd8aa50d4d) (w 0x22ec31b86610cba 0x12d425e84e71002 0x27942e184b3096e 0x22d43f789a912d2))) (q (q (w 0x1eec3f488bd115a 0x1eee45988af16be 0x113c24d8b670931 0x2dac45e86371176) (w 0x26a43ba87230c5a 0x16342dd87130ece 0x15342ac88ad116a 0x168c1ff4b5d8aaa)) (q (w 0x2dae3588b658b42 0xb845b6c3df1155 0x2dd62e6867296e7 0x2da25bbcb450f89) (w 0x1eea5b4c9a90eea 0x1b143df47bb96ee 0x2dee2928b0696f3 0x19742fd8ad10d41))))) (q (q (q (q (w 0x27944b485c30966 0x2aca5bec9a90fde 0x1d9c5b34ab38a46 0x16ec389849b0932) (w 0x12d427345bb8ab2 0xf42273c5c3096e 0x15b42dd4b6783e2 0xe24336898709d2)) (q (w 0x1eac11185cf0d0a 0x17fc2fe82f50ec2 0x1dd425d864f0ca6 0x1b2c3f787d11352) (w 0x193e2c5858d0d6a 0x1eee2b584910f75 0x80c455894f1385 0x15744218825040a))) (q (q (w 0x72c2e385c90b1e 0x2e065bb87e896ff 0x193c5b94b5d96ba 0x1b2c358862d0ca6) (w 0x26a44f28b7f0d6a 0x2e042c484bb1302 0x193e45a88ad10fa 0x2d825b9c24d0445)) (q (w 0x13a429a857b00a2 0x254424d801f16d2 0x1d9c5ae864f089e 0x16342c587130ec6) (w 0x1e4c3dd84211702 0x12ec4d487750f12 0x193e43e88ad116a 0x2df23ddc9851155)))) (q (q (q (w 0x139c45d49518c6e 0x26a44f28b7712a2 0x193c45e88ad116a 0x254618e83de89cf) (w 0x7c40f788ab1002 0x113c2dd4b5d8396 0x22b445a86371176 0x1c8c2a6858b0b1a)) (q (w 0x22f427389a90eea 0x2d8c45d45bb8c9e 0x21f4456862d0c6e 0x101420187630d62) (w 0x22c427485350a66 0x1e243c98abf168a 0x22b445a89a90fda 0x139c2c5858d0b12))) (q (q (w 0x139e2dd864f117a 0x16ee1c9839112d5 0x193e21c84350cb9 0x2d86330843f0cbd) (w 0x101429b801b093d 0x139e2738b5e96c7 0x1a8435383530d0d 0x2df618e83e296d3)) (q (w 0x1a4445f4b7f840e 0x18dc30c88ba9703 0x48c4304b838c5a 0xf7457581fb104a) (w 0x11d42378498970b 0x15400d86c2970f 0x88a24cc49d0932 0xf541a383bf071a))))))) (q (q (q (q (q (q (w 0xc6c455896b07a6 0x21f445a82e1063a 0x17ec56386a092d7 0x1e5c2ca896b0cc6) (w 0x22b445a875d0ec2 0x22a24b5c8010b12 0x19c429a8b8986ce 0x2e2e3418509151a)) (q (w 0x1d543218b5f12d6 0x25a43e88a0b0e2a 0x12f42df84b30fde 0x22c427384b7096a) (w 0x7ac3dd496b8f8a 0x2e365ae88250396 0x14cc29b84ed0931 0x1e5c3cd875d0806))) (q (q (w 0x2d7c5c584998b2a 0x282c43e88ad116a 0x1dd43f789690fa2 0x26a44f285c9171a) (w 0x13b43d98b709717 0x6c40e088608f67 0x1ecc29a811d16e3 0x185403d805316be)) (q (w 0x11bc24d8b631706 0x18dc45d8b8b07e2 0x282c324887d115a 0x1dd43f68abf0fde) (w 0x27942e481cb0c5a 0x22c4273896b1352 0x120423447b38f8a 0x72c03d8b709177)))) (q (q (q (w 0x1ecc391496b823a 0x1a845b786a48f67 0x1c4c5b8c7b116df 0x27c081887e9707) (w 0x16042c181c300c6 0xf744554b8b838a 0x22aa5c7c1cb03d6 0x194c17083cd07c6)) (q (w 0xddc5c7849908f6 0x12ec43e88ad116a 0xa742dd43e38396 0x2e3c11188ab104a) (w 0x12643b081eb03ca 0x126643e88ad116a 0x14d433583711151 0x25ae237849b12d6))) (q (q (w 0x17fc4b585fd0931 0xf8c4c386a70d0a 0x25a450587150e7a 0x1ad436587750fde) (w 0x12ec4d489e50b92 0x1f143d988bd1702 0x16521f1c4e71162 0x22e224cc75d0f2e)) (q (w 0x2e2433843e387c6 0x22e44c38b810ebb 0xf8c28485130a6a 0x1f143f78a0b0fa2) (w 0x3e427843e39162 0xf8a07cc66f0cda 0x16ec41243e3968a 0x7ac0f28b8f1156))))) (q (q (q (q (w 0x1ece31b86b08f2f 0x22b445a8ac71705 0x1a0c3ae8a8c92d7 0x1604270853512d6) (w 0x27942e184b7096a 0x26a450587d112d2 0x22c427388b30fde 0x210a3aec3e30fd2)) (q (w 0x1d7456f859f171a 0x1fa445e84e71166 0x1ab21f1cb5f07c6 0x2d141f144e78c86) (w 0xf444f385c487c7 0x25ae2be86b08ebb 0x160a1f1cb7707c5 0x275c575446588ca))) (q (q (w 0x2dde1ad868e96bf 0x2e0635786790759 0x1aaa592cb250b89 0xedc11646ab8c5a) (w 0x2e26259865c845b 0x274a5c6c9eb0369 0xeb25c7c43d0882 0x11a42c14b91820a)) (q (w 0x1604280800b1727 0x2e5e5638986972b 0x2e662ce859907fd 0x7125c5c1f91715) (w 0x27dc4554b9b80f6 0x14e23cbc79703d6 0x18925cec4ed0252 0x12144a946398c72)))) (q (q (q (w 0x18fc35849538a46 0x31c0a781b8973f 0x2e8e17083e09743 0xffa5d2c1210369) (w 0x1fcc2994ba7890a 0x2eae0e288609753 0x7125d6c1cb03be 0x7125d7c0a703f2)) (q (w 0x21844008bb1814e 0x2ece0e581d903de 0x101a5dac51b1331 0x1dbc3b483f187e2) (w 0x8c02c80ef0d86 0x14d429985750aee 0x2ede15982948ed3 0x21fa5dcc24d1325))) (q (q (w 0x115243fc0a3013a 0x266222aca2109ba 0x2cfa26ec5270a3e 0x4041d6451f8a9e) (w 0x2eee5c88586967f 0x160a3d1c7a30ca5 0x4e42bf4bbd9732 0x14cc0118406977f)) (q (w 0x13a43b444078a6a 0x2f0603084ac8ed3 0x18dc5c78ab30ac5 0x2ed62918bb49787) (w 0x137626e8a191591 0x18e25e2c5e90d65 0x117c2c1463988b2 0x1f6e3ed85c4978f)))))) (q (q (q (q (q (w 0xf725e4c3f70b49 0xbe43624bcb8412 0x19ac1b84bcd85ea 0x2f4609881b8979f) (w 0x2f4e1bb8bcb1549 0x2eb22ddc5bb1795 0xa742dd88ab163a 0x1d842ff86850446)) (q (w 0x2f4c54686a70d4a 0x132426084c51002 0x1f645d985c3104a 0x22f44c08adf0f3e) (w 0x22bc43e88ad116a 0x2c745d5487d87c6 0x20944c288ab03be 0x26242e281cb16ba))) (q (q (w 0x22fc1f188af10fa 0x1a3a43ecb450f8a 0x1124256498986be 0x2eae10383dc968b) (w 0x21825d4c4011751 0x72c08e81c71666 0x258e22c89629667 0x280a553c4cd154d)) (q (w 0x3d435b4a0389a2 0x2acc1ff4bad8d7e 0x12ba559c637171e 0x1ffe20a89f30ffe) (w 0x27ce1fa83f90ac5 0x2ba25e5c4410ac5 0x26543534ae98c0a 0x2f4e34486ae932b)))) (q (q (q (w 0x20940e581f30f75 0x2ce443e47bb96ba 0x1e0c3c6876890fb 0x2f1a3b4c5c50f3e) (w 0x22bc43e8bd58b12 0x10ac5c14bd787c6 0x1e7c3ec85c90d42 0x2f6627d85809707)) (q (w 0x6925edc9cd1151 0x20945eec10f0406 0x1ec053886117b6 0x2f7e31b872297b7) (w 0x101a43fcbdb10fd 0x2a925edca210eb6 0x21fc2574aa5970a 0x14cc25988010802))) (q (q (w 0x1b343c485c912e2 0x22f44c089a90f3e 0x16241f188af17be 0x13a443e858f1086) (w 0x21fe45988bf1682 0x1e242e484c517b5 0x22f44c089a90f3e 0x2e161f188ad116a)) (q (w 0x2e0a5f0c6410d61 0x10042998783158e 0x22b445a8be11082 0x162c5c286490b12) (w 0x13a443f887d0b1a 0x22bc5a088bf1166 0xddc552487f87c6 0x14cc5ed84270d4e))))) (q (q (q (q (w 0x1e843c189690a6a 0x22d425985c90f3e 0x16341f1887f115a 0x21f42c788430b16) (w 0x22cc45f8b4109d2 0x109e5a0852f0f8a 0x12cc4c5487f97ae 0x22d62c48a3e915b)) (q (w 0x2c6a552c42710fa 0x25c429a88010262 0x26044d4879f0f12 0x2c6e1f188af117a) (w 0x198c123c25b048d 0x13ec1ff86030bf2 0x2f44430857f0166 0x12bc03d88b70b02))) (q (q (w 0x1c2445484a908ae 0x162425788a91636 0xf8c457842710fa 0x21fc2e886951162) (w 0x1a544588ba9154a 0x1a543e288ad154a 0x1ada12dcb391172 0xe24362442780fa)) (q (w 0x1f161fc86468aff 0x1724353864d07a9 0x26044f289690e9e 0x70a43fc9a90fde) (w 0x22ac4308a99177e 0x20940e581f303ba 0x13a429a48ad9766 0x2a964588b33116f)))) (q (q (q (w 0x112420a8b4f0af5 0x22c258dc4ad095e 0x100420a856f0a66 0x1e4c3c484af1636) (w 0x18b456c86529637 0x2c6c58e88ab0d62 0x16244d489810f86 0x21f42df85bd0396)) (q (w 0x22cc1f188af04b6 0x2db245ec8bf117a 0x2a9258dcb1d01ae 0x21f42de87f30d2a) (w 0xf8c4578b1b04b6 0x22f445f825b0396 0x262457547f39166 0x7cc41288ab0d5e))) (q (q (w 0x1fcc4008a5703de 0x163c4218589117a 0x1fce12d887d1166 0x14ca2ddc9f70b75) (w 0x1fcc45c48bd89d2 0x2ebc43047f39672 0x72c4c288ab03be 0x210c3f98b5d104a)) (q (w 0x22bc43e88b30b1e 0x1eec400825b07c6 0x22aa3ddc25b0fe6 0x2e2c43081df0b76) (w 0x72c3cb45bb8396 0x2ecc2dd88248f2f 0x1e5c42183e3115e 0x21f42c4825b0f76))))))))) (q (q (q (q (q (q (q (q (w 0x16ec45688008b77 0xf8c45787971086 0x96e12d887d0b12 0xe9a1f1c9c50759) (w 0x2e3c42045bb93e2 0x11423cbc3f5086e 0x1a2c35747bb8242 0x200634586ac8fe7)) (q (w 0xf72421c6cf074d 0xadc356487d86be 0x22be1af86ac915b 0x25c2459c2e107b5) (w 0x71a3d1c4c90f46 0x99c30648b9814e 0x26260bd8576930b 0xd4252bc2910c51))) (q (q (w 0x94c15384790a22 0x21120ccc19b0332 0xa3c1d8435183d2 0x163c0fc884488f3) (w 0x153c46445119006 0x4e40a18aa5904e 0x2c7626a84ac9637 0x1d762ae838f0eb9)) (q (w 0x2cce0be81810d85 0x2ce617182e90d7d 0x2d060bf81830d81 0xf425a7c4770c69) (w 0x88a1c3c3b3070e 0x220a5aec2e305d2 0x2db6467800f001a 0x91a5c1c4bd1005)))) (q (q (q (w 0x27ba123c02b05a6 0x245b642d38b1e 0x2e2e2f882d8970b 0xeba5d4c0a105b9) (w 0x196c16e4bb3851e 0x2f5e09c81c8977f 0xb7a5dfc5f1177d 0x1dba5edc7c70492)) (q (w 0xa6c16c476f80aa 0x283e0918a0e97c7 0x12ba5f2c30f05b9 0x19fc34b4be7816e) (w 0x11f42354be98baa 0x2fb65f384b117d7 0x2fbe2bd8a3b0a65 0x119a5f8c33d0755))) (q (q (w 0x2fce31586270902 0x15962b283f70acd 0x218a2b3c8cf1709 0x2ebc4314b8583b2) (w 0x7ac0ef8bf5908a 0xc5c1c983e097ef 0xe441888b6c97f3 0x2db65fc83dd07be)) (q (w 0x218c5b681d9104d 0x2fdc46181cb175e 0x74c5d8886296db 0x2db60e58b6d108a) (w 0xf7a5fdc39107b9 0x2fec0048bfd8622 0x230c0e588cf17f2 0x2fd25b6cb6d17ee))))) (q (q (q (q (w 0x2db441381d903ca 0xd061a083ac96db 0xb725fac6951435 0x17dc1244bf78152) (w 0xc42a1814897ff 0x300e13082489803 0xb62602c20107c1 0x2945c14c078482)) (q (w 0x159a4f0c8a913c2 0x6da5c1c3910726 0xffa604c1750b66 0x30364fd8c0b881a) (w 0x12ba607c1e9107d 0x1602608c4170146 0x13442544c139432 0x305e1ad8344982b))) (q (q (w 0x30660808029043d 0x72260dc72d0591 0x40410f4c1d8286 0x160c28e8ba6983f) (w 0x308e21a8c218b0e 0x70a5f5cbeb095d 0xa845444c258286 0x30a614683ae984f)) (q (w 0x30ae10e821b05bd 0x30b60a28143112d 0xf4a617c145038d 0x1892618c3b703ce) (w 0x208a5dbc62b176e 0x2132619c82f0286 0x308c2564c358b3e 0x122c2d24c238962)))) (q (q (q (w 0x201261bc6af0d5a 0xcc43384c3985e2 0x30f654986709877 0xdba61fc72d058d) (w 0xbbc59e4c418662 0xfac2ed8a88967b 0x310e18983da9513 0xffa622c4c91295)) (q (w 0x40c0e44c4794a6 0x312e2cf85829893 0x161c280851d0b05 0x2b361378acc989b) (w 0x304a56bc40f15ad 0x304a27cc3ff09f2 0x304e1fb85971656 0x2bba627c07b0391))) (q (q (w 0x2cc52c4aef8966 0x314e21c841e98a3 0x1fea62ac437083d 0x202a62bc087012a) (w 0x315e62b886b0106 0x14d262cc09514a1 0x7744034c5b8262 0x5cc4254c5d90ce)) (q (w 0x216262fc8db10d6 0x3186474887902e6 0x114231dc63b0c4d 0x12ec24d4c638262) (w 0x29d653a871498cb 0x319e477809510cd 0x31a640d830b11fd 0x24fc00680090ef9)))))) (q (q (q (q (q (w 0xc1417f800898d7 0x34004888698db 0x2c40e34c6f91c6 0x86c16c4c71827a) (w 0x31ce0068009043a 0x31ba63ac283075d 0x3c6394c6f801e 0x24006874c98e7)) (q (w 0x31de439800f10e6 0x31e635685270d1d 0x3c4454c7b8d62 0x31f647b8009001a) (w 0x31fe05580b11115 0xb623edc7db0d49 0x2e7a640c26304ba 0x2d2231fc63f18f2))) (q (q (w 0x1b443474c7983fa 0x320e4e782b30da3 0x722642c03d02c9 0x132448a4c878162) (w 0x157440e4c89897a 0x32362ae88309917 0x2112647c58f108d 0x18dc32f4c918b1e)) (q (w 0x32563d682329927 0x4264bc44f0935 0x326605880a50156 0x307264dc145190d) (w 0x326c10e84fd14ca 0xeb2532c28f051a 0x2ec0e44c9d868a 0xa241d74c9f983e)))) (q (q (q (w 0x32765408c9c8513 0x714650c061075d 0x71460c83ac9947 0x1e1e3c388b69833) (w 0x1e2652c69111a1 0x122606e80e50912 0x191a60ccca31831 0x1ab41478ca38916)) (q (w 0xa3c5f94ca78d5e 0x2fa63488be89953 0x1f3e00587cf14c5 0x328e3568ca30d5d) (w 0x7bc3d14cab86be 0x8fc5d447a38aba 0x28404d874c995b 0xa401782dc995f))) (q (q (w 0x2e9e2938ba69963 0xe2143c2870c75 0x136a31dc431002e 0x28c3a64cb387f2) (w 0x12ec2e34cb5813a 0xb74030829a996f 0x98c12e82291902 0xc5418d8c769903)) (q (w 0x32ee02081649973 0x127421880190071 0x6625e80c70b92 0x2e9e3568ba70d61) (w 0x113c4d487750935 0x97c3f34cbd8b62 0x330631b86ac997f 0x2592661c4d907fd))))) (q (q (q (q (w 0x9e430b496585c2 0x331e22f84ac998b 0x33260f8837f1145 0x1832665c553104d) (w 0x1574417460d887e 0x333e2ae881e999b 0x20e2666c54d1999 0x153c41e4cd18a9e)) (q (w 0x335603082d899a7 0x335e1bd83290f91 0x31da66accd505b9 0x21ea66cc3190626) (w 0x98416e4cdb8d22 0x11ac4aa4cdd84ce 0x7345d24cdf87ea 0x2e9619d83ac839b))) (q (q (w 0xeb41d7828d183d 0x29b60ef8a6c99c3 0x338e2c487370ca5 0x12ec4c087e90f86) (w 0x235425d88c699cb 0xc4418b856699cf 0x33ae08a816c99d3 0x1b0a676c095118d)) (q (w 0xffa677c7630112 0x7ac4f44cf18d1a 0x4f444149e9876e 0x11140b64cf38272) (w 0x175a222c60b0882 0xadc24345d78bc6 0x29b65368c5c890f 0x2fe262ec20517f5)))) (q (q (q (w 0xcc5ff4bf98412 0x946128863a97ff 0x2ca231dc0a71969 0x3c3ee4b298b66) (w 0x316e2db8c5a8fbb 0x31e245bc5af116d 0x16e459d4c79827a 0x16ce2d989b89677)) (q (w 0x1e5a4dcc5b71739 0x16dc5e84797887a 0x2f462d689a8973b 0x18fa544c2191511) (w 0xfa4279463f845e 0xf9e1f3845489e7 0x2d8a1fec3fd1825 0x16e43fa44558b6a))) (q (q (w 0x1fd62d78bee8b6b 0x1da2507c5b7141d 0x16ac00c47698b4e 0x2d8e2d58ce48033) (w 0x22f228fc5a90a3d 0x16ac63245a98b5e 0x2fbe2d58cb6917b 0x2b8a3f4c5ab0fd1)) (q (w 0x7c43ae45b18b62 0x2b8e05b8bec8ebb 0x191a5f6c3b712b5 0x296c1ed4c138566) (w 0x2dde33b8b7698cb 0xf7a471c8e318dd 0x329446b4c6f8616 0x32de22f8c22996b))))))) (q (q (q (q (q (q (w 0x33963fc84bd1095 0x19467ac2b30535 0x335467a4cf78c42 0x18dc3304cf585b2) (w 0x17942f3865e99f3 0x337e66f841e99f7 0x1fd267ec0650d71 0x1fd625684010892)) (q (w 0xa5267fc1e51091 0x1896313862500ca 0x2b5a313c1fb07b9 0x2d454f4d018166) (w 0x34160e583dc9a07 0x30aa4aac45f12a9 0x31b40068c2b801e 0x308a636c2ff060a))) (q (q (w 0x113c30d4d0788c2 0x342e24680789a13 0x343616e85d9095d 0x19b2687c6430d61) (w 0x1b44273466d89d2 0x267c0634d118c86 0x340078220933f 0x1d22689c5e30012)) (q (w 0x5bc3614d158e22 0xc3c16d4d1782e2 0x19e033819c9a33 0x32aa0cecbcd0ec5) (w 0x154c45b4cab845e 0x31ec3e2868e9a37 0x13244bb47c59946 0x347e34a88749a3b)))) (q (q (q (w 0x34863e282b718f5 0x301a691c2f10ff5 0xcc41b84d25860a 0x14bc0a28c329a4f) (w 0x34a605b8d0c9867 0x20d4006800f1045 0x1e92695c8350012 0x24e4007800d0012)) (q (w 0x3c004821c9273 0x34004888e9a5b 0x1982487c90f001e 0x5cc4274d2f974e) (w 0x34ce60084b09a63 0x245a698c1851a61 0x4844174d35810e 0x9e44694d378262))) (q (q (w 0x157456f4d399182 0x4269dc25f107a 0x1fda69ec79d03d2 0xb6a69fc1e903ca) (w 0x3506002802b0536 0x350e0bd8185107d 0x34dc41381231191 0x234c64b88c69a6f)) (q (w 0x35160068010992f 0x3400780090ec9 0x3c6354935926a 0x18b4224861898d7) (w 0x30fe61f87149a8f 0x25fa6a4c4d50cc5 0x7324bfcbef012a 0x4c41b9496f92de))))) (q (q (q (q (w 0xb1c0298c269a97 0x5cc0e64d4d8596 0x354610083de9a9f 0xf4a6a9c0290385) (w 0x75c1e84d5585de 0xcbc1ba41d786fe 0xd4c1114d5781de 0x8726acc5e1049e)) (q (w 0x26a26adc13b0282 0x167c0d24d5d84be 0x30ee2748c3a9abf 0x23f26b0c59f0d5d) (w 0x25024a7c7b5129e 0x9941904d639376 0x228a6b2c0e301be 0xc7433048a38702))) (q (q (w 0x16ec2bc4d678c6e 0x35a611f82dc8b77 0x24226b5c08310d9 0xe3c5b34d6d88be) (w 0x260612f898096cf 0xa6a60ccc190385 0x14c14042b18562 0x2bfa140c2c70596)) (q (w 0x7411e4aff8ab2 0x8ea6b7c2c70592 0xdec3624d718042 0x1c646b74d738706) (w 0x1ec2574d6f8d7e 0x35de0518a589aeb 0x13c25a2c07b1689 0x2940e24d79830a)))) (q (q (q (w 0x1afc38c823a9af7 0x18ce23d86329afb 0x12b2588c45f1621 0x60435b4d7f88c2) (w 0x210e42187149b03 0x360e1848303143d 0x36162d681df1645 0x24644f681851605)) (q (w 0xe4c50f49ed90da 0x362603d82dc9b0f 0x287a6c5c20507bd 0x362c62e830505fe) (w 0x764426882f1b17 0x31744264d8d83a6 0x287c0ea81cf105e 0xc1418582ff101a))) (q (q (w 0x97c666898a839f 0x34766668d1c9b1f 0x97c6c8cccd15bd 0x365621a86629b27) (w 0x287a6cbc12d0d6d 0xf7418282ff06ae 0xd5c5194d9987be 0x36763028c929b37)) (q (w 0x6826cfc2e11145 0x199453f4da1856a 0x676260819c9b47 0x300a6d2c25f17d9) (w 0x97c6cf4da78056 0x1a0466689869b3f 0x16246c94da984be 0x36ae6d486af1b27)))))) (q (q (q (q (q (w 0x3926d6c39d0f91 0x1fcc50f4daf8082 0x36ce2c789889b63 0x1afa6dac25f12b5) (w 0x97c4514db78e32 0x13842c089189b73 0x1fac1d28671030a 0x9346be4dbb8e7e)) (q (w 0xcc44e38d270042 0x19c26dec3b3076a 0x27b43f68a93147e 0x1a0446489250662) (w 0x27b646e825f0d5e 0x246c50b8dbd1145 0x1c5439e88f11122 0x237415e88c9124a))) (q (q (w 0x27b66d1825f13da 0x1fb26d1c643143d 0xe943a08dbd84be 0x23741988a7c9b7f) (w 0x36a43574a7d9192 0x1d626d4c82f06fe 0x1546e0c50708da 0x17142e38127025a)) (q (w 0x257c2d98b290aee 0x1d0c366879313ca 0x24642108185074a 0x240412f859f16ca) (w 0x21b4448891d1236 0x5cc5414dc38b12 0x4b402686b69507 0x5cc57a81b7024e)))) (q (q (q (w 0x1b340cd82a70d7e 0xde41d287430dfa 0x24041e983d106fa 0x23c446488911236) (w 0x213454181730b12 0x97c43688c91b86 0x4b40298dc0809b 0x15dc2e285c7024e)) (q (w 0x6d40db83a91652 0x1bfc39f878d13ca 0x66e0c2874f0ea6 0x1541d489f11651) (w 0x49c09686b700a6 0xa9e0c281b5036e 0x248c10184d91b5d 0x1afc17b82f9101a))) (q (q (w 0x24040db82a700f6 0xb840c288911236 0xbdc22784ca8e7f 0x88c5e6877704fe) (w 0x1d843b187130e42 0x171c02d850708da 0xea459485770b8a 0x1bfc3a08a390f3e)) (q (w 0x285c1ea873f0e02 0x246421081850336 0xecc426859f16ca 0x240402683b5076e) (w 0x2324448891d1236 0x162443688f1057a 0x141c5dc404d84be 0x15dc1b685c5076a))))) (q (q (q (q (w 0x75c1c383d508da 0x2e3451c86c90f3e 0x1c0438186ff0336 0x10840c2895f0f52) (w 0x24042cf8b651232 0x1624448891d1236 0x1f5c6a7405b86fe 0x16c42683b702e6)) (q (w 0x97c026882f1a6e 0x232446e8a7d13da 0x21b40ef886d11e2 0x97c38a404d91e2) (w 0x66e65f83d080b7 0x70c0e2813913bd 0x1340ebc1f718e2 0x132e65f83d486db))) (q (q (w 0x36a2380c1891615 0xdb647888c906da 0x1cfe49289ab1881 0x21341db8a171645) (w 0x97c47888dd06da 0xdb442688f103d6 0x1dde1988b0286db 0x2f9c32785ef1429)) (q (w 0x12cc25e865d1212 0x1ea648e825f13d2 0x1d543ebc38107a1 0x97c0f585c70f4e) (w 0x21342c486610966 0x277e0fe81c49357 0x1324484880d016e 0x1d4c4f285c717de)))) (q (q (q (w 0x285c3ae83d1105e 0x7c46c9475d91e2 0x1341b681d7105e 0x19455041d791e2) (w 0x1ea45ff863705be 0x27a425e8909016e 0x162446e88f104be 0x2f9c256804d06da)) (q (w 0x203425e8909016e 0x12cc026830f0612 0xdb42c4825f13d2 0x23c446e81d7109a) (w 0x7f466647a985c2 0x132440680a5038a 0x27a411687a91246 0xdb42c4804d04be))) (q (q (w 0x23c446e81d7109a 0x17c4601422d85c2 0x190c67a86631a82 0x171c4d584b30c6e) (w 0xf44491875313ca 0x232412f81eb0eba 0xedc1b68589009a 0x23c446e81d7109a)) (q (w 0x349a026ca17045a 0x24941c289710e6a 0x36c44178d37199a 0xbfc18288c91b16) (w 0xc2c406830d1246 0x28820ebc25f039e 0xa9c2bc80c908e6 0x2674373878d006e)))))))) (q (q (q (q (q (q (q (w 0x4743d3879f02d2 0x5cc2c78b8d0b8e 0x16d46b68646806f 0x24642c184490902) (w 0x155419880370193 0x347449285470ab2 0x1a2c1b0835f12ee 0x240435786b10d02)) (q (w 0x132412f88911236 0x1afa01bc1731246 0x36ec153822d8776 0x171c3d3879f133a) (w 0x224448d89010b1e 0xe0c49280c90662 0x1ac401b86810d16 0x75c42681730d5e))) (q (q (w 0x287c1a382e11192 0x97c0e782ff060a 0x248c185880d0992 0x162459a4037861a) (w 0x203412f84c9006e 0x73c18689230616 0xd740d2403790da 0x3472064c62703f6)) (q (w 0xd7c1ee81ff15a6 0x21340f486af0d02 0x326406825f0192 0x362c41781ef1669) (w 0x73e2c4880d0992 0x73c42681e91669 0x97c26480c90b12 0x203417f8305143e)))) (q (q (q (w 0xdc18689230616 0xde02688c911ba 0x3202064c35f0d5d 0x34720e7c26b1926) (w 0x75e0e78923158e 0x296c40680c9143e 0xf7c1ed820706ee 0x1346c6825f1b16)) (q (w 0xdb606483da854f 0x28820e7c1cf1b45 0x4b42c981b7084e 0x15642aa86cd024e) (w 0x262c4d48afb166a 0xe5c104880d0992 0x2324448891b1202 0x25ba213c17304be))) (q (q (w 0x109c1c9882f199a 0x1ac434081cf1246 0x5cc1b688c90d5e 0x97c6c682a7109a) (w 0xf6c1bb83df11ba 0xe5a0e7c037009a 0x7fc569880d03ae 0xf7c1ed8d510396)) (q (w 0x97c0e7886d06da 0x73e01b804d1192 0x257c6a78c351231 0x33342e287a7133a) (w 0x1624464882f1a6e 0x2d8469741d784be 0xdb648e8643054f 0x287c1b684271245))))) (q (q (q (q (w 0x362c1c88393109a 0x36341ef83db03ae 0x73c01b804d11ba 0x72c0ff8d9083af) (w 0x97c0eb886d07be 0x73c2c48037009a 0x1363848b3a806f 0x2c0a0e7c58f1669)) (q (w 0x1c5439e832f1aae 0x294c24583fe83af 0xc74406436d8cc2 0x11ce18e8d48884f) (w 0x16d61c1823706dd 0x1c2616681b306e9 0x365a39ac17d1b01 0x8dc539475d824e))) (q (q (w 0x1ea613882770472 0x173a4b7c27914e9 0x13c24d5c6bf0eae 0x2aec27c49e98ebe) (w 0xbbc491863716c2 0x27b648e83cf05c2 0x9e449086371469 0x4dc00d82cd04de)) (q (w 0xca449182230de2 0xdcc17782e905c6 0x1cf45b383cf138e 0x36140eb87550e5a) (w 0x2374448891b0e2a 0x97c01b88b11192 0x97c46488dd0e7e 0x27b430d892083af)))) (q (q (q (w 0x1643ab89190466 0xca45398b390312 0xb8c15f83a3074e 0x1d0455f8755079e) (w 0x240433287ed0e2a 0x97c46e88911236 0x22c446482370472 0xafc1e743a7806e)) (q (w 0x1c543a087550746 0xe9c49283310fda 0x22c446488dd03ae 0x285c48f825f006e) (w 0x1a4448f41d791e2 0x1b0413b8700874f 0x19cc34180f309e2 0x1d7c3f68a930cde))) (q (q (w 0x2cf45a786188e03 0x5340f880591b1e 0x1cd407781370d82 0x1c042e782791616) (w 0x1b1437887570f7e 0x16d411c82230d7e 0x2afc3aa873d1882 0xcc43f687150f92)) (q (w 0x246c48083a7124a 0xdc45888c91122 0x75c1d983b504be 0x75e50b88f111ba) (w 0x246430c859f0e6d 0x21b239bc18900b2 0x1ec08e81b30392 0x1cfc45982ca8e7f)))))) (q (q (q (q (q (w 0xcc4620837506ee 0x173c342866e8eaf 0x189a459c7ab0446 0x21343e489ed86ee) (w 0x5f40bb80ef10da 0x1d5c11c88b30d82 0xe8c2da827704e2 0x24941988ab512de)) (q (w 0x2a4c396873d074e 0x24043f687150e82 0x232446e88911236 0x75c12f80371162) (w 0x27c610081c48eaf 0x1b0251acd511019 0xb1a53ac08f0112 0xb3253ec2a504e2))) (q (q (w 0x1c543968b0b0e7e 0x21b456983dc9507 0x2a0c13b875d1607 0x16d41bb837b0d7e) (w 0x1cf453e8c4106ea 0x246c48087150e5a 0x1d5c53f83311122 0xdc458825f03ae)) (q (w 0x213253ec8dd1192 0x213239bc1790e6e 0xf0a1ddc3bb15d6 0x1c4435b874902ee) (w 0xdec41783bb0d7e 0x27d2541c377070a 0x1eb409b86c506aa 0x1c0436085cf0302)))) (q (q (q (w 0xb2415288b30de2 0x246c480873f01de 0x1cb43f68a931122 0x2c2c3f789690e2a) (w 0x1a0c27846f18662 0x19bc339817b02ee 0x1eb43a485cf0786 0x22cc6b987110ebe)) (q (w 0xddc1c2882f0776 0x183c3788dad19ae 0x2a4c1e288911236 0xeee1988b0b0fda) (w 0x27d42aa8d79026d 0x1afc1aa89870ce2 0x1adc152877f0dde 0x3bc4dd86c30006))) (q (q (w 0x246c4808d270e7e 0x1cb43f68a931122 0x1fbc4b487150e7a 0x248439b8a830662) (w 0x246c4808b0b0776 0x1fb455f83c51122 0x1b121ddc9250662 0x19c43d686ef8d0a)) (q (w 0x22cc38080f30b9e 0x2c0a378c7ed1526 0x1bc43e481bb06ee 0xe7c16288b30d82) (w 0xeec13c827704e2 0x8dc1d389250662 0x1b345498a7d0472 0x246c48089a90fda))))) (q (q (q (q (w 0x22c446488dd1122 0x1d5c0eb825f006e 0x75e69b886c806f 0xb221b6c52306d9) (w 0x2ac461143bb935a 0xabc15b86288de3 0x1cde26b8cc28e03 0x287a39fc2790745)) (q (w 0x2f8a3a4c31b062a 0x136453b475799aa 0x18d65bc8634935b 0x29de30184d90cc5) (w 0x2daa255c4490955 0x2542d94a7d935a 0x2c0e5a286189507 0x21120d4c0710351))) (q (q (w 0x1ccc19c4b3d8702 0x2d161768ab68e67 0x62a5a7c6051a91 0xeba0c5c6bd0df6) (w 0x12cc07046fb8566 0x2dae05a82dc81c3 0x1cce10b80f50e65 0x152c2a484c30ec5)) (q (w 0x2ee617b83d496f3 0x2bf42f94be386fa 0x34541e04afd8262 0x5a2640c34b186b) (w 0xde435f4cc38a8e 0x33d605a82de99af 0x206268ac0830ff1 0x3226644880b0976)))) (q (q (q (w 0xffa68ec4bd1215 0x33b44314d2f80e6 0xe041c7882699db 0xe041c2882a9aaf) (w 0x34dc092881e9adb 0x2540dc4d738a5e 0x256e177895a9af3 0x2b6a696c00d1a59)) (q (w 0xffa3f8c7f10b1e 0x33ba56dcb6517c2 0x13bc283846d011e 0x26742bb85791812) (w 0x1c5456f8a390852 0x5d42c787ed166a 0x33be20085a88e2b 0x14d26c0c3bf0d89))) (q (q (w 0x2b7c57d87890ade 0x24fc63549a99352 0x362e1b482ca98d7 0xbb46c6c3811005) (w 0xa626c8c3d307a2 0x1bec2c280650c42 0x1abc1d686b10bd2 0x2c8a2f4c3af0b3e)) (q (w 0x181c33146fb8702 0x19431088ba9647 0x2c861778b209177 0x365e5f789e71349) (w 0x164e2c985910ec5 0x218a6d1c3bd0d89 0x1c0467c46fb8df6 0x17842ee86a08e03))))))) (q (q (q (q (q (q (w 0x1b5636a86da9b53 0x1b6e48c81311195 0x15e25bcc6c516f1 0x1fb459a8a3908da) (w 0x1c40d3446d8b1a 0x36b608781a48fdb 0x3516004800f1a89 0x68a6d7c1851181)) (q (w 0x6926d8c599022e 0xd5461a4dbb822a 0x228e17788a29b83 0x35225a7c31b169d) (w 0xdd26e1c31b0c0e 0x1ac06f47278e4e 0x371e01f81629b8b 0x37260f581f30ff1))) (q (q (w 0x1a9a514c5891451 0x5926e5c3810a9a 0xeb26e6c5230a52 0x4f45a44dcf867a) (w 0x18dc21f8ba69ba3 0x1b026e9cc9319f2 0x254c0d14dd580a6 0x37661c088c69baf)) (q (w 0x1e726edc3810acd 0x37760068009001e 0x1ac25f6c1eb17d9 0x7ac4254ddf8b3e) (w 0xcc427486729bc3 0x24ec48289929bc7 0x62436049059142 0x13943ac4993830e)))) (q (q (q (w 0x379e0e988489bcb 0x2122593c279164d 0x6b42bb4de98b1e 0x34b26f5c4e9116e) (w 0x74c4234ded855e 0x37c611a8c409bdf 0x37ce0e981dd0ff1 0x21e26fac22f1945)) (q (w 0x9e44a34d239a46 0x8bc1914df791d2 0x8245be4df98456 0x37cc60787fa96fb) (w 0x236c04a8864981f 0x30e661c88e89bf7 0x20326fec1d315e9 0x74c3f84dff810e))) (q (q (w 0x8bc3458ca28fe3 0x77c0ec882a9c03 0x77c0f8881e9c07 0x153c09189a89c0b) (w 0x3400488969353 0xc446954e07801e 0x34ae0ee81d90fee 0x38260ec81d31039)) (q (w 0x382440f81e5107d 0x383631b8ae89c17 0x262a707c55d1059 0x24a47034e118976) (w 0x12f42ae87f69253 0x381e2e285c71c1e 0x2e864ce86e71741 0xeaa709c3111aa1))))) (q (q (q (q (w 0x7bc4064e159a5a 0x204c6a24e17905e 0x20740f787f89c33 0x20c4024d3f9a7e) (w 0x38762ae88289c37 0x171c70784bb12b9 0x7bc40f4e0f8b8a 0x7643fb4e1f83ba)) (q (w 0x212a70fce1f0ff6 0x2162425c82d03ca 0x8f2710c83b03ca 0x14a408c423d849a) (w 0xf62711c1a1034e 0x389e1038e258622 0x3442714c45f176d 0x18dc3124d11845e))) (q (q (w 0x22dc506895e8c4b 0xf5e1eb8da092bf 0x20126d0c20717f9 0x6d4041880f030a) (w 0xfe42b44e2b8372 0x245c25e881a8ad3 0x37ec0c2890a9c5b 0x38be0dc81b5012a)) (q (w 0x237a456c8ad1945 0xb9c1114c8f991e 0x204c62e8d449c63 0xc8a409c1dd1be6) (w 0x8245804d45856e 0x272e4e582c89be7 0x248a6eec8531bb9 0x3222719c83b0a9e)))) (q (q (q (w 0x248271ac4b3095e 0x153c46e4cd199a2 0x2b3c14a4e379052 0x38843f4884a852b) (w 0x34d440d484b95be 0x34d605681c8959f 0x253a685c2b91a15 0x4fc619494f857a)) (q (w 0x35661098d589867 0x37f26d9c5a71b65 0x7e454d4dfd8b5a 0x2bfe2d58afe9c73) (w 0x2932695cd2b1c05 0x16dc6314a4d99f6 0x18ce2ef86328b6f 0x1fc23d4c2170f51))) (q (q (w 0x177c31a47f18b4e 0x272667d89c88c6b 0x25fa2d6c5ad1719 0x85c53945ab8b56) (w 0x29ce2dc8c5892ff 0x1323c3c5a70f0d 0x7545d0404d8b72 0x16be2d78dea83ab)) (q (w 0xdb22d3c5a70e29 0x74c2d3436d99f6 0x16e625e849a8b4f 0x32ca38ac0631899) (w 0x12cc3314b8d87ee 0x14741fc8b929743 0x1fe25c9ca630a02 0x34b262cc80f0b1e)))))) (q (q (q (q (q (w 0x1f7470a4c638566 0xb4e0bd82d29967 0x33c63578be119e1 0x20a26f5c2311432) (w 0xa6270ac80503de 0x35141ef4e3b855e 0x1c5600587149c7b 0x9e46fb82f1102d)) (q (w 0x23762a688dc9c7f 0x39064a182f11029 0x248a721c2d10959 0xc141f04e458a9a) (w 0x392611a8aa09c8f 0x392e6a18d3110dd 0x34b2726c1dd12e1 0x38144334e4f8506))) (q (q (w 0x7bc4034e519c06 0x31fc0f98c989ca7 0x23640f888289933 0x395e0fe8a269cab) (w 0x1e1a57cc0a515f1 0x27ec1ff4e598b1e 0x16245924e5b8816 0x2c962c3858309c2)) (q (w 0x58a72ece531055 0x69272fc10f0406 0x43c0208e6196ca 0x379e6f388669cc7) (w 0xec2732c2030341 0x23ca1d8c21f043a 0x77c41f4de99bd2 0x21aa6f3cde703d6)))) (q (q (q (w 0x21d2733c8ef03be 0x58a734c8f903be 0x1d32533c16714ce 0x1ada735c88b03be) (w 0x6c6ea4e6d81e2 0xed43624dd58446 0x1f9e3f38a5c9cdf 0x19ca738c58d0ec5)) (q (w 0x1862739c2170432 0x1945e04e758c5a 0x2ee61c68bb89783 0x285273bcd110c49) (w 0x12a41fa83fb0902 0x10ec0b44e799082 0x10c2234e7b886e 0x2a9c25440438c0e))) (q (q (w 0x347668e880e9cfb 0x119a4b2c9650f4d 0x7c43fb44678946 0x7ac3ce4e7f83e6) (w 0x21240f488069d03 0x77c47b4dc99b92 0x13b46f24e8390e6 0x117c6108abc9bcb)) (q (w 0xb7c1318e4e9d0b 0x2c6264e4f85ba 0x335611a8cd49d0f 0x17962f285e70cb9) (w 0x1602744c4390839 0xddc6934e8b89fa 0x11847434e8d823a 0x75e6b981d69d1f))))) (q (q (q (q (w 0x2d22748c3131a59 0xcac4e34b49828a 0x3a5609f8af89d27 0x3a5e40c81ed1075) (w 0x2ffa74cc25d07c1 0x3a6e550829b0452 0x71274ec28d17b5 0x2cc0e44ab19562)) (q (w 0x2ab2750c1451d3f 0xd7408d4ea38832 0x217a752c16502d6 0x35b446143eb87d6) (w 0x21ac2d8887690bf 0x6142bb4d6d90de 0x77c47d457784be 0x3aa60ef88f29d4f))) (q (q (w 0xcda755c1f3102d 0x3aa443740f181e2 0x3ab67538876866f 0x3abe47d81f11071) (w 0x2cea758c145183d 0x27ae12f84bd13d6 0x1e92242c4850fc9 0x7cc40a47e59c72)) (q (w 0x242c25d892e9d67 0x391e1c98e469d6b 0x97c42f87c91185 0x43c09d81649d6f) (w 0x3aee31b8b609d73 0x21e25e4c3f51791 0x1afa75ec86b0976 0xbbc1e74ebf8712)))) (q (q (q (w 0x397673f8e5c9d83 0x3b0e0e58c6f1c3d 0x23ba762c20718dd 0x7ac42c4de19bc2) (w 0x2b7c6f087e911fa 0x26bc47e4de184be 0x3b1e6ab83d4935f 0x1f72764c9511c3d)) (q (w 0xf8a765c33d0506 0x3b2c1d64ecd9852 0x9145d44ecb875e 0x1ac03882989753) (w 0x3b46146821c9d9f 0x6820edc1db1675 0x97c3f74ed382b2 0x3b560ef88628fdf))) (q (q (w 0x2cda76bc9810f3d 0x31d44eb4b3784be 0xc647484ed99466 0x18dc5d38a149d23) (w 0x97c3ed4edb944a 0x6d612f81b48fb7 0x14ca0dcc25f0371 0x97c2e4453384be)) (q (w 0x171612f85c48b93 0x6ea0dbc25f036d 0x97c4d941bb84be 0x15e612f85789367) (w 0x171a2bac25f0ae9 0x97c2e145c784be 0x14de12f85368b87 0x14d229cc25f0a71)))))))))) (q (q (q (q (q (q (w 0x97c2bd453584be 0x270e12f89c28af7 0x127224dc25f0935 0x97c24f449d84be) (w 0x294612f8a50893f 0x11424b3c25f12cd 0x97c56f445184be 0x25c612f897095bf)) (q (w 0x1f2257ac25f15e9 0x97c58747c984be 0x261e12f8986961f 0x2c2a35ac25f0d69) (w 0x97c57d4b0b84be 0x2e1e12f8b8695f7 0x101a12dc25f04b5 0x97c4c5440784be))) (q (q (w 0x2b8612f8ae09317 0x25da4c4c25f1311 0x97c3d1497784be 0x332612f8cc88f47) (w 0x73259ac25f1669 0x97c64b41cd84be 0x16ee12f85ba992f 0x25ba6a7c25f1a9d)) (q (w 0x97c0e7496f84be 0x30fe12f8c3e839f 0x11b237dc25f0df5 0x97c421446d84be) (w 0x381e12f8e069087 0x2fb2707c25f1c1d 0x97c0ea4bed84be 0x26a612f89a883ab)))) (q (q (q (w 0x1eea451c25f1145 0x97c4ad47bb84be 0x1dde12f877692b7 0x16e24e5c25f1395) (w 0x97c71545b984be 0x265612f89949c57 0x212a717c25f1c5d 0x97c3f3484b84be)) (q (w 0x384612f8e108fcf 0x2c1243fc25f10fd 0x97c6bc4b0584be 0x2c9612f8b249af3) (w 0x2e5a726c25f1c99 0x1e2429b425f84be 0x34dc0eb8862972f 0x16ee0bd85ba83af))) (q (q (w 0x21aa506ca0d0a71 0x3b7648488c70b6e 0x247c43a85b711a1 0x207c2db88269dbf) (w 0xb6c01582488b6f 0xb646d382da9dc3 0x35ae6b5880c9b4f 0x6e2771c283143d)) (q (w 0x156c3b14ee5810a 0x11ec3294ee78aae 0x13043cf87c30b8e 0x3ba604a849c88f7) (w 0x3bae25a858d0b8d 0x6e2776c173036d 0x3bbe04183bb8776 0x3bc637f879f0b91))))) (q (q (q (q (w 0x1d62779cd790976 0xb1a77ac50901ee 0x3ac3ac4ef7849e 0x93c61340eb8a2a) (w 0xb2407780570042 0x1cb40dc81b70596 0x1b0a28ac34f133a 0xb24077802100ae)) (q (w 0x25cc6bc81b70596 0x171a613c0950dfe 0x7e40e14a37946e 0x3bee13c894c9df3) (w 0xf4a77bcef71add 0x14563aa83d50a2a 0x88c1bc83b3079d 0x8e413882770d82))) (q (q (w 0x1cb416582c9046e 0x2643be4efd8eaa 0x1cdc06f4eff813e 0x3c0e0e1887a9e03) (w 0x3c02782c1cb03be 0x1df2780c157022e 0x3c1409c813d1c72 0x21ec41e885b1036)) (q (w 0x77c0f881eb03e6 0x35744f285c29e0b 0x16240d34f078a9a 0x20f409f89251e0e) (w 0x2b402e81ef1c5a 0x72c71c81c51036 0x4f409c877c9e13 0x189c0648a849e17)))) (q (q (q (w 0x3bfe77f81c49e1b 0x20f40f7881b0396 0x3542787cf091e16 0x3ec0e281a1019a) (w 0x20f40f7881b1e1e 0x23fc0e58f091e16 0x12cc78340fb9e0a 0x206c54d8f0a9e13)) (q (w 0x216c0f281e9107a 0x31aa07dc1cb01f6 0x45406e8e27062e 0x31aa0abc15702b2) (w 0xf64787c3930722 0x3c3c5d5885a9e23 0x682789c85b00e2 0x55e42d8f1302ae))) (q (q (w 0xc5c63581150341 0x389a789cf11019a 0x55c78980711da6 0x74c41e881b10b6) (w 0x3ec43d81d903ba 0x3ee78288ff0396 0x3c3c08a8b0118d5 0x2c060d08da102af)) (q (w 0x55c0b180d907b1 0x216c6d08f0f1602 0x21ec0ee81d31036 0x3c1447f81cb0386) (w 0x371c63540d981f6 0x20f40ec8f0282af 0x3660e580fb01b2 0x6ec07dc99d00b5)))))) (q (q (q (w 0x371604e8dc49603 0x1cc0d1815f01cd 0x371e4ce81b882bf 0x1aba769c2791615) (w 0x70a781c5250a46 0x11f42334f0583fe 0x10f421b8abc88cf 0x255e17889569e27)) (q (w 0x23ca78ac1251185 0x1fac3394f17916e 0x3c6651c857a8fd7 0x298a5f5cbeb0961) (w 0x1fac3cf4f1b8206 0x5140a1888a8fd7 0x3c7e2748b369e3b 0x16a2506ca0d0375))) (q (q (w 0x13a42bd4f218f12 0x3c96184825a9e47 0x30aa3c7c78f0af5 0xa62615c00d0012) (w 0xabc5e0846b1c86 0x140578cfc9c87 0x33f214bc2970536 0x33f614c889b000a)) (q (w 0x23a2770cee105b1 0x10e44204f278662 0xa640328e869083 0x3c5678a882a9d0f) (w 0xdd242fcd5710bd 0xc246154f298662 0x3cb617986c49e57 0x1e3e0c2878f0b65))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,479173073410974445206178222289076642521102),(27,14362820694),(33,4888595568657767060404891605606545),(36,109413823348873),(38,355801964828901393),(45,432),(51,386605299826214757733571640212996262854666),(54,779210707002622091),(100,14765465781),(108,16241279009),(112,6493907013966452818001),(117,16617236399593237087901235419493253126),(120,282280554095039643588122443799),(124,916177787583101432530488442964),(125,287),(171,40212879281571180919325734689263722610),(175,4462667441652123926060145388494993),(197,1825580289944514897476308764278790),(204,212523165492200682788326650029407069528578917757329434),(205,35738154893344),(206,18777373889420711876228171802628988962),(212,8117346603139205333137),(218,1288047087694594070),(219,1288047087694594062),(220,1288047087694561294),(221,1288046537603203086),(230,10551785325185745502233),(231,50033148035101),(234,1072082975572320985181528924174),(235,117658348617751),(237,10551893430268634284049),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(278,960671695881713977011655163933),(281,23757471843),(285,1324083581899038726),(286,1324087980549529606),(291,11879637135),(292,126455112851590),(296,1188999232510689289),(301,1425454),(303,14764671032),(319,10994736874783114616842),(320,747805852612901954708832616486),(323,1085496717980590253),(324,12550774923),(330,6862972516324592582815),(331,70730646913613845308473515),(332,1053937981860438154),(333,1053944578930204810),(339,132506990706864),(344,1053944578862850186),(361,3357703783266283421725),(411,981890282486972449),(412,11289920815357093109778),(416,16308986003),(417,133053390684339),(418,133052988022930),(424,85765531115537),(438,1085489020795486384),(451,11806208973589042167833),(458,12886417581),(464,7505387856700126030729720984199195),(467,16309207126),(472,102814136221830),(477,14508844018487257410486286),(491,7121276475701340643476),(497,133603213262982),(499,262473514573395310948597170186),(501,3911155618682440335366),(504,1468216364644229126),(505,14794739153262386675778),(510,1794261),(515,103375185250551454533009480),(516,1468220762355195910),(531,8892294519963012218896),(546,70428415323580756971954324),(549,2028466290842674116885172300431366),(552,16926990841650492131688462),(553,12175256455500821782538),(554,103375480398456633684475911),(562,129207382007947),(563,981899631356141706),(566,50032946708506),(569,1085495067438227601),(572,129205167079599),(573,1855545174051389472),(578,132505983885488),(579,130307833077937),(580,435806883542358030672054009992),(588,247616118703174372530829410332),(589,1504246261309063182),(590,1504246261309030414),(591,1504245711217672206),(597,936862535235256395),(613,35737886392352),(615,1026937277300465809),(622,72846451628437177124905160),(623,72543482209186732198461582),(627,16376537261),(632,12470404365078758055954),(633,282280555275775397087943393298),(634,12470512453668838203410),(636,1094500068475109576),(648,5940567715208625569808),(650,71946493676246668789299004826024402958),(652,127243722573444371188432916),(655,1540278906819895321),(665,1540279456911474758),(666,1540279456911474710),(667,1540279456911376406),(668,1540278906820018198),(671,134706416525492),(687,1026940026482163865),(690,14564376728),(691,98967590600758),(692,119310770569368),(698,1558296054712647754),(699,12765561280206010277919),(700,1558296054712582170),(701,1558295504352788506),(703,123616354697175889837621282),(713,15052993575241854238749),(723,284756435538732513787516280861),(724,12618090910408166268998),(725,34155548960833047976206358),(726,3394561215127013769238),(727,7018560508610361091499881717309471),(728,481935743771099215),(729,10551947470165694996494),(730,1396146124410445865),(731,391234994805311220671295193102),(732,1504245711217238030),(733,27808651491857247890653213),(737,193520221225040),(738,193520221224992),(739,193520221159456),(740,193519952724000),(741,129207314825423),(743,23757406307),(744,16242262243),(746,15705358563),(747,1859799),(748,15637995687),(754,16175112400),(756,120409074024605),(761,10551929453568162258970),(768,1621357445551554600),(772,120410953302163),(773,128108541313192),(774,131957033410728),(786,8892389113697733558444),(787,106115221414045),(793,32947139713123221101887532),(794,33853944681719847509622818),(796,1085496717980852429),(797,932325396946477086),(799,16242270381),(803,1080994218401956012),(807,132506990485703),(822,13651113095330339184727),(835,1675403390463148084),(839,134706416484532),(853,16376365165),(858,424),(859,14351864145614343323654),(860,8486466158039661658246),(861,14499438098204019736582),(862,14647012050793696149510),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,132506722107441),(868,3449143),(869,3481969),(870,3514655),(871,3547451),(872,134706416681140),(874,2203913),(875,3350793),(877,981902372550991895),(878,3350797),(882,3514641),(883,3547409),(886,3186967),(887,123616982111678016830898210),(888,71032804635591001771688075),(890,3449113),(891,3514649),(892,3547417),(893,711604479279235102),(894,3514653),(895,3383583),(896,1085496716772851885),(899,113810192195723),(900,6288294709540321106910483858055195),(901,3318049),(902,14499591230488700059682),(903,14647165183078376472610),(904,14794739135668052885538),(905,14499591248083033849922),(906,1089991520709369995),(907,120960977592459),(908,3186983),(911,3350823),(913,1933405),(914,932333094467477639),(915,16624574905800796888285198),(916,3481903),(918,3547439),(920,3186995),(921,282270278373146871828672757766),(922,117570471193471488694116358),(923,1085492868750647441),(924,132504104575136),(926,3547447),(927,11585037196439035723823),(928,3416379),(930,14698561693),(932,8892294512816187121750),(934,711649014735487006),(938,3547457),(939,8633913992795529773222),(940,2028448957264014187361744988487686),(941,3187015),(942,117570471175457090184601610),(943,3318099),(944,14942313105852063088706),(945,15052993570294320398402),(946,126453636219014),(948,19109802602634626287982181321174958112),(949,1657454966879428688),(951,262466865186225991416331493382),(952,3383631),(953,3481935),(954,3514703),(955,517946946456313882),(956,1080959577744744497),(958,1089951383434608754),(960,1080944184179867760),(961,3383639),(963,34760011924706101771370518),(964,3514711),(966,3383643),(967,27506087995559712257204238),(969,3514715),(971,1085487371528036553),(974,702641815480746012),(977,508966134742196241),(978,1053922586415644778),(980,247607957310063223079140941863),(985,16175161564),(986,1080943079768596527),(987,3481963),(989,16926990841650492131713038),(992,396364600662482975),(994,1090003066923942060),(995,96218677321870),(996,30790016974870),(998,1860050425496748082),(999,8634062628074900676755),(1000,3449203),(1003,1441187618913443872),(1005,522468140215894048),(1006,1026919683100868776),(1009,11806208973589243494429),(1010,70728027219216661935603818),(1011,292764765259038737),(1012,62128581705807),(1013,1589833896957722674),(1014,990887036516016273),(1015,420),(1016,3357703786014794047517),(1017,16309256373),(1018,4219253764885110406635521900691482),(1023,70730683825120790760251596),(1024,16309387445),(1033,58337017233056073467043871),(1041,684627416971264024),(1056,70730757612093237240627401),(1057,32989308600346),(1061,8855364982675931365464),(1071,12886147129),(1086,134703127896224),(1087,508955140767023136),(1089,80273610948662),(1091,837749804301860922),(1093,864771402066083904),(1095,927821796849270862),(1097,113810661957767),(1099,981864992377716826),(1101,1053937981860438159),(1103,123616539322239865447612450),(1105,508942495712141344),(1107,72846488431781304051630112),(1110,134156526633137),(1111,15839207605),(1113,8195009590264874506729783550083106),(1114,14697603155),(1115,12618090910408166268950),(1116,932333094467453073),(1117,130305953980587),(1118,1504264403250921486),(1134,117660227149882),(1137,837768498281513018),(1154,594245071879327059109264850984),(1159,927840490828922958),(1172,981883686357368922),(1178,126455918198952),(1180,1053941280395296874),(1190,1639370194860736556),(1191,1080969473349263407),(1192,132504104468625),(1193,125359158403281),(1194,1058466322848489614),(1195,11142342353119804121105),(1196,15436283993),(1197,508942496047685664),(1198,131951596798041),(1199,284753715345052498618726211606),(1200,6420237140058287759494),(1201,1058459725644046478),(1202,1589867979603378208),(1203,19647110820264355939139598),(1204,3449209),(1205,129757070647499),(1206,4280113035199748898848),(1207,481918149437308975),(1208,1585329197147226129),(1209,3383599),(1210,1657386792527921231),(1211,522465940655767584),(1212,1585315452715278367),(1213,1035947773545144347),(1214,2892063),(1215,2028404386284037923462673126735878),(1216,413),(1217,3088695),(1218,131957033337009),(1219,7785349176),(1220,12765561280206010277917),(1221,5906235424),(1222,131956831551569),(1223,1080950781651853342),(1224,990912325216264334),(1225,122407096840672632358789126),(1226,6980042808),(1227,226507180802104),(1228,1058466873409683663),(1229,194071587651640),(1230,3547423),(1231,111526358554691710335696904),(1232,1058448728514674830),(1233,1531947),(1234,11806425149669892284448),(1235,1080983767806247005),(1236,409875396994261017),(1237,32040224014487368405155874),(1238,1085497268072161425),(1239,8855301932278463569979),(1240,1026942225639637192),(1241,1585329197147168785),(1242,932341891634348191),(1243,12987489730268841107536),(1244,12618090908207934595091),(1245,11142315338119512449038),(1246,747772005199160331514836926478),(1247,2170465435547780508135207559380998),(1248,13577312593941759467568),(1249,15200626067479390978080),(1250,1094477525801844870),(1251,1396151622304153638),(1252,72846340956976084891861126),(1253,14508844018487257410519054),(1254,1288059732078305294),(1255,16375980203),(1256,2629947),(1257,132506923630800),(1258,132506923581642),(1259,869297544836251801),(1260,118208238706841),(1261,113811198836895),(1262,963850593868234838),(1263,87421443252366),(1264,716150961269555246),(1265,5866722219609307922478),(1266,3514721),(1267,2892097),(1268,14942268070955837972498),(1269,3394556711527386398737),(1270,106113543675961),(1271,3394610785512663023642),(1272,106113543577742),(1273,14564376781),(1274,206715971100697),(1275,120959232483488),(1276,120960977592525),(1277,14698537165),(1278,936862535503962271),(1279,14765433011),(1280,15705235562),(1281,1085485721589465289),(1282,7084265876919165763648),(1283,3383607),(1284,1876188),(1285,3449175),(1286,26297162157915291007500302),(1287,26599578080260235488075790),(1288,2547999),(1289,106114617548960),(1290,8892393619499203035336),(1291,117660629778489),(1292,125359158419656),(1293,14362026038),(1294,2892119),(1295,963869287847886934),(1296,14315123807345938333762),(1297,96218006151307),(1298,229),(1299,87971601784979),(1300,1630361895221936170),(1301,1058442130840871051),(1302,11142315338119445266446),(1303,1062978718233223343),(1304,113811198828694),(1305,132504104665263),(1306,7896075755043464855568),(1307,184174372323360),(1308,3416411),(1309,2842967),(1310,968388282987126926),(1311,14765744211),(1312,1035930179346112573),(1313,8929061886975671803965),(1314,14764908653),(1315,1914089222441615402),(1316,958557),(1317,932347939015483531),(1318,1085497268004847784),(1319,1035930179481075739),(1320,17594266599438),(1321,132505715417264),(1322,8892371093803075444872),(1323,1062978718233125003),(1324,1040445877024571527),(1325,12416557208),(1326,11806208971939372072977),(1327,87421711753366),(1328,118208171581593),(1329,1053962723422486666),(1330,8080642281020750913695),(1331,455612715245090992391564951686),(1332,986406529787314318),(1333,68916852360325877348851855),(1334,105563720646689),(1335,932356186829086879),(1336,3039543),(1337,355810211233259542),(1338,122406174417886809864421391),(1339,1085494517279621265),(1340,113812742193233),(1341,1761394),(1342,8892393620048958431377),(1343,933974),(1344,12550873269),(1345,86441553765684210439553055),(1346,106114952986776),(1347,1049464071731683532),(1348,29922832695026112912244742),(1349,2028466291749516060052333485178886),(1350,1693416687716180024),(1351,6862832853051513225232),(1352,10671472663),(1353,3416435),(1354,7651115062),(1355,117657945956491),(1356,106113543676046),(1357,87971601719435),(1358,963857741633405067),(1359,936862532081139847),(1360,8633913992245169733770),(1361,657603620183785518),(1362,117657945448502),(1363,1085492868750647503),(1364,16242229475),(1365,932333094467453063),(1366,1058466322848465038),(1367,8892393606303452627088),(1368,1058470167984726155),(1369,1085496718115152076),(1370,11585073225236054728730),(1371,1441187618577842208),(1372,1026941125658230984),(1373,15772377293),(1374,1058466322915647686),(1375,3416427),(1376,132506923581610),(1377,648548036309671951),(1378,986406529451417742),(1379,1802357),(1380,134156593750236),(1381,864777993699385374),(1382,1360181105307025455),(1383,8929151952371149299727),(1384,1933429),(1385,7895931630504640978999),(1386,783705503623798799),(1387,1085481323139809415),(1388,12953321521),(1389,1085492868750573725),(1390,14698561741),(1391,6174736416),(1392,414381198463688733),(1393,70730204160225930347012234),(1394,3394597274163891191830),(1395,1058470720626450610),(1396,1085497268072095913),(1397,106115221397657),(1398,12953321529),(1399,132502963167313),(1400,931027632500442577691488813081),(1401,134702725243050),(1402,10551803340134145040406),(1403,129207784562893),(1404,788217356233130129),(1405,17594266632214),(1406,26296202859679909463449626),(1407,193519348686880),(1408,17044175241230),(1409,109415461452963107158966287),(1410,409860003831472150),(1411,1998941),(1412,10671538209),(1413,32438948806682),(1414,10671472673),(1415,47832447205401),(1416,1058466322915647623),(1417,206720602112104),(1418,106114684551225),(1419,1085481872358973600),(1420,1950088878576943126),(1421,716155363745538102),(1422,1085481323206942862),(1423,8486466158589753508040),(1424,13577312604387052888111),(1425,1085481872895901865),(1426,8080583679793862803478),(1427,94904624852840169098043423),(1428,12765561280205473407007),(1429,14765695187),(1430,16376496221),(1431,11437373169657520209951),(1432,8892389113699881304268),(1433,123615100291544634567647238),(1434,6174670880),(1435,50583642456090),(1436,117269494144196338226946082),(1437,10551893412126692425745),(1438,85766269509660),(1439,12550594707),(1440,122407096840658888262115334),(1441,2028466291749552967052931537059858),(1442,11806208971389616259089),(1443,277330306792363168098576302114),(1444,968361891486376071),(1445,87971601694743),(1446,87971600719887),(1447,1085494517682217105),(1448,193140409413007300944476585990),(1449,14765744203),(1450,1085496718383251629),(1451,1531955),(1452,1062978719844114637),(1453,901329760518984575619112189995),(1454,122105197422654854925770786),(1455,869297543963713689),(1456,132506990485680),(1457,62128313196592),(1458,125359158263965),(1459,175926223011865),(1460,13873626945170107465812),(1461,932341891634348167),(1462,113809184702497),(1463,13873572903074627518536),(1464,14463940771027371098184),(1465,122105197364106410166902818),(1466,1666456664415027250),(1467,16443408563),(1468,16617155297192223428673112734328700945),(1469,14564368477),(1470,1085473625417654417),(1471,1085473625417687185),(1472,133605428453563),(1473,869296444452053046),(1474,86865042743321),(1475,1504253408134668358),(1476,132506990739537),(1477,1049465718582927530),(1478,117112015798416),(1479,132506923507913),(1480,14161502355),(1481,73148646149317541103812746),(1482,599233709292125307270466224332),(1483,1932092624492609558),(1484,1026942225773822109),(1485,10738720783),(1486,10551929453568162258958),(1487,15772385453),(1488,132506721845329),(1489,106115221422129),(1490,12550840467),(1491,129757674610888),(1492,1040428282691068039),(1493,106115221397649),(1494,16616688715106468934918845048620662790),(1495,113810125070481),(1496,113810192195729),(1497,15772115119),(1498,1058466323519676623),(1499,8670987639222433071242),(1500,1441187617638187025),(1501,120410080764051),(1502,1026941125121343645),(1503,8892380109248801398926),(1504,114363102224523),(1505,132506923507926),(1506,129757137756339),(1507,129207382008015),(1508,121510666248348),(1509,128107669012692),(1510,123616834470152191827386402),(1511,93696068076206599713513494),(1512,3506207),(1513,16309256405),(1514,129207314800733),(1515,87421443268750),(1516,120960977641619),(1517,1035924132972314758),(1518,990878239953150097),(1519,16175161437),(1520,16175038669),(1521,11806208971389213605905),(1522,1085463728604979342),(1523,936862535235526815),(1524,9003105611336935686322),(1525,8634058125027579117706),(1526,35738087718941),(1527,1585329197416046624),(1528,133603213615274),(1529,8670987648019868237962),(1530,15502876726),(1531,932341891634348177),(1532,106114214731921),(1533,106115020095641),(1534,106114483224721),(1535,13356040359),(1536,109411608748178),(1537,128108541042822),(1538,869295894964723857),(1539,1040428282691272873),(1540,10551947455322220896270),(1541,8523422699330979070151),(1542,8523422703179605336263),(1543,86871888756769),(1544,968388282986668167),(1545,1080994218401956011),(1546,1085481323207401670),(1547,134706416214162),(1548,12550668447),(1549,1950085030084952078),(1550,118208171499662),(1551,98416425255046),(1552,1026941125591122120),(1553,1026941125456904334),(1554,118208238706835),(1555,8377647825138995449960361045000223),(1556,12550791307),(1557,8412526041763293757582),(1558,8043748777478558138458),(1559,968361891486351495),(1560,11806208973588706598929),(1561,968361341193633816),(1562,247606446115881701997610811420),(1563,134155050057884),(1564,8855274904080005603375),(1565,111829918476942290041921591),(1566,1878064824006098994),(1567,26391433527334),(1568,11437499272096421175334),(1569,132504104665261),(1570,1090003058870067217),(1571,8892357583554284716208),(1572,116009148244110),(1573,14698496157),(1574,1089991520709853330),(1575,10671538191),(1576,1040445877024710791),(1577,1049465171377447046),(1578,1035947225669755014),(1579,927828394320977935),(1580,981870490338172944),(1581,12617969311018801094687),(1582,106115020071065),(1583,7600896314770914394139),(1584,8855274911783164182555),(1585,1067478468093370536),(1586,106114684657816),(1587,7600923336362504347663),(1588,8929021365024385925136),(1589,1089970077414260850),(1590,8412584591307564245134),(1591,106114617442449),(1592,788217906391621767),(1593,8412526042313250930856),(1594,12550791341),(1595,810742502202261534),(1596,87421443252359),(1597,16242278580),(1598,864790096045736000),(1599,7084337941660231131200),(1600,247606446115877198397983440924),(1601,133052987973803),(1602,65289410570967669760229511),(1603,96217938968711),(1604,131955220938833),(1605,85772108242972),(1606,119856968712281),(1607,981886983817895994),(1608,85768148836406),(1609,132506923630768),(1610,27381350499),(1611,100953939941839588544659470),(1612,7084337941660231131169),(1613,118209245339783),(1614,133053457834130),(1615,62266284428245546518528134),(1616,12550529163),(1617,134156526633132),(1618,1990710),(1619,9003092074696912765099),(1620,71032730812578761746538634),(1621,131957100322997),(1622,792729753027223687),(1623,6457072074813548388382),(1624,96768768532615),(1625,1026923531458674856),(1626,933942),(1627,1058471271456170126),(1628,8892141388778314014750),(1629,65289410570967669760229521),(1630,481935193277063182),(1631,321),(1632,16376537323),(1633,6789090952341407989849),(1634,13355929156955920621615),(1635,1058466322915647630),(1636,35737819283481),(1637,83568857112630),(1638,14362542169),(1639,86871619870750),(1640,1053959970750283865),(1641,1089954680358510679),(1642,96768768434215),(1643,960671696029278924051612762146),(1644,8892199937224012447774),(1645,127004197142558),(1646,128104850071694),(1647,4746653365566915461945481910894726),(1648,102816082485382),(1649,1657386791521091632),(1650,927827294809628700),(1651,131955220422710),(1652,869293696008462390),(1653,65288783476248604570755208),(1654,927828388281180175),(1655,12618469225971206258775),(1656,1085492869287444661),(1657,716156463526002742),(1658,932341341542989959),(1659,130305752514731),(1660,132506923434160),(1661,16175112368),(1662,70730646913613844503167147),(1663,864776894657339417),(1664,1085481323139948679),(1665,936862533691826311),(1666,12953518113),(1667,1026941125456412811),(1668,13355924648408021327914),(1669,130302598029450),(1670,8597119600882410184846),(1671,16175038637),(1672,16242319533),(1673,124806650757288),(1674,5756032695184325312527),(1675,123615100178952994481725446),(1676,1085463728873414798),(1677,12618090910408098652182),(1678,981897978128842833),(1679,14429700126),(1680,1090003066923942065),(1681,8855148803289835233310),(1682,1040437628540108969),(1683,11437499272096421175318),(1684,8597119600882410184863),(1685,6641625096038660710431),(1686,1026919682631098536),(1687,8412670170694258139277),(1688,981870484633411611),(1689,7637861857213501554830),(1690,113810125013131),(1691,117657944973335),(1692,1053944571010342955),(1693,1089954680358535200),(1694,5756041755717075517473),(1695,85772108693537),(1696,70729023428980979902242951),(1697,711654509138894875),(1698,8855504605810728960144),(1699,1630433370859986986),(1700,1085495067438088337),(1701,11437373169657520111647),(1702,3367548648892260790728930442054176270729756678),(1703,10551803352778528759833),(1704,106114684543121),(1705,87971601703047),(1706,11806425149670160719904),(1707,10201079865),(1708,1819518574713471015),(1709,968367938397724810),(1710,428),(1711,120407261946004),(1712,16376357021),(1713,91282533492991351870316558),(1714,4868293345967603203088656224075916),(1715,1085496716772778129),(1716,792729753027199111),(1717,7895918111459421577231),(1718,70730204155700334916419614),(1719,50180385215554181418736295569766285346),(1720,1324083581899038743),(1721,711652309847171095),(1722,114363102445583),(1723,1040445877024596103),(1724,10551893420373096783894),(1725,96218006151313),(1726,247603725590029680316829155334),(1727,986402681496125579),(1728,1012665177679282908346349535261),(1729,8892294512816187367510),(1730,35738154893343),(1731,64684652625860011387723862),(1732,96768768655375),(1733,91276002557453276517949454),(1734,79169199742992),(1735,117657945374752),(1736,11806564761258609205280),(1737,121510397411360),(1738,1085495067035623600),(1739,34155548960842945191600160),(1740,7896075756693806645334),(1741,1085473625216540847),(1742,1085496718316142761),(1743,97311141584928),(1744,106114483200145),(1745,1012665177679282903948303024157),(1746,292766414593589277),(1747,1049465168827113642),(1748,25233760344),(1749,117657945178144),(1750,990879889489076371),(1751,837719562094108699),(1752,8080633258976881090700),(1753,1558295504352665629),(1754,35738154827808),(1755,10884029392041627942946),(1756,35737819283488),(1757,990891434562527385),(1758,416),(1759,32989308665882),(1760,289708194589033360018655952924),(1761,1085481323140030609),(1762,62871780292669494613074056),(1763,1950076232918024206),(1764,105563586428961),(1765,1693410640334954551),(1766,8154420235271450837128),(1767,16308986037),(1768,720663361822531719),(1769,132506923598000),(1770,16616688715104353277841031299877453839),(1771,68916778546302146491613324),(1772,113254932684857),(1773,810742502201499705),(1774,810742502202245148),(1775,15839486109),(1776,8855365002467409100888),(1777,111829881506892948957519927),(1778,19109680895795185690677187267669344262),(1779,105563720744993),(1780,981890282352779328),(1781,132505849626805),(1782,1026919682966642856),(1783,837755296490463263),(1784,11437733490063571353655),(1785,869295894494912657),(1786,134156526633141),(1787,8855491099955487432747),(1788,1080963428250927248),(1789,7600896314764337471503),(1790,1288061931101593622),(1791,7895855029178331422735),(1792,133606770819253),(1793,105563317084191),(1794,86871619674145),(1795,12987435652987310800928),(1796,85772107784223),(1797,86871888822305),(1798,1085496718316282025),(1799,12987588805061992218656),(1800,62128313196576),(1801,106114483216529),(1802,837753103238774817),(1803,963853892805378081),(1804,810742502202146832),(1805,6862837345655286128655),(1806,102264782659642),(1807,86871620321313),(1808,1080949682677350433),(1809,6641548528797682385036),(1810,869295894763405457),(1811,869295894763380881),(1812,71032730817082911062605962),(1813,708167595791243854139286085654),(1814,1089984369185931345),(1815,5801308950768048777592174132060182),(1816,1000289707586574404256400736290),(1817,1080981568514555993),(1818,1080972771884908625),(1819,963872585039945786),(1820,87421711687819),(1821,1053939631262097546),(1822,72544293802859085679558800),(1823,594281947880267333963476230187),(1824,1080990364070191151),(1825,70730204164734479723012267),(1826,131955757547609),(1827,869290946692645017),(1828,8633913992243559088167),(1829,981871590654828571),(1830,1585329197147217937),(1831,68915671633582329186009230),(1832,105563720712225),(1833,864770297587572761),(1834,864793393237540897),(1835,87421443268753),(1836,34759975017706602023329814),(1837,8412701704141678436551),(1838,105563317993505),(1839,55616380669045303061651592),(1840,1026930676941955220),(1841,68914675383286714017652873),(1842,707149264069992588),(1843,927847086958428193),(1844,126456723390497),(1845,7084261373319203307553),(1846,117570471157442691138142214),(1847,1012665177679282912195445588002),(1848,123314123368391716492607554),(1849,203417369329699),(1850,1630433364417265706),(1851,8929309628393403662510),(1852,72846414743955678869184710),(1853,7416487435122425118868),(1854,8892357580805170086086),(1855,83572547919905),(1856,5756041752418271633441),(1857,125906967576609),(1858,8670996655768946147526),(1859,73148646149317538956542123),(1860,1049465170840576134),(1861,120960977658003),(1862,11437814574651831443511),(1863,1089991520709894283),(1864,8892357570357997478059),(1865,11437499275394888933414),(1866,968370137823649937),(1867,8855121781696299016225),(1868,869291496448516256),(1869,70729503089362892556976266),(1870,8486344543253510054022),(1871,113810125013127),(1872,118211392823431),(1873,8671010166567827783815),(1874,534854175943384603354314457224),(1875,1053947873034772511),(1876,981890277923102751),(1877,1053921484755968033),(1878,1053947876525031457),(1879,1053947876122378273),(1880,968372336846889098),(1881,126453501403169),(1882,1080983771161509969),(1883,864774695634223126),(1884,65289927079803932852248712),(1885,132506923376816),(1886,1080977170870444062),(1887,117269494144199086670413858),(1888,11806425149670160793647),(1889,869290945954381857),(1890,106114617417873),(1891,1441235448004739104),(1892,8892199926227621052449),(1893,1094500066327388328),(1894,133603213566086),(1895,8633859946850014077069),(1896,842269349062525062),(1897,481917599077490714),(1898,86865781112865),(1899,353),(1900,1085473625619161241),(1901,132506923614408),(1902,529900602323375349912157028366),(1903,69521130545904256039518222),(1904,1035924683063902376),(1905,64684431242410379890196566),(1906,10551893412126692392977),(1907,15052993573043099418649),(1908,12322785372643577421855),(1909,1585317101915709472),(1910,10551803340134145040398),(1911,14508844018487257410486289),(1912,157785824821280),(1913,34155401386880458299793430),(1914,16617236416925606785221221818539524102),(1915,50180385222982426264936842372453842978),(1916,87421711728785),(1917,110016271317445334008168491),(1918,589385676195812714046778662438842814054414),(1919,8928944795036775751794),(1920,40047618158598491807209221849269518476),(1921,1777877),(1922,106113543643286),(1923,6174728272),(1924,14026506327),(1925,8928940288138948984946),(1926,8117436675131887034520),(1927,8929093428119875035250),(1928,73147133322625620112515186),(1929,1058466323519627465),(1930,864774697177841687),(1931,846816880412436791966988501014),(1932,1878051077896093722),(1933,8634062628074296598666),(1934,7932964730244871307328),(1935,517964540790104090),(1936,15827824379233628250182),(1937,12765664862997775466522),(1938,132503030800430),(1939,8855274888140710928435),(1940,11437499272096353927190),(1941,72846193157824270782791822),(1942,1012665177679242374300435759121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2392797c083036d 0x28645ec4d639ac6 0x2b46bf4bd987fe 0x1d4c4f285c69aff) (w 0x3cce31b8ba69e63 0x6d279ac7d10fdd 0x3cde0e880890eba 0x23ba79cc6cb0d69)) (q (w 0x1b2c4e04dd99bb2 0x14e279dc6b50996 0x14c424f4f3d8f12 0x132a79fc7750376) (w 0x30f46de4f4185de 0x85410c861a987b 0x6ee04a81ba9e87 0x19820e6c1750399))) (q (q (w 0x2d5450f4f4589aa 0x360c16c8c070bda 0x2e944ee45ed851e 0x38e472b89dc96ab) (w 0x7ac4784f4798f2 0x3d2e54083dc9e93 0xf7a7a6c0370396 0x2ff47a68a1f062e)) (q (w 0x3d267a48f4d8396 0x21b2523ca470d69 0x7c40ef882f1e8e 0x3d344788f49109a) (w 0x774586886c9e93 0xda7a6cf49101a 0x3d344ee8061075e 0x20340ee886d144e)))) (q (q (q (w 0x3d360e58f491c2e 0x21b47a6813d1e09 0x7cc70b81dd11e2 0x277270bcf49101a) (w 0x71409e8ca19942 0x7dc01b8a270386 0x32061528c809e93 0x39a7a6c39315d5)) (q (w 0x5927a7c9230e92 0x33c6eb4f518052 0x1d3c64083d09baf 0x6e422889670dfe) (w 0x5b40b28377023a 0x232470b88911236 0x23c4125818d0732 0x1ec43680371e9a))) (q (q (w 0x1cdc451892288a3 0x98c07388b112cf 0x8940b5806b0136 0x232470b891d0296) (w 0x43c08b8f4d11e2 0x26e101803f08a2 0x259c07384471a5d 0x22c40b5826304d6)) (q (w 0x26c0508029005a 0x385c48e8451022e 0x23c401f82031192 0x309c3b1409b9e9a) (w 0xf54352874f0a26 0x171425b84b5142e 0x14543d387e10b92 0x385c48088911236))))) (q (q (q (q (w 0x11462a38f4d11e2 0x158a4b3c6050cc5 0x9ac2208163022e 0x158e76783ae8883) (w 0x9b40b08dd70cc5 0x248c01f82030882 0x242422882e105de 0x28c014802b1162)) (q (w 0x3d34478891d0142 0x135c073416180f6 0x45c39b44d780e6 0x1f82613c2031bae) (w 0x1104353811d1b8e 0x285c61386630bf6 0xfc1018e17123a 0x26c2a3807b1e9a))) (q (q (w 0x385c43f444190da 0x151c7a688f1142e 0x110622089230136 0x8943f0c10f0345) (w 0x24242e28dc50b12 0x22c428a84510f4e 0xb8418380cd01ae 0x26c2a381610882)) (q (w 0x2404448891b00f6 0x23c401f82031c2e 0x89204dc86d1e9a 0x1ac48f8d771b5a) (w 0x12ec2c480df1212 0x385c2e485c50966 0x35e04d803f0406 0x1d540b0ca171349)))) (q (q (q (w 0x23c470b80d70f4e 0x35e18388b11e9a 0x5864788e1702c1 0x8fc01a815904d9) (w 0xffc112843f086a 0x21fa220c117021e 0x96c220816d06ee 0x1d5470b891d02c2)) (q (w 0x23c425989790f4e 0x45c0d244419e9a 0x11044a9843d07fe 0x39406e806b00e6) (w 0xfc101891d01ae 0x69206bc09b10da 0x96a21ec91d12a6 0x97408e8d791c9e))) (q (q (w 0x267421e816d02ca 0x25e408b89090f4e 0x394259873709aa 0x247406b89230e92) (w 0xfc11582031c2e 0x21b401b8f4d11e2 0xd2c5d640d78136 0xdc41b9801d00a2)) (q (w 0x1e9c4ce873d0372 0x6942c485c70b5a 0x10f61ea83d1054a 0x3d40c586c31ce1) (w 0xdcc2e3801d00a2 0x27940dc81b506e2 0x1d3c3a986ff140e 0x15642aa84b3087a)))))) (q (q (q (q (q (w 0xddc131811d01ca 0x224448d816d02ca 0xe644648e171202 0xfc1258203031a) (w 0x21b401b8f4d11e2 0x62e06b85470136 0x8941ff84350069 0x97406e806b00e6)) (q (w 0xfc101815904c6 0x2a1a01ac10f022e 0x9b606e826d00e6 0x24243a786ff1af1) (w 0xc1c45884cf02c2 0x4740a5802f04da 0x1cdc491803502d6 0x3d341018e17123a))) (q (q (w 0x151c04d886d007e 0x62c087811701ae 0xffc0188446806b 0x1ac039816b044a) (w 0x39406f826304ce 0x62c08b810f006a 0x247404d80d70a8e 0xd67a4803f0406)) (q (w 0x26e2c4854715bd 0x385c54081a519d6 0x3b2c1a28115006e 0xd4101891d075a) (w 0x35e01d8007006e 0x30a41d78b551dc5 0x35e01b803501ae 0x27720b0c3771b2d)))) (q (q (q (w 0x1c40d0810f0512 0x3920c5c203006e 0x151c4a985c512ca 0x1ac5aa426d8b12) (w 0x80c50f81150342 0x62e0c58037006a 0x1c4144ca81143d 0xdc01a82030342)) (q (w 0x23c450b826c887b 0x287c21e8ceb15d6 0x24740d281a100e2 0xec10180351c2e) (w 0x16ac484443d8316 0x3c042c484cf1246 0x287c03881a701be 0x47421e8117022a))) (q (q (w 0x3d1c4368e17123a 0x80c06b88b1006a 0x23c221ec18b0076 0x5ac491890902c2) (w 0x254c39b84cf0622 0x69c06f80dd0b12 0x45c08a8a1f00e2 0x5861018e17123a)) (q (w 0x287c1c8826d11e1 0x58c0b2807106ee 0x10f40b081a50342 0x385c48e818b0076) (w 0x80c06b88b1006a 0xa459f814a81af 0x58606b80371e8e 0x1a9c15282551869))))) (q (q (q (q (w 0x1d544b483d507a2 0x23c42e287a70f42 0xd1c1c8854706ee 0x32c50f816502c6) (w 0x6940d0858900e2 0xe6470b88911236 0xdc01a8203031a 0x3d3a0b0c16101ae)) (q (w 0x248a0c5c4b30976 0xb8417780e70e6e 0x62c2e387a70a2a 0x28405188b11212) (w 0x2404448891b0076 0x328403d8e17123a 0x69c2c48da111e2 0x43c08a8a1f00e2))) (q (q (w 0x21b406b8161022e 0xdc10180351e8e 0x35e294811a806b 0x46e14c889b1539) (w 0x1ad20b0c02d0835 0x5d457d418b8f6e 0x82442681d704db 0x21b470b83dd040e)) (q (w 0xbbc70b84ca8837 0x10f645888f1142e 0x11064588e171145 0xf7447844519192) (w 0x18b43d145ab88a2 0xb846fc85ad98f6 0x7fc1ed880d105e 0x247c34886490402)))) (q (q (q (w 0x29c66345ab8b56 0x16ac22088f08e93 0x330c72644419192 0xeb44f2834501fa) (w 0x99408e81d70e56 0x9bc6f683bb12ae 0xbc41ed8df9075e 0x247470b880d1ad6)) (q (w 0x110443688b10c92 0x99648f80370d22 0x37d404a8cc71211 0xeb4137835b0776) (w 0x34c50f8e17075e 0xb8418b831101b6 0x24641ee864907b6 0xf7410481d70836))) (q (q (w 0x21b4458803704ca 0x115c60542658882 0x106e26784ad095e 0x10f2220c1050689) (w 0x13242e3426584ca 0x16ae20c89dc887b 0x25964eb820917f9 0xf7c5fe83170511)) (q (w 0xdc132845111e2 0x81c136884c8513 0xdc4b281d70512 0x114447882651c2e) (w 0x268c1dd426d8356 0x6ac6b580371c2e 0xa26458880d05e2 0xe9c4b2cc83075d))))))) (q (q (q (q (q (q (w 0xa240eb839113ae 0x1144478826504da 0x16aa136c1ab006e 0x117c55686971776) (w 0x2544848e8f1d0e 0x2944458803700f6 0x9b448c8e1714b6 0xdc13283a7075e)) (q (w 0x275a136c1ab03ae 0xe9c136839112ca 0xdc22888f104ca 0x23c40ff8c1884db) (w 0x9b4436803708a2 0x16ae5408a848513 0x28d617082f11469 0x16b43d1862d115d))) (q (q (w 0x37b22d6cd51101a 0xebc2d682631502 0x20bc132891d074e 0x9b44368a350512) (w 0x22c422888f1006e 0x9b62c48b3484cb 0x1722144c3911b0d 0x163c2bc43a78976)) (q (w 0x16b65ab836e88a3 0x232450b87ef0d92 0x82463747a3806e 0x1324671843c946b) (w 0x23242d68036950f 0x25c22d6c7ef0d92 0xc2c40684c91382 0xddc70b83db05c2)))) (q (q (q (w 0x357436589e50b5a 0x16b63d182650d6a 0x1e8e01b8bb304c9 0x13240ff8e171b1d) (w 0xeb46cc8201101a 0x1eea4e0c265006e 0xddc144882f1b12 0x385c765830507b6)) (q (w 0x16b411a891d1192 0xebc14183ad064e 0x2704436803704ca 0x328c1ad87c48513) (w 0xa244e0c2830b5b 0x99432483ad075e 0x2cd2144c7a3006e 0x1b143b085930982))) (q (q (w 0x15542ac83bd0446 0x21fc1e882f905ea 0x224448d8a171b72 0x23c44648e171202) (w 0x6fa3d1c74f0512 0x4740eb81f9014a 0xbd461a834b0f92 0xdfc66483d105f2)) (q (w 0x1e8c4268035105e 0x232470b88911236 0x23c401b82650732 0x2a1a0dfc74f0512) (w 0x385c0df880d05f6 0x1f0c3cf828911e2 0x2c443641bf9302 0x198c25285f884cb))))) (q (q (q (q (w 0x1814120828985ba 0x36e2252ca1f1b06 0x2bcc35647a39c2e 0x1e8e3d188c8953b) (w 0x31ea5abc28f1581 0x2bbc4ca4bad915e 0x385c6668aef9316 0xf6c1bb8ed91817)) (q (w 0x1e8c4788c27861a 0x1e8e01b81bf1246 0xdc0df8c271245 0xe5454084a4984f) (w 0xe5601b81bf1246 0xcec346811306c5 0x197c5538643094a 0x9142f889dd0cc6))) (q (q (w 0x1292089ca4b123a 0xb7414180b516aa 0x292c1ca811305b2 0xb8401b81bf1246) (w 0x2d1a089cc270f46 0x2dcc4e3436384aa 0x185c25a86690ec2 0x1ab42c4862d166a)) (q (w 0x1a8c2aa86810d5e 0xd1c57f8363132a 0x1e7c48088911236 0x1edc02d873d0fb2) (w 0x1d3c1e882a50d6a 0x5821cace171302 0x259c16e85f9086a 0x287a0b0c6050482)))) (q (q (q (w 0x9bc1418161072a 0x23240898909075e 0x248c5ab8921124a 0x1e8c1708037037e) (w 0x247c6138a1711e2 0x285c4c089968227 0xa3c31b8a9c872b 0x44c2e88aa90bda)) (q (w 0x44e0df8923006e 0x2e9c39b831f1d75 0xb842fd896c894b 0x12942f6c6610cba) (w 0x23c448e8e17142e 0x1ab435885270d02 0x12960df89230c6e 0x31ec2f8c35b0759))) (q (q (w 0x174401b86370d5a 0x164a32fc1bf1246 0xf4401a884d1b46 0xb8c50b8ccd15fe) (w 0x2404448891b05d2 0x36e41e288b11c2e 0x26043cf874f1192 0x12cc70b898b166a)) (q (w 0x275c66640358226 0xc743d1c3db1a22 0xdc4c5803511e2 0x12cc0df89231c2e) (w 0x2cd432c8722806b 0x12cc4918e170f46 0x2f8c66480188cb3 0x1d8c47886d705da)))))) (q (q (q (q (q (w 0x143423784250cb2 0x126c24e8b351316 0x1dd401a880d010e 0x35743a786e30f3e) (w 0x246c01b89091302 0x6fc4648e171202 0x6625981131162 0x121c5a287a311e1)) (q (w 0x247470b8f33174e 0x1d3c26a880d09a2 0x385c01b89811316 0x12cc08988b11192) (w 0x660df89230032 0xb242528087084d 0x9bc14582e104ce 0xdc5608cf913a6))) (q (q (w 0x22c432f81bf1246 0x37fc16440358226 0xd2213c2e1063a 0x242400c805b0e5a) (w 0x9ac5408396806b 0x198c252c3db13ae 0x268c21346599a22 0x6fc49180370cb2)) (q (w 0x242402d872d0032 0x367a213c1131162 0x199c30a46d79c2e 0x24642c4844f0b62) (w 0xe543468deb0d5e 0x259c3018a1f07fe 0x18b43208643123e 0x1b5c33186610bf6)))) (q (q (q (w 0x6fc491891d1192 0x1edc4908019124a 0x23c448480350d6a 0x91c2574035884e) (w 0x390c1d742478bf2 0x1a5c123840d1bd6 0xadc32f8319143e 0x197432080370cc6)) (q (w 0x23c21cac1bf1246 0x385c30783951b72 0x198c17080351192 0xe5600c81bf1246) (w 0x248c1ca89d31241 0x17b21cac019037e 0x277a213ce1715a2 0x21342d3886d014e))) (q (q (w 0x1abc4068b651816 0x37ac34687e71232 0x224448d8643143e 0x249448e8e171202) (w 0x285c21386571162 0xd400c811311e2 0x248c1ca86030c0a 0x196401b4035837e)) (q (w 0x196600c81bf1246 0x6e232fc68d0d59 0x2b4c4368d6b1b16 0x1f64396899d0d46) (w 0x199e70b898100b6 0x287a36bcb1307b9 0x196418986570cbe 0x248c1ca8605006a))))) (q (q (q (q (w 0x199c36b4035837e 0xc7456889810fb2 0x232432c82e10cae 0xe542fd81131162) (w 0x109a089c1bf1246 0x44c4788a170c82 0x2474301803507fe 0xe5400c81bf1246)) (q (w 0xd605384ae8033 0x99200cc019123d 0xd044ce89dd139a 0x385c66685c90f4e) (w 0x261a089c07b105e 0x36aa132cadf1492 0xc641ed83770726 0x6fc4918e17143e))) (q (q (w 0xc4c3488a4c872b 0x248c00c82290c86 0x373c1ca4427837e 0xe5601b8019084e) (w 0x291a213c22b1d95 0x5940894659889e 0x35c1078a53097a 0x196448c859f1432)) (q (w 0x2c405a880d1212 0x32c46b480a1004a 0xebc137828d13ba 0x24842138a1f1b06) (w 0x1ab41a0862d0c6e 0x1612012c91d0d5e 0x11a432c89191702 0x181c3318aa71212)))) (q (q (q (w 0x18b432086a907fe 0xa341378689123a 0x360c1d7828f1242 0x287c6c182a70d16) (w 0x247446480250d16 0x248c1ca80370032 0x3cc45a24025837e 0x16242598737101a)) (q (w 0x247470b86b10bda 0xb8439b866281af 0x32fc5a283d5101a 0x35c32083ff0c0e) (w 0x385c3408689142e 0x6fc491891d1192 0x22c41ca88f10032 0x259c48f4025804a))) (q (q (w 0x2cd46dc84b305c2 0x248c35785891c2e 0xe5447888c9037e 0x646e78a1f004a) (w 0x1cf402d4025806e 0x22c450b80d68227 0x139c63a86810d12 0x248c46480250c86)) (q (w 0x23c401b8019037e 0xe445194019872a 0x35e227857a804b 0x232c46388d309d2) (w 0x349c34e8c3a837f 0x1e5439e813118b6 0x13a43c887d11416 0xe561fa8840854f)))))))) (q (q (q (q (q (q (q (w 0x109e34a853d1cf1 0x2c5c39c8c5d0acd 0x230c46a8827108a 0x7cc26481ef03d2) (w 0x12cc0e58b6d1006 0x70a273c5c30b8a 0x1ca435a453d99e6 0xb3471f8c388b0b)) (q (w 0x1543ac45ed8596 0x262459480f30a0e 0x6dc00d879308da 0x5cc57d8d5d0d9a) (w 0x181e59a8adf0852 0x175450a861d163d 0x1d8a2f1c5d70bc6 0x2bc230ec5490a96))) (q (q (w 0x139a32fc74f0fb2 0x71403184691dae 0x199e2c48ade89cf 0x2a9456f468997ea) (w 0x7240e28cf30396 0x139a36bc6950b12 0x16240de8cf3154a 0x1a2223fc47f0d2a)) (q (w 0x1b5c23f81c30396 0x72c5fa8ade88ff 0x162423f8063038a 0x11e40178c1e88ff) (w 0x98c6f6402f9342 0x22b223cc3df07ba 0x46e117811b1b36 0x46c01786371bf1)))) (q (q (q (w 0xd1460b83db0d5a 0xebc6528eb1193a 0x2b7a08dc3ad0202 0x2b1446584e78b1e) (w 0xebc08d8065152e 0x211410081bd0396 0x7fc413855d03f6 0x6f62ae8ade8237)) (q (w 0x1a260e581ff104e 0x3aec26882d1095d 0x30a444146d78816 0x308a371c1450286) (w 0x28c23acc8cf08fe 0x3374192479199c2 0x17442fc43258cb6 0xc9446887958d22))) (q (q (w 0x36c518802f0236 0x26da08dc0b7038a 0x72c763875313ca 0x22da192c8c30966) (w 0x1d4e2a785c9143a 0x1a22192c2e10649 0x232c19281fb1922 0xabc08d8aa1155a)) (q (w 0xc46588d0319ea 0x7144498145027a 0x46e00280b71462 0xb7a192c55d1315) (w 0x1a2605b8bdb0bee 0x12b434480651d35 0x2b923d1c0b7095e 0x7dc4228bf50b1e))))) (q (q (q (q (w 0x300414b88cb0032 0x288c610811d0a86 0x3a6c0058d35050a 0x100421a86890942) (w 0x1e8c25980b7119e 0x922142c11b0f22 0x11ac11489910eb2 0x19414d88831542)) (q (w 0x2dc14284b108fa 0x10d608d87910f46 0x220c235847f1321 0x21145fa82d288ff) (w 0x72c46581f709d2 0x1c1c69a8461152e 0x1a5446b801908fe 0x11f421a8bdb0d22))) (q (q (w 0x2dc3d182850962 0xa1608d87911182 0x33cc0e58753104d 0x235c51881c5023a) (w 0x12cc34a80190d22 0x2f9c5ed8aad1196 0x2dc34484b108c6 0x262a21ac11b050a)) (q (w 0x71458d847d8396 0x220c05b84b31462 0x46c14284350522 0x11460bd845088ff) (w 0x23544e985ef18a5 0x21145d788030992 0x11f43c28a3908a2 0x50c58d80190a6e)))) (q (q (q (w 0x100444188c1023a 0x1e4451881c51196 0x331c257811b0522 0x2dc23f84ad0892) (w 0x369208dc285086a 0x2e5c6ae41e783ce 0x10d63c48d5c850b 0x17242e284bd0a21)) (q (w 0x73a23ec1cb1dae 0x7f44228803097a 0x11f42ae882703ee 0x11f60e5811b118e) (w 0x72c23fc54d1315 0x144608d88c7097a 0x17be4228cbf0fc5 0x30a40178f1b1725))) (q (q (w 0x217c2f7402f8392 0x7e401788c11186 0x200c0fe8201014a 0x72c23e88cb0a22) (w 0xbe29786650236 0x262a23ece1111a9 0x35ec4018511897a 0x17be08d88c7005e)) (q (w 0x289c63889e30389 0xaf40f78689904e 0x17bc2ae86888eb3 0xaf46bd88030eb2) (w 0x4740e1402f805e 0x70c0a189e28bdf 0xbc00c82bd038a 0x1a240588c2e8d13)))))) (q (q (q (q (q (w 0x2d9a344c02f0032 0x80441388c3076e 0xbdc2bf475983fa 0x230c61887e305e6) (w 0x15742c9882703fe 0x200c25e898b0b8e 0x1d3c3cf8aff0eb2 0x220446288cd1302)) (q (w 0x5140e4457f8396 0x1d66058802f0032 0x209c401855d0a21 0x46c46381f703f2) (w 0x232a288c6890396 0x1e162c4858f1d16 0x18244658ca9192d 0x1e7c3b885b90892))) (q (q (w 0x29440187850b8e 0x220c0e4807b13c2 0x15fc4608c290dc6 0x72c3ac8511108a) (w 0xbc00c85d70d12 0xbe08d88c7057a 0x32d208dc1cb1831 0x18dc517402f805e)) (q (w 0xbcc17b8ebe8a23 0x1f8a179c3d307a2 0x32ac3e243d183a2 0x62e0c5861a8aff) (w 0x16a429b86db10dd 0x186e1c088d88c13 0xc82344c4cb10cd 0x2e72190c227044a)))) (q (q (q (w 0x1b8e46b887b01b2 0x1d66497818511d1 0xeb23c2c293075d 0x2c6402d47918cee) (w 0x21063328d108f47 0x224611486431499 0xb1a449c3311615 0x104c2fc48b185de)) (q (w 0x14e428384f48827 0x9e461f48c98a6e 0x2492484c8eb1292 0x1d7446b49198d2a) (w 0x25b61d98222923b 0x1afa48cc1311231 0x6cc3ae83a50766 0x1f2439a8cd69323))) (q (q (w 0x1b3c4bf899115f6 0xa44315499180b6 0x1374553499788c6 0x17403c44dd89a2) (w 0x1bc622f86f09343 0x26de189831918d5 0xf74131835f18d5 0xf40b449dd87be)) (q (w 0x27861018cba93bf 0x278e67c826713a5 0x7ec3138a8108f1 0x24644a24a17875e) (w 0xf741ab84789233 0x59c22189b0943b 0x3440b3444382c6 0x18c23340d182d2))))) (q (q (q (q (w 0x127e04a849e88cf 0xdb24d8c20901cd 0xc0c3ee436d92a6 0x21d40ec8836943f) (w 0x2b7c45a8534945f 0x23c2523c7ef1416 0x1e1c4974a4b9e2e 0x2b4607d85b28f0f)) (q (w 0x2b4e12e8a811a59 0x1e52572c30b07c1 0x181460385f90c3e 0x14da574cae90482) (w 0x178a578c54f024a 0x11642668e7d0bea 0xfe61fa83f90c72 0x328c16e85f118d9))) (q (q (w 0x22e222ccc75051e 0x166c5f044cd8402 0x178e60983ae8b37 0x1722589c54d0b89) (w 0x7f40e14b198a9a 0x2c7e59f81c89637 0x379a2f3c5e718c5 0x1d146f34b478b3e)) (q (w 0x2d5e0fb8a2696ab 0xdb21cac43f0729 0x179450a436d99f6 0x17965128ba6887f) (w 0x27aa50ac1ab1c5d 0x17741b149eb83ba 0xfe61fd83f886c7 0x10a1fdc1d91351)))) (q (q (q (w 0xfa477a404387ee 0x57e101815e9353 0x582297c52f0c11 0xfa46f241618612) (w 0xa8e1518efa8c13 0x10a4e0c28f1381 0x8bc4b2404389b2 0x259679b81b689b3)) (q (w 0x2db61c983910011 0x35a233fc7910cfd 0x4f46434791816a 0x312c03181c096e7) (w 0x2e5e2a687da9703 0x126a565cacb10c5 0xb846c44ba796a6 0x1f6e1c287da97cf))) (q (q (w 0x32ca603c2b31499 0x1747114c0b944a 0x309e04388189843 0x11a3eec9ff0fb9) (w 0x30be0b481670412 0x261a61cc2051425 0x61446d4c63870a 0x35a640c86b1216)) (q (w 0x12f459a40d7830a 0xd243994c8383ba 0x13ce28384f2990f 0x2302283c2fb1e75) (w 0xe0447e461b8c36 0x1dac1ed4c9191aa 0x163c303476b8d62 0x328607d81b68c0f))))))) (q (q (q (q (q (q (w 0x329643c82fb0ff5 0x397a654cef1036d 0x157c75c4cab8276 0x21e404a89149967) (w 0x41e09d81069977 0x287a661c55d1055 0x31746074a1f8612 0x1d6c3d74cd79c3e)) (q (w 0x2f5c4454ce1880e 0x340c0e44cf596e6 0x121c4b54d2f816e 0x28c40188cb114de) (w 0x2dc624888b1a5e 0x36c3a28210890f 0x276c67a8d031962 0x291a108c0b71462))) (q (q (w 0x72c41588f10a9e 0x276c67a8c1d023a 0x2dc108888b1462 0xc455684868423) (w 0x2dc624888b1462 0x2dc47b8d070422 0x121e0f7898a8423 0x23de468813110e9)) (q (w 0x23ba4b5c125106d 0x23a2537c8fd0976 0x23dc29a4c1d8976 0x666214819891ef) (w 0x1f22214c10f0341 0x17c46514c49823a 0x23ec55b88d299eb 0x1a4c34786ac956f)))) (q (q (q (w 0x341e227849a9a07 0x34be0b5835d02c9 0x237c0ba8d43108d 0x26840724d319a62) (w 0x350e3668f3e9343 0x259a6b4c2791085 0x2b1c61d4d6b8632 0xdfc4794d839526)) (q (w 0x36bc4654d879062 0x21e40e888589b13 0x35746a18f1883a3 0x350e04a844f1b7a) (w 0x21126c5c2ef0ca5 0x28ec4c44d8f870a 0x34724c4c4e9116e 0x2b7c4c58ce50b1e))) (q (q (w 0x7ec1008ce49477 0x34766c7881c99cb 0xeb41d7833d08f1 0x281c5e78534867b) (w 0x267c32a4d8f8f06 0x2f4a218c42f0862 0x7ac415499f8b42 0x3c4c1ff481d903a)) (q (w 0x10b40754bb5976a 0x365e2eb862a97a7 0xc7a6ccc69511f1 0x160a6cfccf913c6) (w 0x2af4259845f04da 0x18dc5ac8b3084db 0x2d6633286969663 0x15de27482a70aed))))) (q (q (q (q (w 0x121a6d1cf3313a5 0x354c0e24487897a 0x3696259898a9aa7 0x36ae27481850af5) (w 0x14526d7cf390ca9 0x1f726e3c2ed0106 0x19b448d4a099412 0x17842ed8927127a)) (q (w 0x206404188788cdb 0x247e58c891e9237 0x203c3fd83fb0fed 0x371c02d480d901a) (w 0x37963c485349baf 0x39e254fc029153d 0x122c0d34ded954e 0x23f203ac0750576))) (q (q (w 0x111a15dc80712e2 0x295a245c40f007a 0x40c2e5446388c6 0x140578e9c94af) (w 0xbbc79d898a9bff 0x26944f383a69c47 0x38fe04c81c09c5f 0x23ea721c13f1e09)) (q (w 0x38fa727c81705f6 0x7ec6124e7183f2 0xb7474c82489cf3 0x1c18580a50402) (w 0x864684889c8493 0x301c6d3489d842a 0x85410c8616980f 0x16162c282c88433)))) (q (q (q (w 0x10341234e8f959e 0x38e4612877c9d33 0x2c3c53f4e9b9692 0x7fc41e8e9d91ae) (w 0xc9c49f83af143a 0x235c48c8a509d63 0x22fc40d81dd0106 0x3c3a75cceb110f6)) (q (w 0x55a75fc20917fa 0x55e1048ebf1c4a 0x24c42c085891a75 0x3ec46b883d039a) (w 0x2a140e5820710b6 0x41407e8eb902ae 0x3ac443d81010676 0x235c09087c88203))) (q (q (w 0xc9c758887b070a 0x364528415791ae 0x8dc17286be839b 0x1d7413782cd0592) (w 0x26740db8171075e 0x22940e6805b0e5a 0x36446b893d120e 0x21ec40d808310b6)) (q (w 0x20f41ee8209040a 0xd1c75888bf02ae 0x406080834506ae 0xeb20abcf0f07b9) (w 0x289c77f41018202 0x206c05389f0839b 0x27c61788eee85cb 0x68269dc9dd0d5d)))))) (q (q (q (q (q (w 0x1240724e2586ba 0xd410080a7180a 0x8e404082cc8093 0x301657687c88103) (w 0x1cb416482cb0f52 0x1b4a3d4cad900b6 0x246457d46d38d76 0x21ec0c288d701b2)) (q (w 0x2466498810111d6 0x12bc0fd807b0f51 0x163c259840110b6 0x1534589898b050a) (w 0x36446b893d120e 0x25c2758cd5d13ca 0x3c3c3134eb98a9a 0x163c0ff885b0e72))) (q (q (w 0x3ac40928b13107a 0x35744f280d911ae 0x252c75c82e49d63 0x22fc6ae89e51d62) (w 0x364498810111d6 0xf82172c9171232 0x1a544a24919936e 0x13ca172c2e5124a)) (q (w 0x73c6d98adf096e 0x3bac3c9893d0b1e 0x34ea279cd5d13ca 0x341c2c48949173e) (w 0x3a6c7168acf166a 0x35743ba849103f6 0x8043d449b781b2 0x13cc24a8e2d01e6)))) (q (q (q (w 0x163c57081cf1b66 0x241c06c89b710b6 0x1e4c24888d7127a 0x2a0a279c9251aba) (w 0x24c408088eb01b2 0x22fc1728d5d0d9a 0x125c67287a8936f 0x2bc456f898b0b1e)) (q (w 0x241c41e8cd3024a 0x1e2424888d7127a 0x2df23d4c4f31aba 0x38b44a58bfd1e1e) (w 0x7fc23f84910976 0x21ec27980d90f52 0x22fc49882e5136e 0x55a172c10111d6))) (q (q (w 0x20f20abc58913ee 0x2cd44c581570aba 0x25444a5415781b2 0x12440ab84bb1c5a) (w 0x13ce2ae848682af 0x8040ff881b107a 0x764528415782ae 0x1ea604a88d70242)) (q (w 0x143423784251441 0x384445e8bef1dd2 0x24624dbc0950976 0x252c39c8c5d1e1e) (w 0x1cd442d8205136e 0x279409681b71dda 0x357452886cd0eea 0x2543d4883d01b2))))) (q (q (q (q (w 0x241c452815710f6 0x40447588d7127a 0x1bc47144157917e 0x24660418a508f53) (w 0x249409285531649 0x24fc22f87a90bae 0x245c06c810111ae 0x13d22ebc2e502ae)) (q (w 0x147c3bd89870a16 0x1fc53f800319a6 0xb2419783650472 0x241c4528e9d1212) (w 0x23ac13c814d11ae 0x1ad439487ef1416 0x30c0aa407f9292 0x334c092898b070a))) (q (q (w 0x1fbc37a814d14fe 0x3642b588d700fe 0xb9408088bf0bae 0x27746fa8c6a80ff) (w 0x8041ef8311062e 0x81c6d08d3a8187 0x2bec0b9885b0b3e 0x235c061887b0242)) (q (w 0x1edc581436581b2 0xd9227ac6b514a2 0x216c65b820712a2 0x24fc0dc8d4f00f6) (w 0x1221b2c0d911ae 0x175c06184d5063a 0x206c0a68157122e 0x3ec1b2404980fe)))) (q (q (q (w 0x206c024887b0242 0x40447588d700fe 0x1260ab891705ca 0x291a03fc4b308fd) (w 0x289c43d80c38262 0x2c4c2c487170efa 0x29fc03f8d770a9a 0x235c6ae89e501b2)) (q (w 0x245c024883d0412 0x4064a282e502ae 0x1c9451387070ef9 0xd962a68a7e829b) (w 0x37ac2e886571d31 0x3c3c3d986b107b6 0x12cc6b58d1118d6 0x25c44c585891296))) (q (q (w 0x29fc4f2854d1626 0x245c06c89451aba 0x12441e82e502ae 0x22fa024c1011036) (w 0x23fc1c781f11e82 0x10ac1b141018092 0x26541aa82a502af 0x17240cd84cb130e)) (q (w 0xe3c0f888a51dae 0x4042ae804911fe 0x12dc3b14101907a 0x3b9c56f898b0b16) (w 0xb966ae89e51dd6 0xe2e174838b0995 0x175e2c48b531179 0x158e1018563034d))))))))) (q (q (q (q (q (q (q (q (w 0x151c06f819f02d9 0x2e6456f84cf0082 0x32dc2b185890b32 0x5bc35b45638406) (w 0x5be1be86bf12ca 0x235a2ccc4b31c45 0x158c42d83bf02de 0x35743668101127e)) (q (w 0x3d044ad834f06ee 0x245c047808900f6 0x241c02d8515012a 0x24f445280d905de) (w 0x5be45f804911fe 0x23fc45f80d90b31 0x39b476945638092 0x93c35f873515f6))) (q (q (w 0x158c66389491212 0xd3c0b788eb076a 0x22403d8f4112b6 0x145404a8917011e) (w 0x364177890700b6 0x12447f893d114a 0xda4078416f917e 0x25244848b27049e)) (q (w 0x23ac58288bf127a 0x13146c540f181b2 0x1adc3de8a21129a 0x15ec2c580f314ea) (w 0x183c25684491652 0xed4582818501e2 0x1b2c6ae879311d6 0x11ec6de87410d6a)))) (q (q (q (w 0x3d044ad834f1302 0x245c047808900f6 0x241c02d8515012a 0x24f445280d905de) (w 0x3c645f804911fe 0x1c84111824f0501 0x2bec079857a8503 0xa045a086c106d3)) (q (w 0x1e4c30784ad0892 0xa0635a87291aba 0x2bec09381291529 0x158e49880d902fe) (w 0xb1c32886130af1 0x93c12b858f02ea 0xa044a482230782 0x1ca43658d5d0f26))) (q (q (w 0x3d044ad834f0d6a 0x245c047808900f6 0x241c02d8515012a 0x24f445280d905de) (w 0x1d2c45f804911fe 0xc82078c0f10732 0x5b4072848b021e 0xffc56f80410a8e)) (q (w 0x1cc03585050b16 0x13142fd8d650ec6 0x216c6c586510406 0x241c14e83bf0556) (w 0x1924080893f127a 0x11ec35a86cb12b6 0x3d041bb82ef1302 0x12447f80d9117e))))) (q (q (q (q (w 0x224361893101e2 0x5bc2b18a75011e 0x145403d8095122e 0x364177890700b6) (w 0x22fc02488ff127a 0x10bc51040f1914a 0x133c6d7898b0a0a 0x158c35b80f10966)) (q (w 0x224047891702de 0x16c23d8515012a 0x241c45282ef1302 0x36445f893f127a) (w 0xda2078c04911fe 0x5be6ae879302fe 0x235a12bc54d1249 0x132c02488ff0702))) (q (q (w 0xa0602488ff01b2 0xc8627085811261 0x19841608e751291 0xc842b781b719f2) (w 0x1e2436688bf0a66 0x12b422486b50f6e 0x162417084af0802 0x3646ae89e50b8a)) (q (w 0xc8620a89448583 0x135425782c1124a 0xa0614080f11296 0x1354257832104ad) (w 0x95e078894b0502 0x43c0b280cb0341 0x404604885b0406 0x28c3be8d5d0d9a)))) (q (q (q (w 0x1ec528811d013a 0x68a140c0d904ae 0x5944f080cb1732 0x2ce2065c203021e) (w 0x241c45283bd123a 0x12447f88bf127a 0x34407e83ac8583 0x23ac1608d8506ee)) (q (w 0x32c42d81711dda 0x40449f82811262 0x145404e80a30efa 0x229402d88bf120e) (w 0x6dc528811d127a 0x23fc06c825700f6 0x32e0248d5d0d9a 0x24c44fd8f03188d))) (q (q (w 0x151c2e2893f0b1e 0x2f7442d40d181b2 0x151c2e2858901a2 0x14543be82e10196) (w 0x95c03d80a3013a 0x22fc49e8907114a 0x252c47f80d90202 0x35744f2805b01e2)) (q (w 0x1b8c49240cb8092 0x6ac49f815f0abe 0x16c483851505c2 0x22fc04a893d114a) (w 0x262c25981010d9a 0x17142c480cb122e 0x23fc06c8d5d13ca 0x10c63540d18092)))))) (q (q (q (q (q (w 0x39c1ff802d00e2 0x24fc01d84d701ca 0x191424740438406 0x10401f83ff18d6) (w 0x1ac07180e700c6 0x45c08a80430efa 0x162406881a5021e 0x24fc4c585c50966)) (q (w 0xb844f280f11296 0x229402d89070a2a 0x32c48b8095127a 0x357447f80d9117e) (w 0x34608082030092 0xfc1ff807518d5 0x38c07380610082 0x1cdc021877d00d6))) (q (q (w 0x24fc0878117022a 0x278473040438406 0x80c06885470086 0x3c44a58101127e) (w 0x14541708a73023a 0x24f4452805b120e 0x22fc0658917012a 0x10e02488ff01b2)) (q (w 0x1b6408583bd00cd 0x1adc3b1859316ba 0x8c25a8d170d82 0x25424f849b0846) (w 0x19e0b880ef05c6 0x160c50c8a771289 0x5d449880670892 0x6dc170804310b6)))) (q (q (q (w 0x245c04a8a730a2a 0x1bf436687750196 0x241c4528d5d00b6 0x36445f893f127a) (w 0x252c05f804911fe 0x28dc24d404381e2 0x161c2c084490b12 0x241c4528dd680cf)) (q (w 0x12447f80d9127a 0x10e45f80431036 0x36d203acd111b3d 0x32e02488ff01b2) (w 0x12447f837d11ad 0x1b142ac876281a3 0xd3c49e8907114a 0x306447540d181a2))) (q (q (w 0x216c0fb80d1076a 0x262c286858d0b1e 0xbb406587e7166a 0x12447f80d9117e) (w 0x12cc021887b0202 0x38e478581c28197 0x10c43d810103fa 0x3440e7885a81a3)) (q (w 0x12cc06c80cb1036 0x3460fe81cc8197 0x3c6021887b0202 0x70c033813f0a01) (w 0x245c5678b8d144e 0x21ec08080d9029a 0x24c407884b30086 0x79a085c8bf0196))))) (q (q (q (q (w 0x268c747415f85da 0x206c176815f11d6 0x22fc02488ff01e2 0x21ec08581f710b6) (w 0x722085c1010086 0x160c38b84a31e16 0x12cc06c8b350b12 0x10c43d80cb1262)) (q (w 0x206a065c10b0202 0x21ec08082ed01a2 0x12447f88bf0086 0x42e6e588d681a3) (w 0x23fc06c80d11b69 0x153454a40d18092 0x206c176898b1b72 0x12447f80d901e2))) (q (q (w 0x2b341d7415f917e 0x7dc7858a430392 0x57c716814d1afe 0x206c176805b0e5a) (w 0x12447f88bf01e2 0x32c021887b0202 0x3c2c627414d81a2 0xebc1378bc10592)) (q (w 0x32c021887b0202 0x57e45f805b0e5a 0x26ec0e6c1f71735 0x23fc0af88eb1486) (w 0x344021887b0202 0x12402d872d1292 0x2b3c6834043917e 0x3c449889171c5a)))) (q (q (q (w 0x53445f8d5d0eea 0x206c176804281a3 0x22fc02488ff01e2 0x388a021c94901a2) (w 0x10c03a894b0992 0x36406580f11036 0x10e45f804911fe 0xa22024c54d1c21)) (q (w 0x32e30282410612 0x1ec05b81b710f5 0x179433040d18086 0x9843ab40f196c2) (w 0xc3462241018452 0x53602188ff18d2 0xb5a0afc1eb039d 0xd944c541e784de))) (q (q (w 0x814723424181b2 0x3646dc88d684af 0x12bc2fb894484c3 0x245c40d80a917ee) (w 0x12cc02184bb0992 0x25a40858a7e8503 0xa044a586630bf6 0xb8412084b30fde)) (q (w 0x15744ca410b84c2 0xf6c0128377107a 0x1984021864318d6 0x23fc0a686630bf6) (w 0x252c12084b30216 0x9612089170976 0x21ec130c9cd1079 0x9ac03d80a516fa))))))) (q (q (q (q (q (q (w 0x252c331802519ba 0x10c48b8e2d0976 0x5342598d5d0d9a 0x90408588ff11ae) (w 0x198c140894a804b 0x2a416e84af0bb2 0x42c0a684b30086 0x300a140c0250482)) (q (w 0x29ac49842898d2a 0x3c44102885b02ea 0x24fc14482d90566 0x1df406c80d10cc2) (w 0x198c68680b5015e 0x1b8c49282610086 0x34a443d8d0d00f6 0x206c264894b0cc6))) (q (q (w 0x53446b80250502 0x904259810b11fe 0x960218d5d0d9a 0x3052021cd0d0cc5) (w 0x195c2fc40d1881a 0x66c1ce87c881b3 0x190421f410b95f6 0x1a6c0cd414d87ea)) (q (w 0x90661081c482eb 0x13842c184490741 0x92130c7450b3e 0x101424e42818d22) (w 0x16f42ba844b0126 0xa262a585c10a92 0xb062c5858d1441 0xb5e5a48c251045)))) (q (q (q (w 0xf1440e83219c72 0xda60e58e7f1c0a 0x20da1ceca971ce1 0x20bc27480250d22) (w 0xa2429a436986d2 0x3a43ba87890f26 0x47404f88231aba 0xc840e181c5105e)) (q (w 0x35ec41288331042 0x381471c8e050396 0x39fc1e2881d06d2 0xa245d7882c8513) (w 0x39fc70283c5103a 0x208c08187448513 0x70c73f839d1aa6 0xf1440e8e050396))) (q (q (w 0x207419082891062 0x72c1e28e7f1c0a 0xe762cf81a686d3 0xe861988a3f1879) (w 0x1abc1af83171a55 0x72c2cf8bab07be 0x20ac0e58321103e 0x1741ce432186d2)) (q (w 0x354c6128a991046 0xda441583211c3e 0x2a6c16b43218396 0xc847058d3f05af) (w 0xb5c70543218396 0xd3c35f42d78396 0x10be2d583dc8783 0x1e7c543443f8396))))) (q (q (q (q (w 0x123e4c0848b8f86 0x1f14065869502c1 0x127e2e884d9072e 0x25da1f1c0b107c5) (w 0x328c46a8681097e 0xf7c0e583db06ee 0x128c5748ede8947 0x16dc3dd8ccb1006)) (q (w 0x72c3498019064e 0x128e1ed837707be 0x3b74251869110e9 0x27146568b6b005a) (w 0xb541d68ecb064e 0xf7c0e5837700f6 0x31d41d7828d1766 0x128e34983db144a))) (q (q (w 0x128a26bca2515a5 0xa3426b82dd07c6 0xf8e1ed8c75075e 0x128e4018085118d) (w 0xf6c63a89d707c5 0x2fc43458ca687c7 0xc3418282ff1816 0x2ecc65143e387c6)) (q (w 0x289422c44d7861a 0x135c57982d1059e 0xb3e18683051816 0x275c34b8a81093d) (w 0xb3c1ed83af051e 0x203a167cc7507c6 0xf8e437892f13e2 0x319222cc22f1509)))) (q (q (q (w 0x127e11486b11a8a 0x136451281ff0679 0x1a944c18b2e867b 0x135e0ee854d1006) (w 0x263c2a6899b0b85 0xc9c3408b9709ae 0xadc2c483ab0d5a 0x2ff44fb847906ee)) (q (w 0x641ee83df0e72 0xade19e822f144a 0xacc3588589172d 0xadc0e58019075e) (w 0x273c1d742b786ee 0xeba15bc2b70d02 0xade15b83db055e 0x310c1888d93093d))) (q (q (w 0x11640e582cf07b6 0x8a415b8397056e 0x172c64f42b7845e 0x19dc33386ae8623) (w 0x10bc0e58ccd0d2e 0x4142e5433d875a 0x34d474f8299043e 0x23521cbc3ad075e)) (q (w 0x11ca22cc83b024a 0x3a1a24fc31d094a 0x232c1d78b2508be 0x211434880251cb2) (w 0xadc1678a25142e 0x129619e80191996 0x12cc6b587dd0759 0x17142e488d50b12)))))) (q (q (q (q (q (w 0x6e437f879f12e2 0x7bc252886315aa 0xadc1678a251006 0x209c00c8ccb067a) (w 0x16b41d644d7918e 0x136422f8b2489b3 0x218c1fd88cb0d22 0x209c00c8ccb094a)) (q (w 0x231c26b849f067a 0x285c422449f856e 0x127c0ec81e510c6 0x139a24fc827144a) (w 0x2114266880303c2 0x75c1cb8a171196 0x2894463849f023a 0xb3c00c8ccb056e))) (q (q (w 0x2eec6264397904e 0x4243418518893f 0x100c08f85310896 0x232c2c78753080a) (w 0x220400c8025093e 0x11242e487a1119a 0x1e7c3b8849d0d22 0x1e7c3b885b90b92)) (q (w 0x285c42284bd0b92 0x64665833d144a 0xb3c4548087104e 0x1722084c1cb072e) (w 0x1dcc3cf85b90926 0x3b9450787050dfe 0x72c08481d710c6 0x21c41380191996)))) (q (q (q (w 0x10bc1cb82cf1152 0x35ac60541099006 0x17241ed84b31502 0x1bfc46a879f063a) (w 0x75c4318d791de6 0x42421781cb0402 0x6466588a9072e 0x42619e82b7059e)) (q (w 0x1e2429b84010f29 0xeb419383710e76 0x19dc2bf411f9b3a 0xa121cbc3ad1946) (w 0x2eb430f85f90802 0x47c1cb8691075e 0xf6c1bb825d04d6 0x199c3ee411f862e))) (q (q (w 0x33341cbca25075a 0x33340eb811f056e 0x6419e81090396 0x1e7a084c201056e) (w 0x47e4bb85c91b1e 0x33341cb8da51ad5 0xe5e0e5833d056e 0x14e427485531061)) (q (w 0x263c4c5444b8a6e 0x25c462c85c4894b 0x27942e289a709af 0x11644d387868a33) (w 0x285c28c8d5c8a63 0x4240e58a25094a 0x1ab2252c397199a 0x127c1fe862116ee))))) (q (q (q (q (w 0x13641d784a5075a 0xcf43488397056e 0x6ac48c880c867b 0xb3c0e5825b1a6e) (w 0x82c2f48109067a 0xb3c084833d0356 0x25cc2454109885e 0x123c43c433d92ae)) (q (w 0x169c1f143978ff6 0x9422084d90b96 0x20443fe88090d22 0x4c41dd8c57102a) (w 0x96c19e88030ff2 0xcf61d683af04de 0x235448d81310775 0xebc137825b067a))) (q (q (w 0xcf61708df9072e 0x2f240a58523185d 0x38ec74380050b4a 0xd643568cc10c82) (w 0x1f746e7835b0676 0xeb419e83191d22 0x72c10481ff075e 0x2d7c4eb83db07ba)) (q (w 0x289416782b70212 0x5cc70d41098032 0x294468a8afb14a2 0x39ec0138046856f) (w 0x37b2023c54502d2 0x5a630583f70872 0x1034167c2470cc5 0x1a5400c433d8c06)))) (q (q (q (w 0xeee3328c7a872f 0xe921f1c97f0745 0x422217c3b9065a 0x19d401244418d2a) (w 0x123e03d8bda8917 0x2e4a24fc0a50391 0x329434444a58e2a 0x36d226ccacb10ce)) (q (w 0x23a447e89af03a2 0x19541e689948a33 0x26043e185fd0972 0x12e604a8ca0879b) (w 0x14de09283691e29 0x1c9a29cc3691055 0x152610a82170426 0x1f222b1cb430935))) (q (q (w 0x1e8a2bdc3311696 0x15fe4498331058a 0x166640a80871221 0x15ea2d2cc271229) (w 0x3d2c402857b95da 0x21c401802500f6 0x231c2bd80248b4f 0x1ec2d38f4b11b6)) (q (w 0x292456f457b98ae 0x1fdc2d3c55d18c6 0x20b22d5c0871006 0x16ac46385ad8b4e) (w 0x315c2bd81cb03fe 0x207c75e83248af7 0x82467685ad012a 0x15ec18e81cb0402)))))))) (q (q (q (q (q (q (w 0xcfe19f8024864b 0x1a3a2bdc5d30049 0x271401245ab8cca 0x16de33285d08b5b) (w 0xd122dec67b0049 0x199428143458cca 0x140633285008a07 0x9227fc4ff0049)) (q (w 0x19e401245c18cfa 0xd0e33283428ba3 0x14fa2e9c6651551 0x19945ca453f8cca) (w 0x13e627c80248bb3 0x922f2c6650da1 0x199464e43418682 0x17de332863e8bd3))) (q (q (w 0x3482302c6650f89 0x199473b461f8cca 0x191676580248c7f 0x9233ac6651725) (w 0x199460b467797d2 0x19ee33289c08cf3 0x313233ec67f0049 0x3b34012467f8cca)) (q (w 0x1a2e3f980248d13 0x1d2347c99f0049 0x199433640758cca 0x1a4640080248cdb) (w 0x1292012ce010049 0x199419244a58cca 0x19966c68806864b 0x394a349c9af11d1)))) (q (q (q (w 0x16ac61b469783e2 0x9ac5188663171a 0x9245328d2d0286 0xf6c4488a810bd2) (w 0x29ec34a8a17075e 0x16b2124c30d19f6 0xebc1d6828d0cf6 0xec2124c2491936)) (q (w 0xdb412f426b9936 0x3a246ca46cb8a8e 0x251c3658545083a 0x1a5455b83811c9e) (w 0x28c464d89810e9e 0xb440528c250396 0x92447d81430392 0x1b2e1d7828f04d6))) (q (q (w 0x1b2a368c3810335 0x66a365c26b1722 0x1a146be46d986fe 0x26043ec8da9130e) (w 0x1b8e1268213054a 0x10741fb89c90c09 0x8437185470a8a 0xc9c19d8371138e)) (q (w 0x36e417083ad18ea 0xaf46cc86d10702 0x29ec64d8c250396 0x28c434a87ef0d92) (w 0x1b2c307826b0286 0x10761358b910492 0x15141c085471329 0x326c6cc86951d12))))) (q (q (q (q (w 0x2e442fd8a310492 0xbc1358143083a 0xa445ed426b9852 0x132a055c0050156) (w 0x27fc1d642919aae 0x33c220ec22f0536 0x196449542318462 0x21e44c786528d97)) (q (w 0x1bd603d8a788dc7 0xa220cec4c50339 0x323c56f428983e2 0x23a470888da8e0b) (w 0x1c5e19887c88e2b 0x23f441d88d506fe 0x215c0e988768e4f 0x1df61988ed28ee3))) (q (q (w 0x261a0d4c1a91705 0x3c7a3c3c6770d02 0x1a5446847bd82f6 0x1abc2f8853e8f8b) (w 0x1fce2cd88d48fbb 0x231a2b4c3f50ad1 0x191c358447d88fa 0x1fe411785aa8ff3)) (q (w 0x27e45da86af0a4a 0x233c3248e11118e 0x21142c788cb0b12 0x2e2c33145258a8e) (w 0x34e4468825b061a 0x234c2248cf70c32 0x1ad43db85830c5a 0x2f0c35887c50212)))) (q (q (q (w 0x16243e2852511aa 0x12cc422858f1196 0x1762292c5470b92 0x23423fcc5810a36) (w 0x2f2c21b8a53048e 0x16dc3fc8b7b07fe 0x1f1446789f31786 0x21142c788cb0b12)) (q (w 0x23542a385c90966 0x1b141df8db4848f 0x21fc1c68389033a 0x230c12384c50b26) (w 0x220446685c90a4a 0x21142c88547118a 0x2a6c44142479dae 0x209c4018c79144e))) (q (q (w 0x74c0f281e910c6 0x211412384378396 0x151c21b8ade848f 0x230a123c247108a) (w 0x10d445b44378212 0x4641ac83ac8a4b 0x146c12381a501fe 0x209c0ec86670b02)) (q (w 0x120c0d341198a8e 0x157c2b0859d177a 0x120e08c8247119e 0x160428d8dad0a01) (w 0x91c2a38adf0b12 0x10de0ef84368a37 0x46624181190a36 0x6dc241c0551e45)))))) (q (q (q (q (w 0x108c16086b70306 0x4a4097898b15be 0x35743c986cd0a4a 0x1e2429784370b23) (w 0x220446680191aba 0x232c4318547118a 0x200c5fe8b5e886f 0x91c0ef81dd1186)) (q (w 0x200c03981a68ccf 0x16245f088d51c9a 0x35744f2866715be 0x151c46784370abe) (w 0x692039c863048e 0x26c357853f06c2 0x1cc41381d9048e 0x62039c8630232))) (q (q (w 0x2d9446585610b5e 0x1e4c0ec88270b3e 0x16246ae8adf0f12 0x218c1238547119e) (w 0xf741bb825e8137 0xd8646181198a8e 0x101c21bc695006d 0x1b143b387630a12)) (q (w 0x23441e983b50e1a 0x233446a83a70c9a 0x1d3c46088c51102 0x35743c489810f3e) (w 0x10ac2a38adf08ea 0xf4a29fc38d0712 0x13140ce87631cde 0x19a413088ca8b5f)))) (q (q (w 0xed442183a3030a 0x5342af426184ea 0x15ac29780370d2a 0x1e643b185950846) (w 0x234c13087110d8a 0x1a0c2d788d51592 0x217c1c4838d0d02 0x220446686a70d42)) (q (w 0x91c0c688cf118a 0x1e243ec874f1182 0x1b3c3f787d11aba 0xf1435a87b700b6) (w 0x25e456f84750966 0x77c4c0879f0a8e 0x14d90c6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,1753174),(18,131957100290162),(23,11745353782),(26,936862535235395729),(27,14362820694),(33,8892267506061763010702),(35,4381532852081048213366829793575056),(36,62128246087712),(38,355801964828901393),(45,432),(51,8080619704192298385422),(54,779210707002622091),(57,8006729189091798048822),(58,72846451538350338552758387),(63,14026465312),(64,11142081144341416517639),(77,995414825264635958),(85,1058472368014614667),(97,8080070268884439269407),(100,14765465781),(101,8892371099300633370793),(104,1085494517682487497),(107,104576031409769848825667615),(108,72846525428928118129041574),(112,6493907013966452818001),(117,16617236399593237087901235419493253126),(120,16175169712),(124,916177787583101432530488442964),(125,287),(128,8634125667475641458857),(131,7933045805483658739859),(132,14362878139),(133,19647221536770239666315286),(137,311),(140,120960843260064),(141,12550660129),(143,284752808613762772654310555670),(166,544759208374181841978318659638),(171,33853797130285256305639458),(175,50033148305437),(176,72846304045474638944657577),(180,596757829693219439930001449128),(183,409868250168680467),(186,526978885125373984),(197,58830449360938),(204,25942769225122153660669548427196984680334556897306),(205,35738154893344),(206,2292159898610926715681485860773922),(212,4462608013577254472483956801544246),(218,1288047087694594070),(219,1288047087694594062),(220,1288047087694561294),(221,10551893420373029634070),(222,6174277657),(223,856725237389638826925274611738),(230,87421711753231),(231,50033148035101),(232,8855148809891133005857),(234,1072082975572320985181528924174),(235,117658348617751),(237,10551893430268634284049),(243,792729752825872427),(264,8080606254972510920768),(268,199018853261347),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(278,960671695881713977011655163933),(280,132505916735669),(281,23757471843),(285,1324083581899038726),(286,1324087980549529606),(288,54407565556920562534727819),(291,119307481538614),(292,968380035307528351),(296,1188999232510689289),(299,869290946692620441),(301,1425454),(303,14764671032),(306,5906038816),(309,118210050777247),(310,1058466322848464928),(319,10994736874783114616842),(320,1892466),(322,48384350666774),(323,1085496717980590253),(324,83568991150113),(328,83567246180384),(330,6862972516324592582815),(331,70730646913613845308473515),(332,1053937981860438154),(333,1053944578930204810),(337,13429720619805338624043),(339,104878558012581432909029407),(344,1053944578862850186),(347,56220806644775441016283158),(349,106394327428013047157358624),(352,14315123812294747291714),(359,72846340961487381704859846),(361,3357703783266283421725),(363,7932802596809591758872),(370,123314123359377918959812633),(377,960738188240665845361017094161),(392,4766908538070559794048185561858182),(400,986406526094942232),(402,510089633534891659451424956431),(411,981890282486972449),(412,11289920815357093109778),(414,8892371099300700741833),(415,99517816004722),(416,12550561906),(417,102266662445171),(418,98968060182643),(424,85765531115537),(432,990911225771065398),(433,33853797089752859659304994),(434,933977),(436,83567246057496),(438,132505983983792),(451,11806208973589042167833),(453,292759817054060569),(458,1053970420540760265),(459,1892438),(462,120407261945996),(464,8117553744529989263415),(467,1585329197147611168),(472,102814136221830),(477,15839166579),(480,117269494126184688160931874),(486,4169360520861176045601),(488,11806208973589243486237),(491,7121276475701340643476),(497,427411269541433626037819477481425268195334),(499,262473514573395310948597170186),(501,3911155618682440335366),(504,1468216364644229126),(505,14794739153262386675778),(508,132506923425997),(509,50033617788953),(510,1794261),(515,103375185250551454533009480),(516,1468220762355195910),(521,8560329705973458714759),(525,69823878784447326914224270),(526,1053963271231856778),(531,72846414689911934054695119),(532,720662262310920332),(535,11585073224685896048666),(536,279801350429790208583092281358),(538,343),(539,15503671382),(542,1585329197415661585),(543,106115422683169),(544,15503728827),(545,564567458592767445992035500180),(546,70428415323580756971954324),(549,103371201042077302919839766),(552,1558295503815794717),(553,12175256455500821782538),(554,103375480398456633684475911),(556,1080947480969535511),(561,1062978718568669323),(562,129207382007947),(563,119860794843279),(566,50032946708506),(569,1085495067438227601),(572,1026926829993549984),(573,1855545174051389472),(574,1080977166172602400),(575,5839126560),(577,104576326557677773400432651),(578,132505983885488),(579,48383813427217),(580,435806883542358030672054009992),(581,16443531378),(583,1035924132972249103),(588,247616118703174372530829410332),(589,1504246261309063182),(590,1504246261309030414),(591,96217938968721),(593,927820691699654671),(594,70730241085243671257931891),(597,936862535235256395),(604,355810211233259546),(613,35737886392352),(614,932351236409311377),(615,1026937277300465809),(619,106393515609144219029667872),(620,8855301933380122443806),(622,8892389114799460065487),(623,72543482209186732198461582),(627,50033684906013),(632,12470404365078758055954),(633,5301805073),(634,515045622238861879591110434838),(636,1026941125255561330),(639,120410684416114),(640,963886882650996851),(641,981901281160478835),(643,4169365025010022088721),(648,1085496716370075823),(650,71946493676246668789299004826024402958),(652,72542633564358457529598000),(653,542283329328637777646969077792),(655,1540278906819895321),(658,517963990832963606),(663,103371201069098900751310918),(664,4868318093887244620691677549092896),(665,1540279456911474758),(666,1540279456911474710),(667,7084234319280275202071),(668,105563317084184),(670,720663361822474294),(671,4868315627072375549949689928794144),(676,247723820377620494),(687,1026940026482163865),(689,454633859402235799525011484646539853447182),(690,14564376728),(691,98967590600758),(692,14564303000),(698,1558296054712647754),(699,34760011924705550136696863),(700,1558296054712582170),(701,129208120270962),(703,34758794277445106273533967),(706,26391433527310),(712,19109680905700217568058613775313666079),(713,15052993575241854238749),(716,1035941173656936463),(717,16175030477),(722,8855364976076176875535),(723,3691249689),(724,12618090910408166268998),(725,134704402956403),(726,842271545871089778),(727,29231292874848680649675685155854446225827614179360),(728,481935743771099215),(729,10551947470165694996494),(730,1396146124410445865),(731,15705333875),(732,1504245711217238030),(733,27808651491857247890653213),(734,15235440754),(736,14161436786),(737,193520221225040),(738,193520221224992),(739,193520221159456),(740,193519952724000),(741,129207314825423),(743,23757406307),(744,134704335839346),(745,15436898419),(746,15705358563),(747,12323411391685023358990),(748,579422437386274564424498511987),(753,1080994218401956027),(754,134706013569139),(755,130304208887976),(756,102816753533043),(758,747788327911460538984306098190),(759,10738720791),(760,16443203765),(761,10551929453568162258970),(763,15772000371),(768,1621357445551554600),(770,1080992565510373491),(771,247615513354708236595070492701),(772,2332724718724998253256490438705158),(773,128108541313192),(774,131957033410728),(781,105565598990393),(782,15052993573043837698114),(783,1080992565510414451),(786,8892389113697733558444),(787,106115221414045),(793,32947139713123221101887532),(794,33853944681719847509622818),(796,1085496717980852429),(797,932325396946477086),(799,8892389113697733558387),(802,1026923531123097714),(803,1080994218401956012),(807,132506990485703),(812,486447589735653418),(815,124528251687747438365638681),(818,105562780409872),(822,1666451723256750181),(826,70730241085243671257890931),(827,9003065067944904376434),(828,134702188085363),(829,8855279426928939196531),(830,1017928977057464434),(831,986405979695497331),(835,1675403390463148084),(836,102816082346098),(837,14765432946),(839,14295474290),(840,15839174770),(841,8855301948774091194429),(843,105562780213273),(853,16376365165),(858,424),(859,14351864145614343323654),(860,8486466158039661658246),(861,14499438098204019736582),(862,14647012050793696149510),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,132506722107441),(868,3449143),(869,8486484118005969707050),(870,3514655),(871,3547451),(872,35738154885152),(873,9777071615334374522886),(874,2203913),(875,72846451569883784093753515),(876,292766964819165209),(877,981902372550991895),(878,3350797),(881,111230030553349177867632670),(882,3514641),(883,3547409),(886,3186967),(887,123616982111678016830898210),(888,8670996659618042208395),(890,113812741693455),(891,3514649),(892,3547417),(893,711604479279235102),(894,3514653),(895,3383583),(896,1085496716772851885),(898,8043618171435868438560),(899,113810192195723),(900,6288294709540321106910483858055195),(901,3318049),(902,14499591230488700059682),(903,14647165183078376472610),(904,14794739135668052885538),(905,14499591248083033849922),(906,8855364999164310536224),(907,517946396499173398),(908,3186983),(911,3350823),(913,1933405),(914,932333094467477639),(915,72542633411212427745779734),(916,3481903),(918,3547439),(920,3186995),(921,282270278373146871828672757766),(922,117570471193471488694116358),(923,1085492868750647441),(924,132504104575136),(926,3547447),(927,11585037196439035723823),(928,3416379),(930,14698561693),(932,8670956117324985524369),(934,711649014735487006),(937,34759975013199154105229334),(938,3547457),(939,8633913992795529773222),(940,8855419042361449373723),(941,3187015),(942,117570471175457090184601610),(943,3318099),(944,14942313105852063088706),(945,15052993570294320398402),(946,126453636219014),(948,19109802602634626287982181321174958112),(949,13577794536283472535632),(951,262466865186225991416331493382),(952,1053929184693141537),(953,3481935),(954,3514703),(955,517946946456313882),(956,1080959577744744497),(958,4243233054552609906714),(960,1080944184179867760),(961,3383639),(962,15772115083),(963,70730056599773140342210616),(964,3514711),(966,3383643),(967,27506087995559712257204238),(968,932341891634372743),(969,3514715),(970,1053969871657287846),(971,1085487371528036553),(974,702641815480746012),(977,30239925518358),(978,1053922586415644778),(980,71032804635591001771557038),(985,16175161564),(986,1080943079768596527),(987,3481963),(989,16926990841650492131713038),(990,4243165518152532975645),(992,396364600662482975),(994,1761334),(995,96218677321870),(996,30790016974870),(998,1860050425496748082),(999,8634062628074900676755),(1000,3449203),(1003,1441187618913443872),(1005,4280059004648536932377),(1006,120960843210867),(1008,8117288054694513631372),(1009,11806208973589243494429),(1010,70728027219216661935603818),(1011,292764765259038737),(1012,62128581705807),(1013,1589833896957722674),(1014,990887036516016273),(1015,420),(1016,3357703786014794047517),(1017,120410281476150),(1018,4219253764885110406635521900691482),(1020,579422437386288076322892251251),(1023,70730683825120790760251596),(1033,58337017233056073467043871),(1056,16174653555),(1057,32989308600346),(1061,8855364982675931365464),(1071,12886147129),(1086,134703127896224),(1087,508955140767023136),(1089,80273610948662),(1091,837749804301860922),(1093,864771402066083904),(1095,927821796849270862),(1096,132506587627693),(1097,517946396431958042),(1099,981864992377716826),(1101,1053937981860438159),(1102,1630431714076123171),(1103,123616539322239865447612450),(1105,508942495712141344),(1107,72846488431781304051630112),(1110,134156526633137),(1111,15839207605),(1112,11142342363015744405542),(1113,8195009590264874506729783550083106),(1114,14697603155),(1115,12618090910408166268950),(1116,932333094467453073),(1117,130305953980587),(1118,1504264403250921486),(1124,846853145309220564801958363154),(1134,117660227149882),(1137,837768498281513018),(1147,12618608861198953406546),(1154,594245071879327059109264850984),(1159,927840490828922958),(1164,211686776753012753),(1167,1585393527033561120),(1172,981883686357368922),(1178,126455918198952),(1180,1053941280395296874),(1191,1080969473349263407),(1192,132504104468625),(1193,125359158403281),(1194,1058466322848489614),(1195,11142342353119804121105),(1196,15436283993),(1197,508942496047685664),(1198,131951596798041),(1199,284753715345052498618726211606),(1200,6420237140058287759494),(1201,1058459725644046478),(1203,1085494517749383337),(1204,3449209),(1205,1035911483017846807),(1206,1000285777286429109445917474850),(1207,481918149437308975),(1208,1585329197147226129),(1209,3383599),(1210,1657386792527921231),(1211,522465940655767584),(1212,1585315452715278367),(1213,1035947773545144347),(1214,2892063),(1215,2028404386284037923462673126735878),(1216,413),(1218,131957033337009),(1219,7785349176),(1220,284754017687192385712879280150),(1221,5906235424),(1222,131956831551569),(1223,1080950781651853342),(1224,9135121246392914320891094153031535434934031302662),(1225,122407096840672632358789126),(1226,6980042808),(1227,1058470171138973835),(1228,1058466873409683663),(1230,3547423),(1232,4219246330294658346999938901188744),(1234,11806425149669892284448),(1235,1080983767806247005),(1236,2028471242300489109506482273075206),(1237,32040224014487368405155874),(1238,1085497268072161425),(1240,62871263855890825760309384),(1241,1585329197147168785),(1242,932341891634348191),(1244,12618090908207934595091),(1245,11142315338119512449038),(1246,747772005199160331514836926478),(1247,2170465435547780508135207559380998),(1249,15200626067479390978080),(1251,1396151622304153638),(1253,14508844018487257410519054),(1254,1288059732078305294),(1256,2629947),(1257,132506923630800),(1258,132506923581642),(1259,869297544836251801),(1260,118208238706841),(1261,113811198836895),(1263,65289410679054060817121415),(1264,65289410557456870878118033),(1265,132506923434153),(1266,3514721),(1267,2892097),(1268,14942268070955837972498),(1269,414374598507970577),(1270,106113543675961),(1271,3394610785512663023642),(1274,206715971100697),(1275,120959232483488),(1277,14698537165),(1278,936862535503962271),(1280,15705235562),(1281,1085485721589465289),(1282,7084265876919165763648),(1283,3383607),(1284,120958292951208),(1285,3449175),(1286,26297162157915291007500302),(1288,2547999),(1289,106114617548960),(1290,708167596529302768272017711126),(1291,1026926830463213725),(1292,125359158419656),(1293,14362026038),(1294,1026926829926441120),(1295,8892357563211104788655),(1296,14315123807345938333762),(1297,96218006151307),(1298,229),(1299,87971601784979),(1300,1630361895221936170),(1301,1058442130840871051),(1302,11142315338119445266446),(1303,126454441639969),(1304,113811198828694),(1305,132504104665263),(1306,106114617385105),(1308,3416411),(1309,8043708243432174190624),(1310,968388282987126926),(1312,1035930179346112573),(1314,14764908653),(1315,986336702744494102),(1317,846816881224440323224990384150),(1318,1085497268004847784),(1319,1035930179481075739),(1320,17594266599438),(1321,132505715417264),(1322,8892371093803075444872),(1323,1058466322848080019),(1324,1040445877024571527),(1325,12416557208),(1326,11806208971939372072977),(1327,87421711753366),(1328,118208171581593),(1329,1053962723422486666),(1331,455612715245090992391564951686),(1332,986406529787314318),(1334,105563720646689),(1335,1080977173152145472),(1336,3039543),(1337,355810211233259542),(1338,122406174417886809864421391),(1339,1085494517279621265),(1341,1761394),(1342,8892393620048958431377),(1343,933974),(1344,12550873269),(1346,106114952986776),(1348,29922832695026112912244742),(1349,2028466291749516060052333485178886),(1350,1693416687716180024),(1351,6862832853051513225232),(1352,10671472663),(1353,3416435),(1355,117657945956491),(1356,106113543676046),(1357,87971601719435),(1358,129754922918058),(1359,114363102060679),(1360,8633913992245169733770),(1361,657603620183785518),(1362,117657945448502),(1363,1085492868750647503),(1365,932333094467453063),(1366,1058466322848465038),(1367,8892393606303452627088),(1368,1058470167984726155),(1369,1085496718115152076),(1370,11585073225236054728730),(1371,11806970155047147929632),(1372,1026941125658230984),(1373,15772377293),(1374,1058466322915647686),(1375,3416427),(1376,132506923581610),(1377,648548036309671951),(1378,986406529451417742),(1379,1802357),(1380,134156593750236),(1381,105563719933982),(1384,409860003831472142),(1387,1085481323139809415),(1388,12953321521),(1389,1085492868750573725),(1390,14698561741),(1391,6174736416),(1393,70730204160225930347012234),(1394,869295894897623185),(1395,1058470720626450610),(1397,106115221397657),(1398,12953321529),(1399,1085464273125572640),(1402,10551803340134145040406),(1403,129207784562893),(1404,788217356233130129),(1405,17594266632214),(1406,26296202859679909463449626),(1407,193519348686880),(1408,17044175241230),(1410,409860003831472150),(1411,1998941),(1412,10671538209),(1413,32438948806682),(1414,10671472673),(1415,47832447205401),(1416,1058466322915647623),(1417,193520221216800),(1418,106114684551225),(1419,1085481872358973600),(1420,193519885615136),(1421,87421443293329),(1422,1085481323206942862),(1423,102815008710798),(1424,13577312604387052888111),(1425,1085481872895901865),(1426,8080583679793862803478),(1427,94904624852840169098043423),(1428,12765561280205473407007),(1429,14765695187),(1430,16376496221),(1431,11437373169657520209951),(1432,8892389113700082729166),(1433,123615100291544634567647238),(1434,6174670880),(1435,50583642456090),(1436,117269494144196338226946082),(1437,10551893412126692425745),(1438,85766269509660),(1439,12550594707),(1442,11806208971389616259089),(1443,995415927058317345),(1444,968361891486376071),(1446,87971600719887),(1447,1085494517682217105),(1448,193140409413007300944476585990),(1449,14765744203),(1450,986403780001251361),(1451,87421711753363),(1452,15436791923),(1453,901329760518984575619112189995),(1454,122105197422654854925770786),(1457,62128313196592),(1458,125359158263965),(1459,175926223011865),(1460,13873626945170107465812),(1462,8412584594056007590023),(1463,13873572903074627518536),(1464,14463940771027371098184),(1465,96217938993287),(1466,1666456664415027250),(1467,16443408563),(1468,16617155297192223428673112734328700945),(1470,1085473625417654417),(1471,1085473625417687185),(1472,8080394567646874615947),(1473,869296444452053046),(1474,86865042743321),(1475,1504253408134668358),(1476,132506990739537),(1477,1049465718582927530),(1479,132506923507913),(1480,14161502355),(1484,1026942225773822109),(1486,10551929453568162258958),(1488,132506721845329),(1489,106115221422129),(1490,12550840467),(1491,12323415953557894586382),(1492,1040428282691068039),(1495,113810125070481),(1496,113810192195729),(1497,15772115119),(1499,8670987639222433071242),(1500,1441187617638187025),(1501,120410080764051),(1503,8892380109248801398926),(1504,114363102224523),(1506,129757137756339),(1507,129207382008015),(1508,121510666248348),(1510,123616834470152191827386402),(1511,93696068076206599713513494),(1512,3506207),(1513,136128400686889749762659555718424179056646),(1514,129207314800733),(1515,87421443268750),(1516,1026941125255561363),(1519,16175161437),(1520,16175038669),(1521,11806208971389213605905),(1522,1085463728604979342),(1523,96218407903247),(1525,8634058125027579117706),(1526,35738087718941),(1527,1585329197416046624),(1529,8670987648019868237962),(1530,15502876726),(1531,932341891634348177),(1532,106114214731921),(1533,106115020095641),(1534,106114483224721),(1535,13356040359),(1536,109411608748178),(1537,128108541042822),(1538,869282692704124950),(1539,72846377850444439491027112),(1542,8523422703179605336263),(1543,86871888756769),(1544,968388282986668167),(1545,1080994218401956011),(1548,12550668447),(1549,1950085030084952078),(1550,1080966170586767418),(1551,98416425255046),(1553,1026941125456904334),(1554,118208238706835),(1556,12550791307),(1557,8412526041763293757582),(1558,8043748777478558138458),(1560,11806208973588706598929),(1561,968361341193633816),(1562,247606446115881701997610811420),(1564,869290946961055897),(1565,111829918476942290041921591),(1566,63779392602162),(1567,26391433527334),(1568,11437499272096421175334),(1572,83016886444082),(1573,14698496157),(1576,1040445877024710791),(1577,1049465171377447046),(1578,1035947225669755014),(1579,927828394320977935),(1581,12617969311018801094687),(1582,106115020071065),(1583,7600896314770914394139),(1584,8855274911783164182555),(1585,63777580441625),(1587,7600923336362504347663),(1590,8412584591307564245134),(1591,106114617442449),(1592,788217906391621767),(1593,8412526042313250930856),(1595,810742502202261534),(1596,87421443252359),(1598,864790096045736000),(1599,7084337941660231131200),(1600,8043708259925788049435),(1601,50582836731921),(1602,65289410570967669760229511),(1603,282270278373169389826809610246),(1604,131955220938833),(1605,85772108242972),(1606,119856968712281),(1607,981886983817895994),(1608,131954281152569),(1609,132506923630768),(1610,27381350499),(1611,100953939941839588544659470),(1612,7084337941660231131169),(1613,118209245339783),(1617,134156526633132),(1620,3246987262537337356302),(1621,64986551913254707258335368),(1622,792729753027223687),(1623,6457072074813548388382),(1624,96768768532615),(1625,564565645203929936007949082760),(1626,933942),(1627,1058471271456170126),(1628,8892141388778314014750),(1629,8855364983772758269967),(1630,481935193277063182),(1631,321),(1632,16376537323),(1633,105563317542976),(1634,13355929156955920621615),(1636,35737819283481),(1638,14362542169),(1639,86871619870750),(1640,1053959970750283865),(1642,96768768434215),(1643,869294244489199649),(1644,8892199937224012447774),(1645,127004197142558),(1647,4746653365566915461945481910894726),(1648,109118173189531301818515528),(1649,1657386791521091632),(1651,131955220422710),(1652,869293696008462390),(1653,65288783476248604570755208),(1654,927828388281180175),(1655,12618469225971206258775),(1657,716156463526002742),(1658,1080992565980209324),(1660,132506923434160),(1662,70730646913613844503167147),(1663,864776894657339417),(1664,1085481323139948679),(1665,129756802220212),(1666,12953518113),(1667,12322906976431257542670),(1668,13355924648408021327914),(1669,130302598029450),(1671,16175038637),(1673,124806650757288),(1676,1085463728873414798),(1677,12618090910408098652182),(1678,85772107980828),(1679,14429700126),(1681,8855148803289835233310),(1682,1040437628540108969),(1683,11437499272096421175318),(1686,1026919682631098536),(1687,7969808679346279465096),(1688,8043618172539943247899),(1689,7637861857213501554830),(1690,113810125013131),(1692,1053944571010342955),(1694,5756041755717075517473),(1695,85772108693537),(1696,70729023428980979902242951),(1697,32342123373969347006685210),(1698,8855504605810728960144),(1699,1630433370859986986),(1700,1085495067438088337),(1701,11437373169657520111647),(1702,3367548648892260790728930442054176270729756678),(1704,106114684543121),(1705,10738720903),(1706,11806425149670160719904),(1708,1819518574713471015),(1709,968367938397724810),(1710,428),(1711,120407261946004),(1712,16376357021),(1713,91282533493061170858680334),(1715,1085496716772778129),(1716,481918149437284378),(1717,1085494517749522601),(1718,70730204155700334916419614),(1719,50180385215554181418736295569766285346),(1720,1324083581899038743),(1721,711652309847171095),(1722,114363102445583),(1724,10551893420373096783894),(1725,96218006151313),(1728,1012665177679282908346349535261),(1729,126038633780181514431455287),(1730,35738154893343),(1731,8043645190834743615543),(1732,981886976972283931),(1733,13577312604387119996975),(1734,79169199742992),(1735,1022573837773095336522956595222),(1736,11806564761258609205280),(1739,129207046324394),(1740,14429978688),(1741,1085473625216540847),(1744,106114483200145),(1745,1085496718383677640),(1746,14026473504),(1747,1049465168827113642),(1748,25233760344),(1749,104576326557677776622018591),(1751,62129386946608),(1752,8080633258976881090700),(1754,35738154827808),(1755,10884029392041627942946),(1756,35737819283488),(1757,990891434562527385),(1758,416),(1759,32989308665882),(1760,289708194589033360018655952924),(1761,1085481323140030609),(1762,62871780292669494613074056),(1763,8782530966338704681682979587874833),(1764,105563586428961),(1765,1693410640334954551),(1766,8154420235271450837128),(1768,720663361822531719),(1769,132506923598000),(1770,16616688715104353277841031299877453839),(1771,247607957531388113819781029905),(1772,113262583201849),(1773,810742502201499705),(1774,810742502202245148),(1775,15839486109),(1776,8855365002467409100888),(1777,111829881506892948957519927),(1778,1932092624492707862),(1779,105563720744993),(1780,981890282352779328),(1781,132505849626805),(1783,837755296490463263),(1784,11437733490063571353655),(1785,869295894494912657),(1786,134156526633141),(1787,8855491099955487432747),(1788,1080963428250927248),(1789,7600896314764337471503),(1790,1288061931101593622),(1791,1035941726299480203),(1793,105563317084191),(1795,12987435652987310800928),(1796,85772107784223),(1797,86871888822305),(1798,1085496718316282025),(1799,12987588805061992218656),(1800,62128313196576),(1801,106114483216529),(1802,837753103238774817),(1803,14362001441),(1804,810742502202146832),(1806,102264782659642),(1807,86871620321313),(1808,1080949682677350433),(1809,508950742720438304),(1810,833265447604560012),(1811,869295894763380881),(1812,71032730817082911062605962),(1813,708167595791243854139286085654),(1815,34155401386890355515187232),(1816,1000289707586574404256400736290),(1817,1080981568514555993),(1818,1080972771884908625),(1819,963872585039945786),(1820,87421711687819),(1822,72544293802859085679558800),(1823,720663361621205131),(1824,1080990364070191151),(1825,118210453299353),(1826,131955757547609),(1827,869290946692645017),(1828,8633913992243559088167),(1829,981871590654828571),(1830,1585329197147217937),(1832,105563720712225),(1834,864793393237540897),(1835,87421443268753),(1837,8412701704141678436551),(1838,105563317993505),(1839,55616380669045303061651592),(1841,68914675383286714017652873),(1842,707149264069992588),(1843,927847086958428193),(1844,126456723390497),(1845,7084261373319203307553),(1849,203417369329699),(1852,968380033428332691),(1854,8892357580805170086086),(1856,5756041752418271633441),(1857,125906967576609),(1858,8670996655768946147526),(1861,120960977658003),(1862,11437814574651831443511),(1864,8892357570357997478059),(1865,11437499275394888933414),(1866,968370137823649937),(1867,8855121781696299016225),(1871,113810125013127),(1872,118211392823431),(1873,8671010166567827783815),(1874,534854175943384603354314457224),(1875,1053947873034772511),(1876,981890277923102751),(1877,1053921484755968033),(1878,1053947876525031457),(1879,1053947876122378273),(1881,126453501403169),(1882,1080983771161509969),(1883,864774695634223126),(1885,132506923376816),(1886,1080977170870444062),(1888,11806425149670160793647),(1889,869290945954381857),(1890,106114617417873),(1891,1441235448004739104),(1892,8892199926227621052449),(1896,842269349062525062),(1897,481917599077490714),(1898,86865781112865),(1899,353),(1901,132506923614408),(1904,1035924683063902376),(1909,1585317101915709472),(1910,10551803340134145040398),(1915,50180385222982426264936842372453842978),(1916,87421711728785),(1918,589385676195812714046778662438842814054414),(1922,106113543643286),(1923,6174728272),(1924,14026506327),(1926,8117436675131887034520),(1930,864774697177841687),(1934,7932964730244871307328),(1935,517964540790104090),(1936,15827824379233628250182),(1937,12765664862997775466522),(1938,132503030800430),(1939,8855274888140710928435),(1940,11437499272096353927190),(1941,72846193157824270782791822),(1942,1012665177679242374300435759121),(1943,10551749296938616569873),(1945,1085496718115086536),(1946,371),(1949,4169365025010022219808),(1950,1932092074401251350),(1952,508942495779250208),(1953,199018785882147),(1954,1085497266461343889),(1960,65287897906425678936473735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c1da889f0995 0x1a0c34281750d36 0x23343868b7082eb 0x26043ec85471102) (w 0x1b1c1e942618c92 0xe3429f8261076a 0x10ac0ba89870712 0x12cc23a814d0bf6)) (q (w 0xd840ef897915be 0x23344c0874f0f3e 0x218c2a388c51102 0x1ce04d80731182) (w 0xe440d4852b0b55 0x200c53d83dd0d5e 0x7744618845104e 0x218c76a81d303b2))) (q (q (w 0x794422409b8396 0x6a64678b65029b 0x16242598f07072d 0x231c206803484c3) (w 0x157446882610fd2 0x230c401895111aa 0x7640f881ef10c6 0x209c0d485890396)) (q (w 0x384c5c183dc8353 0x9840f4880284c3 0x74c43181a90396 0x621b0c1eb1186) (w 0x23542648f070f8a 0x230c3138b830e72 0x72c0ee81f310c6 0xd8442281a90b12)))) (q (q (q (w 0x278408788828a57 0x38e4679453f9c7e 0x37444678b650a7e 0x37c0358cf28a7f) (w 0xb844dd40df8382 0x14f604c853c8ccf 0x10429f895301be 0x2e0a29fc8cf16ca)) (q (w 0x3b5446183dd1b42 0x211429588030a7e 0x6a60e581a906c2 0x26c3408a1b130d) (w 0x230c1ee83770d5e 0x26e0d481cb1daa 0x26404f87e11105 0x14f406f81c5019e))) (q (q (w 0x1fb46dd8566819f 0x26c01fc0cf007e 0x218a067c1a90396 0x7ac0e988c304c2) (w 0x33e0e580cf108a 0x37e067814d104d 0x33a20a6c48d0c8d 0x3263138d510192)) (q (w 0x6a406481f11185 0x2e1406f80cf104e 0x2e0a064c0cf104e 0x189c0f7882713ee) (w 0x32440181a90396 0x7cc461409b8136 0xd4406488030136 0x75a04dc0c91006))))) (q (q (q (q (w 0x153456f40c98d2a 0x25a42a686a4819f 0x1ab434080190fde 0x210453d40df8c86) (w 0x7cc47c40df81be 0x3c414083150cca 0x72c32187391082 0x7ac42340df81be)) (q (w 0x31c412d41a991b2 0x1e7c5898a7e84c3 0x210435885891302 0x2cd21a8c0df0c86) (w 0x1fc443243618966 0x6442388df11ba 0x352c6208864891b 0x8a41418ee08a57))) (q (q (w 0x14f61868dd28453 0x170a124c2490211 0x35c41b7453f8982 0x335c536466986e2) (w 0x151c08e85248d8f 0x32ac6758e5f1c2e 0x1040e588af0d22 0x35b42d88ea68d23)) (q (w 0xcfc33b47999cce 0x1aa43cc84e109d2 0xcdc2c486910c6e 0x1046598e170b3e) (w 0x72c5368e8316ca 0x198a19fc5a31ca2 0x68435c8169019a 0x18dc235879714aa)))) (q (q (q (w 0x1cdc2cf800b000e 0x104659810f0b42 0x3365b28dc30b46 0xc5422288af001d) (w 0x3344d68f450cba 0x1cdc5b281cb1b86 0x43c2d08a6d1d06 0x39a066c33f1ca2)) (q (w 0x2c8a0b4c31500e2 0x3340b4800f0636 0x39445b287370082 0x16840e58a6d1d06) (w 0xe441c9800e819b 0xcfe51283158886 0x254470f80770851 0x72c2d180cd01be))) (q (q (w 0x74c42940cd8016 0x1044d8442990e6 0x111618e873707fe 0x2fe414086371499) (w 0x42442385770cee 0x307c09d8103109a 0x11ae18e800b000e 0x213c23581110629)) (q (w 0x1e422285270b2e 0x1212235c00b0b12 0x74c2354485863a 0x303c24284291c16) (w 0x379c04d80df0396 0x182c649446b819a 0x262433b8cdb17f2 0x385c084848d0a9a)))))) (q (q (q (q (q (w 0x21bc08e8c1f0276 0x14742938597062a 0x382c22283f70222 0x121403c846b107e) (w 0xc7404d80df0852 0x2c0668de7181e 0x3362c481cb000e 0xc565b6803b02d9)) (q (w 0x11ae1c883930019 0xc543a6848d87b2 0x268218ac5230a52 0x1cdc1ff84450082) (w 0x10a40668e0b062a 0x72c6078485063a 0x1e7218acde701be 0xa4244452383a6))) (q (q (w 0x148c01d84451b9a 0xc54705848d00f2 0x10a418e848501be 0x3340e58de7181e) (w 0x460ee80108053 0x2418ac31907b1 0x68408a801116da 0x3340e5895100ee)) (q (w 0x10a606f80290b46 0x72c214846b07b9 0x72c764442981be 0x23e2214c429088b) (w 0x12160ef8a6d14ee 0x138c3b184550d85 0x1dd43c4817f0306 0x35746a18799096a)))) (q (q (q (w 0x385c7338f07089e 0x2e3c2b087971d4e 0x22242108e510a8e 0x11560ef88ed11ea) (w 0xc40a584111cd1 0x10464578657088e 0x45422a816d02ca 0xc3c18d825b18fa)) (q (w 0xcdc2c481df090a 0x1040b480cd0b3e 0x72c0148a6d1ca2 0x10a453683ff0e6e) (w 0x5a601485a30b42 0x1ec43ea868716dd 0x13a427187130ec2 0x399c6b687d9096a))) (q (q (w 0xd1c3cb89811e0e 0x21a443886491972 0x151c536842110de 0x39442b08e17171e) (w 0xffc2cf858914a6 0x5a401485a10b46 0x32bc7a880bc8853 0x3940cf806b0c76)) (q (w 0x104467540e781ce 0x10a40738cb91a5e 0x29b472887370082 0x5a41ff80cd0396) (w 0x39e01485a10b46 0x1d320cfcc5d19b1 0x67c24683d916da 0x5a4073844501be))))) (q (q (q (q (w 0x289401480cd0396 0x22b41af85aa8053 0x16840e583df07ba 0x391c63b40cd8052) (w 0x72c5098ec301cf 0x263c7838a7e82d3 0x2a141c98c771b42 0x72c066802507ba)) (q (w 0x21d2066c0290b12 0x1b1c0b4419f99b6 0x5a60e5886118de 0x7d2208caed1881) (w 0x1c2c4c9826f0102 0x21a42e787ab0c56 0x11242e6860f10ba 0x13a46f1851f0aea))) (q (q (w 0x219468f8e171e3e 0x21bc0c683c50b12 0x1e4c3c4805b0e5a 0x2063f787d11aba) (w 0x5a40408d1f0211 0x167c04d80cd033e 0x3362bf8b008103 0x9bc34a85d30c55)) (q (w 0x2c9c44984491072 0x20a419881851652 0x35743678793087e 0x16240ec883100b6) (w 0x3b0c12d809b0b3e 0x5a60d58e091ca2 0x20a42748185166d 0x385c08481d91062)))) (q (q (q (w 0x38242cf8e5102d2 0x1f220b4c5890356 0xddc41483310bde 0x14e450b86270136) (w 0x7d60e5881f106a 0x1f24292833111bd 0x189c292886e8853 0x26c092837702a2)) (q (w 0x11142a78428888b 0x7d4084809b024a 0x10a60b4859f1c2e 0x349c6c381510a49) (w 0x26c70b85370226 0x5a42cf81f51caa 0x46c72841138852 0x222a089c1130852))) (q (q (w 0x1a5c6128e391692 0x44c0e58e510a72 0x2d2434a87648237 0x6820a8ce791c72) (w 0x2a1452d835d00ee 0x44c0a886270b46 0x389412041518396 0x189c0a881c500ba)) (q (w 0x20408981cb1cf2 0x7c408d411382d2 0x33fa089c1130a72 0x44c08dc53903e2) (w 0x26c0e58c0482a3 0x42409288470662 0x72c61241699c2e 0x7d454d879c83eb))))))) (q (q (q (q (q (q (w 0x5a40f281cb1692 0x44c705809b03ca 0x174c5f9416982a2 0x3334266884a83eb) (w 0x25441bb87c9023a 0x424414833107ba 0x16240e5816905ae 0x5440898e0b0136)) (q (w 0x2012089c1131a7e 0xb2a0a8c84703d2 0x1d7435f823705d6 0xa9416441698362) (w 0x6c61cf834f0786 0x9062e78d590cdd 0x6c41d1896f04e2 0x8e436087ab0e96))) (q (q (w 0xdd40c081af02fa 0x1cb419880cd0f92 0x1f4402d86cf0e7a 0x173c33741b18fde) (w 0x1b040b487ab06aa 0x1ddc449827104ee 0x4b409381ad1da6 0x1fbc39687d10362)) (q (w 0x23e20b4c33100b6 0x18a43ca41ad8502 0x126c137862d0892 0x1dd42fd82c90ca6) (w 0x35746d7872d0f86 0x1ec47c805b1302 0x19244a7802b005a 0x201c25f8c7f1156)))) (q (q (q (w 0x23ea015ca05013e 0x126c31686130c52 0x1f0c3ba82c90ca6 0x16c4c08d5d0e5a) (w 0x12fc4558649129e 0x18c0308099100e 0x281463f802b1116 0x26c6d2402b80f6)) (q (w 0x13a4203402d8a8e 0x231c3ff80190363 0x38443f9435d8ad6 0x1fe2214c5470136) (w 0x232c24884290d2a 0x151c04d8adf0b12 0x14246708b6e8853 0x1d6c1ae44458a26))) (q (q (w 0x6422284991442 0x25a450584750d2a 0x2b7c3f7898b005a 0x231446685471566) (w 0x91c0c688cf0136 0x146c465435d8c92 0x132440185650406 0x26c46a82471316)) (q (w 0x1d6c0d844458a8e 0x233400c84450582 0x1fbc5058adf118a 0x151c04d898b098a) (w 0x232a222c69511aa 0x642b385a91bd6 0x21044018695169e 0xd7421084c70846))))) (q (q (q (q (w 0x1fbc4c584451416 0xd7604d8547118e 0x233c2b58ab30852 0x11162c487dc8853) (w 0x9d419a81870751 0x1d843768223026a 0x8c21188d30582 0x235429285a91566)) (q (w 0xe242af85af0032 0x233442f838f071a 0x262c46788c51102 0x1fbc505858d0b16) (w 0x26043a78dbd0e82 0x2b7c22288c10356 0x230c465809b0a8e 0x261c21581748047))) (q (q (w 0x23344618023132a 0x16344c588c51102 0x151c56f84451182 0x462011c8cb0136) (w 0x1624123802303f6 0x8e04d854715be 0x23544638ab3084d 0x159440184c9097a)) (q (w 0x233c08c8205040e 0x1624016898b048e 0xb604d854715be 0x370208cc5910a5d) (w 0x954152842b02ea 0x3b1c5b38995130e 0x642af882710be 0x218c01688c30232)))) (q (q (q (w 0x1634505874f0046 0x2b7c3f789811316 0x220446685471196 0x634467809b118a) (w 0xd744684023848e 0x10a4468402d8922 0xb44638e1111aa 0x8e011809b0a8e)) (q (w 0x168c101803f00e5 0xb60118569048e 0x200c2648be111a9 0x26c2a3898b005a) (w 0x8e01182470b46 0x16c2016c1891125 0x26c23e403f89d2 0x4660898ade80e7))) (q (q (w 0x11620bace811115 0x1f2429b8f151e82 0xebc16a8b1e8407 0x86e1228c290436) (w 0x181212ac2d1075d 0x225a16acca30be2 0x16243d2888f007e 0xfe1d6841d0676)) (q (w 0x18b425986611911 0xb5219ac659197a 0x16dc49482d582c2 0xb5449c435d816e) (w 0x243a1c7c0b70b6e 0xd741c7833505aa 0x95416c826f007e 0x2dc052807b0b6e)))))) (q (q (q (q (q (w 0x95600c8c290162 0x9545318b910949 0x187a12acc29016e 0x36216aca251e56) (w 0xd6c01f86ad0062 0x72458f83ad0cea 0x30a416a8cf50b6e 0x2ecc12a82dd05be)) (q (w 0x1832018c0190436 0x10642fc865b04ce 0x36e4108403f98a2 0x276c0e582dd05c2) (w 0x100421a844a81b3 0x72408e80d915c6 0xc401f8ed117ae 0x16dc12a82df05ba))) (q (q (w 0x30a4017821b1766 0xc6084825b0032 0xf3a01fc4e91879 0x96a06cc05b0eaa) (w 0x279c589421b93b6 0x153443f42558fae 0x67459a42678702 0x153421a853485ab)) (q (w 0x194a19ac86d05bf 0x17c0d1435d8966 0x68e79e8d5c80bf 0xb7a1c7c77907a5) (w 0xb7e00c84e1023a 0xf3e0e581a5181d 0x1d3216fc54105bd 0x76441440118022)))) (q (q (q (w 0x77448c441d90ca 0x17c6f34427902a 0x2b2c7a0405f8396 0x10f2214c87910ce) (w 0x200c46588450b1e 0x163c645443591aa 0x7dc5114445991a 0x109e2138874888f)) (q (w 0x2a62225c695023a 0x8140d04455815a 0x56c512855f00de 0x1be00281470296) (w 0x140a3815d15d5 0x5b4036846a82b7 0x140a3820502b6 0x109a036ca2500de))) (q (q (w 0xbfc713825b0d2a 0x96a037c20507b2 0x345fc83050896 0x52c08e83d900de) (w 0x1b408a8159040a 0x1b65128005028e 0x1be4a182bf12ad 0x31ca0a3c3930629)) (q (w 0x306a0acca251872 0xffa0adc05b0b32 0x28942af415d944a 0xffe5128a18862b) (w 0x32007ca25001d 0x2894004400d944a 0x109e5128ab28013 0x2d92225ca251731))))) (q (q (q (q (w 0x2894611447d944a 0x122651284f8890b 0x3032246ca251571 0x289455344a5944a) (w 0x131e5128c6c897f 0x34b227cca2514f9 0x289473e4509944a 0x148e5128e848a37)) (q (w 0x1912294ca251cb5 0x28947484547944a 0x15a65128c2a8abf 0x2f622bbca251e65) (w 0x289423c457f944a 0x110e512844288f3 0x1372267ca25099d 0x289437844dd944a))) (q (q (w 0x16665128ada8b2f 0x106a2d0ca25143d 0x289465b441b944a 0x16be5128da28b47) (w 0x28722d8ca250f51 0x28946e945f1944a 0x182e5128e628c0b 0x11aa29eca250a79)) (q (w 0xee4116446b944a 0x5e40bb896f0d6e 0x8dc11c877d0662 0xb6c509829a845b) (w 0x183618683de8773 0x11d40a98bd302a9 0x12762b1849c8c27 0x207c0eb8d1b033d)))) (q (q (q (w 0x263a2b1cd5d0f12 0x15342e485c517be 0x21b40eb87528c3f 0x263c23f4629903e) (w 0x158c436462b90da 0x30e462e80e68ac7 0x64c03440e7840a 0x1b9436680c5036e)) (q (w 0x1d8c36e8d5d00d3 0x194c2ef86310c5e 0x64e17884310a1a 0x8407786d304a1) (w 0x6e40db80c70426 0x267437381d50596 0x171c0c987cb0e5a 0x64e76b82f112e2))) (q (q (w 0x13c39586e50189 0xbc413d89cb12ae 0x1a436a8038809f 0x19541568259029e) (w 0x6e44b885c70ca6 0x27943e180c5018e 0x1cac4b986e50d9a 0x1b54034403985e2)) (q (w 0x25c42e3814f04a2 0x31c36689e50372 0x255c1398d5d0dca 0x41f680390596) (w 0x13c178819307de 0x1534299400180f6 0x35743c486951202 0x56201cc3e907ca)))))))) (q (q (q (q (q (q (q (w 0x13e186825718ba 0x1812034c44b0349 0x3161c083d505c2 0x1d541c081f307a9) (w 0x15ec2d840c780b6 0x5664aa848c829f 0x240a0c9cf350ce5 0x2f9c0dc40398072)) (q (w 0x7563aa899d07aa 0x9460458183036d 0x1a9c352868506c5 0x51404f81c884af) (w 0xab622f8a6884b3 0xbc60ae84f70919 0x4662c48ccf0231 0xdd46a58051190d))) (q (q (w 0x267439e85f3173a 0x80c46a43e58072 0x31c40c42039e82 0xb52063c8fd11aa) (w 0x163c16ac0390796 0xfa617a82f9186a 0x100420a87c10031 0xbbc174863487db)) (q (w 0xd2c36243ef8552 0x1f240cd838b05c6 0x7c41bf8cc905ca 0x78c3f144158072) (w 0x7b60f68a5c83c7 0x1d3c6aa8c910335 0x37647a044319302 0x228c468448d922a)))) (q (q (q (w 0x24c04686b68c6b 0x18d44a140938072 0x19160fc81c68c6b 0x1b3446a8b9d072d) (w 0xd2c35f46559aba 0x2241b9836f0eba 0xb8c17486550586 0x1fbc2188db90d92)) (q (w 0x324446a88a11276 0x195601c8943078a 0x132c04782c307c9 0xf960988a5100b6) (w 0x12ae2bc84b30955 0x195e1a58355007d 0x1440bf801f16a1 0x294457d81a30a96))) (q (q (w 0x152e01c84e90a4a 0x422023c4e1008d 0x2cc43d9465994f6 0x19de2a785c88cbb) (w 0x12dc128875d0581 0x35744c58adf0d9a 0x15c42dc44b78072 0x1a466ae87751906)) (q (w 0x1a5e1b88a110369 0x21e2354c5891625 0x66a35cc85903a6 0x3bb2369c8fd0d26) (w 0xcb414f82531baa 0x210c36985190d9a 0x22846ae8afb1b7e 0x216447488791276))))) (q (q (q (q (w 0xe447e81d10d26 0x94e27f874483a3 0x1ae457a897d1625 0x16042c4825310b2) (w 0x21e409888e909fe 0x1a4a129ca7b1246 0x235447e82550e8a 0xa7e2c480ce84ab)) (q (w 0x29ec49184ff0b02 0x289c3a28e20865b 0xcb40e5825309fe 0x2b9c33e425391aa) (w 0x161c12980070b5a 0x1752196c00b09fe 0x16b433e832d0502 0x13fc005800704a6))) (q (q (w 0xa1424b898a84a7 0x1ec0338914865b 0x125e0e581c91912 0x31842c0858913d5) (w 0x206448a849710f2 0x125e0038a670e8a 0x1624221820904a9 0x1d1456e85810d72)) (q (w 0x307c07e849715f2 0x8ac08280070016 0x956129834306ae 0x72c35c860b02c5) (w 0x3f443c81311af2 0x2c6c003800b183e 0x2454003800b183e 0x253c618885882c7)))) (q (q (q (w 0x21e478281f711fa 0x169453381cb173a 0x1d3c36681631032 0x95412d89811aba) (w 0x23541a1822b06ae 0x1c0058c1f01fa 0x3f6491825311d2 0x235441d8327161d)) (q (w 0x206207ec92301fa 0xf6c1858e33090e 0x1a544a141639076 0xd0a07ec0fd04ab) (w 0x41407e85cb1bea 0x178c35640fd84a6 0x4142e580fd15ba 0xebc45d86ac892f))) (q (q (w 0x3f408284970b0e 0x16960988a508a33 0x38ca2eac8791976 0x378418881c303fa) (w 0x1c60f825b0baa 0x298c46a85810b12 0x7ac49181050016 0x4245d9885911fa)) (q (w 0x316a188ca630e8a 0x175649184e11c8a 0x125c19d85270b55 0x16ae25985c6892f) (w 0x160424bc4970759 0x21622f1c2531722 0x25bc2cf86a9031e 0xcc42e589470efa)))))) (q (q (q (q (q (w 0x16ac58480b88c17 0x1c2068abd09a6 0x40c2c483ff0016 0x21622d5c57d090a) (w 0x1ca4516822d0b3e 0x1ec2d589470d6a 0x24ec450857d090a 0xe412d825311d2)) (q (w 0x178c30588e88cfb 0x248c12d89e511aa 0x7422f1c2530d2a 0x178c2c041d198c2) (w 0x1aac30c45e39aba 0x30f42c186810892 0x1edc2f184e10cfa 0x37dc4c086b50f3e))) (q (q (w 0x94c4748331128e 0x17343f545e384b6 0x172c71484e10b56 0xcc400585e3178e) (w 0x12122d5c25311d2 0x39142e4457d8afa 0x1e0c259879f079e 0x106c20685d5095e)) (q (w 0x115c0ae88d51286 0x21e407f84fb09fa 0x1ec2be81031462 0x178e03d857d0b06) (w 0x1e2c4ce83cf1739 0x13ec4a1841b0baa 0x21e427e892301fe 0x15f42f181031462)))) (q (q (q (w 0x774528457d91aa 0x15f405488190bc6 0x28c443c88d50262 0x15f627e89230206) (w 0x16ae46a85ab1285 0x1d142becb910afa 0x2a8411a87a28bab 0x2c51880b7023a)) (q (w 0xcc42d5857d0b96 0xd0a2f1c25311d2 0x3f612980fd06b6 0x1b34137848f1dd9) (w 0x16021a1cd5d1616 0x17cc37f879f0d52 0xcc41a186951246 0x1ae4630885911d2))) (q (q (w 0x1c2f188790baa 0x23542d582530afa 0x160424b82528687 0x2dda1a1c57d0686) (w 0x14641888e8b0a4e 0xeb40058343020a 0x273207ec0fd0623 0x76446a80fb065a)) (q (w 0x245441d8e330246 0x8ea07dc92310f2 0x60404886c10e3a 0xe45398afb14a2) (w 0x77c57588fc8247 0xdd442c824f0246 0x1b3436483771bfa 0x3a46ae87ef0f92))))) (q (q (q (q (w 0xd0c07d89151142 0x94c18888e90662 0x235443c89230262 0x4841c287c881f7) (w 0x235419888791076 0x206451a825a8247 0x31840e88b3b0972 0x48c083810f0d72)) (q (w 0x24540748d5d0d9a 0x94c18888e90686 0x3ec27e80fd10f2 0x43c0fb8d5e81d3) (w 0x4e478283110da6 0x3c145848c9101d2 0x121a07dc0e90272 0x24540fc881912ba))) (q (q (w 0xddc0b140fd9076 0x309408e87c90e4e 0x245407e81078386 0x235419880fb0686) (w 0x3a4129831111d2 0xd0c08389148247 0x23a446a833101f6 0x41e07482530622)) (q (w 0x235407d83851075 0x322427e806682c7 0x1164548892300f6 0xd0c48a81631a4e) (w 0xc443f786c911d2 0x3a446a80fb04a6 0x80408e872680cf 0x23a40838067093e)))) (q (q (q (w 0x3a407d82530622 0x7846bd881880cf 0x48c42c80670396 0x19e07d883b01d2) (w 0x23f44a7837f0995 0x2a440b187c8820f 0xd0c00580070176 0x23a446a833101d2)) (q (w 0x19e03382530622 0x8046128b0f1245 0xcc407d883b01d2 0x94c18888e911aa) (w 0x3f4612406780ce 0x11640f1892310b2 0x19c47e872706fe 0x1d3c07d883b11aa))) (q (q (w 0xc4447483431302 0x22e2033c0e904a6 0xefc5bc40e983fa 0x2f8c2e285c706f2) (w 0x1d3c3cf8a5d071e 0x206412d893b1142 0x21644d389810072 0x3a451381cb03ee)) (q (w 0x4e478288fd00ce 0x2f5a07dc92311aa 0x2c00381fd0176 0x3ee09c80fb0386) (w 0x7dc64489a71669 0x28c457c81c30396 0x95409c806701f6 0x269c71085c481f7))))))) (q (q (q (q (q (q (w 0x48e0fc8d7a81fb 0x14c20b1c37f03d9 0x78403389231c66 0x216407d883b1032) (w 0x7862708b7483a3 0x78a0f6ca3104b5 0x74414041e386fe 0x78c47e8943099a)) (q (w 0x9544c0874f10b2 0x74607d883b11aa 0x70c0e581fb020d 0x744518825b175e) (w 0x74607d883b11aa 0xf5412d82e11369 0x2ebc40c8e9702c6 0x78c1b98859046a))) (q (q (w 0x250a0b1c83b06fe 0x1cf446a8d270502 0x58c47e89ed00b6 0x26043a7805b0e7a) (w 0x3ec0e8811d11aa 0x58c71980fc82c7 0x50c4c0879f01f6 0xa020b1c06703a2)) (q (w 0x1e247198943116e 0x24bc49184591aba 0x74607d8c2500ce 0x2f8c1c38f2d05c9) (w 0x7ec40c88fd1992 0x1d3c0e881cb03f2 0x20ec49d88a11302 0x2454033892f01f6)))) (q (q (q (w 0x74646a803902c6 0x7444d3895d1095 0x58e07d806702c6 0x12d41de83bf1209) (w 0xe2c36c85570ab6 0x269c47e884b166a 0x2ec77c820110b2 0x20ec0058007122a)) (q (w 0x50c0e4806701f6 0x30940e5826b04b6 0x3f20e8c16311d2 0x29c0838e7912ba) (w 0x20ec4c0879f03a2 0x50c0e4806701f6 0x30940e5826b04b6 0x41e46a816311d2))) (q (q (w 0x38cc22c85250681 0x19c49781071246 0x3ee0b188e901f6 0x23a43ac83310d2d) (w 0x113c5ad8d08820f 0x74601c89be82c7 0xa0f1c0390d79 0xe436040038072)) (q (w 0x95601c86c284a7 0xfca172c0390931 0xe43b043118072 0xd0e01c8a208683) (w 0x1c4a1bcc0390ec5 0xe435b437f8072 0xe2e01c86ba870f 0x2cca1c7c0390ed1))))) (q (q (q (q (w 0xe46a643bf8072 0x116601c8a7487e7 0x25fa247c0390eb9 0xe439a44978072) (w 0x127e01c86328933 0x1cca28cc0390b25 0xe44c945278072 0x145601c85148a63)) (q (w 0x3aa2abc0391df9 0xe44c840eb8072 0x15f601c861c8ab7 0x6722c9c0390c0d) (w 0xe40cc419d8072 0x16ae01c8dd68333 0xf8a2e3c0391b8d 0xe416043e38072))) (q (q (w 0x164601c85908583 0x8b20b4c03902d1 0xe4309422d8072 0x17560d58d308073) (w 0x1d5a036c00b00d9 0x74c2c945e39a82 0xc613580308b27 0x17b21cfc39f0591)) (q (w 0x12122f6c07b013a 0x2be057848588c2 0x17404e839d181d 0x1760e58485015a) (w 0x160c2c483610951 0x13dc294805d08c2 0x348c037881486c3 0x1be056809d0bda)))) (q (q (q (w 0xd8623083610b0d 0x235446984c90001 0x314c33140019006 0xb8403784bf0a36) (w 0x1402d872d1ac6 0x121403d80af04b6 0x161c2c1851d06c2 0x2c33f828108c2)) (q (w 0x2c92037c46106c2 0x10ec75281d70a9a 0x6402e84a518aa 0x121405680050296) (w 0x161c28e83610016 0x11842c1859f07fe 0x403d85a489ef 0x13dc28d828110ea))) (q (q (w 0x96c2cf8109041e 0x1214056809d015e 0x2c33f801900ba 0x161c2c1851d06c2) (w 0x165a000c06f08c2 0x19fc2c380010b7a 0x623083610016 0xd0a02ec33306e9)) (q (w 0x2a34199806f870e 0x1a440ed409d86e2 0x35743358de4815f 0xe140928c630f92) (w 0x108c23a89a883b7 0xe045e786a486c3 0xe8c02b83a488c3 0x36fc1b38afa80af)))))) (q (q (q (q (q (w 0xe9657e843686cf 0x10b400a858d01d5 0x5540a985c50b92 0x14439d86f713ca) (w 0x7643dd83710d2e 0x60c01c40eb8242 0x27342e285c9002a 0x1b344f28155036a)) (q (w 0x5609081d90dee 0x60c2c6866b13dd 0x1cc41c383110672 0x145c08686e90dd6) (w 0x54c219801701da 0x5e1a681d902aa 0x1634215809d0a4d 0x17142e48183003a))) (q (q (w 0x1bfc3d381b5139a 0xd3400b86f30df2 0x1cec4fa86a706e6 0x48407580150fbe) (w 0x20da00ac55d03b2 0x20b200bc81503de 0xe1c35f4039870a 0x14e40e583de813b)) (q (w 0x3b609c864481d7 0x43646c81df10c9 0x1b3c69383c90745 0xcc43f7805b0d92) (w 0x5562b981a282a7 0x31da0c1cf2711a9 0x1f5a0d1c26306be 0xdba0dacab513a2)))) (q (q (q (w 0xf6c16c8377046a 0x1cec3a183a904de 0x1f6c41442d98662 0x11f411843119c3a) (w 0x126c2378b348463 0xce66ae8775096a 0x236218dc31b12cd 0x2b7a1a6c8f3030a)) (q (w 0xd0a1afc3430aaa 0x94424784b70aaa 0x16a1b7cd5d0d9a 0x158423e43c98a2a) (w 0xc0417f8a6c885b 0x303c40980e68603 0x391c1ef830b0602 0x37bc43243018396))) (q (q (w 0x44c5638c628867 0x2a1224dc09b090b 0x72c04084b58d16 0x764667849b1c16) (w 0x44e0898f0c8937 0x29ec24d84f78396 0x126c64584848937 0x121604d81e514f6)) (q (w 0x126e1c2871714f5 0x301228bcae504b5 0xb845b1451b8662 0x26c1e281688a3b) (w 0x96c18580ea82d3 0x387c410883302d2 0x207c53d8e0b031a 0x181441c40eb890a))))) (q (q (q (q (w 0xc74761825b0efa 0x387c0c280eb1076 0x20c453d809b103e 0x1072075c4850642) (w 0x34fa075c0eb087e 0x3ac24284f705ae 0x178435f40eb94f6 0x9c413b866f070e)) (q (w 0x2a240b4c2150662 0x3346fd8b0085af 0x36845fc89348643 0x10fe075869518ba) (w 0x2ff46ee81d318ed 0x3ac0e5843f17f2 0x10fc1c88d04887f 0x26ac337443f81d6))) (q (q (w 0x317407544858b6a 0x4227bc43f181e 0x303c075813b00da 0x10fc1e7406d887e) (w 0x15840a08c848277 0x441eb846a8283 0x10ec2a284fd07be 0x504036844302ca)) (q (w 0x72c225859d0ac2 0x4ec21f8c0f01d6 0x140c15c833e879f 0x15140d08a7b1a06) (w 0xfd41fb85610876 0x303c07581cb08fa 0xf3c09d84f7087e 0x10b40b241a180da)))) (q (q (q (w 0x3ac0e5806d0342 0x1b609d843f181e 0x4ec036814108f9 0x10fc60780eb0396) (w 0x33640ee8e1880db 0x4209dc3190626 0xe4c004c009001a 0x4ec0e580df07b2)) (q (w 0x3ac036810f09ee 0x340a008c43f181e 0xe4c18083df1a8a 0xf7408b84f70022) (w 0x1b40e5843f181e 0x460758e4301d6 0x27c0088a611b91 0x27e75988f880db))) (q (q (w 0x5140e5806d038d 0x72c5a48e5c80db 0x96a036c06d0022 0x1a5473440df9542) (w 0x1b603680eb8022 0x4ee00884fd16a9 0x5060088c4b1bcd 0x374131854102d5)) (q (w 0xc540ae800d0082 0x160408a81170fda 0x1ac02f806308ba 0x72c09d8e6b0b3e) (w 0x29b46f38e5100da 0x297a020c1410022 0x222c0f885391866 0x72c612806d0022))))))))) (q (q (q (q (q (q (q (q (w 0x4fc5c0405f8082 0x2a6c72e406b8396 0x4402f806b0396 0x2640ba405f8082) (w 0x46c6e4813f0382 0x3094036801100be 0x2c22020c0410396 0x4408d805f827e)) (q (w 0x30b41448f1c80d7 0x2fca036c011027e 0x1b206ec221043a 0x1ac0208b091c72) (w 0x4402f8e5c8083 0x96a008c0eb0082 0x30941d84041861e 0x38e477c814503f2))) (q (q (w 0x221c24d888280bf 0x2d246128c33023a 0x7e40e18e3903f2 0xbbc1e4405f80be) (w 0x70c09c87e480d7 0x3aac0f5885718f2 0x72c47d8ead1d5e 0x1c462e893880db)) (q (w 0x3992038c06d17f2 0x2fe47138939022a 0x24e2038c07100da 0x2fe403883911b42) (w 0x76c3c3407180da 0x4941bb87c9064e 0x147c270862711a6 0x76443b8d5d0f12)))) (q (q (q (w 0x385c038883919a2 0x1c6008806d11a6 0x205c0ee862710ed 0x1aca075c06d00e2) (w 0x170c2c48a131c7a 0x1ce434089470992 0xe4449c854d0d4a 0x1f6407583770726)) (q (w 0x35744c0883913ca 0x72c038881703de 0x1c6008806d1c2e 0x2ff42358df31271) (w 0x79441c80eb97f6 0x72c03681e9102e 0x1e92036c07110ae 0x31e40368117944e))) (q (q (w 0x7a440b81e51072 0x1c442b81cb0ee2 0x45c0ff80ea80db 0x24e2038c1ff18f2) (w 0x7fc0a38bfb06a2 0x1b44c584c9128e 0x2482038c071102e 0x3ae4a086950a9a)) (q (w 0x3bac1b7407180e2 0x26043cf8b05022f 0x50650081088277 0x1b40a08b0511cd) (w 0x234c50089210262 0x506496807110ee 0x234c098806d148d 0x24840a0807110ee))))) (q (q (q (q (w 0xefa038c0eb1402 0x39241ba41418122 0x16c528873d00f6 0x404603829682cb) (w 0xe1457741019b4e 0x234c03685a682d7 0x3e2038c0711072 0xd043d6858d0b9e)) (q (w 0x3e611186c50ebe 0x96a0bac17f15f5 0xcb452841a18506 0x76625988a68383) (w 0x12fa0f7c3b51ded 0x2ecc12d42638d1e 0x282c23085348507 0x3c82144c9690d92))) (q (q (w 0xd8214bcbd10b22 0x2b7c4c5890d111a 0x2944028801f0382 0x35743c4853515f6) (w 0x1d6c160401f850a 0x1e242d484230362 0x7066ae8adf1316 0xe2c04581811601)) (q (w 0xdd41c1823b0e36 0x16c39e83311a4e 0x282c1448a4a8117 0xc060988f288573) (w 0x219c565887f10f1 0xc56098895e8627 0x15f4094812f04a9 0xc660e0854b08da)))) (q (q (q (w 0x250a114c3030451 0x3562181c9111c22 0x13144c5432d8682 0x85410982cc86c3) (w 0xc642418ad08723 0x35743c988c11b12 0x13a46de8a931ce6 0xc64098854a8633)) (q (w 0x36f4549866d1ce6 0x1ca18cc01909d2 0x237438a43c99436 0x260078008879f) (w 0x247a0dfc5f3037d 0x4c465a43d7931a 0xfde2a6801e87eb 0x2b2c216c54d04c9))) (q (q (w 0x110e6db8668887f 0x230442285931195 0x15e222ec8cd1102 0xc7a230cb35092a) (w 0x330427c85e50456 0x11ae31b88410c0a 0x29442aa809100dd 0x2bfc170836f15de)) (q (w 0x2384442861b0996 0x6140bf8d891dd6 0x1b3412889e5069a 0x3c7c21b406f9aba) (w 0x5fe31b86b10b12 0x23844608aff06dd 0xdbe6ae89e51dd6 0x1ee42ed8163126d)))))) (q (q (q (q (q (w 0x5fc0df843682c7 0x36f451c849100de 0x1b6a037cd5d0d9a 0x232c1c087170d2a) (w 0x1be03788df11e6 0x61406b817f1d59 0x385c19b810d09d2 0x36f451c806f0022)) (q (w 0xe1a037c2810356 0x234c1a1844f02de 0x35743668251119a 0x4ec247816281af) (w 0x11842c58aff01ae 0x94444e89e51dd6 0x1b340db809115f6 0x29ec01b40d79aba))) (q (q (w 0x52a0bfc13102c7 0x5b40b3803b0206 0x52e34a83188207 0x9f42ad416d80de) (w 0x310409683b5049a 0x2b440da8db91126 0x244c4638dd9160a 0x243444688db1902)) (q (w 0x16c39e81ab11de 0x282c67784a8836b 0x32a438184490966 0x13a40c285b30f1e) (w 0x1d4446e8288837f 0x236446080c50262 0x1fd42574461806e 0x2ee41da896c8907)))) (q (q (q (w 0x1d541c3825305e6 0x2c6440187a700fa 0x1ec24184b309aa 0x2204094812f037e) (w 0x153418a895f119a 0x259a0dfc4e9030a 0x5b414042f38612 0x2c64215825682db)) (q (w 0xe0444a854d1b96 0x1f5c1ea83b5062b 0x281c4f2874f0fb2 0x1a5401b8b2f0e76) (w 0xcc447983810c92 0xa040b688df1196 0x120e0d58e6682db 0xa43458d0f18f9))) (q (q (w 0x77c0b64495969e 0x1ec2008a0c8937 0x3c8c22484ad0952 0x126c1a688d9054e) (w 0x120c26a8ea909d2 0x4c40d58a6d00de 0x5b40088e170136 0xa9c24d8494854f)) (q (w 0x1bc0b68a6d0906 0xcac1f4406f8356 0x36e41b7819b0f92 0x230430d88e90aaa) (w 0x2384442871511b6 0xa9e24786be82db 0x4ee09d8559096d 0x228449d8c91020e))))) (q (q (q (q (w 0x10da083c06f11aa 0xfa625d834d88fe 0x99c21b4107820e 0x125648a88c70907) (w 0x41e037816d020e 0x5b649784831195 0x270a083c06f020e 0x2372241c2fb0992)) (q (w 0x153421b449b8d2a 0x132630d887e896f 0x41c0a5c4910295 0x13de24d84c8820f) (w 0x77c037810702d9 0x2c1409d88c280df 0x23cc47a888911de 0x52c479410791b2))) (q (q (w 0x15342924107820e 0x26c09880111c2e 0x23cc08380111c2e 0x162c1a0406f80de) (w 0x1bc14041078446 0x17742ef865080df 0x52e50d887e8277 0x10da0b6c4f711d1)) (q (w 0xffc3d944f78262 0x19945ef8c8289f3 0xb84281c4cb1bb2 0x1bc2cd8637155e) (w 0x9fc12987208a4f 0x22cc538866884ff 0x26b427c45298e3a 0x1bc29cc63709f3)))) (q (q (q (w 0x3cc4f445278a4e 0xd2c33883710a52 0x127c4ba869901f2 0x1cf454982f505f2) (w 0x66c2ac85550f86 0x36f459a847f1b72 0x228c264898100b6 0x230425d888511c2)) (q (w 0x183c037856b0c36 0x3ce29388e911b6 0xefc3d685cf0325 0x119427087810026) (w 0x6ac63087450b3e 0xe9403388a10c1e 0x1bc0c188d51922 0xe84440870c8027))) (q (q (w 0x2e1c04884090ece 0xf441d982e50672 0x177434f86990336 0xbd417c849f12ea) (w 0x16243a787c30eea 0x11fc2ac85551e76 0x384459a89811aba 0x183c2b580130976)) (q (w 0x1254079852700de 0xbe422140138a4e 0xa02033c3b50766 0xffc5e340138026) (w 0x34622f80d101e7 0x255207cc1310511 0x211477683ff00f6 0x267407c88c10b3e))))))) (q (q (q (q (q (q (w 0x153458987a70f42 0x2f1c2c48695006e 0x4e140806f0026 0xdc2a68131003d) (w 0x4c00fc8c30d2a 0x15340988b248327 0x4c4618695006e 0x4e037819308be)) (q (w 0x134c254419383be 0x112c5e342f5881a 0x1eca1a5c45f05ea 0x4c0d58de70b3e) (w 0x319c5d3437180de 0x23bc6ae87750356 0x1014276808a874b 0x26c09887c118b6))) (q (q (w 0x29bc6ae8789074a 0x1bc477859f06e2 0x15346f388d91112 0x6ac0c980111c2e) (w 0x379c037834b0026 0xa040d5801314da 0x1a5406780368027 0x6ac5a38589019f)) (q (w 0x2cac2ec419380de 0x1bc34a859b0b02 0x2f320c9c1930026 0x1c521a5c519077a) (w 0x12e433443718936 0x93435f87190932 0x31041da83b3025a 0x60c6dc87d70216)))) (q (q (q (w 0x228449d88d51922 0x1b244c0874f122a 0xe961f481838fde 0x36141ea833100cd) (w 0x22346ec88c7091a 0x26043a783a5121a 0x60e0c187ef0d92 0xdc2033c0670fad)) (q (w 0x60e0ef81930306 0xdc270854d18b5 0x7a0c9c6950b02 0x13845aa401f8306) (w 0x35743c481ab18b6 0x153404d80111c2e 0x1bc00f80111c2e 0xa943428156803f))) (q (q (w 0x36e43eb8987132a 0x126c460861b1316 0x10845b74157910a 0x376c34087b10462) (w 0x2104357870d108a 0x36a432483b5076e 0x60e1c4838d1102 0x198c321829b1715)) (q (w 0x60c6da82e10cc2 0x26043ec800105e6 0xfbc30c423184be 0x60c2c18db50892) (w 0x34e42e38803169e 0x97c1c4823104b6 0x2c4c2c4847500b6 0x26043ec8da90f3e))))) (q (q (q (q (w 0x234c440847f0966 0x1a5401b854d01f2 0x1d5455f81570fde 0x1bc324805b1b7a) (w 0xb920abc01f0026 0x14ca118c41b0a0a 0x12bc172840109ca 0x11ec25984c51b52)) (q (w 0x1e7c23f8b130a9a 0x35743c489810fb2 0x14140ce8bed05e7 0x15346d4856b0836) (w 0x67623f89810fb2 0x1ec054806b04b5 0x120c1c48803033a 0x3e444088d50296))) (q (q (w 0x1f643f7854d1b52 0x1a5401b816d1302 0x3e600f806f02ae 0x5742528603059d) (w 0x52e3a284fb097e 0x35d207cc1df01f1 0x15345ce84b307da 0x267434a803708fe)) (q (w 0x3e4461801f00b6 0x52e2cd814a82af 0x17ec35086811ac1 0xc046f382350bf2) (w 0x1f64461815707da 0x16c4c0854d0e7a 0x3e446c8695006e 0x1bc0d585b7003e)))) (q (q (q (w 0xf4200fc2810026 0x1d3c0b983b706ce 0xd8c4ca406f9302 0x55e09681b881f3) (w 0x67610988b11141 0x506528814115f5 0x504096812704a9 0x30e2a680c28283)) (q (w 0x24420dcc0a90835 0x7c46842cf8d96 0xe9665f80c486cf 0x1814170830f0a05) (w 0xf4600f85d30c7e 0x35a1f4c01f11c9 0x24ac6ae8793030a 0x35c0da890a81af))) (q (q (w 0x7c6de8abf07d2 0x1be037885481af 0x16042708ac70ce1 0x1ba0dac7ef0fa2) (w 0x239419881b50b3e 0x7c1b383d101ae 0x323c2bc406f8c92 0x15d206bc8df0baa)) (q (w 0x2f7c4578115008e 0xb4441485691ab6 0x181400a8309061e 0x1d3c3c680d7031a) (w 0x230430d8461018a 0x2b0446f88e1110a 0x112431f8463050e 0x117c31c8637084e)))))) (q (q (q (q (q (w 0x1bc00f85d313aa 0x163c1db85ba808f 0x1ecc36b847c81af 0xda08ac5d31582) (w 0x35c4228115037e 0x2b04137863f1196 0x174c4ea845f0892 0x1e4c5ef8b2881af)) (q (w 0x9bc0c283a90e86 0x174c4ea84491582 0x11c06b892b0662 0x7c2e989d508be) (w 0x280c178404780de 0x1ec0f3825a81af 0x6145688b271126 0x24ac02d86cf0662))) (q (q (w 0x271c577823501d6 0x1fbc6dc86c905c2 0x11c00f83810662 0x2a2208ac3e906ce) (w 0x112430a861904fa 0x49c01b862d01ae 0x8412680f101d6 0xed4132810b165e)) (q (w 0xe044e382e10766 0x23441988db90fae 0x36f43a786c9157e 0x166c00f89810fde) (w 0x1bc02383e9022a 0x4a4237876e808f 0x1be00d8f1f1b56 0x36e41c088a300cd)))) (q (q (q (w 0x24cc44c88d10662 0x1b244c0874f1286 0x11c033c8e50fde 0xaa430b4047803e) (w 0x11c47c40d784ea 0x7c47c4047803e 0x99453d88dc8217 0x24aa08ac0470c36)) (q (w 0x45600f8115030a 0x1534523813111a1 0x6fe53d8037036b 0x45600f8047022a) (w 0x79e55d8ebb0911 0x9d62678a3d02b9 0x2342023c04714f5 0x45402380370be6))) (q (q (w 0x11e00f8d5d0d9a 0x4562a683a71285 0x96a143cbd51625 0x77c02340a18142) (w 0x385c2a883cc808f 0x12ac78342a98022 0x11e023810a85e3 0x42e39683910a29)) (q (w 0xc263cd83390b29 0x236a17cc2f907a9 0xdf417c430f983a 0x55e048815685f3) (w 0x2b0431282af0c09 0xc262868308855f 0x5f444a801d0115 0x2c1450a83751902))))) (q (q (q (q (w 0x1b340d58a5115f6 0xcc43f786c91aba 0xd7a1b3c28109ee 0xdbc0ba83870582) (w 0x2bfc775815704a2 0x238444288df11b6 0x35743cf86cd06ce 0x3b1412d41759302)) (q (w 0x117456884b90946 0x23046c488c71196 0x84c045417582ea 0x1b24048817d06ea) (w 0x1fbc5288afb14e6 0x28d4414408b8662 0xb7411a8373070a 0x21412d88050616))) (q (q (w 0x294453986c900f6 0x22e27b808b0fde 0x167c5fc8dbb121d 0x1c6c14e823b18ae) (w 0xe1c1c582050d7e 0xe0c1bd8039003a 0xdd4028817d18be 0x13dc5288afb0f92)) (q (w 0x223419887ef0d92 0x6ac045890d11b6 0x291a045c28102ea 0x148408140918a9a) (w 0x8242ec85811706 0x200c5f088411ace 0x2c4c25984bd0b12 0xdc1e481d708fe)))) (q (q (q (w 0x8c0ba81ab0d2a 0x22c46389810f3e 0x128c76288448207 0x29cc5288af504b6) (w 0x231c6ae86cd0206 0x22e140808b1182 0x40e52886f51315 0x153401b417587da)) (q (w 0x13dc34a808b02ea 0xc6618c88ca82eb 0x1824104807d1005 0x1a841bb842b02ce) (w 0x44429686810d4a 0x10340ae853309f6 0x12bc44184570802 0x233403d8a59095a))) (q (q (w 0x12cc00080231102 0x103408780688047 0x452c84af1106 0x8f45164069840a) (w 0x393446a407d9376 0x96c054804f1006 0xe2c38d806900fa 0x6dc7768181108a)) (q (w 0x234c2c484750046 0x11fc1438b130966 0x4a406483191436 0x12440d5811d025e) (w 0x26043ec879f1102 0x35743c486cd1182 0x1a5401b805b0e5a 0x40a011c1750116)))))))) (q (q (q (q (q (q (w 0x8c50d82850802 0x5d40458695006e 0x2bec0488d888047 0x8c1404069806e) (w 0x62c12a8c948047 0x36f455f82791e86 0x22e4dd806c80fb 0x4c40e58aed1a4d)) (q (w 0x4470b87ef0d92 0x368432340c98136 0x7742cf88050d62 0x6ac4fd80c90866) (w 0x15341f641038046 0xf841ca89848223 0x349c11a83770bf2 0x4a62db81310602))) (q (q (w 0x59e46f849b0a49 0x4c40e581110252 0x4470b87ef0d92 0x40e08180230136) (w 0x1f4433984e10b95 0x148a088c3310fde 0x77440283ed05ea 0x4a622f809b0936)) (q (w 0x16c42e6809b0222 0x8a081c1030046 0x4c40b381118192 0x8c0088e170136) (w 0x1b1c00441038206 0xf84182830b05fe 0x5d61bb80098396 0x4c40d583310f92)))) (q (q (q (w 0x8f60088e170136 0xb6a142c1030046 0xc2c0548db10562 0x10cc0ee88050372) (w 0x6ac1428129083a 0x408180230396 0x59c0ba8d268253 0x4c40d587ef0d92)) (q (w 0x8c0088e170136 0x5a2081c1290206 0x1f4416489bb0b9e 0x4a602d872d0fde) (w 0x4a42e783530cdd 0xefc3d68ba31376 0x15241808239046e 0x1b243e8872d06ee))) (q (q (w 0x16c3e481af02fa 0x6ac19883210fde 0x385c04d81310396 0x59e08180230022) (w 0x101462d846f1351 0x1e243e087e90806 0x30f20b4c0591aba 0x23740b441758d02)) (q (w 0xc846ae8775117a 0x221446d88e91bf6 0x4c40d5816711c2 0x8c0088e170136) (w 0x28d440241038206 0x6ac11e81dd083a 0x40e081825b0046 0x9020b3c1db1051))))) (q (q (q (q (w 0xefc13882530f5a 0x1cfc02b83a302fa 0x1fbc3e883310eee 0x8e4109805b0d9e) (w 0x8f60d7839e8373 0x3365d181b9019a 0x29dc22587890325 0x35740ee8805063a)) (q (w 0x40c08884330136 0x237a081c1ab0046 0x26c09881030a4a 0x4408888dd1c2e) (w 0x72c06640238046 0x1f241bb805b0e5a 0x1b2418083310262 0x26c0088e170fde))) (q (q (w 0x12641e08b2e819b 0xb9c11c849707c6 0xb245168851049a 0x6bc0b981810a92) (w 0x1cb43f786c90262 0x4470b805b0d9e 0x112403e410384f2 0x125c1bb8b2e8223)) (q (w 0xbac173823907b2 0x22c516892705c2 0x6bc0c281810eb2 0x1cb43f786c90396) (w 0x26c0088e1700b6 0x8c140419380da 0x167c08186b88047 0x8e403e84490b06)))) (q (q (q (w 0x6bc0c0817d145a 0x40e02d872d0356 0x35a0dccb150f91 0x8c46840d78466) (w 0x20543f686468483 0x21544ab859f1bbe 0x1df40b9894313f6 0x16c39682790482)) (q (w 0x81c40a42858046 0x5cc4a1885512ae 0x9e414282410efa 0x8c02d872d00e2) (w 0x2fbc04a8308850b 0x250c48881410606 0x1c240b981810426 0xa1446883310efa))) (q (q (w 0x1b244c0879f04f2 0x1c402d872d0fde 0x24aa0a0c56b0046 0x5041208331164e) (w 0x8c02d86cf019a 0x351c2c1414180e2 0x21540c0c59f1bbe 0x9e4120813115ea)) (q (w 0x50453d803700e2 0x2afc6ae86cd04b6 0xdca142c0231b7a 0xc0617082b1962a) (w 0x1f446483f108a5 0xe2c3bd876d0ece 0x85c197800303c6 0x2c04769808f0112)))))) (q (q (q (w 0x26c09881030376 0x35743668789050a 0x1c42b58a7b006e 0x58a081c25b0282) (w 0x1b344bd82858be6 0x50401182411aba 0xf0a181c10304b6 0x8cc0e98cc50c62)) (q (w 0x11643d5874b1286 0x85c194832f157e 0x3b4c6b48dbd1602 0x385c04d81930262) (w 0x50408183030022 0x1c401183c504b6 0x19bc28584f08207 0x30e452d41418ce6))) (q (q (w 0x12044c686470ed6 0x167c6ef8ec50b06 0x1f0c0d58943149e 0x8c4bd80231302) (w 0xc0e72389348327 0xc2662e8c39040a 0x17fc620824d0ca1 0x215421786bf0706)) (q (w 0x18444a188370612 0xc3bd81410bb6 0xa8410a827d070e 0x29ec3bb83311126) (w 0x1b244c087c30ad6 0x16c36787ef0fa2 0x3806e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14698537099),(1,179610332723452310452784757330697606569972703531515910),(4,869295894897606689),(6,98967590600843),(7,98967590600851),(8,1761313),(9,1058472918911500319),(10,2028466282983807649069808555884569),(11,126454038921249),(12,1753174),(15,127006479433759),(17,127006546542623),(18,131957100290162),(20,132505983500321),(21,7084265876919166050368),(22,4243160996958571937803),(23,11745353782),(24,69822365953252905672663086),(26,936862535235395729),(27,14362820694),(28,927825091356991543),(31,522480784801194034),(32,132503030603822),(33,8892267506061763010702),(35,12886425631),(36,62128246087712),(38,355801964828901393),(39,1085473624813707417),(43,1414163272303001611),(45,432),(46,11437499269896189689875),(47,118208171581585),(51,8855473085557179424800),(52,7896044162767340691478),(53,279804674422274725315143262222),(54,15704342561),(55,3858185466848698294028083097479201133080797199),(56,15705055338),(57,131955220480054),(58,72846451538350338552758387),(62,282282670453125255134183505926),(63,14026465312),(64,8154330162179659276318),(69,91282532722869768208785422),(72,120402361974806),(73,14351922699557398528015),(77,442401),(78,247603725516224686323537100806),(79,126456723275809),(80,79724190687278),(85,1058472368014614667),(87,86441553765687507900571662),(97,986336150841196575),(98,11807001703881288114208),(99,1080969473349779504),(100,869257953960796191),(101,8892371099300633370793),(102,7120961158847781937183),(103,127006076010528),(104,1085496718316495055),(107,109420847483397312025600045),(108,35738154893360),(110,8670951612621752713350),(111,8633913987295756763182),(112,6493907013966452818001),(115,7121231429258632699934),(116,932332544308986001),(117,15704342617),(118,5866771764703640297614),(120,16175169712),(121,129207314800840),(124,277325167824540080203146559522),(125,131952066846832),(126,106394327545113238834118744),(128,4888640140846853588850128364896431),(129,72544183122401240893841439),(131,2028471244718340748745637368234018),(132,14362878139),(133,1072086299564922611997035716622),(134,864793393640194081),(136,502638114283592378532113760262),(137,58336574470668107352268833),(138,12987588818251769569312),(139,58488060280825629666265367622831038487),(140,995382389268963358),(141,105563586494497),(143,284752808613762772654310555670),(145,96217939026065),(148,481858940409286628167388137305431362093062),(157,202317723639856),(160,916177787546131378791088799762),(163,1085473624411078809),(165,72846304045477387790688403),(166,1080994218401693837),(167,71032915284523648158122098),(168,837755302262030369),(169,34759015656392788417978390),(170,3357699275819103510550),(171,10551893424771143294983),(172,8670956118424497504398),(173,8486430094597690875946),(174,14228750536),(175,50033148305437),(176,72846304045474638944657577),(177,12483182678),(178,4746544413844701197895758948589590),(179,56220658940241005825703991),(180,18777373899326045837535579875397853211),(181,8892123325444623958041),(182,72544072437433191694286880),(183,409868250168680467),(186,134697892593714),(191,837732206544936983),(192,1630423472168329258),(193,511824727305010565056018251450908221579318),(197,58830449360938),(201,72544183122401240960720923),(204,3166841946426044148029137236295895989476368410),(205,35738154893344),(206,11142914320168420458531),(207,10604134430),(208,102815948431406),(209,9039737859367066910750),(212,864793393505976353),(214,12885835840),(216,846849518568659713212377841736),(218,1035948316657188895),(219,1288047087694594062),(220,7121235933950925750294),(221,10551893420373029634070),(222,6174277657),(223,8486488664487019937823),(224,34760307072611281124573216),(230,87421711753231),(231,50033148035101),(232,264949393471234821048244518918),(234,1072108970650359255324858507286),(235,117658348617751),(236,72846487891345500476473376),(237,517962341498150937),(240,1666456670857748530),(241,1787947744971800582),(243,1085496717510836338),(246,113810125013038),(247,3367548648726107308589696849339122878318460962),(250,71032878386531350281797747),(257,4868253719793877659362401133649952),(264,8080606254972510920768),(268,199018853261347),(269,113810192195630),(270,94018043199622),(271,98416089710726),(272,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,1085493966584275117),(278,2332742053813671624023010051375133),(280,314457298850149585800023781040356846010396),(281,23757471843),(285,1324083581899038726),(286,747734222024050808454564274203),(288,106115354771487),(291,119307481538614),(292,106115422871711),(296,10551947481160811274251),(297,1823976541990764550),(298,1841990940500246534),(299,7626470771035233617323945839919138),(300,118208171483271),(301,1425454),(303,14764671032),(304,720663361822449710),(305,1085482423054213234),(306,5906038816),(307,508954591011201056),(309,118210050777247),(310,1058466322848464928),(314,7933054828629254611086),(319,262457192598933338477446643718),(320,1892466),(321,15772114990),(322,86445058804682002182430746),(323,12987566294214371893280),(324,127243685661941274161635350),(328,83567246180384),(330,6862972516324592582815),(331,284756435538831614969550995487),(332,1053937981860438154),(333,1053944578930204810),(335,14831771680),(337,13429720619805338624043),(339,2028377149487147582856308617043978),(340,508950193501642785),(342,1058466323385409678),(343,1085496717980680366),(344,93698872256067711965380630),(347,56220806644775441016283158),(348,8539434249679097091350955622326294),(349,106394327428013047157358624),(352,1747451637243011144),(359,8486484171882106806314),(361,3357703783266283421725),(362,2292159901028889030869387816869922),(363,4125794401421121043079227024865435404541706246),(364,1059735010793124028277760385050),(367,1728663),(370,30226576990133590396829724),(376,856717076402198422209696555034),(377,4198810397687839509208197939593244),(378,1040445326933696657),(380,11806425149669825126432),(384,93698872183952393164341270),(385,69520355881797781170684057),(388,1035934028912631961),(391,1080977172749492282),(392,56220658944746802530148384),(393,8855301933376364347422),(394,4193019251120177471534421786325395994237567008),(397,1085494517749325969),(402,510089633534891659451424956431),(406,289708195437664667596891717671),(410,963857187179053078),(411,981890282486972449),(412,43435876941838),(414,8892371099300700741833),(415,4482917660280064795871778228568211),(416,1824012830304206920),(417,1747451636638908488),(418,98968060182643),(421,2292159901330677763915275879858205),(422,127006075912224),(424,1974445),(430,1657439569421631536),(432,62128313147424),(433,33853797089752859659304994),(434,933977),(436,83567246057496),(438,132505983983792),(440,8855477600156687745056),(444,1837523629186318408),(447,1769969634775760968),(451,1751918947952836614),(453,1769933346462318598),(455,2332739575516922154294699868045344),(456,166029410197518),(459,1892438),(462,120407261945996),(464,8117553744529989263415),(466,1085496707175079968),(472,102814136221830),(476,579414275919335899682846130314),(477,15839166579),(479,15089702383366206349318),(484,131955758317622),(487,8855401038963022446624),(491,12987588818260292927520),(498,2312410116030310727779912348074015),(499,262473514573395310948597170186),(501,3911155618682440335366),(502,8523328116583991533599),(503,32946032782360415232712738),(505,411077715827796721407849408258558233034758),(506,62678001508375),(507,927789354141868054),(508,132506923425997),(509,50033617788953),(510,1794261),(511,14832853192),(515,103375185250551454533009480),(520,93698872183985379184402470),(521,8560329705973458714759),(522,2028466289331000243447085521903638),(525,8523382166934332252302),(532,8855301933373612883998),(534,5838929952),(536,8855301882247194730528),(538,106394327545113238296772640),(539,15503671382),(542,1585329197415661585),(543,864777995712462878),(544,15503728827),(545,51509613216291764290733799189728526370),(546,981870490875043929),(547,788217356501590155),(549,121510733349021),(552,1558295503815794717),(553,12175256455500821782538),(554,932351236409368715),(556,14942074387581001416719),(562,129207382007947),(563,119860794843279),(565,72846451641933129982386291),(566,50032946708506),(569,1085495067438227601),(572,106114953076896),(575,5839126560),(577,1855545173245952017),(578,4126059831139285923338016067524165366752575522),(579,48383813427217),(581,16443531378),(582,72543150100170132588716064),(583,14351814606019314769930),(587,247605841542286926641138581510),(589,127006075985978),(590,55497297290311987246705503494408912910),(591,4021867640762111950892),(602,990898031632253042),(603,15503671385),(604,355810211233259546),(611,869293696008708238),(612,58035302039252761106137120),(613,35737886392352),(614,932351236409311377),(619,106393515609144219029667872),(620,8855301933380122443806),(622,1085496717511106767),(623,72543482209186732198461582),(627,50033684906013),(633,5301805073),(634,515045622238861879591110434838),(636,8892393622248183521425),(639,120410684416114),(640,963886882650996851),(643,4169365025010022088721),(644,98967590625448),(648,1085496716370075823),(650,8782530966035846037480816169443342),(651,869295893890867246),(652,1837523629790265373),(653,7121163851618144673814),(654,97314363080783),(655,1540278906819895321),(658,517963990832963606),(661,767579045237236939775961128998),(663,103371201069098900751310918),(664,14942272559708702466054),(665,1540279456911474758),(666,1540279456911474710),(667,7084234319280275202071),(668,1085496718316494993),(670,132506923311279),(671,1585329197416120397),(675,102816082624626),(683,71946493673768975580257750110984880142),(687,1085473625149415595),(689,963857191877173278),(690,14564376728),(691,98967590600758),(692,810744151738220686),(698,1558296054712647754),(699,132506923442376),(701,129208120270962),(703,120410215088275),(706,26391433527310),(713,3689758674745876013085),(716,132505379864733),(717,16175030477),(720,1085466478256726191),(721,129207314800782),(722,391843406298734606),(723,3691249689),(724,12618090910408166268998),(725,30225543778783187941187601),(726,842271545871089778),(727,132506923630792),(728,8670987648569691291822),(730,1396146124410445865),(731,15705333875),(732,1504245711217238030),(736,14161436786),(738,193520221224992),(740,193519952724000),(741,129207314825423),(743,23757406307),(744,134704335839346),(745,15436898419),(747,12323411391685023358990),(748,579422437386274564424498511987),(753,8633913992795529773191),(755,130304208887976),(756,102816753533043),(759,10738720791),(760,106114885968032),(761,10551929453568162258970),(763,15772000371),(768,1621357445551554600),(770,16175161520),(774,132504104591520),(781,105565598990393),(783,106394142807449922663874590),(788,529886094992345697907225395230),(789,8855401012571924594718),(794,1080990358768574496),(797,932325396946477086),(799,8892389113697733558387),(807,132506990485703),(810,8854941594276132552735),(811,517963990765641781),(812,12953542770),(814,1085496717980942542),(815,124528251687747438365638681),(819,11142630616482445647886),(820,93702597957880921314410536),(822,1666451723256750181),(826,70730241085243671257890931),(827,1585314902959194137),(828,134702188085363),(829,8855279426928939196531),(831,986405979695497331),(835,1675403390463148084),(836,102816082346098),(837,14765432946),(839,14295474290),(853,16376365165),(858,424),(863,14315123789751604543522),(866,15089887040847405711394),(868,3449143),(870,3514655),(871,3547451),(872,35738154885152),(873,72542633564357355064721440),(881,111230030553349177867632670),(886,3186967),(887,123616982111678016830898210),(893,711604479279235102),(894,3514653),(896,1085496716772851885),(898,8043618171435868438560),(899,113810192195723),(902,14499591230488700059682),(903,14647165183078376472610),(904,14794739135668052885538),(906,8855364999164310536224),(911,3350823),(913,1933405),(914,932333094467477639),(916,3481903),(918,3547439),(926,3547447),(927,11585037196439035723823),(928,3416379),(930,14698561693),(932,8670956117324985524369),(934,711649014735487006),(938,3547457),(939,8633913992795529773222),(946,126453636219014),(953,3481935),(954,3514703),(955,517946946456313882),(958,4243233054552609906714),(960,1080944184179867760),(962,15772115083),(963,70730056599773140342210616),(964,3514711),(968,932341891634372743),(969,3514715),(985,16175161564),(986,1080943079768596527),(987,3481963),(990,4243165518152532975645),(992,396364600662482975),(994,1761334),(995,96218677321870),(996,30790016974870),(998,1860050425496748082),(999,8634062628074900676755),(1000,3449203),(1003,1441187618913443872),(1009,11806208973589243494429),(1011,292764765259038737),(1012,62128581705807),(1015,420),(1056,16174653555),(1071,12886147129),(1086,134703127896224),(1089,80273610948662),(1091,837749804301860922),(1093,864771402066083904),(1096,132506587627693),(1097,517946396431958042),(1101,1053937981860438159),(1105,508942495712141344),(1112,11142342363015744405542),(1114,14697603155),(1117,130305953980587),(1118,1504264403250921486),(1134,117660227149882),(1137,837768498281513018),(1147,12618608861198953406546),(1159,927840490828922958),(1167,1585393527033561120),(1172,981883686357368922),(1178,126455918198952),(1191,1080969473349263407),(1192,132504104468625),(1194,1058466322848489614),(1195,11142342353119804121105),(1196,15436283993),(1197,508942496047685664),(1198,131951596798041),(1200,6420237140058287759494),(1201,1058459725644046478),(1204,3449209),(1205,1035911483017846807),(1207,481918149437308975),(1208,1585329197147226129),(1211,522465940655767584),(1213,1035947773545144347),(1216,413),(1219,7785349176),(1221,5906235424),(1222,131956831551569),(1223,1080950781651853342),(1226,6980042808),(1227,1058470171138973835),(1228,1058466873409683663),(1230,3547423),(1234,11806425149669892284448),(1241,1585329197147168785),(1244,12618090908207934595091),(1245,11142315338119512449038),(1246,747772005199160331514836926478),(1251,1396151622304153638),(1257,132506923630800),(1259,869297544836251801),(1260,118208238706841),(1261,113811198836895),(1263,65289410679054060817121415),(1265,132506923434153),(1266,3514721),(1267,2892097),(1274,206715971100697),(1277,14698537165),(1278,936862535503962271),(1284,120958292951208),(1289,106114617548960),(1293,14362026038),(1297,96218006151307),(1299,87971601784979),(1300,1630361895221936170),(1301,1058442130840871051),(1302,11142315338119445266446),(1303,126454441639969),(1305,132504104665263),(1309,8043708243432174190624),(1312,1035930179346112573),(1314,14764908653),(1315,986336702744494102),(1317,846816881224440323224990384150),(1319,1035930179481075739),(1320,17594266599438),(1322,8892371093803075444872),(1323,1058466322848080019),(1328,118208171581593),(1329,1053962723422486666),(1334,105563720646689),(1335,1080977173152145472),(1337,355810211233259542),(1339,1085494517279621265),(1341,1761394),(1343,933974),(1344,12550873269),(1346,106114952986776),(1348,29922832695026112912244742),(1349,2028466291749516060052333485178886),(1350,1693416687716180024),(1351,6862832853051513225232),(1355,117657945956491),(1357,87971601719435),(1358,129754922918058),(1359,114363102060679),(1361,657603620183785518),(1362,117657945448502),(1365,932333094467453063),(1366,1058466322848465038),(1368,1058470167984726155),(1371,11806970155047147929632),(1373,15772377293),(1374,1058466322915647686),(1375,3416427),(1376,132506923581610),(1377,648548036309671951),(1378,986406529451417742),(1380,134156593750236),(1381,105563719933982),(1387,1085481323139809415),(1388,12953321521),(1391,6174736416),(1397,106115221397657),(1399,1085464273125572640),(1403,129207784562893),(1404,788217356233130129),(1405,17594266632214),(1407,193519348686880),(1408,17044175241230),(1411,1998941),(1412,10671538209),(1413,32438948806682),(1414,10671472673),(1415,47832447205401),(1416,1058466322915647623),(1417,193520221216800),(1419,1085481872358973600),(1420,193519885615136),(1422,1085481323206942862),(1423,102815008710798),(1424,13577312604387052888111),(1430,16376496221),(1434,6174670880),(1436,117269494144196338226946082),(1438,85766269509660),(1439,12550594707),(1442,11806208971389616259089),(1444,968361891486376071),(1446,87971600719887),(1447,1085494517682217105),(1449,14765744203),(1451,87421711753363),(1452,15436791923),(1454,122105197422654854925770786),(1460,13873626945170107465812),(1465,96217938993287),(1470,1085473625417654417),(1471,1085473625417687185),(1476,132506990739537),(1488,132506721845329),(1489,106115221422129),(1490,12550840467),(1492,1040428282691068039),(1495,113810125070481),(1496,113810192195729),(1499,8670987639222433071242),(1500,1441187617638187025),(1501,120410080764051),(1503,8892380109248801398926),(1504,114363102224523),(1506,129757137756339),(1507,129207382008015),(1508,121510666248348),(1515,87421443268750),(1519,16175161437),(1522,1085463728604979342),(1525,8634058125027579117706),(1526,35738087718941),(1527,1585329197416046624),(1529,8670987648019868237962),(1530,15502876726),(1531,932341891634348177),(1532,106114214731921),(1533,106115020095641),(1535,13356040359),(1536,109411608748178),(1537,128108541042822),(1543,86871888756769),(1544,968388282986668167),(1545,1080994218401956011),(1548,12550668447),(1551,98416425255046),(1554,118208238706835),(1560,11806208973588706598929),(1562,247606446115881701997610811420),(1565,111829918476942290041921591),(1566,63779392602162),(1567,26391433527334),(1568,11437499272096421175334),(1572,83016886444082),(1573,14698496157),(1576,1040445877024710791),(1577,1049465171377447046),(1579,927828394320977935),(1587,7600923336362504347663),(1591,106114617442449),(1595,810742502202261534),(1596,87421443252359),(1600,8043708259925788049435),(1604,131955220938833),(1605,85772108242972),(1606,119856968712281),(1608,131954281152569),(1611,100953939941839588544659470),(1612,7084337941660231131169),(1613,118209245339783),(1617,134156526633132),(1622,792729753027223687),(1624,96768768532615),(1626,933942),(1632,16376537323),(1633,105563317542976),(1634,13355929156955920621615),(1636,35737819283481),(1638,14362542169),(1639,86871619870750),(1642,96768768434215),(1644,8892199937224012447774),(1645,127004197142558),(1647,4746653365566915461945481910894726),(1649,1657386791521091632),(1651,131955220422710),(1654,927828388281180175),(1660,132506923434160),(1662,70730646913613844503167147),(1664,1085481323139948679),(1667,12322906976431257542670),(1669,130302598029450),(1671,16175038637),(1673,124806650757288),(1676,1085463728873414798),(1678,85772107980828),(1679,14429700126),(1681,8855148803289835233310),(1682,1040437628540108969),(1683,11437499272096421175318),(1687,7969808679346279465096),(1689,7637861857213501554830),(1690,113810125013131),(1692,1053944571010342955),(1694,5756041755717075517473),(1695,85772108693537),(1699,1630433370859986986),(1700,1085495067438088337),(1705,10738720903),(1709,968367938397724810),(1710,428),(1713,91282533493061170858680334),(1715,1085496716772778129),(1717,1085494517749522601),(1719,50180385215554181418736295569766285346),(1721,711652309847171095),(1724,10551893420373096783894),(1725,96218006151313),(1728,1012665177679282908346349535261),(1729,126038633780181514431455287),(1730,35738154893343),(1732,981886976972283931),(1733,13577312604387119996975),(1734,79169199742992),(1735,1022573837773095336522956595222),(1736,11806564761258609205280),(1739,129207046324394),(1740,14429978688),(1741,1085473625216540847),(1748,25233760344),(1751,62129386946608),(1756,35737819283488),(1757,990891434562527385),(1758,416),(1759,32989308665882),(1762,62871780292669494613074056),(1764,105563586428961),(1765,1693410640334954551),(1772,113262583201849),(1774,810742502202245148),(1776,8855365002467409100888),(1777,111829881506892948957519927),(1779,105563720744993),(1780,981890282352779328),(1781,132505849626805),(1784,11437733490063571353655),(1786,134156526633141),(1787,8855491099955487432747),(1788,1080963428250927248),(1791,1035941726299480203),(1793,105563317084191),(1795,12987435652987310800928),(1798,1085496718316282025),(1799,12987588805061992218656),(1800,62128313196576),(1801,106114483216529),(1802,837753103238774817),(1803,14362001441),(1806,102264782659642),(1807,86871620321313),(1809,508950742720438304),(1813,708167595791243854139286085654),(1815,34155401386890355515187232),(1816,1000289707586574404256400736290),(1818,1080972771884908625),(1819,963872585039945786),(1824,1080990364070191151),(1825,118210453299353),(1826,131955757547609),(1827,869290946692645017),(1829,981871590654828571),(1832,105563720712225),(1835,87421443268753),(1838,105563317993505),(1844,126456723390497),(1862,11437814574651831443511),(1865,11437499275394888933414),(1866,968370137823649937),(1871,113810125013127),(1872,118211392823431),(1873,8671010166567827783815),(1882,1080983771161509969),(1883,864774695634223126),(1886,1080977170870444062),(1888,11806425149670160793647),(1891,1441235448004739104),(1896,842269349062525062),(1897,481917599077490714),(1901,132506923614408),(1909,1585317101915709472),(1916,87421711728785),(1923,6174728272),(1924,14026506327),(1926,8117436675131887034520),(1930,864774697177841687),(1934,7932964730244871307328),(1935,517964540790104090),(1937,12765664862997775466522),(1938,132503030800430),(1943,10551749296938616569873),(1952,508942495779250208),(1954,1085497266461343889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164c13ec30910a9 0x24cc44c892b106e 0xc66723890e8613 0x4b409080030611) (w 0x64c2f98afb024e 0x8c1208d5d0d9a 0x28ba001c10300e2 0x64e0e981ab04fa)) (q (w 0xe01181030006 0x5d2081c023037d 0x167c3a286af09c2 0x6ac52781030662) (w 0x40e011897b11a2 0x85402982a104fd 0x6c3bb8893024e 0x2bec36681b711a2))) (q (q (w 0xaf430780231aba 0xda029c1030006 0x14c57d8a7b07ea 0x5fc57d40538206) (w 0x5d653989108207 0x1eb43bf85cf0281 0x5f40d98391077e 0x16c39687d10c1e)) (q (w 0x5d4098812d0ad6 0xcc400185d30b62 0x8c029825b0fde 0x50425c89108283) (w 0x14c12d80030b62 0x25ea0a0c0230ba6 0x16d416b417d8046 0x9c41628c41069e)))) (q (q (q (w 0x224c093812d0112 0x5f457d81b70eee 0x1b3412d83310282 0x1fbc3e886c91aba) (w 0x168c0ba414180a6 0x5d60bf8a5100f6 0x5040ba817d0509 0x3574366825b0006)) (q (w 0x2fba0a0c02300a6 0x16c44638ced0bae 0x5d612d81ab1b12 0x9520bec55906c1) (w 0x5f41bc83e702de 0x1bc01b82750a0a 0x258c2d888cb08da 0x200c03d808f0112))) (q (q (w 0x3cbc57d81b7118e 0x1dd43c981750972 0x26046ae879f0d9a 0x8c12d860f0ba6) (w 0x32d446a8881119a 0x14e0a0800300a6 0x22f2037c0cd04b5 0x250c488854d02d2)) (q (w 0x26c70b89331132 0x3360088d5d0eea 0x506011819300a5 0x3360d780230199) (w 0x172c05184ff0441 0x3342d880010b46 0xc06481dd102a 0x28e01180530282))))) (q (q (q (q (w 0x357436681bb1221 0x1ec2d180cd8262 0x50412d80a31602 0x385c09880230006) (w 0xe029809b0022 0x25ea051c0c900a5 0xac2064c0230006 0x1fbc36482dd046a)) (q (w 0x131c5fd8e1e8283 0x72c0d581410616 0x385c0988b0100f6 0x2da20a0c09b0022) (w 0xe1c3ea82c10bfa 0x13ac27182f108b2 0x15343e085350802 0x24cc44c89431256))) (q (q (w 0x1e4c3c489810fb2 0x224047807b1aba 0x4470b81311602 0x50412d80cd0136) (w 0x385c01180a30192 0x14c001809b0022 0x293c02788368007 0x14e01181ab0242)) (q (w 0x14c0b28cd506e9 0xcc418687ef0d92 0x2c2a051c00300a7 0x1ec16d80c984de) (w 0x28c16c86cd036e 0x2344001830d0662 0xddc51940a38046 0x1ec16e823506e6)))) (q (q (q (w 0xc343f786c914a2 0x33600180a302fe 0x29ec02781d700d1 0x13e0d58173108a) (w 0xdc0808ba108fd 0x231c011830d14f6 0x334401804f009a 0x3462026c0030146)) (q (w 0x1b340db807b0192 0xc34198805305b2 0x3472029c02311a2 0xdcc1bb8b7f16fa) (w 0x1b2403d8be5046a 0x10a034c7ef14a2 0x1a2051c4d50152 0x1a6081817302fe))) (q (q (w 0x29ec0eb820907bd 0x13c57d830d0356 0xc026805300d2 0x24ac0c08a4e809b) (w 0x9e40d5877d030a 0x13e0118dbd157e 0x5fc15b81811c55 0x2afc6ae86cd04f2)) (q (w 0x14e12d804f1b7a 0x320453d8091006d 0x35743668d790356 0x13d2034c04f02fe) (w 0x1a426a8f450c5a 0xc74027827902fe 0x1b340278053050a 0x8c468825b1aba)))))) (q (q (q (q (q (w 0x36f455f8180809f 0x1c4026804e80a7 0x14f4001404d8006 0x174c157404f809a) (w 0x134027800300d3 0x168c1fb40c98046 0x25ec528807b006e 0x3240bf8a7b0046)) (q (w 0x3240bf8afb009a 0x3240348cb48193 0xc011804d009e 0x2afc13c8180809b) (w 0x6e2027cdbd04b6 0x385c09881cb061a 0xcc4037809b0022 0x1a602680030136))) (q (q (w 0x25ea037c1cb0c19 0x9e40d58a4f0302 0x3260118dbd157e 0x205448884491639) (w 0x1ec047808900fa 0x3b4c58081bb065e 0x96c6ae86cd0192 0x8c001807100de)) (q (w 0x26c0088e170262 0x326034804d03ba 0x25ec40a831d03cd 0x1a4064802303ba) (w 0x107a034c04d0006 0x12bc07284390076 0x205418e84d508e6 0x244400881cb145e)))) (q (q (q (w 0x6ac580807b012a 0x26c0088e170262 0x774037825b00d2 0xe02680030046) (w 0xe001802311c9 0x2a427f85d3176d 0x117c2e585a30c76 0xe2c36f40238002)) (q (w 0x6e00d803b812e 0x1360018baf10e9 0xc4328a8f0389 0x8c0268e4a80d3) (w 0x124405f80690006 0x17342d840239762 0x168c27080a90ce6 0xfac6f1404d8b96))) (q (q (w 0x32621b806f8266 0x25c33783530251 0x78c3d686e10b9e 0x93c11c8ba304aa) (w 0x324693837506ee 0x61c0c48c6f04b6 0x336c198804d10de 0x16c39e860f0046)) (q (w 0x2fc03487ef0fa2 0xc5d8885d0922 0x2a418583b88047 0x144077801a809b) (w 0x3360018874812f 0x8b408841039762 0x57441f82f502f2 0x8e44fd818107fa))))) (q (q (q (q (w 0x12440778097145a 0x36f455f805b0e5a 0xc42e8871017e 0x2e8a088c25b04f2) (w 0x14a090c7c906ee 0x13c034405384f2 0x35a027c491017e 0x8b412a84970f5a)) (q (w 0x28b412682390242 0x2afc02d872d137a 0xc42e88711b7a 0xff420d412984b6) (w 0x5e40bb812900f6 0x134088804f107e 0x124405f80690002 0x13e5d8800310ee))) (q (q (w 0x2cd2088c657086d 0x8cc2b88cc50c96 0xbf4111811100fa 0x1cfc3d5872f054a) (w 0x93411c836b0a62 0xf1404b89bd145a 0x16c367872d0922 0x21744388dbd157e)) (q (w 0x6240c3800310ee 0x1eac06b407d84b6 0x48429884970662 0x26f4516824d0472) (w 0x36f455f805b0e5a 0x624001885d10e2 0xc0416340d784b6 0x1f406b803b0472)))) (q (q (q (w 0x624637825b04f2 0x40c027886f030e 0x1cf4396802310ee 0x124405f806900b6) (w 0x8e0018bb110ba 0x145c556825d17fd 0xaf4054830b17ee 0x16c42fa88748077)) (q (w 0x9b401d804f8006 0x29c16f81588077 0xee22f803b099a 0x1a6064812b086d) (w 0x121434e82d30785 0xd3c38787470662 0xd3c111825309de 0xdd46938239049e))) (q (q (w 0x224c138827700d2 0x33466d87770662 0x1cf41e28c6f04b6 0x183c3f787d100b6) (w 0x21bc432885d10e2 0x2ec401180030076 0x1a614080cc8077 0x8c00188650efa)) (q (w 0x4026825b00e2 0x96a026cbb10076 0x2b64163407d98de 0x28a205fc27906d6) (w 0xdc19a8b130ada 0xc038869510de 0x36f455f8d5d13ca 0x9e47698875017e))))))) (q (q (q (q (q (q (w 0x16c396800310ca 0x1345d8807d00e2 0x35ca011c03b0046 0xdc1fc81b9067e) (w 0x13f407f830d0662 0x1c043a680b909fe 0x2cd4259898f1622 0x168c2c182df0b12)) (q (w 0xc43280010b96 0xa1c01b403b88be 0x2c3c5fd881e809b 0x1a54692803718ee) (w 0x96c509829b10ea 0xc43283310002 0xb1c0608b34817f 0x20fc1168195145a))) (q (q (w 0x2fc13c873f0302 0x2afc02d86cf0e5a 0x1fec42e88711b7a 0x1c400188650662) (w 0x2fe011803b00d2 0x31dc4c58bfb199d 0xc3417f8305131e 0x3063be825b07be)) (q (w 0x12cc18681010cc5 0x2fc06080688193 0xc432803b00e2 0x295c0e1403b8046) (w 0x2cc6008aac80d3 0x1a411087251556 0x410d82bd0b62 0x26ec24d8d6280d3)))) (q (q (q (w 0x16042c48adf15b2 0x70c0e282df00f6 0x96c038805b0e5a 0xee01d806913b6) (w 0x1a60e18e8d07b9 0xc0738119034d 0x73c29e898e8167 0x2ca05fc86f107e)) (q (w 0x174c57b899700ee 0x18a2059c25b1426 0x14f44c780b30d2a 0x96c43780bf01ce) (w 0x338c59a40b38006 0x1f0c4c788791a46 0x1c8c06740bf9302 0x2fc31b82af0ba6))) (q (q (w 0xec05982bd0006 0x187c01b40b38046 0x2cc00180d794f6 0x2ce0118d5d13ca) (w 0x68c37181190d55 0xf7c1ee82e1061a 0xc12d8a1301ce 0x30f4522861881cf)) (q (w 0x2afc2c4856f0ae2 0x21d406780ff9b7a 0xc432833104f2 0x1f0c0608e4b01ce) (w 0xc43788651302 0x32423f40c180e2 0x29ec14080370c56 0x35aa064c25b0006))))) (q (q (q (q (w 0x1a2c41f8c7704c6 0x21d406785890b1e 0xc43780bf06a2 0x8c05980c10192) (w 0x15340e040b38076 0x30603488e4817f 0x10da064c05b0e7a 0x237c47084910382)) (q (w 0x1cf403480c90936 0xee059803b00b6 0x2ce31b848b0d59 0x1a2c49a40e7855e) (w 0x2c4c2598589162e 0x27941eb8351123e 0x8c53d80371aba 0x8e01d82810076))) (q (q (w 0x3cc31b864f1579 0x183431f403b89ba 0x70c08e8a4681e7 0x234434a80371436) (w 0x406011800310c6 0xa044668bf50381 0x232c2488695006e 0x2f7c589410391a2)) (q (w 0x4666ae89e50223 0x8e01181010205 0x30943b281450385 0x2fbc2c48465123e) (w 0x279448889430976 0x3cc01180cd1aba 0x309410e41018ba6 0x174c0558c9b17e6)))) (q (q (q (w 0x11e411782948207 0x4a670e87148243 0x40c0908ab103e9 0x8c08080cd0ba6) (w 0x3af41a6410196b2 0x322423f41038006 0x70c08e80908243 0x40434a8103006e)) (q (w 0x21f466040918046 0xd4470680f31a26 0x246080809101e7 0x3ad2081cebd08fd) (w 0x11fc2c48dbd1b06 0xf3c6ae89e51626 0x4040118695006e 0x24608080f30122))) (q (q (w 0x1cf403489d90251 0xc011887500b6 0x47428d40f396b2 0x1a5407941018386) (w 0x40c08083708283 0x8c0a08003006e 0x183412d40f381e6 0x1cf406080cc8203)) (q (w 0x315c33340c180b6 0x183412d895107be 0xc432805b0e5a 0x2fec471410380e2) (w 0x76c25988291ad6 0xd4401b88dd08fe 0x1cf403480c10d2a 0x244011810300b6)))))) (q (q (q (q (q (w 0x8c488409181e6 0x35744f281148183 0x306060809102c6 0xc0a079cbfb0631) (w 0xa04060410397f6 0x14f407340c18122 0x456170815a81cf 0x24d20a0cbfb18ed)) (q (w 0x51e1a8814717f6 0x12d20acce1d0e09 0x29ec6668adf0b12 0x2440608281028e) (w 0x3063e28a1a8123 0x2544401407380e6 0x3044c54163897a 0x24403988c702c6))) (q (q (w 0x2a402740238046 0x10f44aa87fb04da 0x27945e3858907fe 0xc43c80031aba) (w 0x8142d3881e809f 0x2b7c1048cce80e7 0x20fc0e7858f131e 0x21bc011800300e6)) (q (w 0xab2027c04f0006 0x174c5ac85b1016e 0x24434a804c8123 0x13602789810f3e) (w 0x224c224826f1b2d 0x322c646817b08a2 0x2466ae8793199a 0x562054c4d701f9)))) (q (q (q (w 0x35744f280a90122 0x8c0fd820103fe 0x30634a89588123 0x136027804d0121) (w 0x2c64027cd1f006d 0x35744f28209131e 0x2c3c02740918006 0x21941988091103e)) (q (w 0x25c2027c0230006 0x24647488051c3a 0x30407ec98d1315 0x13c0ff82010d2a) (w 0x1a041d041638046 0x333456f85890d5e 0x8040ff809102c6 0x35744f28023009e))) (q (q (w 0x11244fe825a8123 0x5ec22884b30efa 0x5646468c8b039e 0x2440548d5d0f26) (w 0x1340388d5d13ca 0x13c0fd820103fe 0x304666404d8046 0x7fc644898b0123)) (q (w 0x134011804f0402 0x4946c789f4809b 0x333201cc82d0072 0x8040ff80fd14f6) (w 0xa040268023019a 0x333c4c5404d809a 0x13e6b382090966 0x174c054c53d055d))))) (q (q (q (q (w 0x357402789e501ae 0x13e02680230006 0x13c34a8119006d 0x174c059404f809a) (w 0x16ba059c04d0152 0x17ac01d86b11792 0x8c0fd86370152 0x306027804d0166)) (q (w 0xc443cf83310f99 0x33042c486811c0e 0x7fc05485cd0f66 0x2cc14080230402) (w 0x13e060804f009a 0x20da054c5a71051 0x2dc02140b38b4e 0x7fc05940c1861a))) (q (q (w 0x8a059c023019a 0xcf2039c00300e6 0x31dc3458deb0b6e 0x12dc4c584b31ad6) (w 0x33c2c4858f10de 0x12f41a640d78006 0x5aa07ec86b0ff6 0xc74104881f199e)) (q (w 0x13c01180d701fa 0x20fc02683510166 0x213a039c00300e6 0x70452a8ddd1bd6) (w 0x25bc01b8565032a 0x11412d86950efa 0x12cc6288d6b0182 0x2446d48adf1316)))) (q (q (q (w 0x8041a880710922 0xcc44c087d9009e 0x8c0ff81fb0152 0x13405980730502) (w 0x13e34a8ccc809b 0x147c41684bd0fed 0x160434a84e1006e 0x16240278a3b1316)) (q (w 0x1e244f2804d1c0e 0x7ec10081ff1aba 0x13605980730046 0x40a027c55303b5) (w 0x38dc0b340739426 0xa3c12d4091806e 0x2ce05a825a8153 0x96a05ac24504b5))) (q (q (w 0x2c412d40c1847e 0x2ee15e80ba8163 0x258205cc2bd0171 0xb7412d40d7857a) (w 0x40e186825a81fb 0xc7a0acc2bd0531 0xa3412d4163857a 0x59e182825a82cb)) (q (w 0x2f2052c0a504b5 0x2dc12d40bd857a 0x5a6168825a816f 0xc8a0b5c30704b5) (w 0x28ac12d416f857a 0x5d63e3825a82e7 0x96a0bbcbbf04b5 0x178c12d41799962)))))))) (q (q (q (q (q (q (q (w 0x6066cd825a82ff 0x226a0c2c2bd1bf1 0xaf431f4193857a 0x6be15e85b08347) (w 0x96a0dcc2bd055d 0x151c12d41bb9426 0x73e5d4825a837f 0x33f20e9cd7b04b5)) (q (w 0x15a412d41dd857a 0x7d6723825a83cf 0x96a017c02f04b5 0x144412d416182c2) (w 0x82674a825a840b 0x96a110c67b04b5 0x2dcc12d422d95f2 0x8fe3c8825a8467))) (q (q (w 0x96a108c21104b5 0x32b412d42418b42 0x32e065825a848b 0x96a03ac2bd00e9) (w 0x288c12d424f9bfe 0x10e021825a84bb 0x96a131c68904b5 0x111c12d426d9da2)) (q (w 0x8a6114825a84eb 0x96a055c0ab04b5 0xc412d426b84d6 0x9f664c825a8063) (w 0x96a124c24904b5 0x75412d427f8eae 0x48e091825a83ab 0x11aa079c0f304b5)))) (q (q (q (w 0xaf40a74285857a 0x28e051825a829f 0x96a004c00904b5 0x4470b407380e6) (w 0xa360088b5884b7 0x314a147cb530c31 0x86a013c0e5004e 0x396066804d0396)) (q (w 0x894113816f07bd 0x5be3928b5708aa 0x20540b781e910a9 0x72c5d881e9802e) (w 0x39602680e5019a 0x72c03e8073002d 0x167c7864073809a 0x89e0e58d3f044b))) (q (q (w 0x2a6c5138c790ec9 0x7941128854852b 0xf7a0f2c1cb106e 0x250c488854d0a3a) (w 0x394026825b0396 0x445ac80e681cb 0x32072c0e5009a 0x72c0e18a9717f6)) (q (w 0x98469e400d8022 0x792073c1cb1a7e 0x13406681cb052a 0x1c940b78d3c844b) (w 0x72c0008227144e 0x89403980cd009a 0x5bc0a381e482df 0x5be066804d0396))))) (q (q (q (q (w 0x239413c8e4102b5 0x72c0b78227028e 0x1c403980cd009a 0x7a20b7c22501ca) (w 0x51c00b41e58396 0x3340398bb103ca 0x2a1200bc04d0396 0x324012893517f2)) (q (w 0x384c072804d0396 0x1340e58951019a 0x113c04385b8804b 0x2444012892b102a) (w 0x5bc6ae8775002e 0x5e072807100e6 0x35cc0dd81f50281 0xcc412d81cb0f92))) (q (q (w 0xc432800906ee 0x2600b8281009a 0x9845ab825d110d 0x960e58e1502a2) (w 0xe7469f8a2701cd 0x72c0dd8abb00ee 0x2fec00780dc80e7 0x6ec10d81f504c2)) (q (w 0x1de0898d3e801f 0x1f41408073001e 0x104411a81730396 0x94140805b0e7a) (w 0x72c00b800900fa 0x1f3c33a400f809a 0x32600881cb00e7 0x2fec0798d071251)))) (q (q (q (w 0x1ec06480770376 0x3410d80df1912 0x40411a827f02ce 0x1cf414081bb0822) (w 0x1f46ae877500b6 0x1f401280710396 0x5c00780090396 0x2bac6074009809a)) (q (w 0x2fec63b8bf90726 0x72c2fb8b0f103e 0x2194198804d04b6 0x36001801719b6) (w 0x3e0d781e11331 0x960cb81911b7d 0x3c22f82f50895 0x14e029883e801f))) (q (q (w 0xf7c66c82b50299 0x1a046dd81a70d66 0x14c437803f0102 0x25bc40f818f107e) (w 0x72c198877d03b6 0xfe12d854d00e2 0x3401f8281002d 0xc026800910ca)) (q (w 0x3b4c0c7896e8013 0xfe63c8886801b 0x7146a98063110d 0x2a6c01f40539896) (w 0x72c513805302a2 0x237c2f78524807f 0x24401f825b0396 0x16c39e806911ba)))))) (q (q (q (q (q (w 0x13400480110396 0x6a004c0170502 0x26c0de401780aa 0x24468401b8b1e) (w 0x11452a857e807f 0x23546288d6b1106 0x44fd89b30966 0x64465854f0cee)) (q (w 0x260434a801b0f3e 0x211401f8281048e 0x209c100880303f6 0x218c04d802303fe) (w 0x209a00dc0090006 0x6c46381ff09e6 0x26c01182011006 0xe004800310c6))) (q (q (w 0x26001804710e9 0x172200dc00311f1 0x7dc0fc8e3512ba 0x5e407e81c70066) (w 0x1d3c3cf83d505c2 0xce08e8b088047 0xcc41c0803f8f92 0x6c03388e5008b)) (q (w 0xb8407e404d8012 0x1cf462084cb046a 0x2dc029c38100b6 0x18140b481c880ab) (w 0x2b0405580031e3a 0x18e2e981a316b2 0x18c5ac80110749 0x2012031c009009a)))) (q (q (q (w 0x99c53f40678412 0x1a1c285840680d3 0x1c4438687d30ece 0x3b0444c83b50766) (w 0x17742a685fd0bfe 0x18c034801a80ef 0x260401186d280d3 0x3ec3c080b10006)) (q (w 0x2ac00d838100d2 0x289c3b240238012 0x9f4551406984c2 0x7c4034836880fb) (w 0x2ac011801b0396 0x18d400d40098012 0x144c24f40238012 0x1dc1da8b210fd2))) (q (q (w 0x250c2a685fd1d82 0x261c3c4874f0f86 0x23946ae8981132a 0x96c00d854d0702) (w 0x183c03180090046 0x15340ec8b188013 0x984513807c8047 0x18e0e581f106d2)) (q (w 0x1a600483a50035 0x2b244e985891e11 0x261c4ca86810bf6 0x241c0807d8a9a) (w 0x2600d806904b6 0x23c2034c05f11b9 0x4e444540819b32 0x20a2048c2610386))))) (q (q (q (q (w 0xdcc08e8125045a 0xbec07e8805046a 0x16c39e84cb05c2 0x17842ed866e8157) (w 0xbec05288048193 0x2012055c4cb0156 0x23640d481f30246 0x9dc01640cd8006)) (q (w 0x28e02080a2805b 0x236206ec1fd03a5 0x219a06fc00302da 0x153418940e58422) (w 0x39c05b85a281cf 0x23ca05bc6950032 0x19b402a80bf817e 0x124400187ef0fa2))) (q (q (w 0x2dc00c80e70032 0xc004801301be 0x19a02ac0090d2a 0x132409483cf0a0e) (w 0xc3c474800311b2 0x2de001801310ca 0x9d4048c1f70121 0x3ce34a800881bf)) (q (w 0x12647e804911dd 0x14a07ec0550241 0x12407380fd014a 0x240098055016e) (w 0x14e07980190006 0xecc12682130885 0x66c2658c41076a 0x1f44064805b0e7a)))) (q (q (q (w 0x15a02ac3310fde 0x1c6c1c5870d076a 0x17fc342852b0476 0x1d0439e81330256) (w 0x16c3e48995130e 0x15e2a683311b7a 0x21e4565805304b6 0x21c442e886710ca)) (q (w 0x2de00180090026 0x94424825d0121 0x29bc5878f071056 0x11412d81cb0436) (w 0x2dc00180cd0662 0x279c011404580a6 0x2b2c1cb8637018a 0xa43d9402390ce))) (q (q (w 0xc00480130046 0x46400c4023808a 0x114029c0090d2a 0x37c29b8eb6808b) (w 0x72c12e806304b6 0x372406e811a80c7 0x114066833100c6 0x224a011c0230006)) (q (w 0x88c162825300a2 0xecc62085b50aae 0x1cf4099812b076a 0x16c3e4825b01b2) (w 0x21c47a082ef0662 0x21e4432886710ba 0x2fa022c0031596 0x15340248e11050e))))))) (q (q (q (q (q (q (w 0x62031c8fd11ea 0x26043cf806301e6 0x253c06340638006 0x17c36940918006) (w 0x2400980450122 0x18c45183810006 0x391413240918046 0x8c1c088a30122)) (q (w 0x2d3445e406380c6 0x117c27088ef0a6a 0x312c2cf85810892 0x4ac016806e8123) (w 0x96c00888f31496 0x12cc3a4402d9112 0x37240128f071bc2 0x24412d854d1092))) (q (q (w 0x96c307854d005a 0x1e243ba833111fa 0x72c3f787d11aba 0x4c011804511b2) (w 0xb603180030012 0x25c0078f1f11bd 0x362c16488db0b7e 0xaac150836b1642)) (q (w 0x4cc0958c3507e6 0x1f4414483550bfe 0x261c4ca87c30e5a 0x16c3f780d9100a) (w 0xbbc0f981eb1302 0x238447488dd0352 0xc0048013110a 0x18c12d80110046)))) (q (q (q (w 0xfa007c02d0702 0x114007803f8662 0xc00480130046 0x3e016838100c6) (w 0x3a009c1110031 0x186c03e402d80a6 0xdd2022c25b0006 0x3302029c1330472)) (q (w 0x1fbc3e8866f0d02 0x8c0dc85cd0662 0x3e007802d008a 0x22011c1fd152d) (w 0x3e2004c00f0502 0x228472282e30766 0xe047a08db90336 0x11fc2158994801f))) (q (q (w 0x647a0800f1c8a 0xbbc328400f8702 0xc066810c805b 0x72c12e8072808b) (w 0x2fc00c40638022 0x23d424880e50d2a 0x1ce024839680df 0xc026801f00de)) (q (w 0x23cc072806280df 0x37c42480250f7a 0x7c4338b0f1056 0xc46c83310012) (w 0x96026806f04b6 0x186c43280ab072d 0x940268003003e 0xe0402a406391d2))))) (q (q (q (q (w 0x18e012806300ab 0x2b2c42e805710f1 0x940268003003e 0x11419880c904b6) (w 0x963f787d100c6 0x72c13e8a271cb9 0x1be5868057814a 0x960318003004a)) (q (w 0x134001801f0851 0x8540ce401f804a 0x23a430d89a480c7 0xc46c89810e9e) (w 0x29c118407d804a 0x70423a8195017e 0x33c00c898b0576 0x1e7c2488695096e))) (q (q (w 0xc47e817d1302 0x32400f804d00e6 0x25bc3be87ef0fa2 0xcc4001800911f6) (w 0x2ada026c02500fa 0x2cf2039c94705de 0x26944dd8ec7039a 0x1cb44c0874f05de)) (q (w 0x24621883b700b6 0x36e4007805f0f69 0xedc039809110b2 0x3e4c0874f0862) (w 0x132048c5010e89 0x240128003001e 0x1402007c07d003e 0x1d140d28521021e)))) (q (q (q (w 0x108c1a1401f8b3e 0x3c1c29f83870d06 0x3fc0c38c3b0b52 0x20ac00f88f30312) (w 0x26043cf854d161e 0x1fbc3e88d5d0f12 0x212419888f51112 0x9e43be800d00a6)) (q (w 0x236447e88fb0662 0x9402d873d0006 0x96c00881cb0012 0x2c8400b404d801e) (w 0x74431882c90c32 0x1a14099812b186a 0x3b0435282890bfe 0xc30d88dd1b96))) (q (q (w 0x1f643e1874f0fde 0x2afc02d872d1302 0x2447388e11b7a 0x6ac0f581f305de) (w 0x96c0088003021a 0x134031800f11d2 0x5e012805b0e5a 0xed409582370139)) (q (w 0x1440a988b10766 0x22c13c877d12de 0x1f44064872d00da 0x1cf419880530fde) (w 0xbbc12d800900b6 0x8f4019887880a3 0x1df44b781530796 0xcc402889471bee)))))) (q (q (q (q (q (w 0x1cb40268063002e 0x3c004802500b6 0x23740338e1c801f 0x11c26488650906) (w 0x23a44c0800311b2 0xc46c88e91146 0x328a012c045002f 0x1a041aa8c35053a)) (q (w 0x372c06c89870bfe 0x2384442861b11ba 0x23a401282ef0022 0x26043ec88d903d6) (w 0x5c12d80090006 0x99c0078a7e802f 0x71200dc9430036 0x1bc43a402580ae))) (q (q (w 0xce00d8003008e 0x2c843f4862d1659 0xe044c3868100ee 0x3c47c8dcb0a9a) (w 0x26043ec87c30e9e 0x96c0018d5d0f12 0x250c00d80170066 0x24a007c00f0502)) (q (w 0x100c29940178256 0xca43c3836309c2 0xf2c171873f064e 0x1b3c4ca825b0022) (w 0x5c3e4401b80b6 0x37c200bc4970d7e 0x10406e827f10be 0x219c00788d90012)))) (q (q (q (w 0x202019c003008e 0x13647784bd1632 0x3946f480cf11f1 0x1e7c023804d0006) (w 0x1cf401988071302 0xc007835100b6 0x121c0f688ee809b 0x20ac75b855d023a)) (q (w 0xcc403804d01be 0x219c1a8805b0e7a 0x2364198800f008e 0x11c433806f0006) (w 0xce00181ad0006 0x212434a81f7003d 0x33c07f819511e6 0x9e4023886711f2))) (q (q (w 0x2364198896f0efa 0xc00488fb0066 0x108c2268378809b 0x15d43418f0704aa) (w 0x3fc0c381890b52 0x7c47984e91876 0x342a680531092 0x1340e5801104b6)) (q (w 0x1e2413c88f51112 0x16c39e8d5d0f26 0xcc43be87ef0fa2 0x2447d803311b2) (w 0x2c3c040400d8006 0x2364198800d1056 0x3600181ad0006 0x352426a80270069))))) (q (q (q (q (w 0xde42618b34804f 0x211c5dc86c50a32 0x824530832b100a 0x38742aa8559138e) (w 0x9fc577823511ba 0x1d3c39e82e1054a 0x260402d8db90336 0x24007800d06a2)) (q (w 0x219430d88e1110a 0xce0228003008e 0x2bbc376854d026d 0x36e41da82e10d7e) (w 0x8400180470da2 0x1f2402d873d138e 0x9fa010c00f0662 0x8d402a8a6d0082))) (q (q (w 0x3c02d873d138e 0xd4419880030012 0x116019800f001a 0x36e411a82e104fd) (w 0x341a88009138e 0xcc198805b0e7a 0x114001806f001e 0x2b2c1b282648067)) (q (w 0x198c2598b18808b 0xb8413f817f1806 0x244c08db90f3e 0x29ec00c828106a2) (w 0x136006800f0066 0x36e4170854d15dd 0x3400c8381001e 0xa04734405194f6)))) (q (q (q (w 0xc02681cb004a 0x157401040258066 0x1df469380ef15de 0x16c39e887110ba) (w 0xb84432819b0766 0x21dc56584cb05d2 0x240018047001e 0x11c0cf800d004a)) (q (w 0x153412f40218006 0x2b2c010825b0052 0x860018047001e 0x349c08e8ef91029) (w 0xe043f3802111ca 0x34012805b0e7a 0x20140348aee8067 0x52c1fe8090809b))) (q (q (w 0x192434a8019062a 0x166c2348c4a80a7 0x14c34a8019062a 0x3bc29883870096) (w 0xafc59c82231126 0x310406482130472 0x1341d983311a4e 0x1f9c01086490066)) (q (w 0x26043ec8d5d13ca 0x1fbc3e8805b0e7a 0x36e417482e305c2 0xe04007819b004a) (w 0xce00485b7001a 0x12e1c08a410335 0xcc02584b715dd 0x36e4170800f0702))))))))) (q (q (q (q (q (q (q (q (w 0x29c0134033801a 0xce0198050804f 0x27a025c03f11c9 0x72c06c82e1004e) (w 0x1d92013c3810022 0x3b421d840f1b8a 0x1ec26a80350b32 0x26ec664809f106e)) (q (w 0xc01383cb0d1e 0x239402d872d0396 0x3c01083810096 0x24019806d001a) (w 0x6c4884035804a 0x25bc10b838101b2 0x6e036825b0a9a 0x740468237002d))) (q (q (w 0x30fc44c89331222 0xf2c1da83b31376 0x1cb41c0825b0036 0x5e036827900b6) (w 0x5c01380351481 0x35743c4804b11ca 0x8400786490006 0xe0401280090066)) (q (w 0x17bc1444009801a 0x8400688dd0502 0x1fbc12d80110396 0xa02007c0330012) (w 0xe04004800f007e 0x260198021001a 0x36001804710c6 0x3e0068009005d)))) (q (q (q (w 0x2faa00bc0090135 0x24468401b99be 0x57c0cc85c4803b 0x2fb43f1858f02f6) (w 0x35744f286fd076e 0xa8a010c9810e9e 0x1a6c0168daf08ee 0x1eb43df85cf0cde)) (q (w 0x1f446b786c50736 0xed41c687c30e5a 0x260402d87ef0766 0x96177895b1e82) (w 0x3d0439683b303dd 0x9e177805b12b6 0x230400180251185 0x9600488cd1102))) (q (q (w 0xecc1c68475020d 0x5f471180cf04e2 0x232c013895b1e82 0x230c3078025029e) (w 0x233444088c10006 0x2446a800f0012 0x34400e4025803a 0x232c5ef838e804f)) (q (w 0x124434a8037004e 0x7425b88810c1e 0x15ec0dc40278012 0x9400e800f004e) (w 0x160c6a386b0804b 0x162455f81c11196 0x1a540678dbd006e 0x7425b88cd0922))))) (q (q (q (q (w 0x34e446982810012 0x9400e800f0012 0x2e2012c0090136 0x2f1c1ff895505ea) (w 0xb92013c00108be 0x339c711402d8a1a 0xc4618025001e 0x388a019c00911aa)) (q (w 0x26c01940358976 0x14e400e40338012 0xd045ae403f8066 0x17640c1850507a6) (w 0x11d42c483890636 0x11fc589842d0966 0x1f6400e80371436 0x35744f28aff0b36))) (q (q (w 0x9446389810e9e 0x233400188c3001e 0xcc00488c11102 0xfe00e8695007e) (w 0x262c59a8aff0059 0x1d3c3cf83391862 0x260404382ed097a 0x230446688c71006)) (q (w 0x9400480031186 0xb6007856b007e 0x1bb479180ef0269 0xb0420284930cbe) (w 0x2c4c2d485250966 0xcc01b8a1b08fe 0x1e2446680031186 0x1e7c57f8d5d0f26)))) (q (q (q (w 0x2401288c71302 0x12f41428c96806f 0xdc02f8803010e 0x1ad40108773108a) (w 0x220446688c71196 0x2400188c31182 0x7400681ab004a 0x5c016800f0066)) (q (w 0xe64001c01d0502 0x3614180028013 0xa007c3af0005 0x8841d640178cb2) (w 0xc1d7801d8006 0x1d1445d8bc48043 0xc62583ad0b3e 0xb619d8002804b))) (q (q (w 0xa019c28b0005 0x2a400140378526 0x11e2d68002807f 0xa025c3ab0005) (w 0x684001404d875a 0x14e0b2800280a3 0xa02ac9d70005 0x17a400140579832)) (q (w 0x18e540800280bf 0xa033cb3f0005 0x2461a40699776 0x1be1d8800280db) (w 0xa03bc1bf0005 0x814001407d953a 0x21e3c280028103 0xa045cb1f0005)))))) (q (q (q (q (q (w 0x424001408d849e 0x25e13180028123 0xa04ec26d0005 0x9ac00140a58452) (w 0xc601880028153 0xa055c2490005 0x2e9400140b78882 0x2e600483e48007)) (q (w 0x79a004c0090029 0x49c468401582ea 0x304c2e886b2818b 0x1342cf89fb0e8a) (w 0x29ec0da8018818f 0xef41a582d4819b 0x20fc0be8db90aaa 0x21c443383130df6))) (q (q (w 0x334431887910ba 0x3401080c7002e 0xf2406180e6819b 0x5ac12240c38032) (w 0x29ec04880c2819f 0x30e0078021019a 0x2446f380c7001d 0x30c010800d0022)) (q (w 0x2440128de6801b 0x3c00680c30022 0x30e792823e801b 0x31e00c854d11ed) (w 0x356c01e85611a5d 0xb840208291041e 0x1284021403d80a6 0x2d641b68545094e)))) (q (q (q (w 0x1a42c08a630482 0x27460f8105005a 0xfc0268053001a 0xd1456b8dea8087) (w 0x13402180b3000e 0x28407140cd801a 0x2cd41068e070966 0x1e42c4803d13be)) (q (w 0x166c6f5853b0a82 0x8ac02f80251412 0x298c1a283590302 0x1e7c02980070cea) (w 0x33447c803f1302 0x10c00383450302 0x96026800d014a 0x1dc06185c114c5))) (q (q (w 0x14c0268025008e 0x96007800d007e 0xf60e581011cd1 0x2342006c00d004a) (w 0x105c00c854d0f82 0x33c5f584d90802 0x23404b80770166 0x1da012c03f002e)) (q (w 0x5c5368097019e 0x10c00680248087 0x752012c00f0042 0x203c408880b022e) (w 0x13646c687fd1006 0x26043cf805b019e 0x1dc47c84830182 0x260400b817d012e))))) (q (q (q (q (w 0x6454580c68087 0x944775815715fe 0x24bc46a891514f6 0x10c450893b10f2) (w 0x16c4ce8021001a 0x35743c489810f3e 0x8400b8e69004a 0x96193804c8043)) (q (w 0x344c00a846713c5 0x2b0431b808100fa 0x3401080a5007e 0x24ac0048836802b) (w 0x234443a88991266 0xddc02a820b031a 0x34081810107b6 0x19a2004c021014a))) (q (q (w 0xde438f86c50656 0x24cc40a844d05ee 0x3c431682190c32 0xa942ac80eb0aaa) (w 0x99439e87b705c2 0x16c35a8db91b0a 0x24ac05188f90702 0x3a021c00f04de)) (q (w 0x10c468404784de 0x28c004800d10ea 0x1da021c021002a 0x294403d801b0186) (w 0x2b5c2cc401b94f6 0x14e04b868f0166 0x139a00dc1310035 0x15642288cb1436)))) (q (q (q (w 0x14c02a801b087d 0x340218a7b0032 0x540518009011a 0x40453640098042) (w 0x8405180090396 0x18b413782ce8013 0x6e03880f1001e 0x18b416780eb04c9)) (q (w 0xe04007826f01e2 0x8400d88f911a2 0x5600a8009001a 0x37646c68085015d) (w 0x10447c892b0996 0x8400a82e10206 0x24006805b133a 0x26010803d10ea))) (q (q (w 0x2d62006c54d052d 0x312200ac0090152 0x8cc0e4885f004a 0x2ac00a80970162) (w 0xf6a004c009005e 0xa0200ac34506ae 0x6e0078009003a 0x2cc2fc8177095d)) (q (w 0x27200ec0b50832 0x32c284801d0006 0x16dc028801b0012 0xa7c504401d807e) (w 0x2434a801902c2 0xfc2db80510036 0x142200ec04d003a 0x73c0b0809d0006))))))) (q (q (q (q (q (q (w 0x40453680410146 0x16dc00e81cb0022 0x6c004803f00a2 0xe0048281001e) (w 0x2402880310501 0x262a001c00f0006 0x1a8a004cb35088a 0xb9c32683790dde)) (q (w 0x250c28284c1098a 0x102c1c882c902ba 0x12cc25684a900f6 0xc5c1ed83770012) (w 0x2440088bf9040e 0x1ca44c087d90496 0x1fbc3e880c90d6a 0x35c26f401b8006))) (q (q (w 0x24413780030036 0x38200dc069000e 0x342c1ed800904d2 0x445fc8207062e) (w 0x255c40a40098122 0x1ca40ad8d231286 0x6c05e80090d6a 0x564310863d00d2)) (q (w 0xc1dd85e70566 0xd14005800704de 0x3c02685f1064e 0x2d6431a8d988013) (w 0x153409882b88037 0xa00ec0191186 0x39a200dc0090036 0x23f2004c01b0012)))) (q (q (q (w 0xc9c025401b8caa 0x379c00f8e508043 0x562017c0110396 0x157c1a286050016) (w 0xc6007804d1082 0x2401ec6370775 0x1a1430086a2807f 0x123c54485590f5e)) (q (w 0x185c30c805904ca 0x29440db862d018a 0xb8c16182bf0776 0x8dc1c08db91282) (w 0x357436682130472 0x1ad43db89810fb2 0x116416640418006 0xccc5ae812d03a2))) (q (q (w 0x271c6dc824b06e6 0x24cc4a089350702 0xd440208e931132 0x1b2435a87290c92) (w 0x10646880030fde 0x21d2010c26f0041 0xc401f88f90082 0xdca004c0030012)) (q (w 0x3a4c6dc8b39091e 0x319c6ec890d111a 0x22404a87ef0d92 0x261468008807f) (w 0xc92020c0911cd1 0xf7416480db1822 0x2441ed82e1030a 0xdc016821f04de))))) (q (q (q (q (w 0x240078063009a 0xde00186b50e52 0xc4a188a311f1 0xba447e4037806e) (w 0x10e11b8c3f05d6 0x37d201bc03711a1 0x2401b804d06b6 0x1341ad8cc0806f)) (q (w 0x172025c0370012 0x18c1ed4051824e 0x9ec11b82a680a7 0x16141658a5104e6) (w 0x116202ac6b50e52 0x14a02cc2c300a2 0x20546dc88f9063a 0x22641a380550106))) (q (q (w 0x1b43eb40559266 0x29440db848f02e2 0x2ce417482e300b2 0xb8402988f916ba) (w 0x24cc43a894100aa 0xdc00483471132 0x26043a78d5d0d9a 0xc02587ef0d92)) (q (w 0x44020400991a2 0x1ec2c240098012 0x1064518654806f 0x12e10a819d1111) (w 0x16c4ce85f3072d 0xbbc09d83f280a7 0x1f0c3a7895b05f2 0x15602d872d1302)))) (q (q (q (w 0x16c39e802106e9 0x10c71882c68043 0xd2402a88f50042 0x1441ba837308b2) (w 0x1cb4025873d011e 0x10040aa402180b6 0x112423884b108a6 0x36f455f818b0c2e)) (q (w 0x1f0c1ae84f48087 0xdec3e440519302 0x1db40218a890656 0x23c044807b03c6) (w 0x8dc16281b3012a 0x109419640438006 0x1f2429a8c3d0a1e 0x10c07a80f71372))) (q (q (w 0x4ec02886310c5e 0x1f0c01082c3058a 0x12c6ae87891302 0x6cc001805b0e5a) (w 0x14c34a80190036 0x245200dc0030012 0x8604a88ef1146 0x8400d807311f5)) (q (w 0x6e4c0874f0006 0x1a541f6854d0031 0x1ec40384d5095e 0xdca010c0030106) (w 0xb0c6dc40438702 0x16c39e804300a3 0x14c01081b30006 0x23bc028803e8043)))))) (q (q (q (q (q (w 0x6c010803f812a 0x2405b80090006 0x294409883968037 0x6e004801b0043) (w 0x2b2c34a842d10d9 0x6e004801b016e 0xa3a021c4290005 0x162446581d107de)) (q (w 0x10b4589800d0712 0x1a5400c812f0672 0x42c174888114a2 0x146001805b119a) (w 0x574589868d160d 0x6432186410ace 0x231c34a8b4f1e8a 0x6dc53b80ef00a2))) (q (q (w 0x1b344f2880305c2 0x29442d5810b157e 0x230c6de8d5d00b6 0x22044318009016e) (w 0xc00d88d3119a 0x1ac05b88c280a3 0x235400188cd1102 0x218c004805100a7)) (q (w 0x22d429940518036 0x286c2008b130a5e 0x2b0c03d84d5095e 0x1e244c0879f10c6) (w 0x33b434a80191aba 0xc00d800900a2 0xbcc6c0851880ab 0x388c58984c5001a)))) (q (q (q (w 0xbbc4668881071a 0xc7a0895b069e 0x1e7c02a88d5001b 0x2dc00c88c31302) (w 0x14403d8ced0d2a 0x24001801b10c6 0x2dc1d288668037 0x10a028c0090036)) (q (w 0x10e0288009016e 0x22013cea3004d 0x22010c0430042 0xfc01040518d2a) (w 0xc0218009016e 0x1ec01380be8043 0x23d424880030b4a 0x84004801b016e))) (q (q (w 0x8602180510032 0x8402180410005 0x8600d8021074a 0x4a01fc06b0005) (w 0x181417085150f4e 0xc67680530d2a 0x230c466888110c6 0x84004801b016e)) (q (w 0x220401f88628027 0x2405b88c3119a 0x1c8c1c7403f8042 0x10600c88811436) (w 0x235431b803b1196 0x124400d860f007e 0x8400480130d2a 0x35744f2800c807f))))) (q (q (q (q (w 0x235431b8040801b 0x1ec01388cb001a 0x124434a8019007e 0x8443188c30026) (w 0xc00d860f016e 0x3601780098012 0x2446f3801f1c05 0x4e00480110396)) (q (w 0x1fbc04880110039 0x77c00480130022 0x24c24e40138012 0x3c1c546812b0582) (w 0x2b2c19a82a90a9a 0x35744c087750fb2 0x26c006886f09d2 0x2174004825b0022))) (q (q (w 0xc43c886710e2 0x6e0098ebd10d6 0x1d9c32984c106fd 0xcdc03681b10556) (w 0x17fc2fe8355001a 0x372c76086a5151a 0x21c442e809b1596 0x1e2443382ef03d6)) (q (w 0x1f0c02d87551aba 0x124400189810fb2 0x4c004825b0a9a 0x3600988790036) (w 0x1a9434080290d5d 0x26043ec854d1596 0x4c004825b001a 0x2600480110122)))) (q (q (q (w 0x360e2809900dd 0x4e0048c251692 0x6e4778de917dd 0xc05d8c1f0391) (w 0x22c1378036803b 0x86177801f801e 0x2400ec01d0099 0x6e00d88fc804f)) (q (w 0x2640e480230389 0xd1411781588047 0x15a014c04d001e 0xde004802f8396) (w 0x162409f89e51c1d 0x19fc2c181c91aba 0x1bc007806500c2 0x2984661403f8012))) (q (q (w 0x23bc47e801b1c22 0xd601a848c8037 0x4c12b81fd12b9 0x2bfc265894f05c6) (w 0x6c24680351922 0x1f646ae89e50012 0x16c396804b1302 0x3222009c003007e)) (q (w 0x39143c0898b0046 0x4c00c8049006a 0x25da009c0090006 0x395c78a885f1b1e) (w 0x2c642a6879f004e 0x2c00488c314de 0x231c4b480388037 0x3b1c717874f0ea2)))))))) (q (q (q (q (q (w 0x9e177854d10be 0x2c72b80bb17ad 0x3ec013801a8073 0x6e00180090072) (w 0x6c00c80351b31 0x24001801301f6 0x333442f811e8027 0x4740a2813d0032)) (q (w 0x230c537802b0392 0x95a00dc00711fa 0x206417182591c8a 0x235457f8b4507aa) (w 0x1d543ec88a11922 0x260401a848d13ca 0x4c00d8d5d00b6 0xaea009c0090006))) (q (q (w 0x13c4f2882b1cae 0x24000806f1aba 0x642a688c30026 0x3a415d401b9b32) (w 0x14944f2882b023a 0x6c4798d5d009e 0x230c6cc80190a9a 0x250a00dc0130012)) (q (w 0x4fc42f86951e82 0x8407d40279a6a 0xc013802180de 0x9e00d80130012) (w 0x2400180010041 0x10d44518c908003 0x2a5c4a781f70996 0x279469a87070046)))) (q (q (q (w 0x9c00080211aba 0x4c00480030036 0x1e245238a4a8003 0x94101401b9aba) (w 0x642a6885f0036 0x3a7c750811d027a 0x2400180130002 0x2b1433f4001806e)) (q (w 0x3c037806500c2 0x105441b40138012 0x244449988991256 0x307c026401b91a2) (w 0x96043806e8043 0x72408e813f0035 0x3c037806111f2 0x1a5400980090006))) (q (q (w 0x7dc2a68a3a8037 0x8c0e481c50292 0x24007806f00c2 0x4e00d80190026) (w 0x224400dc159001d 0x354069869519f2 0x72400580bb184a 0xc6c50440278286)) (q (w 0x7425985891a1e 0x2c4c58adf009a 0xe40008027199a 0x2d6400180090026) (w 0x240098001004e 0x8ac0b140138006 0x9640018605007a 0x76004800f0066))))) (q (q (q (q (w 0x196c26d82430825 0x2d6427c807502c6 0xcc00080030c0a 0x19fc310862308b6) (w 0x4c00e8007001e 0xbb440a401d8002 0x1ec34a8d990b0a 0x9bc0a282590392)) (q (w 0x2e2423f4027801e 0x432e86370bd6 0x9c00c865d0ba6 0x40048003003a) (w 0x1400180290026 0x15da009c013000e 0x724053807509a2 0x4c012800300ce))) (q (q (w 0x2a7a00ec0090002 0x746808e9f0aee 0x7600080130012 0x34d403285430961) (w 0x210400781590326 0x400980090006 0x1fc5e04025803a 0x640098021001e)) (q (w 0x210400d4021804a 0x2400180211a6a 0x600e80010026 0x400280070051) (w 0x601b8003003a 0x80408a4013816e 0x3c02b801504de 0x4c0048003009a)))) (w 0x80405d40138002 0x2c0a18c250392 0x400480030026 0x5c0010122)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1572979),(1,46),(4,1294451),(5,13825523827),(6,720663361352769670),(7,170),(8,1761313),(11,1581170),(12,1753174),(15,87421039804463),(17,117658415669387),(20,1053922586415489071),(22,12148170899),(23,1302561),(24,1085473625148907567),(29,132506923524303),(34,864777997524402206),(35,43),(38,178),(43,1310879),(45,432),(47,12416335987),(72,1753281),(79,126456723275809),(92,282276625491972282262648782879),(173,8486430094597690875946),(194,1080963428250681391),(235,117658348617751),(238,70730646913613844368941103),(270,94018043199622),(300,118208171483271),(306,5906038816),(320,1892466),(418,98968060182643),(424,1974445),(509,50033617788953),(534,5838929952),(689,963857191877173278),(794,1080990358768574496),(828,134702188085363),(938,3547457),(946,126453636219014),(985,16175161564),(996,30790016974870),(1071,12886147129),(1205,1035911483017846807),(1315,986336702744494102),(1341,1761394),(1362,117657945448502),(1508,121510666248348),(1596,87421443252359),(1638,14362542169),(1689,7637861857213501554830),(1690,113810125013131),(1736,11806564761258609205280),(1824,1080990364070191151),(1825,118210453299353),(1832,105563720712225),(1835,87421443268753),(1844,126456723390497),(1872,118211392823431),(1901,132506923614408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x17c1ed81850689 0xc0038259009a 0x4e00080090016 0x18dc02686790d59) (w 0x1400180290026 0x4048800b000e 0x2b40328d32800b 0x1e007821d1a6a)) (q (w 0x7c01680311c81 0x13402b8201000e 0x400180050012 0x247218ea10d2a) (w 0x404880050002 0xa02002ca7b0003 0x25ac3e440078002 0x23ca004c04d064e))) (q (q (w 0x2e433882b07f6 0xa009c56310dd 0x6200ac0010172 0x1466681d7148e) (w 0x209c1fd88ca8037 0x6c0058013002a 0x394442f80050032 0x29ec00480188017)) (q (w 0x26003800110be 0x2453d8aa504c9 0x2a004c00110be 0x2600481cb00ae) (w 0x24005c001002d 0x4e00388f88013 0x2e200ac0071cd1 0x4c00280190702)))) (q (q (q (w 0x1c46880030002 0x4e00a8001008a 0x395c63c80230ec9 0x7dc02b40158012) (w 0x18d447c40178012 0x31e472b800c8037 0x26009800903fa 0x3600180070035)) (q (w 0x3400880070029 0x1c006809f0026 0x56c1e3842c801b 0xc02d87551b22) (w 0x1400c88f9008e 0x3b6a002c0070012 0x5c01d87b31792 0x4c0068005000e))) (q (w 0xd440ee800e8013 0x24001800114f6 0xbc0068005000e 0xb0026) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h48 h51 h55 h59 h60 h61 h77 h91 h94 h95 h97 h112 h123 h124 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3900,(R u1 Z11 1),(R u1 Z11 1)⟩,Z811,Z1746,(R Z2670 u51 51)⟩,⟨⟨Z306,(R Z3983 u91 91),Z306,Z306⟩,Z1048,(R u98 Z1937 98),Z2965⟩,⟨⟨(R u65 Z446 65),Z4081,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1211,(R Z2114 u97 97),Z3462⟩,⟨Z632,(R u60 Z1401 60),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3710⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3920,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z866 65) 82),Z1799,Z2736⟩,⟨⟨Z332,Z4009,Z332,Z332⟩,(R u18 Z1081 18),Z1985,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨Z518,Z4119,Z518,Z518⟩,Z1230,(R u98 Z2152 98),Z3524⟩,⟨(R (R Z718 u77 77) u94 94),Z1464,(R u126 Z2374 126),Z3760⟩⟩,⟨⟨⟨Z185,Z3942,Z185,Z185⟩,Z950,(R u98 Z1839 98),(R u126 Z2793 126)⟩,⟨⟨Z363,(R Z4034 u91 91),Z363,Z363⟩,Z1132,(R u48 Z2025 48),Z3325⟩,⟨⟨Z547,(R Z4153 u51 51),Z547,Z547⟩,Z1280,(R u123 Z2212 123),Z3591⟩,⟨(R (R Z772 u77 77) u111 111),(R Z1525 u62 62),(R u48 Z2453 48),Z3823⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3963,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1000 82),Z1893,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z402,Z4057,Z402,Z402⟩,Z1182,Z2064,Z3385⟩,⟨Z607,(R u82 Z1334 82),Z2258,Z3639⟩,⟨Z788,(R (R Z1657 u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,Z820,(R Z1770 u51 51),(R Z2695 u124 124)⟩,⟨⟨Z314,Z3987,Z314,Z314⟩,Z1057,(R u98 Z1944 98),(R u126 Z2997 126)⟩,⟨⟨Z472,Z4103,Z472,Z472⟩,Z1215,(R u34 Z2122 34),Z3467⟩,⟨Z638,(R u60 Z1407 60),Z2329,Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z906 82),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z336,(R Z4017 u91 91),Z336,Z336⟩,(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),(R u126 Z3220 126)⟩,⟨⟨Z525,Z4126,Z525,Z525⟩,Z1236,(R u98 Z2161 98),Z3540⟩,⟨(R Z723 u94 94),(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3765⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3946,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z967 u91 91),Z1852,Z2859⟩,⟨⟨Z379,(R Z4039 u91 91),Z379,Z379⟩,(R (R Z1153 u31 31) u55 55),(R u48 Z2031 48),Z3333⟩,⟨⟨(R Z562 u91 91),Z4159,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u18 Z1290 18),(R u48 Z2224 48),Z3602⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),Z1618,(R (R u48 Z2460 48) u64 64),Z3831⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3967,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1010 82),(R Z1901 u97 97),Z2921⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,Z1187,Z2076,Z3412⟩,⟨Z615,Z1349,(R (R Z2275 u112 112) u124 124),Z3651⟩,⟨(R u48 Z792 48),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3910,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z829 u112 112),Z1780,Z2707⟩,⟨⟨Z318,Z3995,Z318,Z318⟩,Z1065,Z1958,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z489,(R Z4108 u51 51),Z489,Z489⟩,Z1222,(R u34 Z2132 34),Z3491⟩,⟨Z675,Z1432,(R u48 Z2342 48),Z3737⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z914 82),(R u34 Z1814 34),Z2757⟩,⟨⟨Z343,Z4023,Z343,Z343⟩,(R u82 Z1108 82),(R (R Z2010 u111 111) u119 119),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,Z1248,Z2185,Z3553⟩,⟨Z729,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u63 Z2396 63),Z3794⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3953,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z973 18),Z1867,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z384,(R (R Z4044 u51 51) u91 91),Z384,Z384⟩,Z1158,Z2043,Z3341⟩,⟨Z584,(R u18 Z1302 18),(R u60 Z2231 60),Z3616⟩,⟨Z780,(R (R Z1629 u31 31) u64 64),(R Z2512 u51 51),Z3837⟩⟩,⟨⟨⟨Z287,Z3973,Z287,Z287⟩,Z1025,(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4068,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1192,Z2086,Z3428⟩,⟨Z620,(R (R Z1364 u31 31) u59 59),Z2285,Z3680⟩,⟨(R u48 Z796 48),(R u34 Z1719 34),(R u123 Z2629 123),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3914,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 (R u1 Z840 1) 18),Z1791,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z328,(R Z4005 u51 51),Z328,Z328⟩,Z1072,(R Z1979 u55 55),(R u60 Z3085 60)⟩,⟨⟨(R Z509 u66 66),Z4114,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1226,Z2140,Z3498⟩,⟨Z694,Z1447,Z2362,Z3746⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3935,(R Z165 u2 2),(R Z165 u2 2)⟩,Z934,(R u98 Z1828 98),Z2782⟩,⟨⟨Z347,(R Z4028 u51 51),Z347,Z347⟩,(R u82 Z1121 82),Z2017,Z3318⟩,⟨⟨Z539,Z4144,Z539,Z539⟩,Z1260,(R Z2196 u59 59),Z3575⟩,⟨(R Z749 u31 31),Z1506,(R u63 Z2402 63),Z3810⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3957,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z986 18),Z1881,Z2901⟩,⟨⟨Z391,Z4050,Z391,Z391⟩,(R (R Z1177 u95 95) u119 119),Z2056,Z3372⟩,⟨Z594,(R u82 Z1322 82),(R u60 (R u48 Z2240 48) 60),Z3632⟩,⟨(R u48 Z784 48),(R (R Z1653 u94 94) u95 95),(R Z2539 u97 97),Z3858⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3977,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1038,(R u34 Z1918 34),Z2948⟩,⟨⟨(R u1 Z426 1),(R Z4073 u51 51),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1200,Z2096,Z3439⟩,⟨Z626,Z1395,(R Z2300 u61 61),Z3697⟩,⟨Z805,(R u98 Z1739 98),(R Z2643 u119 119),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3901 u91 91),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z814,Z1751,Z2679⟩,⟨⟨Z308,(R Z3984 u91 91),Z308,Z308⟩,Z1051,(R u98 Z1938 98),(R u60 Z2968 60)⟩,⟨⟨(R u65 Z447 65),(R Z4091 u51 51),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1212,(R Z2115 u97 97),Z3463⟩,⟨Z633,(R u60 Z1403 60),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3921,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2745⟩,⟨⟨Z333,Z4010,Z333,Z333⟩,(R u18 Z1083 18),Z1988,(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨Z519,Z4120,Z519,Z519⟩,Z1231,(R u98 Z2154 98),Z3536⟩,⟨(R Z719 u77 77),(R (R Z1469 u31 31) u61 61),(R u126 Z2375 126),Z3762⟩⟩,⟨⟨⟨Z186,Z3943,Z186,Z186⟩,Z953,(R u98 Z1840 98),(R u126 Z2794 126)⟩,⟨⟨Z372,(R Z4035 u91 91),Z372,Z372⟩,Z1135,(R u48 Z2026 48),Z3327⟩,⟨⟨Z551,(R Z4154 u51 51),Z551,Z551⟩,(R Z1283 u91 91),(R u123 Z2216 123),Z3595⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R Z1526 u62 62),(R (R u48 Z2456 48) u64 64),Z3826⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3964 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1007 82),Z1894,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z403,Z4058,Z403,Z403⟩,Z1184,Z2065,Z3392⟩,⟨Z612,(R Z1337 u94 94),(R (R Z2270 u112 112) u124 124),Z3641⟩,⟨Z789,(R (R Z1658 u94 94) u128 128),(R u98 (R u82 Z2577 82) 98),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3906,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z825 u112 112),Z1777,(R Z2697 u124 124)⟩,⟨⟨Z315,Z3988,Z315,Z315⟩,Z1058,(R u98 Z1948 98),(R u126 Z2998 126)⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,Z1216,(R u34 Z2125 34),Z3473⟩,⟨Z643,Z1411,(R u48 Z2330 48),Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3925,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z907 82),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z340,Z4019,Z340,Z340⟩,(R u18 Z1094 18),(R Z2006 u111 111),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z528,(R Z4127 u51 51),Z528,Z528⟩,Z1239,(R u98 Z2163 98),Z3542⟩,⟨Z724,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 (R u48 Z2390 48) 63),Z3773⟩⟩,⟨⟨⟨Z194,Z3949,Z194,Z194⟩,Z970,Z1854,Z2875⟩,⟨⟨Z380,(R Z4040 u91 91),Z380,Z380⟩,(R (R Z1154 u31 31) u55 55),Z2034,Z3335⟩,⟨⟨(R Z564 u91 91),Z4162,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u18 Z1293 18),(R u48 Z2228 48),Z3603⟩,⟨Z777,Z1620,(R (R u48 Z2461 48) u64 64),Z3832⟩⟩,⟨⟨⟨Z275,Z3969,Z275,Z275⟩,(R u82 Z1011 82),(R Z1903 u97 97),Z2922⟩,⟨⟨(R u1 Z411 1),Z4062,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1189,Z2077,Z3417⟩,⟨Z616,Z1355,Z2276,Z3661⟩,⟨(R u48 Z793 48),(R u34 (R u1 Z1669 1) 34),(R u123 Z2622 123),Z3881⟩⟩⟩,⟨⟨⟨⟨Z88,Z3911,Z88,Z88⟩,(R u18 (R u1 Z833 1) 18),Z1782,Z2710⟩,⟨⟨Z319,Z3996,Z319,Z319⟩,Z1069,Z1959,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z495,Z4109,Z495,Z495⟩,Z1223,(R u34 Z2134 34),Z3493⟩,⟨Z680,Z1437,(R u48 Z2344 48),Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3932,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1815 34),(R Z2778 u62 62)⟩,⟨⟨Z344,Z4024,Z344,Z344⟩,(R u82 Z1109 82),Z2011,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨Z532,(R Z4141 u51 51),Z532,Z532⟩,Z1251,(R Z2191 u59 59),Z3560⟩,⟨Z735,Z1501,(R u63 Z2398 63),Z3800⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3954,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z981 18),Z1874,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z387,(R Z4045 u91 91),Z387,Z387⟩,Z1161,Z2044,Z3352⟩,⟨Z588,(R u18 Z1303 18),(R u60 Z2233 60),Z3618⟩,⟨(R u48 Z781 48),(R (R Z1630 u31 31) u64 64),Z2525,Z3847⟩⟩,⟨⟨⟨Z288,Z3974,Z288,Z288⟩,Z1027,(R u34 Z1912 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4069,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1196,Z2088,Z3432⟩,⟨Z621,(R (R Z1366 u31 31) u59 59),Z2294,Z3684⟩,⟨(R u48 Z797 48),(R u34 (R Z1729 u2 2) 34),Z2630,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3915,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z859 65) 82),(R Z1794 u97 97),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z329,(R Z4006 u51 51),Z329,Z329⟩,Z1074,(R Z1982 u55 55),(R u60 Z3086 60)⟩,⟨⟨(R Z510 u66 66),Z4116,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1227,(R u98 Z2145 98),Z3500⟩,⟨Z695,Z1452,(R u126 Z2363 126),Z3749⟩⟩,⟨⟨⟨Z172,Z3936,Z172,Z172⟩,(R Z940 u51 51),(R u98 Z1829 98),Z2783⟩,⟨⟨Z349,Z4029,Z349,Z349⟩,(R Z1126 u94 94),(R u48 Z2019 48),Z3319⟩,⟨⟨Z542,Z4145,Z542,Z542⟩,Z1267,(R u123 Z2199 123),Z3578⟩,⟨(R Z750 u31 31),Z1508,(R u48 Z2446 48),Z3813⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3958,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z997 82),Z1886,Z2904⟩,⟨⟨Z399,Z4053,Z399,Z399⟩,(R (R Z1179 u95 95) u119 119),(R Z2059 u112 112),Z3375⟩,⟨Z595,(R u82 Z1323 82),(R u48 Z2241 48),Z3633⟩,⟨Z785,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3860⟩⟩,⟨⟨⟨Z300,Z3978,Z300,Z300⟩,Z1039,(R u34 Z1922 34),(R u123 Z2952 123)⟩,⟨⟨(R u65 Z434 65),Z4074,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,Z2097,Z3445⟩,⟨Z628,(R u60 Z1398 60),(R Z2302 u61 61),Z3703⟩,⟨Z806,(R u98 Z1740 98),Z2647,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3902,(R u65 Z24 65),(R u65 Z24 65)⟩,Z815,Z1764,Z2680⟩,⟨⟨Z309,Z3985,Z309,Z309⟩,Z1052,(R u98 Z1942 98),(R u60 Z2969 60)⟩,⟨⟨(R u65 Z452 65),Z4095,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1213,Z2117,Z3464⟩,⟨Z634,(R u60 Z1404 60),(R (R Z2327 u77 77) u125 125),Z3718⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3922,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z901 82),(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z334,Z4011,Z334,Z334⟩,(R u18 Z1087 18),Z1991,(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,Z1234,(R u98 Z2157 98),Z3538⟩,⟨(R (R Z720 u77 77) u94 94),(R (R Z1470 u31 31) u61 61),(R Z2377 u112 112),Z3763⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3944 u91 91),(R Z188 u66 66),(R Z188 u66 66)⟩,Z962,(R u98 Z1841 98),Z2795⟩,⟨⟨Z377,(R Z4036 u91 91),Z377,Z377⟩,Z1141,(R u48 Z2028 48),Z3328⟩,⟨⟨Z556,(R Z4155 u51 51),Z556,Z556⟩,(R Z1285 u91 91),(R Z2218 u111 111),Z3596⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z1606,(R (R u48 Z2458 48) u64 64),Z3829⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3965,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1008 82),Z1898,Z2912⟩,⟨⟨Z404,(R Z4059 u51 51),Z404,Z404⟩,Z1185,Z2067,Z3397⟩,⟨Z613,Z1343,(R (R Z2272 u112 112) u124 124),Z3642⟩,⟨(R u48 Z790 48),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3907,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z826 u112 112),Z1778,(R Z2699 u124 124)⟩,⟨⟨Z316,Z3993,Z316,Z316⟩,Z1063,(R u98 Z1950 98),(R u126 Z3010 126)⟩,⟨⟨(R Z484 u2 2),Z4106,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1217,(R u34 Z2128 34),Z3488⟩,⟨Z671,(R u60 Z1412 60),(R u48 Z2331 48),Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3928,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z909 82),(R u34 Z1812 34),Z2753⟩,⟨⟨Z341,Z4020,Z341,Z341⟩,(R u18 Z1095 18),(R (R Z2008 u111 111) u119 119),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z529,Z4128,Z529,Z529⟩,Z1242,Z2166,Z3543⟩,⟨Z725,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R u63 (R u48 Z2392 48) 63),Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3950,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z971 18),Z1860,Z2878⟩,⟨⟨Z382,(R Z4042 u91 91),Z382,Z382⟩,(R (R Z1155 u31 31) u55 55),Z2040,Z3337⟩,⟨Z565,(R u18 Z1297 18),(R u60 (R u48 Z2229 48) 60),Z3613⟩,⟨Z778,Z1623,Z2488,Z3833⟩⟩,⟨⟨⟨Z281,Z3970,Z281,Z281⟩,Z1021,(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4065,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1190,Z2080,Z3422⟩,⟨Z617,(R Z1362 u31 31),Z2281,Z3665⟩,⟨Z794,(R u34 Z1714 34),Z2624,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3912 u51 51),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z836 1) 18),Z1789,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z320,Z3997,Z320,Z320⟩,Z1070,Z1962,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,Z1224,(R u34 Z2135 34),Z3495⟩,⟨Z681,(R (R Z1442 u91 91) u124 124),(R Z2354 u62 62),Z3741⟩⟩,⟨⟨⟨Z139,Z3933,Z139,Z139⟩,Z917,(R u98 Z1826 98),(R Z2779 u62 62)⟩,⟨⟨Z345,Z4026,Z345,Z345⟩,(R u82 Z1114 82),(R u48 Z2013 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z533,(R Z4142 u51 51),Z533,Z533⟩,Z1254,(R Z2193 u59 59),Z3572⟩,⟨(R Z747 u31 31),Z1502,(R u63 Z2399 63),Z3803⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3955 u51 51),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z983 18),Z1875,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z388,(R Z4046 u91 91),Z388,Z388⟩,Z1167,Z2047,Z3353⟩,⟨Z590,(R u18 Z1306 18),(R u60 (R u48 Z2235 48) 60),Z3619⟩,⟨Z782,(R (R Z1631 u31 31) u64 64),(R Z2537 u97 97),Z3848⟩⟩,⟨⟨⟨Z293,(R Z3975 u51 51),Z293,Z293⟩,Z1032,(R u34 Z1916 34),(R u123 Z2940 123)⟩,⟨⟨(R u1 Z423 1),Z4071,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1197,Z2089,Z3434⟩,⟨Z622,(R (R Z1367 u31 31) u59 59),(R Z2297 u61 61),Z3686⟩,⟨Z798,(R u98 Z1735 98),(R u123 Z2634 123),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3918,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),Z2732⟩,⟨⟨Z330,Z4007,Z330,Z330⟩,Z1076,(R Z1983 u55 55),(R u60 Z3087 60)⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,Z1228,(R u98 Z2148 98),Z3505⟩,⟨Z697,Z1453,Z2364,Z3756⟩⟩,⟨⟨⟨Z176,Z3937,Z176,Z176⟩,(R Z941 u51 51),(R u98 Z1836 98),(R u126 Z2787 126)⟩,⟨⟨Z352,Z4030,Z352,Z352⟩,Z1129,(R u48 Z2020 48),Z3321⟩,⟨⟨Z543,Z4147,Z543,Z543⟩,Z1268,(R u123 Z2204 123),Z3579⟩,⟨Z755,Z1512,(R u48 Z2448 48),Z3816⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3961,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z998 82),Z1887,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z400,Z4054,Z400,Z400⟩,(R (R Z1180 u95 95) u119 119),(R Z2061 u112 112),Z3380⟩,⟨Z599,(R u82 Z1328 82),(R u60 (R u48 Z2242 48) 60),Z3635⟩,⟨(R u48 Z786 48),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3861⟩⟩,⟨⟨⟨Z302,Z3981,Z302,Z302⟩,Z1043,(R u98 Z1932 98),(R u123 Z2954 123)⟩,⟨⟨(R u65 Z440 65),Z4075,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1208,Z2103,Z3456⟩,⟨Z630,Z1399,Z2307,Z3704⟩,⟨Z808,(R u98 Z1742 98),(R u60 Z2664 60),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,Z817,(R Z1769 u51 51),Z2692⟩,⟨⟨Z310,Z3986,Z310,Z310⟩,Z1053,(R u98 Z1943 98),(R Z2990 u62 62)⟩,⟨⟨(R Z455 u77 77),Z4097,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1214,(R u34 Z2119 34),Z3465⟩,⟨Z637,Z1406,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3923 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z902 82),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z335,Z4012,Z335,Z335⟩,(R u18 Z1088 18),Z1997,(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨Z524,Z4125,Z524,Z524⟩,Z1235,(R u98 Z2160 98),Z3539⟩,⟨(R (R Z721 u77 77) u94 94),(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3764⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3945,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z964 u91 91),Z1850,Z2802⟩,⟨⟨Z378,(R Z4038 u91 91),Z378,Z378⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2029 48),Z3331⟩,⟨⟨(R Z559 u91 91),Z4158,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1288,Z2223,Z3601⟩,⟨(R (R Z775 u95 95) u111 111),Z1617,(R (R u48 Z2459 48) u64 64),Z3830⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3966,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1009 82),(R Z1900 u97 97),Z2920⟩,⟨⟨Z405,Z4060,Z405,Z405⟩,Z1186,Z2070,Z3399⟩,⟨Z614,Z1344,(R (R Z2274 u112 112) u124 124),Z3644⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z827 u112 112),Z1779,Z2700⟩,⟨⟨Z317,Z3994,Z317,Z317⟩,Z1064,Z1955,(R Z3015 u124 124)⟩,⟨⟨Z486,Z4107,Z486,Z486⟩,Z1218,(R u34 Z2131 34),Z3489⟩,⟨Z674,(R u60 Z1413 60),(R u48 Z2333 48),Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3929,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z910 82),(R u34 Z1813 34),Z2756⟩,⟨⟨Z342,Z4022,Z342,Z342⟩,(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z530,Z4129,Z530,Z530⟩,Z1247,Z2170,Z3550⟩,⟨Z726,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u63 Z2394 63),Z3793⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3951,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z972 18),Z1866,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z383,(R Z4043 u91 91),Z383,Z383⟩,Z1156,Z2041,Z3339⟩,⟨Z574,(R u18 Z1299 18),(R u48 Z2230 48),Z3614⟩,⟨Z779,(R (R Z1628 u31 31) u64 64),(R Z2511 u51 51),Z3835⟩⟩,⟨⟨⟨Z282,Z3971,Z282,Z282⟩,Z1023,(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4067,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1191,Z2083,Z3427⟩,⟨Z619,(R (R Z1363 u31 31) u59 59),Z2283,Z3670⟩,⟨(R u48 Z795 48),(R u34 Z1715 34),(R u123 Z2628 123),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3913,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z838 1) 18),Z1790,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z322,Z3998,Z322,Z322⟩,Z1071,Z1965,(R (R u123 (R Z3068 u91 91) 123) u124 124)⟩,⟨⟨Z498,Z4111,Z498,Z498⟩,Z1225,(R u34 Z2137 34),Z3496⟩,⟨Z687,(R (R Z1444 u91 91) u124 124),(R u126 Z2361 126),Z3745⟩⟩,⟨⟨⟨Z141,(R Z3934 u51 51),Z141,Z141⟩,Z922,(R u98 Z1827 98),(R u126 Z2781 126)⟩,⟨⟨Z346,Z4027,Z346,Z346⟩,(R u82 Z1115 82),(R u48 Z2016 48),Z3317⟩,⟨⟨Z534,Z4143,Z534,Z534⟩,Z1259,(R Z2195 u59 59),Z3574⟩,⟨(R Z748 u31 31),Z1503,(R u63 Z2401 63),Z3806⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3956,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z985 18),Z1880,Z2898⟩,⟨⟨Z389,(R Z4047 u91 91),Z389,Z389⟩,(R Z1176 u95 95),Z2053,Z3359⟩,⟨Z593,(R u82 Z1316 82),(R u48 Z2236 48),Z3620⟩,⟨Z783,Z1649,(R Z2538 u97 97),Z3854⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3976,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1037,(R u34 Z1917 34),(R u123 Z2942 123)⟩,⟨⟨(R u1 Z424 1),Z4072,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1199,Z2091,Z3437⟩,⟨Z624,Z1394,(R Z2299 u61 61),Z3690⟩,⟨Z804,(R u98 Z1736 98),(R u123 Z2640 123),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3919,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z864 65) 82),(R Z1796 u97 97),Z2733⟩,⟨⟨Z331,Z4008,Z331,Z331⟩,(R u18 Z1077 18),(R Z1984 u55 55),(R u60 Z3091 60)⟩,⟨⟨Z516,(R Z4118 u51 51),Z516,Z516⟩,Z1229,(R u98 Z2151 98),Z3506⟩,⟨Z715,Z1455,(R u126 Z2365 126),Z3758⟩⟩,⟨⟨⟨Z184,Z3940,Z184,Z184⟩,Z949,(R u98 Z1837 98),(R u126 Z2788 126)⟩,⟨⟨Z353,Z4031,Z353,Z353⟩,Z1130,Z2021,Z3323⟩,⟨⟨Z545,Z4148,Z545,Z545⟩,Z1271,(R u123 Z2210 123),Z3589⟩,⟨(R (R Z771 u77 77) u95 95),Z1514,(R u48 Z2450 48),Z3817⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3962,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z999 82),Z1892,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z401,Z4055,Z401,Z401⟩,(R (R Z1181 u95 95) u119 119),(R Z2063 u112 112),Z3384⟩,⟨Z606,(R u82 Z1329 82),Z2253,Z3637⟩,⟨(R u48 Z787 48),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u34 (R u18 Z2560 18) 34),Z3863⟩⟩,⟨⟨⟨Z303,Z3982,Z303,Z303⟩,Z1046,(R u98 Z1936 98),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z441 65),Z4076,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1210,Z2109,Z3460⟩,⟨Z631,Z1400,(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨Z809,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 Z2665 60),Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
