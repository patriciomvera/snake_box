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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (lf 783718705347707014) (lf 14027399305) (lf 130307900137643)) (node (node (lf 1171471) (lf 102265185058846) (lf 1171471) (lf 1171471)) (lf 1360113478899417126) (lf 7583965263) (lf 134706483601589)) (node (node (lf 99516339658901) (lf 119859250413626) (lf 99516339658901) (lf 99516339658901)) (lf 133603213615283) (lf 12617996333166656798742) (lf 3227941)) (node (lf 1279072875734867988) (lf 11658617006051033448476) (lf 1585318752055656528) (lf 3457359))) (node (node (node (lf 2617434119) (lf 9664118800) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 129206509478091) (lf 15906726061)) (node (node (lf 113809185431691) (lf 12483584058) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688749) (lf 941365585509941392) (lf 16376496348)) (node (node (lf 47830836371463) (lf 133053792796736) (lf 47830836371463) (lf 47830836371463)) (lf 16443154611) (lf 729161) (lf 3440943)) (node (lf 88521357631641) (lf 614467) (lf 893029) (lf 3277149))) (node (node (node (lf 84122371432583) (lf 10939990040) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 5436448781) (lf 132506789224625)) (node (node (lf 1187857) (lf 16107462768) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 120410819158163) (lf 3449251)) (node (node (lf 48929945346057) (lf 119861129461846) (lf 48929945346057) (lf 48929945346057)) (lf 3825655861) (lf 14832853203) (lf 3359035)) (node (lf 352291) (lf 47834057990151) (lf 15638257831) (lf 3506535))) (node (node (node (lf 9814001136676590682123) (lf 95667980976156) (lf 9814001136676590682123) (lf 9814001136676590682123)) (lf 4094042157) (lf 12322848423588720623686) (lf 16443662547)) (node (node (lf 7674638256168252833928) (lf 12482723894) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320592) (lf 14832804051) (lf 3277077)) (node (node (lf 14698127507) (lf 15705350250) (lf 14698127507) (lf 14698127507)) (lf 105565532782744) (lf 14832803997) (lf 3547567)) (node (lf 1876149) (lf 1035945575462789254) (lf 132506789404873) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 8560262142083443769480) (lf 1062978719843958954)) (node (node (lf 25840603766799) (lf 119857371365406) (lf 25840603766799) (lf 25840603766799)) (lf 97318524510375) (lf 5436448785) (lf 1990871)) (node (node (lf 954862087519248530) (lf 128655343566906) (lf 954862087519248530) (lf 954862087519248530)) (lf 1089973376418857106) (lf 14430134471) (lf 3162407)) (node (lf 14832345237) (lf 1441187618913452080) (lf 193520221225040) (lf 3162451))) (node (node (node (lf 11208302727) (lf 113259361976336) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 129206509461643) (lf 8855504637150434525356)) (node (node (lf 96217938927759) (lf 13825761358) (lf 96217938927759) (lf 96217938927759)) (lf 35737416622097) (lf 63227757764691) (lf 16376496348)) (node (node (lf 84023517438318590189256710) (lf 15435874371) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1098979476296319124) (lf 119311441666201) (lf 3211569)) (node (lf 106113677910169) (lf 11953940565911115726914) (lf 1941733) (lf 3473761))) (node (node (node (lf 110511187370119) (lf 105563317338136) (lf 110511187370119) (lf 110511187370119)) (lf 129205167055019) (lf 15906480331) (lf 132506722107568)) (node (node (lf 10035389090457605750796) (lf 102266258800686) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106114751783057) (lf 1089988771796639890) (lf 3383707)) (node (node (lf 119307280490633) (lf 128657222615126) (lf 119307280490633) (lf 119307280490633)) (lf 3825655849) (lf 1810525) (lf 3506491)) (node (lf 1400995) (lf 98531217785703672605851654) (lf 127008828350631) (lf 3391851))) (node (node (node (lf 11476787339) (lf 113260167282716) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 114912858300615) (lf 134706483585203)) (node (node (lf 5570224147) (lf 14362001462) (lf 5570224147) (lf 5570224147)) (lf 32439284441139) (lf 16443449557) (lf 3375385)) (node (node (lf 12550660243) (lf 16242221170) (lf 12550660243) (lf 12550660243)) (lf 172627352576050) (lf 778327) (lf 3260741)) (node (lf 56628003282983) (lf 7047028807) (lf 1049465172316979368) (lf 3178869)))) (node (node (node (node (lf 89070240874630) (lf 3506559) (lf 89070240874630) (lf 89070240874630)) (lf 7046832169) (lf 58829979623499) (lf 62129722712109)) (node (node (lf 43432789794827) (lf 128653464518686) (lf 43432789794827) (lf 43432789794827)) (lf 792729753094504590) (lf 101553901283135817486237712) (lf 7852597305)) (node (node (lf 30238650343447) (lf 113262583201856) (lf 30238650343447) (lf 30238650343447)) (lf 7852171315) (lf 1777753) (lf 3375401)) (node (lf 1302559) (lf 106115288670369) (lf 106994141352965631956762658) (lf 3408215))) (node (node (node (lf 13355835527) (lf 15369109520) (lf 13355835527) (lf 13355835527)) (lf 58827831877675) (lf 1053962173263995018) (lf 62129722499121)) (node (node (lf 113810124955787) (lf 14631067738) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446957) (lf 50033618214931) (lf 3195139)) (node (node (lf 87421443301511) (lf 117661569302606) (lf 87421443301511) (lf 87421443301511)) (lf 30239992635415) (lf 119311240331416) (lf 3309875)) (node (lf 106113677893777) (lf 1876173) (lf 57731273252903) (lf 3162467))) (node (node (node (lf 900812294115631238) (lf 10201374744) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913991695816810658) (lf 14027432077) (lf 64329148555315)) (node (node (lf 114910844559503) (lf 117659421818926) (lf 114910844559503) (lf 114910844559503)) (lf 132504104607917) (lf 6241820755) (lf 3326221)) (node (node (lf 7969822186296669536392) (lf 15369715802) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953443865) (lf 51133398294557) (lf 3277117)) (node (lf 10773348927599370633250) (lf 113812943986823) (lf 7584161895) (lf 3309933))) (node (node (node (lf 13624500363) (lf 126454307012636) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 114363102478534) (lf 1099011914909499570)) (node (node (lf 14161207443) (lf 15435874358) (lf 14161207443) (lf 14161207443)) (lf 63225475784723) (lf 16443416725) (lf 3359007)) (node (node (lf 14698373279) (lf 131957099724906) (lf 14698373279) (lf 14698373279)) (lf 12550815914) (lf 6376087631) (lf 3211591)) (node (lf 56628003266567) (lf 5973286921) (lf 59930564976683) (lf 3252619)))) (node (node (node (node (lf 4764803079) (lf 86871082516496) (lf 4764803079) (lf 4764803079)) (lf 11879653543) (lf 58829979607051) (lf 16175177963)) (node (node (lf 43433863536647) (lf 11678277678) (lf 43433863536647) (lf 43433863536647)) (lf 96218677297294) (lf 114912858284177) (lf 206715971502136)) (node (node (lf 30238650327059) (lf 15369502784) (lf 30238650327059) (lf 30238650327059)) (lf 7852236853) (lf 5973401625) (lf 3309867)) (node (lf 1288081172555022350) (lf 12953452704) (lf 1089997568963535010) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 133050571571216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831861259) (lf 7315497035) (lf 1657386792527724592)) (node (node (lf 113811198697607) (lf 15436374118) (lf 113811198697607) (lf 113811198697607)) (lf 62126769446929) (lf 102158438002440724053245970) (lf 3293443)) (node (node (lf 118208171532423) (lf 126457662455886) (lf 118208171532423) (lf 118208171532423)) (lf 1396146674501730326) (lf 1558297154291458130) (lf 3424567)) (node (lf 864779649745649808) (lf 47834058006599) (lf 1612345298024710182) (lf 3359079))) (node (node (node (lf 1006739467) (lf 133051108442136) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 44535523139655) (lf 1666395641519816754)) (node (node (lf 7674566190327676371080) (lf 126455514972206) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607889) (lf 5973385237) (lf 3375377)) (node (node (lf 10671595659) (lf 133055537627226) (lf 10671595659) (lf 10671595659)) (lf 106115288604825) (lf 12839352759550854397980) (lf 3440961)) (node (lf 1417385) (lf 118211393151111) (lf 7047274537) (lf 3441009))) (node (node (node (lf 112710479126669) (lf 10603487262) (lf 112710479126669) (lf 112710479126669)) (lf 26941189349415) (lf 113813011087502) (lf 7852433461)) (node (node (lf 10182981059645553156114) (lf 105565599039546) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 63225878437907) (lf 48934106488855) (lf 3490079)) (node (lf 981871590655541386) (lf 33539064504349) (lf 6375989279) (lf 3244363)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 1630362445917274154) (lf 3449251))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3219847) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1035923583082487970) (lf 15638143177) (lf 129758144512202)) (node (node (lf 17043571204107) (lf 105563719991326) (lf 17043571204107) (lf 17043571204107)) (lf 1360113478899417102) (lf 5436465169) (lf 16443416757)) (node (node (lf 117108525703317) (lf 12483076154) (lf 117108525703317) (lf 117108525703317)) (lf 133603213598867) (lf 12617996332616565440534) (lf 3260709)) (node (lf 1279072875734867980) (lf 11658630518499183001628) (lf 193520355475544) (lf 3490127))) (node (node (node (lf 4764917767) (lf 102264245534736) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 129207314784459) (lf 16175177933)) (node (node (lf 87420906365063) (lf 12885426211) (lf 87420906365063) (lf 87420906365063)) (lf 35737416622121) (lf 1080978823225868432) (lf 1999084)) (node (node (lf 47832447049751) (lf 13825065027) (lf 47832447049751) (lf 47832447049751)) (lf 12416622741) (lf 5973286937) (lf 3457327)) (node (lf 88521357631633) (lf 680003) (lf 958565) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 95667712540696) (lf 92918464454791) (lf 92918464454791)) (lf 129204361732267) (lf 7315628109) (lf 132506990739664)) (node (node (lf 44533509398543) (lf 16241279011) (lf 44533509398543) (lf 44533509398543)) (lf 106114751783081) (lf 133605361377491) (lf 3482023)) (node (node (lf 10330573028832560988180) (lf 14362124374) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 35737953558569) (lf 14832853195) (lf 3391803)) (node (lf 417827) (lf 56630151012359) (lf 128108608413863) (lf 3178857))) (node (node (node (lf 1155211) (lf 10469425180) (lf 1155211) (lf 1155211)) (lf 3288702989) (lf 12322848423588720623630) (lf 16443662515)) (node (node (lf 1204243) (lf 12885426230) (lf 1204243) (lf 1204243)) (lf 8855301943827497287824) (lf 16443416787) (lf 3162391)) (node (node (lf 12550643851) (lf 16107044965) (lf 12550643851) (lf 12550643851)) (lf 1531963) (lf 14832738461) (lf 3178821)) (node (lf 1026919682631073954) (lf 1646665) (lf 132506789404841) (lf 3359091)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (lf 3288670247) (lf 1663051) (lf 129207784521898)) (node (node (lf 43432789811215) (lf 10604027934) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510351) (lf 7583965257) (lf 1892567)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 14430134423) (lf 3211559)) (node (lf 14832345229) (lf 175926223011896) (lf 1859683) (lf 3277139))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 129207314768011) (lf 1974385)) (node (node (lf 113810124972175) (lf 14362001443) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446959) (lf 63228026200147) (lf 3129438)) (node (node (lf 84023517546404981246148614) (lf 15704342595) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 31339772796967) (lf 119311374647496) (lf 3244337)) (node (lf 106113677910161) (lf 1679561) (lf 2007269) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 113259898847256) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 13758980237) (lf 1085497268139327664)) (node (node (lf 10035389090457605750792) (lf 105564793733166) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607919) (lf 1089990970819895442) (lf 3293449)) (node (node (lf 6789122479188201341064) (lf 131955757547606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655833) (lf 6241869909) (lf 3522875)) (node (lf 1466531) (lf 98531217821732469624815622) (lf 15503777959) (lf 3457387))) (node (node (node (lf 13624270987) (lf 117658213859356) (lf 13624270987) (lf 13624270987)) (lf 7315234829) (lf 114912858300559) (lf 16309313747)) (node (node (lf 5570453523) (lf 14630469686) (lf 5570453523) (lf 5570453523)) (lf 63225610018867) (lf 14564368533) (lf 3424537)) (node (node (lf 14698143891) (lf 128658296356966) (lf 14698143891) (lf 14698143891)) (lf 172627352576042) (lf 778319) (lf 3293509)) (node (lf 56628540153895) (lf 5973352521) (lf 1080992018976014504) (lf 3277173)))) (node (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 58829979639883) (lf 59930564993069)) (node (node (lf 43433863536651) (lf 131951999451166) (lf 43433863536651) (lf 43433863536651)) (lf 96768768688294) (lf 132505178595533) (lf 7852466233)) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (lf 4094107701) (lf 5973401685) (lf 3162411)) (node (lf 157236471259158) (lf 106115221553312) (lf 106994141370980030466244642) (lf 3424599))) (node (node (node (lf 11208417415) (lf 126453501706256) (lf 11208417415) (lf 11208417415)) (lf 32438747488267) (lf 1679437) (lf 62129454063665)) (node (node (lf 113811198697611) (lf 1335397) (lf 113811198697611) (lf 113811198697611)) (lf 62125695672337) (lf 63227757748243) (lf 3227907)) (node (node (lf 118208171548823) (lf 119860592590926) (lf 118208171548823) (lf 118208171548823)) (lf 11437233557518980268054) (lf 1794139) (lf 3391797)) (node (lf 106113677861009) (lf 1876181) (lf 1612345848116297798) (lf 3260771))) (node (node (node (lf 900812294652502150) (lf 126454038577176) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633859947400709554314) (lf 15906611405) (lf 64329148424243)) (node (node (lf 114910844559501) (lf 119858445107246) (lf 114910844559501) (lf 114910844559501)) (lf 106114751733905) (lf 7852433491) (lf 3211535)) (node (node (lf 7969822190145161576584) (lf 126458467762266) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362543145) (lf 51133398229021) (lf 3309885)) (node (lf 1384611) (lf 118210990497927) (lf 62129454243913) (lf 3342701))) (node (node (node (lf 9887797121271134814221) (lf 128653330300956) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 15906250925) (lf 936862535504150670) (lf 2007157)) (node (node (lf 1466515) (lf 15704342582) (lf 1466515) (lf 1466515)) (lf 32439284424723) (lf 9003002018649834406036) (lf 3408159)) (node (node (lf 14698373267) (lf 133056611369066) (lf 14698373267) (lf 14698373267)) (lf 35738222026805) (lf 6376087583) (lf 3342663)) (node (lf 56628540137479) (lf 7047028745) (lf 58830516477995) (lf 3375481)))) (node (node (node (node (lf 1543626759) (lf 9663963152) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 99739700883462732043010058) (lf 132507057873101)) (node (node (lf 43433863667727) (lf 442403) (lf 43433863667727) (lf 43433863667727)) (lf 1450033) (lf 132505178595473) (lf 206715971371064)) (node (node (lf 47830836371475) (lf 126456722931776) (lf 47830836371475) (lf 47830836371475)) (lf 93091568025198314593337364) (lf 5973401625) (lf 3326251)) (node (lf 10805829783) (lf 106115221553312) (lf 1089999767986790562) (lf 3391835))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 90067113590792198824411146) (lf 5167996941) (lf 1657386792259289136)) (node (node (lf 113811198828687) (lf 15704342563) (lf 113811198828687) (lf 113811198828687)) (lf 91882494582086001678942224) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 963853893275631750) (lf 128656685744206) (lf 963853893275631750) (lf 963853893275631750)) (lf 1396146124410372118) (lf 1558297154291458122) (lf 3473719)) (node (lf 864779649611399312) (lf 56630151028807) (lf 15638257891) (lf 3408231))) (node (node (node (lf 2885804043) (lf 86871887822876) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 44535523139599) (lf 1666395641519685682)) (node (node (lf 7674638247921714299016) (lf 128654538260526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7084346957107568115856) (lf 7852499029) (lf 3490065)) (node (node (lf 12550660253) (lf 15435874405) (lf 12550660253) (lf 12550660253)) (lf 105565532881064) (lf 14832853205) (lf 3473729)) (node (lf 1482921) (lf 127007486173319) (lf 7584161865) (lf 3457393))) (node (node (node (lf 774704907479523466) (lf 10940039198) (lf 774704907479523466) (lf 774704907479523466)) (lf 26941189349391) (lf 1712209) (lf 13724904574675183108148)) (node (node (lf 86321931657363) (lf 12482797626) (lf 86321931657363) (lf 86321931657363)) (lf 92487031301390908245950482) (lf 47834326425623) (lf 3522847)) (node (lf 981886983818330250) (lf 33539064438813) (lf 6376104017) (lf 3342667)) (node (lf 96218610196615) (lf 13490512009) (lf 1630361895557480490) (lf 3473785))))) (node (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (lf 8486285992611741450374) (lf 14564270217) (lf 129758144512170)) (node (node (lf 25839664226315) (lf 113260301500446) (lf 25839664226315) (lf 25839664226315)) (lf 1360113478899384334) (lf 62127843434513) (lf 1103514964915290292)) (node (node (lf 954848893111279762) (lf 15369453626) (lf 954848893111279762) (lf 954848893111279762)) (lf 837768498751226002) (lf 14564384979) (lf 3309861)) (node (lf 14832378013) (lf 1581121) (lf 193520355475536) (lf 3539279))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (lf 12416524425) (lf 129207314800843) (lf 16175177901)) (node (node (lf 96216999387271) (lf 12886237248) (lf 96216999387271) (lf 96216999387271)) (lf 26941189333009) (lf 1728595) (lf 1999068)) (node (node (lf 47832446984199) (lf 14362001475) (lf 47832446984199) (lf 47832446984199)) (lf 16443187381) (lf 729113) (lf 3506479)) (node (lf 106113677910173) (lf 811075) (lf 1876195) (lf 3375457))) (node (node (node (lf 110510650499207) (lf 10200989720) (lf 110510650499207) (lf 110510650499207)) (lf 129205167038635) (lf 14027432139) (lf 132506990739632)) (node (node (lf 44533509398537) (lf 16241680498) (lf 44533509398537) (lf 44533509398537)) (lf 97318524493969) (lf 120410953375891) (lf 3514795)) (node (node (lf 10330573028832560988168) (lf 15369683030) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35737953558553) (lf 14698569931) (lf 3440955)) (node (lf 811043) (lf 56630687883271) (lf 15504007367) (lf 3211625))) (node (node (node (lf 13624254603) (lf 102265050841116) (lf 13624254603) (lf 13624254603)) (lf 7315267629) (lf 12322848423588720590862) (lf 134706483716307)) (node (node (lf 3422724115) (lf 548918) (lf 3422724115) (lf 3422724115)) (lf 8855301943827363070096) (lf 14295916693) (lf 3211543)) (node (node (lf 14698127499) (lf 16108003440) (lf 14698127499) (lf 14698127499)) (lf 33539064487979) (lf 995415378645057692) (lf 3195205)) (node (lf 1368103) (lf 5436416071) (lf 128108608430249) (lf 3391859)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (lf 3825541159) (lf 50033081294923) (lf 1941613)) (node (node (lf 43433863553039) (lf 15369224222) (lf 43433863553039) (lf 43433863553039)) (lf 97318524477583) (lf 5436416017) (lf 16242229462)) (node (node (lf 17044108140563) (lf 133053390143546) (lf 17044108140563) (lf 17044108140563)) (lf 3825639475) (lf 14430036119) (lf 3309863)) (node (lf 121506840682645) (lf 175926223011888) (lf 63229100089443) (lf 3293523))) (node (node (node (lf 10134610055) (lf 119856431841296) (lf 10134610055) (lf 10134610055)) (lf 32438747504683) (lf 981897982156300426) (lf 62129722695761)) (node (node (lf 113811198713999) (lf 14362632278) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688721) (lf 63227623530515) (lf 3162371)) (node (node (lf 87421443301523) (lf 16107044931) (lf 87421443301523) (lf 87421443301523)) (lf 31339772796951) (lf 119311374647448) (lf 3162419)) (node (lf 88521223381137) (lf 1745097) (lf 1892455) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 117657945423896) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 14832771277) (lf 1990771)) (node (node (lf 10035389090457605734408) (lf 11677491246) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 132503030849681) (lf 1744981) (lf 3326217)) (node (node (lf 7969714099905612644488) (lf 133055269191766) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542169) (lf 6241869901) (lf 3178813)) (node (lf 1859747) (lf 118211393167559) (lf 1044962122311188646) (lf 3178861))) (node (node (node (lf 1400971) (lf 119857237147676) (lf 1400971) (lf 1400971)) (lf 11879686315) (lf 114912858267791) (lf 16309313715)) (node (node (lf 1220755) (lf 827446) (lf 1220755) (lf 1220755)) (lf 32439150206995) (lf 16443482325) (lf 3375389)) (node (node (lf 12550660235) (lf 131956831289446) (lf 12550660235) (lf 12550660235)) (lf 172627285393450) (lf 778271) (lf 3342661)) (node (lf 30239724199943) (lf 7047094345) (lf 1925227) (lf 3309941)))) (node (node (node (node (lf 1543577607) (lf 83572547584016) (lf 1543577607) (lf 1543577607)) (lf 7046766601) (lf 50033081278475) (lf 13429720636300764741676)) (node (node (lf 25840603750407) (lf 133051511095326) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688270) (lf 114912858316945) (lf 7047159865)) (node (node (lf 30238247673863) (lf 119859653066816) (lf 30238247673863) (lf 30238247673863)) (lf 3825639445) (lf 5973401673) (lf 3244331)) (node (lf 157236471259150) (lf 12953518256) (lf 133606435250403) (lf 3490135))) (node (node (node (lf 13355901063) (lf 128652524994576) (lf 13355901063) (lf 13355901063)) (lf 58827831894059) (lf 5436448843) (lf 1657386792527921232)) (node (node (lf 96217938911367) (lf 1876131) (lf 96217938911367) (lf 96217938911367)) (lf 35737416572945) (lf 63228026183699) (lf 3260675)) (node (node (lf 118207768879239) (lf 13825253454) (lf 118207768879239) (lf 118207768879239)) (lf 1396146674501828646) (lf 51133398278219) (lf 3359031)) (node (lf 725166411895472272) (lf 125358554317000) (lf 1612345848116297766) (lf 3309923))) (node (node (node (lf 900812294652559497) (lf 128653061865496) (lf 900812294652559497) (lf 900812294652559497)) (lf 8633913990596238000266) (lf 15906480269) (lf 63228563054643)) (node (node (lf 114910844690577) (lf 11677769774) (lf 114910844690577) (lf 114910844690577)) (lf 132504104607913) (lf 6241853525) (lf 3244303)) (node (node (lf 7969822190145161560200) (lf 128657491050586) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362543129) (lf 6241820701) (lf 3350935)) (node (lf 1417379) (lf 127007083520135) (lf 62129454243881) (lf 3285391))) (node (node (node (lf 86321394720907) (lf 131951865233436) (lf 86321394720907) (lf 86321394720907)) (lf 1062946280693907596) (lf 114363102478478) (lf 7852679253)) (node (node (lf 1728659) (lf 16107044918) (lf 1728659) (lf 1728659)) (lf 63225878470707) (lf 1761367) (lf 3440927)) (node (node (lf 14698373259) (lf 133057014022256) (lf 14698373259) (lf 14698373259)) (lf 35738222026797) (lf 6376054863) (lf 3162443)) (node (lf 88858040197222780681601030) (lf 14027399367) (lf 1630362445917470794) (lf 3408249)))) (node (node (node (node (lf 2617368583) (lf 10939924496) (lf 2617368583) (lf 2617368583)) (lf 15637749927) (lf 99740291179273090748661770) (lf 132507057873069)) (node (node (lf 81605370651179753903570950) (lf 1335350) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 35737416622125) (lf 132505178579089) (lf 206715166064696)) (node (node (lf 47832446984211) (lf 128655746220096) (lf 47832446984211) (lf 47832446984211)) (lf 12416622771) (lf 729173) (lf 3359023)) (node (lf 10805829775) (lf 106115221553312) (lf 827491) (lf 3490139))) (node (node (node (lf 22541666230281) (lf 86871619387416) (lf 22541666230281) (lf 22541666230281)) (lf 90068884478223274941366282) (lf 6241787981) (lf 132507057856689)) (node (node (lf 6420178585566483398790) (lf 15704809578) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 91882494649641645356941328) (lf 120410953392339) (lf 3350935)) (node (node (lf 963857191810515078) (lf 131955220676686) (lf 963857191810515078) (lf 963857191810515078)) (lf 1515577) (lf 1558297154224275530) (lf 3506487)) (node (lf 1335331) (lf 56630687899719) (lf 128108608643239) (lf 3424615))) (node (node (node (lf 5033287691) (lf 10469269532) (lf 5033287691) (lf 5033287691)) (lf 3020251149) (lf 44535523106831) (lf 1666395090623021106)) (node (node (lf 7674638256168252850316) (lf 131953073193006) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320616) (lf 7852433429) (lf 3522833)) (node (node (lf 14698143901) (lf 15436914790) (lf 14698143901) (lf 14698143901)) (lf 105565532881048) (lf 14832853197) (lf 3506497)) (node (lf 1482925) (lf 963883583378350214) (lf 7584161833) (lf 3482023))) (node (node (node (lf 918828891648401546) (lf 95668115193886) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189316623) (lf 5436465229) (lf 16443662549)) (node (node (lf 117108257235091) (lf 113262180548666) (lf 117108257235091) (lf 117108257235091)) (lf 92487031319405306755432466) (lf 12617996333166656897094) (lf 3178789)) (node (lf 981886983952547978) (lf 35738221977629) (lf 6241853521) (lf 3359055)) (node (lf 127005338443943) (lf 14564335817) (lf 130307900334283) (lf 3506553))))) (node (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 1035920284480454790) (lf 15638012041) (lf 129758144315562)) (node (node (lf 25839664226311) (lf 117658348077086) (lf 25839664226311) (lf 25839664226311)) (lf 1360112928808026126) (lf 7583965261) (lf 1990887)) (node (node (lf 954862087250813074) (lf 126456320278586) (lf 954862087250813074) (lf 954862087250813074)) (lf 1089970077883973778) (lf 14564384967) (lf 3326245)) (node (lf 10537312397) (lf 35738222010417) (lf 193520355442768) (lf 3211601))) (node (node (node (lf 9597689991) (lf 9664225296) (lf 9597689991) (lf 9597689991)) (lf 15637881001) (lf 120410416439435) (lf 15906480301)) (node (node (lf 113809185431687) (lf 13825064995) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688745) (lf 50033618231379) (lf 1933532)) (node (node (lf 84022336846697872777953286) (lf 14630469699) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16443154581) (lf 119311441764505) (lf 3522863)) (node (lf 88521357598865) (lf 630857) (lf 1908965) (lf 3440993))) (node (node (node (lf 92919001325703) (lf 102264782405656) (lf 92919001325703) (lf 92919001325703)) (lf 102816082649227) (lf 14832738507) (lf 132506990543024)) (node (node (lf 82209907429028706310520840) (lf 11677384750) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132503030849705) (lf 981902380739747986) (lf 3547567)) (node (node (lf 119307280507029) (lf 126458199326806) (lf 119307280507029) (lf 119307280507029)) (lf 4362543159) (lf 120960977617098) (lf 3473723)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 15504007335) (lf 3359083))) (node (node (node (lf 1171595) (lf 105563585773596) (lf 1171595) (lf 1171595)) (lf 4094009357) (lf 12322848423038629232654) (lf 134706483716275)) (node (node (lf 3422740499) (lf 13825065014) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 14832836821) (lf 3293463)) (node (node (lf 14698373277) (lf 16241279077) (lf 14698373277) (lf 14698373277)) (lf 1414163272303001642) (lf 778331) (lf 3227973)) (node (lf 30239724216359) (lf 5973286983) (lf 132506789159081) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 58829174317131) (lf 62129722712141)) (node (node (lf 25840603750411) (lf 126454441230366) (lf 25840603750411) (lf 25840603750411)) (lf 96218744414351) (lf 7583965201) (lf 7852597337)) (node (node (lf 30238247673875) (lf 12885450816) (lf 30238247673875) (lf 30238247673875)) (lf 4094074931) (lf 972895731106496662) (lf 3326247)) (node (lf 990879889489035404) (lf 175926222979120) (lf 106993846205060452603936802) (lf 3359063))) (node (node (node (lf 11208351879) (lf 9664503824) (lf 11208351879) (lf 11208351879)) (lf 58827026571307) (lf 1053955576194228362) (lf 62129722695729)) (node (node (lf 96217938911371) (lf 14630469667) (lf 96217938911371) (lf 96217938911371)) (lf 35737416605713) (lf 63228026216531) (lf 3187075)) (node (node (lf 118207768879251) (lf 16241279043) (lf 118207768879251) (lf 118207768879251)) (lf 31339772698647) (lf 119311374549144) (lf 3277107)) (node (lf 106113677893785) (lf 1745101) (lf 57731273482279) (lf 3539297))) (node (node (node (lf 110512261243017) (lf 119856968712216) (lf 110512261243017) (lf 110512261243017)) (lf 6862972516324592599178) (lf 15906513101) (lf 64329148555347)) (node (node (lf 97317584773263) (lf 113261375242286) (lf 97317584773263) (lf 97317584773263)) (lf 106114751766673) (lf 5973385299) (lf 3490059)) (node (node (lf 7969822190145161576596) (lf 14630559834) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362543157) (lf 6241869853) (lf 3244349)) (node (lf 434217) (lf 127007486189767) (lf 1908841) (lf 3244397))) (node (node (node (lf 1663115) (lf 10469810204) (lf 1663115) (lf 1663115)) (lf 15906218155) (lf 113813078204559) (lf 16309182643)) (node (node (lf 1237139) (lf 1876022) (lf 1237139) (lf 1237139)) (lf 63225878454323) (lf 14832803989) (lf 3490077)) (node (node (lf 14698143883) (lf 133056342933606) (lf 14698143883) (lf 14698143883)) (lf 12550824107) (lf 6376087639) (lf 3162439)) (node (lf 56628540203047) (lf 7047159881) (lf 59930565173291) (lf 3342709)))) (node (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (lf 89464347826477860678582280) (lf 58829174300683) (lf 13429734148748914294828)) (node (node (lf 43432789794823) (lf 11677319203) (lf 43432789794823) (lf 43432789794823)) (lf 96768768655502) (lf 132505178595529) (lf 206715971502168)) (node (node (lf 47832447000599) (lf 12885729344) (lf 47832447000599) (lf 47832447000599)) (lf 7852204085) (lf 729175) (lf 3260715)) (node (lf 1288081172555022350) (lf 12953518240) (lf 1053968771944571042) (lf 3539287))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (lf 58827026554891) (lf 6241755211) (lf 1657386792527921200)) (node (node (lf 113810124955783) (lf 15435874339) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446953) (lf 102157552558725185994768402) (lf 3285391)) (node (node (lf 118208171532435) (lf 15369617486) (lf 118208171532435) (lf 118208171532435)) (lf 1396146674501828630) (lf 12765570287955625001034) (lf 3408183)) (node (lf 864779649745649816) (lf 1630279) (lf 1612345848116068390) (lf 3342691))) (node (node (node (lf 1138699) (lf 131951596797976) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 1695823) (lf 1666395641519816786)) (node (node (lf 6493974569610265067656) (lf 15369355310) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030800529) (lf 7852466261) (lf 3293455)) (node (node (lf 10671595667) (lf 131956025983066) (lf 10671595667) (lf 10671595667)) (lf 106115288703129) (lf 6241755165) (lf 3375425)) (node (lf 1482915) (lf 127008023109831) (lf 7047274569) (lf 3375473))) (node (node (node (lf 95118293082253) (lf 133051376877596) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 114363102445710) (lf 7852679221)) (node (node (lf 46732801122323) (lf 16241279030) (lf 46732801122323) (lf 46732801122323)) (lf 63225610002451) (lf 48934106587159) (lf 3473695)) (node (lf 837756402579685514) (lf 35738222026781) (lf 6376054815) (lf 3195211)) (node (lf 88859811084653856798556166) (lf 14564270279) (lf 1630362445917470762) (lf 3424633)))) (node (node (node (node (lf 4764852231) (lf 95667175669776) (lf 4764852231) (lf 4764852231)) (lf 12416589993) (lf 120410416455883) (lf 15906726093)) (node (node (lf 81605370723237347941498886) (lf 12482723875) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 26941189365777) (lf 132505178546321) (lf 16443613405)) (node (node (lf 30238650327047) (lf 131954281152576) (lf 30238650327047) (lf 30238650327047)) (lf 12148170901) (lf 5973385241) (lf 3408175)) (node (lf 87971601760398) (lf 581699) (lf 860261) (lf 3244381))) (node (node (node (lf 9740205152083657170950) (lf 10200834072) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 90068884532266470469812234) (lf 7315529805) (lf 132507057660081)) (node (node (lf 7600842263877932630150) (lf 16107044899) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 106114751783085) (lf 133605361361107) (lf 3416479)) (node (node (lf 1253401) (lf 133054732320846) (lf 1253401) (lf 1253401)) (lf 35737953558581) (lf 121510733439179) (lf 3522871)) (node (lf 319523) (lf 56630687948871) (lf 15638257863) (lf 3457383))) (node (node (node (lf 5033517067) (lf 10940022812) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 43435743043599) (lf 16443662563)) (node (node (lf 7674638256168252850312) (lf 133052584837166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855234388183685070992) (lf 14564368595) (lf 3178773)) (node (node (lf 12550643859) (lf 15704342629) (lf 12550643859) (lf 12550643859)) (lf 101716906541208) (lf 14832853149) (lf 3522881)) (node (lf 1876141) (lf 1035941177416278150) (lf 108807456308923179341512744) (lf 3506545))) (node (node (node (lf 918828892453707914) (lf 10603642910) (lf 918828892453707914) (lf 918828892453707914)) (lf 25841409253391) (lf 5436465225) (lf 16443662517)) (node (node (lf 117110136283283) (lf 117660227125306) (lf 117110136283283) (lf 117110136283283)) (lf 102816485367955) (lf 12617996333166656897046) (lf 3195173)) (node (lf 1286173) (lf 35738221912093) (lf 1585318752055656528) (lf 3440975)) (node (lf 127005338427527) (lf 15638077641) (lf 130307900334251) (lf 3539321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232a4bbc5a10c29 0x20924bcc2ad0572 0x25e64bc881f0556 0x25ee240856b08c1) (w 0x25f60df81c50b69 0x11d24bfc3fd0769 0xfd423a498188f6 0x224141498388f2)) (q (w 0x261e40487b8930b 0x1d5c4c4c8090de1 0x26363fc87209317 0x1d5a4c7c52510a5) (w 0x149442b49919012 0x265603480bc9327 0x1d7a4cbc49508e9 0x26661c7875f8d8e))) (q (q (w 0x266e3de87f90de9 0x1be41c786c50eb9 0x267e3fc87f6933b 0xe3c34c89a18eb2) (w 0x1fdc3fc87d89347 0x1a6c36387fe8fb3 0x14a41da49a58df6 0x26a6404871c934f)) (q (w 0x1fe43d349ab8fe6 0x161c4d7c7f7135b 0x161a4d9c69b1363 0x174434b49b58ada) (w 0x26e64c487a4936f 0x26ee36488070d55 0x1a6a4dec8090fe5 0x1e924dfc6c10fee)))) (q (q (q (w 0x202440349c19012 0x271635587a51387 0x261c3f949c78b0e 0x272e40487409393) (w 0x27364b6848f1065 0x273e449848f1031 0x7443b587a30e09 0x1efa4e9c3a913a3)) (q (w 0x275e2dc89d58d86 0x1aac4e1c9c30fe5 0x1a624edc9b713b3 0x26f439a49dd8fe6) (w 0x277e2128546937b 0x25fa261c4c30a8d 0x20243eb49e1888a 0xed24f2c80713c7))) (q (q (w 0xe24f3c4950932 0x1bea4f4c46b0802 0x1fc43e749eb8d8e 0x74430a870113db) (w 0x18544f6876693df 0x1eb436d46158752 0xa624f6c7df0db7 0x7bc14049f18492)) (q (w 0x27d64d487d693e7 0x21d24fbc2ab071d 0x1aaa4fcc9570a9e 0x1b1c40949fb9022) (w 0x1bee37d89fd8d56 0x27fe39187dd0ded 0x2202500c37710e9 0x67a501c87d0492))))) (q (q (q (q (w 0x123c2c34a058262 0x159c2b48940940f 0x159c2b688889413 0x283611a82829417) (w 0x21342a781a110d5 0x161428b85251282 0x1a5431d4a0f8b0e 0x1f5c1c785871423)) (q (w 0x42509c7570f4a 0x254a50ac1cb0606 0x1cb250bc94107ae 0xbec37e872d9002) (w 0xd1c19a4a1983a2 0xfe42e185e89437 0x18d44f187b88b87 0x287e4ff8194943b))) (q (q (w 0xc12510c111032d 0x9bc3514305863a 0x28964e587569447 0x21ca513c6190c85) (w 0x28a64368869084a 0x78a515c6190c05 0x4cc0cf4a2d86ae 0x28c64568010945f)) (q (w 0x28ce46380bb11cd 0x231c44e80af0021 0x28de3d687aa946b 0x28ee2c28a398eba) (w 0x1e0a51ec7dd0f01 0x1b0439c47838f5a 0x29064dc8584947f 0x42521c56f1111)))) (q (q (q (w 0x1e620b2c16102ca 0x29163d287999012 0x1d0a523c6c50e91 0x291c3ce4a49900a) (w 0x292e4588010948f 0x4251dca3b0719 0x22840084a4d914a 0x29460ab8159149f)) (q (w 0x1aaa529c3d708e1 0x27f439f480d901a 0x1a9c139839893fb 0x28b61ac8a2c94ab) (w 0xe32293c527134d 0x2ec49949a79472 0x2c44994a5791a6 0x1b0c3914a599496))) (q (q (w 0x29763ad828514b7 0x22b449880b10021 0x244a52fc56b0ad2 0x15dc4984a618ad2) (w 0x15d44434a63910a 0x42531ca630af2 0x29961da88b5916a 0x5ac533c16f0021)) (q (w 0x25462b3895094d3 0x1d5c535c8090e69 0x1cf2537c33914db 0x29c637c83390d8a) (w 0x29ce2d485ab0d41 0x1bd453ac7f90f25 0x1e3a53cc50114ef 0x29ee3f9878f9012)))))) (q (q (q (q (q (w 0x1bd2378c9e30de1 0x1b1c3f04a7d947e 0x3bc09e47e18c76 0x2a0644e801094ff) (w 0x1c8c541c7dd101d 0x2a1614287238d56 0x1dfa543c6c70e4d 0x2a26232850114ea)) (q (w 0x23a2545c2bf0731 0xed2546c913068e 0x145c4744a8f8aba 0x2a4e3c787a49523) (w 0xa52362c6c50df1 0x5b400846f98176 0xbf435b872e952b 0x22b40f146b78e06))) (q (q (w 0x1d8c1d4472f928a 0x7240e58370952f 0x16a42d586a29533 0x28b654c8a2d1537) (w 0x1af60e886bd0e0d 0xc561d4831513a1 0x23fa383c8ad1529 0x2c452649d18ad2)) (q (w 0x2c405788ce952b 0x5b40b48a4a9533 0x2a544884a9d82e2 0x5b40b48010952b) (w 0x2a861248606953f 0x1cda551c2cb0729 0x16543024aa59492 0x2aa6402879a954f)))) (q (q (q (w 0xf3423b47918f22 0x2ab651e86f69557 0xe624c6c98d0e71 0x2a244424aaf85a2) (w 0x290c4434a89910e 0x15dc2b989409487 0x109c2a34a439486 0xe344c888069563)) (q (w 0xddc43849918d56 0xddc4864ab3920e 0x12bc4904ab590ee 0x17442db4ab7922a) (w 0x65a55dc8931573 0x11944984abd933a 0x1b0c3c987810a02 0x65c37a86f70d82))) (q (q (w 0x226400847819512 0x13bc0c481089513 0x22a40084abf81da 0x15a42b688869583) (w 0x2b162b6888e9587 0x2254563c58d1121 0x15b44464ac98ada 0x2b362b6887a9597)) (q (w 0x2b3e05982470529 0x2b4614289ff032d 0x17a2102c1c70409 0x2b4e323864507fe) (w 0x65a408c7ad1021 0x100c3244ad58df6 0x1b0c3ed4ad787fa 0x2b6e28b88d095b3))))) (q (q (q (q (w 0x2b761d683af0945 0xd741af821f0731 0x1f6434e4adf864a 0x299a571c63515c3) (w 0x2b960cf8131025a 0xdaa573c3db08ed 0x76c1ae4ae9846a 0x7741af435d86c2)) (q (w 0xaa41c7436183b2 0xaa452e838e95d7 0x2bbe252850e95db 0x2bc61b880f3060d) (w 0x1912579c7f90fcd 0xf6423b4af58c1a 0x7640ee835a95ef 0x2bee10d820295f3))) (q (q (w 0x20b257ec3d90071 0x295c05581ef15da 0x15ac2b38933122a 0x2dc0084aff8102) (w 0x23ac0f789529603 0x2bb60f78aec9607 0x2062582c5270a1d 0x2e4053887d15da)) (q (w 0x15b42b588850102 0x18343238892960f 0xa142fa829b055a 0xed23e3c71d0f8e) (w 0x173c2878409097a 0x1fcc34d86990a22 0x107c23587c70d92 0x1cda3e3c0810816)))) (q (q (q (w 0x11e2584c7e5100a 0x2c360088b0b87b2 0x2b923e3c1ef0f8d 0x4dc0084ae58352) (w 0x11ec23b4b0f8272 0x1a2c344896e9623 0x251c343894c9627 0x4e45334b159626)) (q (w 0x28ba533c19f01de 0x28941b44b178352 0x1cba58dc38b1633 0x263419a4b1d843e) (w 0x26341434b1f850e 0xbd411a8b1e931b 0x2c8640086ac963f 0x2c8e0e880030dfa))) (q (q (w 0x1a6a117c22f046e 0x149434d4b258cea 0x2ca640287e4964f 0x233c05a816b1581) (w 0x1962595ca9914ae 0x2212596c6c90fc6 0x13ac0844b2b9656 0x24440d4884a965f)) (q (w 0x2cce1a3891c9663 0x2cd6474868911ed 0x2cde35786ad0005 0x1eea59cc3f507c1) (w 0xd2c19c47bb9492 0x2cf601a84769677 0x26f619c89bd0d39 0x2ce623c8b3908e9))))))) (q (q (q (q (q (q (w 0x1c7a59fc26d04a9 0xf410b4b41900a 0x2cfc14b403d8bb2 0x72414c42178532) (w 0x85e10b8b3f838e 0x80a5a1ca2506d5 0x100402a4b45838e 0x232a02acb4515fa)) (q (w 0x24fa5a3c8c7068e 0x15ac4734b498ad6 0x159c2b589329697 0x2d3e24b83b4969b) (w 0xa1a5a8c2f506d9 0x1b1c3a54b5383de 0x295c5a989528d8f 0xd2c593474b8102))) (q (q (w 0x25625aac84b164f 0x16e25abca090d12 0x16942cc4b5983de 0x2dc0cf4b5b839a) (w 0x1cee361873a96bb 0x2d7e036806f0c15 0x11e25b0c60d0c09 0xffc2504b63884a)) (q (w 0x24c25b2c6450c8e 0x28242128b678ad2 0xd1c1c74b698ad6 0xddc2928b3096d7) (w 0x1d043d483670b12 0x1f5c3ed86c90d86 0xab431d4b6d8ad6 0x18643024b6f891e)))) (q (q (q (w 0x1df64f1877c96e3 0xa6c4f1c64912ad 0x1a7414285cf0ba2 0x1b2436087f30e42) (w 0x22125b9c7350e72 0x10945bac56b0ada 0x19cc3504b779416 0x794115829896f3)) (q (w 0x1cd43a0833506da 0x2df601b829696f7 0x159258dc3771635 0x7425bfc6a709da) (w 0x1abc37e827b007a 0x21404380030d5a 0x1ab61248294807b 0x15457d822515f9))) (q (q (w 0x11dc34583950d5a 0x88457e4afb87b2 0x9241b84afd8432 0x2dfe5bf86a29703) (w 0xd2c07a8b05109d 0x11bc4a888eb1496 0x2da42128421016e 0x2c162b38b7700de)) (q (w 0x212c013852702a5 0x108c0b5834b0022 0x2c145a68b4b126e 0x1bc5b48b0f033e) (w 0x2c1619e856b16ee 0x2e0e45484251161 0x143c19a851116e5 0x7bc48080f505ea))))) (q (q (q (q (w 0x254c52b8a9d1496 0x11ac23788eb16ae 0x2c143458425016e 0x2e0c587819f0102) (w 0x2da403785670ad6 0x174449e4b7396ee 0x1fcc302869d0c32 0x1cd452a86c9049e)) (q (w 0x144457683351222 0x20a4467850f03de 0xbd405180b50062 0x5c40b588fd0022) (w 0x2d2449c85450a86 0x2045b98b4d1696 0x1a245ad8b05033e 0x15ac5c18b0f0d16))) (q (q (w 0x2ddc5b4806f0ace 0x2c1633986a495db 0x1cd436487f3164e 0xa6430086a696e7) (w 0xcd40f281ef119e 0x24440d4884b16e6 0x23f443482f51636 0x24e42a1817102ba)) (q (w 0x1a2c5a68b4b1692 0x6742b58b690d12 0x18ea5c2cb7715da 0x20b44ab85d1091e) (w 0xe3c48a81ab0596 0x2dec36487570fae 0xa6c124890105ea 0x7bc46982970532)))) (q (q (q (w 0x18ea5c3c56703ca 0x17442478ae195c2 0x159c14d82cb12ae 0x2d4455283349713) (w 0xa54480822b05ea 0x2a962b38b890d5a 0x11ec24785cf13c5 0x1e943f985890d3a)) (q (w 0x1cd45b986c90a92 0x14942b382f5066a 0x240457d8a9c93c7 0x159c416884f13c6) (w 0x2bf402a847695f7 0xf25c4c68b07b2 0xdb4142867706f6 0x1d0c3908b2706d2))) (q (q (w 0x1afc36087110fe6 0x1cd439b87390d92 0x240407182f5066a 0xa6c5c48a9d1496) (w 0x149455288d315f6 0x6ac436884f105a 0x249c45781a50352 0x1a2c4a98b87129e)) (q (w 0x2dc201ec19d0ace 0x3544f484a30456 0x234c23b82030502 0x2a745c083d915fa) (w 0xcd417382f51202 0x1d5c364871d0e6a 0x1a245ad829b071e 0x1a2c4a98b870842)))))) (q (q (q (q (q (w 0x2d5c01e8915033a 0x2e0c5878aed11d6 0x2da45bb806f0ad6 0x80e5c284250ace) (w 0x2b74388c6190d41 0x143c26584e109c6 0xf640dd84770a4e 0x1a2454e816902b6)) (q (w 0x6844364aa5833a 0xbd44f18b1b109e 0x10844168aa51202 0x1a2c4a98b8712a2) (w 0x2d5c01e8915033a 0x2e0c5878aed11d6 0x2da45bb806f0ad6 0x80c5c284250ace))) (q (q (w 0x2a9617a8b1a93c7 0x255c2e882ab15c1 0x234c23b847b0936 0x240454e86ad07b2) (w 0x213c4368525154a 0x80c4f181a70346 0x2d5c4a9803d122a 0x1a2c5c2842511d6)) (q (w 0x159c2b58b83161e 0x2bb40ce8b6900de 0x6a4427403d96ee 0x23ac1a3834b122a) (w 0xd1c1a58b308407 0xf410184251696 0x2ddc2b3856b15da 0x5c45a88846807b)))) (q (q (q (w 0x18d43eb86c90e82 0x186442b85d1091e 0x182c301822b0c1a 0x2164429881516b6) (w 0x278e344868b0696 0x2b860b5819d1619 0x128a4f1c03d13c5 0xd2c4264aed8c32)) (q (w 0x6ac4f1856915f7 0x15b441e49e38352 0x7bc156828095fb 0x1c743a08b511406) (w 0x123c31a87d70d92 0x183430c88930ba2 0x2d6c30586030456 0xf42b688951032))) (q (q (w 0x2b0c3458ac50d12 0x278c1a58afd0366 0x2c361a3888293c7 0x5bc5704b318ada) (w 0x22942b5891115c3 0x2cc401e834714c2 0x2b8447348a593c6 0x15ac2b488e9113a)) (q (w 0x21fa4f1c8a5007a 0x22944f18ae18ada 0x21fc1cb8b30914b 0x278e2b688a5067a) (w 0x5ac12780b50021 0x1884533806902e2 0x2d6c30586030392 0x2a34598c6890d16))))) (q (q (q (q (w 0x19725b4c03d114a 0xe5c5b44b7785ea 0x15a4452833d13c6 0x159c1018396914b) (w 0x278e4528a0b067a 0x24525b4c1cd0b31 0x278c2b388eb068e 0x2a7412748a5914a)) (q (w 0x2c3c0cf80b70176 0x24024f1c1c900da 0x68c54e886d154a 0x11d41ec83cd0946) (w 0x24544f18aff08f2 0x159c4758b5712a6 0x182c5a68a0b114a 0x180c30f86190c42))) (q (q (w 0x2824345868916d2 0x128a57fc03d12a2 0x2e0623c8475079a 0x14943a589ab0d39) (w 0x6a40d5884f1702 0x254c4ab89e30ba2 0x187c57f856711d6 0x180c11586210c32)) (q (w 0x1a2422b8b690c16 0x282c4a88b4d0d16 0x1d2e452803d1412 0x93a4a8c68f0cad) (w 0x5bc0b8801116fa 0x187c25180d502d6 0x180c0e486210c32 0x11e423a83f50c16)))) (q (q (q (w 0x278e2ad8a8e9357 0x1a343358a8f8a8e 0xfd44d585a50b8a 0x2992335c47908ea) (w 0x5bc0b5855b0aba 0x19ac28483d90a8e 0x67423c847507ea 0x29a2335c74b007a)) (q (w 0x2db431a49ab87a6 0x20a42e882f5091e 0x24e4434893d11fa 0x1f5c2bd863494cb) (w 0x2dec0d586c914ca 0x174455282f51222 0x24e4434893d11fa 0x5c40ae824f0ad6))) (q (q (w 0x1834310861902de 0x182c30181c90456 0x1a245a58b4916b6 0x1d2c452803d0d16) (w 0x15ac5b3457b8cd6 0x29940ce857a94cb 0x5cc008457b8cd6 0x1a405680a7049e)) (q (w 0x2d4c5a88a028cd7 0x1f5c364871d0e82 0x19ac40c848f0c6a 0x21fc44a88930ba2) (w 0x2b343a580810ada 0x1834305822b158a 0x2da430186190c42 0x2b0c34586891596)))))))) (q (q (q (q (q (q (q (w 0x19ae2bd8b75007a 0x1c762a3855b0769 0x19ac23c8509079a 0x2da4301861f16ea) (w 0x2b0c565868b0d12 0x15ee3a5803d0af6 0x14241e6861f0e39 0x1a245b484790c06)) (q (w 0x2b0c5658b750d16 0x28c2335c74b007a 0x1c7628680350ad2 0x11e43a0cb3114c9) (w 0x67c0b7816b0e3a 0x15ec3a5803d0cd6 0x1d2c01e87408cd7 0x5ac52f47418af6))) (q (q (w 0xf43a080b71662 0x1d06335857b0e96 0x15b443f8b071105 0x1a943428325072e) (w 0x2b741fe850f0a82 0x29c01684710946 0x15ec3a588a507b2 0x18643358ac516ea)) (q (w 0x2b2c5b486030c3e 0x1d04561868b0d12 0x2b34008457b807a 0x11c41fe850e914b) (w 0x156c501c3b5079a 0x229426280ef0a8e 0x180c034861f0af6 0x1a2c3448b690c16)))) (q (q (q (w 0x1d045618acb16ea 0xf601e874b0cd6 0x15ee0ee86851445 0x151c0b9855b04aa) (w 0x1d0627486848cd7 0x95428781dd1446 0x1314344817301de 0xf4335846f0e97)) (q (w 0x1a245ba8acd1596 0x19ae5618a0b098a 0x282c52fc1731149 0x149c097850e94d3) (w 0x2c1e31486a695ff 0x79452a82930596 0x2dcc58d83351106 0x22041a582f50a86))) (q (q (w 0x15b443f889510b6 0x2b0c344803d1596 0x282c20f8acd02ca 0x2dd405681b516ea) (w 0x282c566816515fa 0x2c6e0f78b1e82cb 0xd2c58d816510f9 0x224443f88951102)) (q (w 0x29a457f8afd0ada 0x2b2c01e841f08de 0x1a2c562868916ea 0x2b0c262866b0102) (w 0x280a0b2ca0b114a 0x151c077855b0aba 0x2b0c45284c502ca 0x5965ba8acb1416))))) (q (q (q (q (w 0x11c42ad855d12fd 0x150c505446f8a8e 0x280e19086a48cd7 0x94a534c37115e2) (w 0x2bc63538a6904de 0x206443e834b0f8d 0x19cc2b6889110fe 0x1a2c5628ac90d4a)) (q (w 0xb40538689007a 0x149c57e866b004e 0x2b2c1ec846f083e 0x14140b28b750172) (w 0x1f92237ca0b1586 0x8d432e8b531682 0x2254440887d05ea 0x2b242b6889110fe))) (q (q (w 0x19ae2bd82528a0b 0x1414335854114d1 0x11bc28784a5097a 0x5941ec80b9005a) (w 0x2b345658a0b007a 0x1a2c562868916ea 0x59603380811586 0xed435084970c51)) (q (w 0x15b443e446f8d0a 0x19ae2a48b048a0b 0x1e943f98589164e 0xf6452f45898a4a) (w 0x282c56184770f8f 0x11e23f2c16516ea 0x2dd45058ac30f8e 0x150c57847c782ca)))) (q (q (q (w 0x282c56686890f8e 0x282c0ba803d1586 0xf344f18ab08f8f 0x297e21384790a12) (w 0x11e42a383cd13c5 0x2ac62b6889094d3 0x1d1c578c7dd0f95 0x2bf611a8b510bf6)) (q (w 0x102c2b688951102 0x2dd45658a0b14d2 0x1a243458ac51592 0x2ac45618ae102ca) (w 0x14163e38505007a 0x2d140ec81db08dd 0x107c29f83b513d2 0x12f423c8477114a))) (q (q (w 0x14142858509098a 0x297c344868b007a 0x282c5658b7502ca 0x125c583446f9586) (w 0x9cc3504505876a 0x7742bd8685052a 0x14fc282c4770a0a 0x107c3448509097a)) (q (w 0xed41e685048f8f 0x9cc14a45058d12 0x2ac635389e984de 0xcc35284e90a1d) (w 0xa5414b874b114a 0x11a435386290c7e 0x14143e38a5f159a 0x2b2c5ba8a0b083e)))))) (q (q (q (q (q (w 0x11bc558803d1586 0x86414a450582ca 0x85c12a82070e97 0x141423b87e507b2) (w 0x297c3458acd1562 0x2b2c5ba816508de 0x11be01e8ac31416 0xa6410c8033040d)) (q (w 0x150c2374505852a 0x1424534446f9416 0x2dd40b2846f08f2 0x5965618a0b1596) (w 0x5bc0b588b514d1 0x22c2237c3d90a12 0x20242c447c78ace 0x234a2c4c5b90f72))) (q (q (w 0x16240f281ef042e 0x2a9448a81a9109e 0x594525815710da 0x25542c6890111d6) (w 0x1ee62b38b57007a 0x7940f7829911a5 0x24540d4884f0b12 0x1b40ac886d154a)) (q (w 0x80c480858d0f72 0x25544758b5712a6 0xedc345803d0ace 0x14343e38a9f033e) (w 0x1b414c420382ca 0x1efa3dcc2170b13 0x1cee2dc83350e76 0x11d423d846f0405)))) (q (q (q (w 0xed2101c16507b2 0x15ac45489371356 0x2d342a3855b0aba 0x80e28481650406) (w 0x150c237c4490d4d 0x1bc01e8b4d085e 0x10c4223846e8fcb 0x1eec5a84809807a)) (q (w 0x16340f782350b72 0x231459f88991142 0x4445e889d1172 0x159c3f283d9153a) (w 0xedc344868b007a 0x80c037880902d6 0xbd41b4420382ca 0x229627486a48f77))) (q (q (w 0x4e4454c50f13c2 0x1f9423b8a7302ca 0x1bc40485430a8a 0x2cfc54448b18406) (w 0x20240b588b10022 0x22a2458c16500de 0x2bf445088a9961e 0x29cc0b281711162)) (q (w 0x150c2a287e508ee 0x80c205806f1012 0x22d645e88a89163 0x29cc0b2803d1162) (w 0x150c2a287e508ee 0x22c6101806f1012 0x1a2c2c688b91151 0x1f9423b8a7302ca))))) (q (q (q (q (w 0x1bc40485430a8a 0xf445a88b10406 0x1f9423b8a7302ca 0x1bc40485430a8a) (w 0x231445448b18406 0x11dc53981650d12 0x20242a185450fca 0x22a245ac20300de)) (q (w 0x11dc45a88b1113a 0x150c2a28a730fca 0x80c0b2806f1012 0x20262b388ea8fcb) (w 0x2b02454c8050f91 0x8c40e848b18ad6 0x2d4437e86770bb2 0x1d0c3578b270d3a))) (q (q (w 0x1b2435f876f0fe6 0x1cec39a8737078e 0xd2c01c81e5066a 0xed442583e3080a) (w 0x139c2ae85110a4e 0x4c27a85470a1e 0x24dc49a8923114e 0x1a2c2b589390b1a)) (q (w 0x2d52202c2f508f2 0x1a9448886730352 0x1fcc3a2836906ee 0x1f8c3f386c90d82) (w 0x101425285410cba 0x23f4434858d05ea 0xf42b5893b1272 0x1a245a48b4b0d16)))) (q (q (q (w 0x299c09c815d02e2 0x5bc0b588b10012 0x1f9423c8b4d02ca 0x19cc35142038406) (w 0xd2c0d4884c880b 0x1cdc19a86af951a 0x1b261b687430d7e 0x1cde2ad84bf0a8d)) (q (w 0x113c2a386610d41 0x1cee39b83b50aba 0x23440f782350d91 0x67c17a87b9128e) (w 0x1c744e8803707b6 0x5ac0b781711462 0x253401e894902ca 0x11e41fa89450e76))) (q (q (w 0x80c5048a6508ea 0x1b262b4820311d2 0x11da38ec4e30991 0x18fc314473b892e) (w 0x28240b881648e8b 0x183435347e38406 0x1f243f3c5f90fcb 0x11dc3a286a68f93)) (q (w 0x1ee45588295006e 0x2524115823511a2 0x2c9c47448b1928a 0xddc5308ae5109a) (w 0x1f2c361874706d6 0x1a9430686730bf2 0x1f2435f87f50d4e 0x150c008886b1162))))))) (q (q (q (q (q (q (w 0x1f8c4e8816b02ba 0x109c2b48949115a 0x2994364840b083e 0x59401e82031412) (w 0x1b0e36383668407 0xa0a364c5e10c85 0x1ce419a474793ea 0x5ac00846c18d82)) (q (w 0x22b439cc0b1016e 0x80c0b28a0914ca 0x2d2c0588b008f93 0x19c00847cb913a) (w 0x5c445047e38406 0x29623e3c1650f8e 0x2d3422b80b70ace 0x15ac05b88fc8feb))) (q (q (w 0x1f1c10181650fc6 0x80c0b287f502e2 0x1f8e30685f48f8f 0x5ac0b485671201) (w 0x59411a87c70feb 0x22863248970913b 0x15ac4aa87391275 0xf444e88bd0ace)) (q (w 0x192201ec20302ca 0x159c4a947398536 0x2d442b38b56913b 0x2d4c38f86bf0e86) (w 0x5940b5889d1012 0x1f2434582030102 0x1fd60b287f5007a 0x15ec404c4ed0d4d)))) (q (q (q (w 0x15ee0ef8a2304de 0x1c7c5a9856b1271 0x2d245a887430d7e 0x1a2c0408011016e) (w 0x80c3e387cb0d12 0x19c101489d82ca 0x1afc3a18b50915b 0x22e44628b530e3e)) (q (w 0x1f2c3e388ad113a 0x2040b2803d0fea 0x1f24344868b0406 0x1afe4008788807b) (w 0x5ac544471f8ec6 0x2a6405b80bb0e87 0x159c2b58b2b14ae 0x80c0b28191007a))) (q (q (w 0x5964008774807b 0x2a2201ec5690079 0x2b02101c0b70176 0x5ac10188cf016a) (w 0x1dd60cf806714ae 0x18e23c4c0b71409 0x192448f47c78536 0x237415488368f93)) (q (w 0x1fd613b82ab0f97 0x29323e5c9790f95 0x22762a380f502de 0x11e23dec7f90f79) (w 0x2ec23a48ad87ae 0x22d61e684709163 0x24de48880b71529 0x17a24d5c1dd05c9))))) (q (q (q (q (w 0x17a632186470446 0x24724e8c3f70769 0x76417049e18c16 0x163448e42e185c6) (w 0x92c14c42e39236 0x281657885f893eb 0x11e23a3c7470c71 0x1f843934a0b8176)) (q (w 0x1f8642080108e4f 0xea40018b210ec5 0xc1618283968ec7 0x210617482f31645) (w 0xd7a0e9c1d30021 0x295e1cc8397043e 0x151a52cc4e90d41 0x7bc4a34a6189be))) (q (q (w 0x23442b788d294cb 0x165e2d2859694cf 0x1f7a4d3c9a70b05 0x109423847df8f5a) (w 0x2a660448820952b 0x1adc0e84a9f918e 0x9ae13589d28d6f 0x1bca552c5c916b5)) (q (w 0x270c34d4ac3900a 0x27142c149c38d56 0x2b26554880a958b 0x1662565c6ab0a6e) (w 0x1d8a2ccc6890d16 0x10ba206c40d082a 0x1a12217c54700de 0x1912334c3210cd2)))) (q (q (q (w 0xfec0294acd85aa 0x161a029c2250056 0xe5a112c5011526 0x2b0c3cd4ae1835e) (w 0x2b0e29d81930f37 0x2b9625884a70ec5 0xa6c57ec5cf0c91 0x2c061aa838f0d3a)) (q (w 0xdc2583c4130a75 0x26e42c34b0f8642 0x14944d8869c9637 0x1d2c14c49b18ba2) (w 0x1bc03384748e97 0x14e45228582963f 0x1aec3aa877a9643 0x180a595c003083a))) (q (q (w 0x2d062108b318c3e 0x1eaa5a2c1a7033d 0x122c31a47ab8fbe 0x19f41da47df8ba6) (w 0x2d2e4fe83369693 0x23725a6c6fb0325 0x2d4e2e88b518c32 0x160a5aaca7d066d)) (q (w 0x64a3c9c793135a 0x120431a49ad9636 0x48c53c81929637 0x1f045a985b294f3) (w 0x2d4e23f85868f83 0x1e525abc2d30735 0x1aaa408c6ab1022 0x1524352480b9016)))))) (q (q (q (q (q (w 0x1db63b683a896cf 0x16cc3558a830f7d 0x1a723dfc8dd0ba2 0x23742e885b31392) (w 0x270439a49c991b2 0x287650e85b28e6b 0x2f2541c0ab15d9 0x1bdc0cc4aed80ce)) (q (w 0x174431a87db0fba 0x48c576849b11ba 0x20446c860d10fa 0xebc4638a8308f6) (w 0xf84238847911a2 0x2b8a541c68914ce 0x15fa571c5d10902 0x2872403c8071382))) (q (q (w 0x1e524e0c5d10902 0x14043e087958f5a 0x19ec4db47c18246 0x1f7440087fb0fd2) (w 0xd042c987db0f62 0x120457189c10c6a 0x225c46688dd0ba2 0x133430685ed11aa)) (q (w 0x193456d88c70c32 0x204a3edc8d1077e 0x1aac1b687dd8d8e 0x233c34487da8fd3) (w 0x151a3edc8d91506 0x423edc7db0ab6 0x19c45af889901e6 0x1f6e3ed85fd0cfa)))) (q (q (q (w 0x2d2a39fc7610e7d 0x11c23fdc1170696 0xc4238489988f6 0xcf434c49c188ea) (w 0x2a0e4e088ce943b 0x2b8e31a87ab0afd 0x2b8c23d84811505 0x183446e85d116ce)) (q (w 0x1f6c33e861911b2 0x2a0e3448adb14ce 0x21f4576c1ab033d 0x164c4e487c1168e) (w 0x1e8c1db80350f6a 0xea4053876b08ee 0x122c2478487103e 0x235444b88cd08f6))) (q (q (w 0x237446388d90bda 0x1f042e88ae28f83 0x1f0646c860d11ba 0xe6a4e4c33d0735) (w 0x2b8e16a8649044e 0x10b45b386190f81 0xebc3268adb1506 0x19f44688005099a)) (q (w 0x1f063448a670fb6 0x4c40cf80270299 0x1cde39b87c08fb7 0x12044bd877d0c69) (w 0xefc30688dd0ba2 0x186434488d1119e 0x1f0439b840b084a 0xf8239bc68711b2))))) (q (q (q (q (w 0xed23e0c4711382 0x1cde46b87370c3e 0x1aaa541c1230325 0x1e8c3f649e593ca) (w 0xc5c1d4867b0ed6 0x18d434b869d090e 0x17443eb87f30fbe 0x2db62e885b296d3)) (q (w 0x2da23b3c7670751 0x23544668adb1376 0x299c46c88dd0c1a 0x187c1da84cd097e) (w 0x1a1c39b864d11ae 0xea239bc6190d12 0x99430a476b8ed6 0x201e40386aa94cf))) (q (q (w 0x1e7238fc71f0751 0x1f74355479d8f5a 0x2da609183368fbb 0x23625b9c9db11b9) (w 0x2dcc46c47bf8f7e 0x180c038842c96e7 0x1f741b44b758c0a 0x2dee4e285848fbb)) (q (w 0x2df63558ac90a71 0x14ea5c1c7370d45 0x25ea564c6ab1592 0x10845a44b85877e) (w 0x1fe43bf8b85119e 0x19cc46b89b70fee 0x11145a4477f8816 0x2b6c3bf88dd0bd2)))) (q (q (q (w 0x235c5c1865f0c06 0x1a2446888d90e6e 0x19c0cf47378d0e 0x1fde04581948eff) (w 0x165a5a4c345071d 0x71c1004597839a 0x1a162d586848403 0xc1a2cdc1cd0b35)) (q (w 0x72412743078396 0x9460e48250849f 0x94a12ac1c904a9 0x71c10342538392) (w 0xc260e58308840f 0x18a22e1c5a70b85 0x169c2f546298b52 0x1f2e1c287ca8bd7))) (q (q (w 0x1d02101c0b10405 0x16ac33447418b56 0x16660e685988b57 0x177a11ec1c10479) (w 0x168c33d45df8b3e 0xf2e1cf83ca8cd3 0x106a20ec3a10839 0x70411f441b8742)) (q (w 0xbf60e182fc847f 0x7d217dc1c305f5 0x168430b41f5837e 0x12ee1d184ba8c2f) (w 0x12e225bc3a3096d 0x70411d44b98746 0x7e60df81f88477 0xf220fbc1bf03ed))))))))) (q (q (q (q (q (q (q (q (w 0xe7c1e343c9873e 0x16460e28590878f 0x164a2c7c1c50b1d 0x15b45104593838a) (w 0x1d162d487448cf7 0x1412510c5730325 0x72c1824505967e 0x28660e18a18860b)) (q (w 0x283a595c3a11655 0x7041174a099412 0x8962b48224845f 0x2b92206c3a10819) (w 0x15b44d64a0f8746 0x2b962b38b20935b 0xa3c0ca630f01 0x1aec00146b98d72))) (q (q (w 0x1ac635880028d77 0xa359c6b30005 0x1b3c03040038d6a 0x1ad637e81d080c3) (w 0x742367c6ff03a1 0x1c0c0e846fd8e02 0x74638281d08dff 0xea218dc7330635)) (q (w 0x1da41d447018eca 0x1c0e40986aa8753 0xc6a355c80f0d55 0x1fe4375431b900a) (w 0x1bbe3d686ee8dd7 0x1b72030c7ad00c1 0x20043d846dd8ec2 0x1cce400876e8e0b)))) (q (q (q (w 0x1c22371c8010dc5 0x200438947099002 0x1d8640187768e27 0x1b3a358c8030d61) (w 0x200c38046cf9006 0x1ace3f886b28e03 0x1d9a37ec7f10df9 0x1f543d947658fe2)) (q (w 0x1c5e3ea87168ecf 0x1bfa001c7d50005 0x1f541d446ff8faa 0x1b2e3d186ca8753) (w 0x1b9a36bc7a30dad 0x1e8c3c646e78f46 0x1ae63d186b88ed3 0x1b323b5c7a30ed5))) (q (q (w 0x1d5436846cd8eaa 0x1c3e3aa870e8da3 0x1aea38dc7550e35 0x71c00846bb8eaa) (w 0x75e0eb8010838f 0x420e6c1cd0021 0x72400841bd837a 0x72e0e580108393)) (q (w 0x420eac1d50021 0x21ec00847559166 0x1dde45c80108edf 0x423c6c8c50021) (w 0x217c00847a39182 0x1ec645e80108f5b 0x78a008c81d0021 0x340f140098012))))) (q (q (q (q (w 0x3e00781e2801b 0x163a0f1c3a50b21 0xe942c9458f874a 0x78e2ce81e28b23) (w 0x16422c7c59d0b1d 0x16942cd45918b3a 0x166e10e85c28b27 0x1d122d5c4e30b55)) (q (w 0x15dc54145c3889e 0x1ece2b98ac28e8b 0x14f23eac57714f1 0x71a3f8c80b1552) (w 0x29241b447f9806e 0x3400481ca9003 0x20161bb838a9007 0x203e2eb85d913a5))) (q (q (w 0x1d5a409c06d04a5 0x29ec27f481d9376 0x107c3e0485f8d36 0x200640086f290f7) (w 0x17a2459c74510f9 0x2ab40ca48b98c46 0x23060ca887c917b 0x11c4462c06b0861)) (q (w 0x3c42634a6388ee 0x29ee35d87b694f3 0x1af2541c06904a5 0x20741c74aad8422) (w 0x2c8658f8a149587 0x26861c789a10d39 0x191c321829b0b9e 0x3c0048a88967f)))) (q (q (q (w 0x22f42314b83801a 0x2e1e1a589c2917b 0x22f25c4c00702f5 0xe5245ec08b090a) (w 0xa6c1cc4b8b867a 0x2e3e25a840c971b 0x2e462b885390a76 0xe5a42fc11710bd)) (q (w 0x20741c54b93867a 0x141f08476972b 0x2e662188b9780d6 0x1a923e3c60d0f8d) (w 0x64c43e4b9b89c6 0x2e7e08b84fe973b 0x217a5d0c02f038d 0x18645ba485f8696))) (q (q (w 0x2e9634588d89747 0x2e9e36787c50bbd 0x67a53dca7b0b1d 0x27045444ba98146) (w 0x2a225d5c545163e 0x67a57fcaff026a 0x42c0cf4bad967a 0x18ea5d8c081175f)) (q (w 0x14025d9c39b0536 0x1d0a5d8c4651762 0x1874322474382de 0x2ede2238602976b) (w 0x185a5dcc08108cd 0x17ec5ddc5f504be 0x2e0e46b8b82977b 0x1a9a38fc71f0971)))))) (q (q (q (q (q (w 0x2ee40cf4bbf8a92 0x42c092847f081a 0x14045d884b1094e 0x29d43c1887d09fa) (w 0x235440689fb0faa 0x236446883bf112e 0x237c3438689118e 0x14f25d8c8d3119e)) (q (w 0x103429e4bb98826 0x202c5548bb89783 0x12bc5df861911b6 0x104c5654bc3919e) (w 0x14dc22c857e978b 0x29d45548a3709fa 0x2f1e406880b13f6 0x25ec5e4c01f0795))) (q (q (w 0x195a5e5c48108c6 0x104c2c7866b0a6a 0x1dac3b887b51796 0x18d42e885db0e02) (w 0x152c2a688cd11aa 0x1e0c4068af30902 0x176e4dd87d713f6 0x2f2e2a484f50fca)) (q (w 0x177a403c481100d 0x270c34b8bcd8426 0x20344cf858d0c9e 0x1d943e287cf177a) (w 0x104c5e284ab0e02 0x2f025e7c80b1152 0xee41e088c7023a 0x234425784fd09fe)))) (q (q (q (w 0x152c44b88d51796 0x202c554880d14ea 0x104c2c685f49783 0x2f2e306861911b6) (w 0x23443458bbf11b2 0x22a45e088dd1786 0x1a725e0c8cf1016 0x190c16c85cf168e)) (q (w 0x207c46d86190c8e 0x11fc23e8483179e 0x267c51b857f08f6 0x233446a880d13f6) (w 0x2ec45e0880711ba 0x2f22403c8d3119e 0x17d423184610b1a 0x237430c88db0826))) (q (q (w 0x1e0c5df860d0bb6 0x1dc440589fb1152 0x23542a6857d0e02 0x147428b8521119a) (w 0x15842b183b48bb7 0xe3a5e0c6a71763 0xa6c16c88cb168e 0x11ec2418647103e)) (q (w 0x12042c24bc38b0a 0x23745e58bc29793 0x28dc34588d91792 0x202c4fd875f1152) (w 0x233c2ed88cf0e06 0x2b6a2edcadb11a6 0x176c5e1c8df0d12 0x2f4634488de8bb7))))) (q (q (q (q (w 0x1f4a2edc5db100d 0x13a45b348078d7a 0x173c202869697a7 0x267c2bf847b0c86) (w 0x2f564fd880d146e 0x2e9252cc4e714b1 0x11f45e74bcb9796 0x176a5e7c57f08fe)) (q (w 0x2f5e29985db88ae 0x6b446589791425 0x14944308843035e 0x2f662c285870a9e) (w 0x27ec51b89bb17ae 0x82c0e84bd78902 0x65400d8b9097b7 0x207c0d3887d169a))) (q (q (w 0x225c46a85850906 0x2f7634585e89723 0x14944218b910bb5 0x1b1429985210a3a) (w 0x176e4fd8a370f3a 0x236a5c8c61917a9 0x28dc2ed8b91179e 0x237446688d513f6)) (q (w 0xb641cc45db97ae 0x2f3e2c786589723 0x236a5e5cbcb0d4d 0x12bc35386191772) (w 0x1e744548bcb11a2 0x176c2a489fb1016 0x2f0c2edcbd711ba 0xfe41fa86429787)))) (q (q (q (w 0x191c1ff86449797 0x2f7e16c864897ab 0x14ea5f0c5db17a1 0x14042dc8021081a) (w 0x11f43b587b50b22 0x1ef45548a370afe 0x203440589fb14ea 0xefc5e384a70962)) (q (w 0x2d465eb8b508aff 0xf04280801b08cd 0x236c2098ac88783 0x23625a8cb51178f) (w 0xf8c5ba857f0b2a 0x23542f687370756 0x14cc22b8897119a 0x23445a88bc711be))) (q (q (w 0x15fe5e185db17c2 0x1a5c34e83170cd1 0xe7616c839c862f 0x1cde27e853512f5) (w 0x25ee46f868711b1 0x29d43c18737077e 0x25ea39bc80d13f6 0x17e446d4b518bb6)) (q (w 0x16c353860d0c32 0x1184233847f141e 0x1e0c27e85350782 0x202c4fd8a751152) (w 0x23745a883bf101a 0x23545f088d10e6e 0x15fc2a68549112e 0x10ba2bfcbc30bb6))))))) (q (q (q (q (q (q (w 0x115c2edc6190c46 0x210c089887c8e6f 0x2d461cb8ae1034a 0x12942a4873711a5) (w 0xefc4068a7509fa 0x10f421b84608e6f 0x17400d86ba96eb 0x1a9a230c46508c2)) (q (w 0x23442a4857f0e6e 0xd4c0e8473795b6 0xe341c7830b06fe 0xb6416b88cb1706) (w 0x2f0e44b88d50536 0x19242e78b050d2d 0x1dac3cf85591786 0x152446688d50eca))) (q (q (w 0xcb44634bc3903e 0x1344592865b09fe 0x18944bd8bc30cea 0x2bcc53a87030ebe) (w 0x25ee23d880d133e 0x13f428080e90975 0x11f4241897a9787 0x2b6c468857f08fe)) (q (w 0x2efc56d89c70e6e 0x1a5c5e6869a8e6f 0x2f1e38087c512f7 0x23745e6c481138d) (w 0x156239bcadb0e6e 0x12da3cfc7650f3e 0x3ae32c865701d6 0x28c1e980450071)))) (q (q (q (w 0x79443e87430272 0x116c40f85b9032a 0x17d42c3848308b2 0xed434588d90b1a) (w 0x188c46d842f097a 0x235c353860d0c32 0x27ac39b854908ae 0x22a440687bd0e06)) (q (w 0x234c4fd8a371016 0x12042c340458afe 0x27ec51b804511ba 0x2e72022c73717a2) (w 0x1cda5cec10b0266 0x110c5334ba5974a 0x299e2e886350c76 0x23745e8c6190d4d))) (q (q (w 0x233446a85ed14ce 0x2c140754bd78a92 0x233446a8a970d7e 0x10dc2fa4be18b1a) (w 0x13d45f04be38886 0x2f8c46d880d15e6 0x2e945eb88db0b1a 0x202c35588a915b2)) (q (w 0x14842bf87370a92 0x237c022857d0a3a 0x2b14022c7370d12 0x2e9631286a28e6f) (w 0x2f861c58a390b05 0x278c5e58aff0a1d 0x1a9a57fc8d70d4e 0x108c2158aff0a7e))))) (q (q (q (q (w 0x18643458b5b0c06 0x103c30985f48a7f 0x16c11d4aff8d6a 0x118c2fa85fb0c26) (w 0x1c5c1d4847d081e 0x196407582f50f16 0x2a5a38bc8cd11aa 0x15c59b4aff95fe)) (q (w 0x4d45a58a8905ee 0x225c466810b025e 0x18342a086a697cb 0xbdc59b84170bea) (w 0x2f9428784a50cba 0xedc1e181eb15fe 0x1a4c33b85b30b6a 0x163446387170d1e))) (q (q (w 0x22a43c1868b11b2 0x202c4fd87bd15e6 0x237c29f88db101a 0x144444b88cd11aa) (w 0x2b6c28e85170a42 0x234c39b85251086 0x1cdc56d86890afe 0x12040228b7a8aff)) (q (w 0x2b82022c57f11ba 0xddc4d3457f945a 0x1cde23d86428e2f 0x289a57fca410325) (w 0x2a225f2c3fd0806 0x13225f3c135025e 0xefc27e4be981ea 0x2fb65f4842e97d7)))) (q (q (q (w 0x8f25f7cb051385 0x196a38ac6fd0e2a 0x2c1432c4bf185f2 0x186e30d860297e7) (w 0x2fd6273844d12fd 0x1a9a5f4cbe90a8d 0x108c5984bf78c42 0xdc407983068847)) (q (w 0x1ad4389823a9663 0x2034579865697f3 0x2ff63068bbe97f7 0x12ac5c74bff8bea) (w 0x20442578bea971f 0x2fae30686a29023 0xed2600c1110325 0x1c1435a4c03889a))) (q (q (w 0x301e26f89de980b 0x80e04082031181 0x93a604c41f17d1 0x82c4e94c0b84de) (w 0xaec3678728981b 0x29c0508a888577 0x2a5c0b2841c8e53 0x304631086a2981f)) (q (w 0x304e27684e313bd 0x30225cfc519173d 0x6a44594c09875e 0x30563d586389167) (w 0x13fc27e80230791 0x305e25785388793 0x182c60cc06908e9 0x29642954c1b8852)))))) (q (q (q (q (q (w 0x301a60ec61917ca 0x278c3884c0789ce 0x108430d4c1f9826 0x277c26282028c37) (w 0x93c0b98a88898b 0x182c1378c1b1382 0x2eaa60dc4250c06 0x26bc2c14bab81ea)) (q (w 0x943b883c6935f 0x121c33a85b50e02 0x1efc5b985d10916 0x11446688d511ba) (w 0x308640687bd11b2 0x308e3b884870e01 0x184431b82590bed 0x16d43b5820d03a2))) (q (q (w 0x121c33a86770d3a 0x23745b985d10916 0x163444b88cd11aa 0x1ef44dd87f30fae) (w 0x236440588a9101a 0x3096380877096e7 0x308e2c28c23078d 0xe5a613c3ad0ac9)) (q (w 0x2f645d94c298366 0x2d1c614881f091e 0x2ece3eb87a5067a 0xd641ab8c111705) (w 0xadc35e4b839852 0x232c1c78bd98562 0x121c40f876d1706 0x233446a8585091e)))) (q (q (q (w 0x1a643398677112e 0x11ec60d88d31766 0x1d5c3d287f30b0a 0x166402288cf1376) (w 0x210c28e852111ae 0x236446e85d10a4a 0x11a45ee4b838d16 0x12945654469879a)) (q (w 0x10a45f384690a1e 0x14fc30188d30816 0x149442185110c32 0x166446f8ac51706) (w 0x11a602288cf11ae 0x17442da80251845 0x233446a88dd0f7e 0x1e942c684f5008a))) (q (q (w 0x148440687bd1376 0x1a2c46c8ac50a3a 0x17640f585b48a7f 0x16d419586989597) (w 0x17dc11583709707 0x161423d86430c1a 0xbd44648b830b9e 0x1fcc3d2865905ce)) (q (w 0x1ef429f880b1152 0x16344dd880d15e6 0x2e0e463868b11b2 0x126c04080c7103d) (w 0x10ec12c847108f2 0x17d42fb840b086a 0x1b3c3668613007e 0xf1c3b887730e02))))) (q (q (q (q (w 0x16cc2da83b7004a 0x2b2c5c186770d1e 0x148428e85250a7e 0x1b643de88a9158a) (w 0x16344dd880d1016 0x231c46c846911b6 0x233446a84f50d16 0x237c02288cf112e)) (q (w 0x11a63298336818f 0x2d1a29fc123032d 0x2b12309c33d072e 0x31e0638b8395b6) (w 0x28b25d9c1b1072d 0x2f9e1cb8399059e 0x2a24608c42908e9 0x11dc1e88a898e52))) (q (q (w 0x265a24cc7290932 0x1ca41da89978842 0xf1a24cc8d70932 0x2d3a60dc5b5004a) (w 0x125c45a4b4f8926 0x2f9452c83b4916b 0x231423b4a598c32 0x14aa462c3d714a6)) (q (w 0x14aa529c3ab075e 0x178c56644038806 0x2f964ec869c959b 0x2e0a611c67d0d49) (w 0x2caa063c0c70d12 0x1dac3f64b83886a 0x30b63d585869857 0x2f1a617c3db08f1)))) (q (q (q (w 0x1fcc2c3869707da 0x8e42fd4bc78f4a 0x30ce34588d09863 0x1ca6544872915ed) (w 0x14f41b686551841 0x11d435d840b00b6 0x65451080810036 0x57c0ab88c910fa)) (q (w 0x2dcc46d872901c6 0x11ec245881f0eda 0x1e745248587140e 0x27ec40587a50d8a) (w 0x233446a88dd1376 0x21842a5854d112e 0x233c46880c70a9e 0x18645df4729808a))) (q (q (w 0x298c3118bbe9193 0x2c0ab80bc9513 0x102c06084750406 0x18343c385f50922) (w 0x173c1f686430e02 0x2a241db83d90b66 0x22a43de858708f6 0x202c40687a50d8a)) (q (w 0x236c2c689bb13f6 0x2364394862b1192 0x153446688d51866 0x218446888df0a96) (w 0x233c06388d30a9e 0x14845334729808a 0x23744dd87d70afa 0x17b434588d91192)))))))) (q (q (q (q (q (q (q (w 0x234c2a588cd11aa 0x16343df4af7818e 0x17442da47bf91b2 0x2a5c39983c7004a) (w 0x235446e87bf07ce 0x31c2a5854d119a 0x20343de858d008a 0x138c5b347bf91b2)) (q (w 0x14944218b9d0a1e 0x2a242498497076a 0x2ef2544c51111ae 0x1f4434786570a6a) (w 0xedc2d983ef0ed6 0x1ef43df862b1512 0x203436288a91652 0x23642c689fb1016))) (q (q (w 0x1ca457b88db0d16 0x233c46688d511a2 0x237c2a5854d008a 0x31a394c0c711a6) (w 0x2ac46047bf96ce 0x1ccc1e448c18102 0x2d445a34a89952e 0xedc460847695ef)) (q (w 0x281c27e847b103e 0x1e9436287950b0e 0x232446e89bb13f6 0x12bc0638045119e) (w 0x207e46988df0e52 0x1e542c3848b1511 0x23744dd89fb0f4a 0x230602288cd11aa)))) (q (q (q (w 0x2f1a5a8c6230d4d 0xedc27e878f160a 0x233446a8b5114c6 0x16b4460862b0a92) (w 0x207c063854d0a96 0x1ca446f88d3095e 0x2bda460c045119e 0x2a241f4869d067a)) (q (w 0x1e3c4cf84ff09fa 0x11ec2c387a50f4e 0x23042d688cd11aa 0x21842a5854d008a) (w 0x1ca425780c70a9e 0x1aea3d3c8d311be 0x39c3b68bff0832 0x13f432e8023077a))) (q (q (w 0x1e544548b2909fe 0x23642c689fb1016 0x235440f88db0f4e 0x152c2a68897119a) (w 0x237c39484af018e 0x1ca427a8adb11a6 0x6540b5887c8e53 0x271a101c0810406)) (q (w 0x1d0c1ed847708f6 0x1bec3a2820310fa 0x233c34588d1118e 0x8023a1c729008a) (w 0x2b6c3a147a78432 0x190c46e47438d16 0xedc2d985cf0c5a 0x17d423d84770c1a))))) (q (q (q (q (w 0x22a43de85870406 0x202c40687a50d8a 0x236c2c689bb13f6 0x15242a389df0816) (w 0x1ca402288cf018e 0x80e46f874311b2 0x1e942c3847b1755 0x233c39482031376)) (q (w 0x1bc42624203808a 0x12641f18b8117ae 0x1a94609871d076a 0x108c30180f50c32) (w 0x152446b89df084a 0x23643948045119e 0x13542be874316b6 0xed2211c0c70406))) (q (q (w 0x306c2d94499889e 0x1ccc35f80eb0d1e 0x233446a8521152e 0x2ca43de8be30a2e) (w 0x1634405880d1152 0x114299842311b6 0x237c3a188d90e52 0x116063820309aa)) (q (w 0xed2063c083166d 0xd3c35e42039172 0x13161d786288847 0x161c34e8633071d) (w 0x26ec51b899f0eae 0x112316c9fb101a 0x22cc42140458d12 0x2e1c3628613168e)))) (q (q (q (w 0x234446389fb1386 0x184e3df8673008a 0x123c50387ab0c75 0x11456d86128de3) (w 0x184e25784fe808b 0x18ea394c4af09f9 0x291c1b547438ba2 0x1efe33f86a48f57)) (q (w 0xdaa40fc67f0d45 0x114c32148438d8e 0x22941da4861876a 0x225e192839690fb) (w 0x1a8a459c2730d45 0xa6c1ca48b9864a 0x123c60a8a069183 0x234e055819e919f))) (q (q (w 0xc5246ac24b0c0d 0x83c131844109b2 0x2a020c0c1830302 0x4cc422431582ae) (w 0x136603681c88883 0x110654885250881 0x10c246bc2c9052d 0xa5224ac479092a)) (q (w 0x56418a48d98456 0x153c0d18862862b 0xd545f048db9042 0xa8c35a4a898a4a) (w 0x10fc30b4adb853a 0xdcc1a6838a95ef 0xa7415181d0869b 0x3c0068a80968f)))))) (q (q (q (q (q (w 0x120c4104b6791de 0xbc14687a696e7 0x2e062a78ae48f4f 0xa4a5b3c00916cd) (w 0x29414b4b878b82 0x17043208296973b 0x2ef605984789757 0x2f1e3a582070531)) (q (w 0x2caa5bcc54916f1 0x19345524bd780ba 0x2f8607a8546954b 0xa5a5ffc2550525) (w 0x2ec23b4c13859a 0x165c338868c982b 0x308622284309837 0x13f2619cc1508f2))) (q (q (w 0xdc23c8c53d0f22 0x5a45404c358602 0x11242164c3782da 0x14ba61cc60b0c0a) (w 0xc5a296c52d075a 0x23bc5b3452f9856 0x30ae1ac839a96cf 0xd5c1cb4c3b85a6)) (q (w 0x30fe1678398987b 0x11d423b844713a1 0x31063458a9093a3 0x2682621c0ad052d) (w 0x81a4d0c2ab0ba2 0x3b40c74c458b96 0xd4286813a988f 0x312610e82068a1b)))) (q (q (q (w 0x312e05380a11501 0xa4a626c1ab0735 0x3cc1b84c4f83fa 0x28cc0548b7298a3) (w 0xd645b348c7918e 0x15cc0ca4a3386ae 0x314e1e783b496e7 0x315633084e30d09)) (q (w 0x11da62bc1e50531 0x11c262cc3d9014e 0x18342fb4c5b892e 0x317e190830698bb) (w 0x2b4a3bcc6fd0ef1 0xa0a630c1d90582 0x1c9c1424c63950e 0x29be537838e8e4f))) (q (q (w 0x2c8a610cc2108ed 0x71c14c4c6584b6 0xb2c0dd4c678392 0x29be1a28a6e98d3) (w 0xe32635c139033d 0x2dc5d64c6d86ee 0x182c6058602975b 0x213409b87e09817)) (q (w 0x31be0f78776826f 0x2c8a638c4250c15 0x1592639c1f103d2 0x31d635286a308a6) (w 0x208a63bc58d0cad 0x1c4c35a4c79855a 0xe7c61283c68e27 0x31ee22684a2984b))))) (q (q (q (q (w 0xcd263eca870501 0xaac5a44c7f85ea 0xe942ce8b229693 0x320e16883949903) (w 0x1cea642c48f12e9 0x11ec57e473b87a2 0x321e05b8ae695fb 0x1962644c4470861)) (q (w 0x26c40c4c8b8b1a 0x2244144c8d811a 0x1192646cc8d110a 0x121431d4c8f877e) (w 0x324e04d8ad49923 0x181264ac12309fd 0x1b0c3814c978c3a 0x244404d88828d87))) (q (q (w 0x8ec35c87189933 0x20e416489209937 0x34004878c993b 0xafc0044c9f92d2) (w 0xafc4014ca18586 0x245274ca38586 0x67a652c905001a 0x32a60988ca7816a)) (q (w 0x32ae0e481c70525 0x2e82656c00d0012 0x2e8614a829300ce 0x12bc5724caf8482) (w 0x9046288cae9963 0x32960078ca4995f 0x32b2659cc511741 0x13842654cad801e)))) (q (q (q (w 0x343b74cb58a82 0x2234007888d0012 0x1a8c2768684911b 0x293265cc6a7196f) (w 0x2464004800d001e 0x2bc05a81d69977 0x26be4d7869a997b 0x67c5ae80bb0409)) (q (w 0x5a40b68a4c840b 0x246c1df8912997f 0x330e34386891983 0x331610f821b0525) (w 0x32de3108cb717ed 0x131a663c1a71751 0x202434244c789c2 0x3326511826f1013))) (q (q (w 0x1812630c62518c1 0xc741b84ccb8c42 0x120c247893c999b 0x3346292883a999f) (w 0x2192669c525109d 0x18643224cd58a9e 0x2d410d820699af 0x118a66cc2950526)) (q (w 0xefc4734cdb8826 0x1e4e3c9861299bb 0x337e1df868711e1 0x1fa670c58d11e1) (w 0x114606b80df08a2 0x11c0a98b2f0295 0x114c3144b2f8262 0x1a94351824919c7))))))) (q (q (q (q (q (q (w 0x339e1928ccd19cb 0x52a025c04b01bd 0x92461c4ce98442 0x33b6019819e99d7) (w 0x182a677cccd072d 0x1a1c60d4cf18492 0x92434385969837 0x33ce07a8c510ce2)) (q (w 0x338e3518ce30d49 0x339c1cb4cf5864a 0x131e2a084c699cf 0x233a67bc6710d12) (w 0xcc14b4cf98a4a 0xb044464cfb805a 0x13b46014cfd858e 0x325e1218c969807))) (q (q (w 0x5e1f88017007d 0x97400b86cb03a1 0x1dba00bc0c90196 0x95212ec0a1014e) (w 0x764662829700d2 0x18da365c21f0436 0x33fe1558cc58ba2 0x532680c66716b5)) (q (w 0x1ad2681c1b3009a 0x6401f4d058e66 0x32c2c3846507e2 0x300c35340198906) (w 0x2bcc32e4c038d46 0x342623d8b7a9a0f 0x1a8a685c03d1039 0x22a42fb4d0d8c32)))) (q (q (q (w 0x344624f83b49a1f 0x217a689c2350bed 0x109423a485f8a36 0x345e1a28ac29a2b) (w 0x275e2c689d70d55 0x17aa68cc51b1089 0x14944264d1b87fe 0x347e292883c9a3b)) (q (w 0x216268ec5171a39 0x1a41494d218a32 0x115403e4069852e 0x11560c786a700c6) (w 0xa5a691c6871129 0x260a692c223043a 0x32b2693c3ab0862 0x34a62d2859703fa))) (q (q (w 0x34ae2a487e50c71 0x34b616a82d116cd 0x34be47a848111cd 0x239a032c06500fd) (w 0x23c35d4d318136 0x1a0c1da4d338eda 0x28ee1bb8a3a9a6b 0x34de09681311501)) (q (w 0x170a2ccc5a50b31 0x3d465a45c384e6 0x34e60d78c3c996b 0x311261dc1b31875) (w 0x2ac12e4c45806e 0x15ce2b9853a84bb 0x3252401c00f1005 0x15bc3094c958aee))))) (q (q (q (q (w 0x331e0988cc68c27 0x2c1a0efc1df18c1 0x15e43fb4b078ae2 0x14fe2bb853e8fef) (w 0x32022bbc56d13f5 0x77465b4c61838a 0x1c7e1d1871e9903 0x2042607c3a1181d)) (q (w 0x139c4e848118ae2 0x326e0e08c9a93a3 0x2cba65bc1dd19cd 0x15d41e04b2f83b6) (w 0x21ee1d5887a8783 0x1e4245ec5791179 0x156c61147918ade 0x31ce0df8c7299cf))) (q (q (w 0x1fc2407c59f101d 0x15ac00c47f18af2 0x2e7e2b48b9e8033 0x2f22394c56f0e51) (w 0xc0c6794bc98ad6 0x27465fa89d08607 0x2f12597c007165d 0x2ec6194bc58ae2)) (q (w 0x33ce1bb89909867 0x119269dc26f0c51 0x15a41df8483011a 0x1acc36a809e8ad3) (w 0x171c3368b5a9a7b 0x35061b083949a7f 0x350e03785430861 0xe62482c9051949)))) (q (q (q (w 0x22e41cb4ca58592 0x337e66f88f69a8b 0x2e226a3c58d0b69 0x123c4104b89800a) (w 0x120c4344d498356 0x9bc12a4d4b902e 0x353e30080711a9b 0x35324c3c9870b6d)) (q (w 0x16da6a6c29300d2 0x18643234d51877e 0x35563db85909aa7 0x19124c3c5cf130d) (w 0xf826abc5a70b52 0x1c459c4d599a4e 0xedc20587909ab7 0x2b423b479188ea))) (q (q (w 0x180c038824e9abb 0x6941cb4d5f8c0a 0x358e05b873a9ac3 0x260a6b2c425042d) (w 0x2fac31c4d67884a 0x35ae2e8896e9ad3 0x346b6c00f18cd 0x35be15f82c31942)) (q (w 0x35c600284291671 0x32ca6b9c4130bf5 0x3bc0bc4d758492 0xa5c2cd84769aef) (w 0x35ee2a78b069af3 0x1a9a6bec0ad0369 0x12bc32b4d7f8c4a 0x18944048ba49b03)))))) (q (q (q (q (q (w 0x27b64f680ca9b07 0x24006800f0399 0x3c0e345a58b4a 0x361e12d8bf89b0b) (w 0xca23a8c6ff0ea1 0x5e2271c4e509c6 0x1a626c4cc5100de 0x2e46174d8b8ba2)) (q (w 0x36361668294985f 0x1db26c7c0a50531 0x77467a4d9197b2 0x16ac65a86a499eb) (w 0x364e28d86128b57 0x338c65c84c50d09 0x365624789b2898b 0x36226cbc68b111d))) (q (q (w 0xab440c4d998a86 0x36760b98ba09b37 0x26f26cfc3bf1109 0x26f61a5851b022e) (w 0x4da6d0c2f5066d 0x1ec209bc4f50272 0x2584007800d0012 0x3c00481c892c3)) (q (w 0x24e40f788e69b47 0x369e60186469b4b 0x24fa6d4c58d12a5 0x4444264dab811a) (w 0x8d44794dad8246 0x14945624daf91c2 0x292a6d8c03d10b2 0x1f23d6c7ad0a9e)))) (q (q (q (w 0xa526d9c18f00c6 0x36d6002802f04aa 0x36b4422811311d1 0x23cc66d88e69b5b) (w 0x46006801099b7 0x3400780090eed 0x3c64f495d92ba 0x183420585f8993f)) (q (w 0x31f663e87029b6f 0x23826dcc49b0c91 0x36ee34488ff0246 0xce24d2c9a51801) (w 0x16c6324dbd8246 0xe62632c2850502 0x9146654dbf8356 0x370611582809997))) (q (q (w 0xe2a6e1c2ab0719 0x4d40e44dc5868a 0xf44fd4dc7825e 0x372e04d8ad09b93) (w 0x1cfc34c85af18fd 0x37364dd87030fe6 0x1fd63fa8979123d 0x283447981ef12d5)) (q (w 0x88416e4979850a 0x2b0a110c0dd01b2 0x2a46c64ac3868e 0x186416c86469b9f) (w 0x1eae3d5853a9ba3 0x221a6e9c1fb052d 0x10944984dd58112 0x27664ec86989baf))))) (q (q (q (q (w 0x28c26ecc3550715 0xf44dd4ddb82b2 0x19a45ec87ee9bbb 0x1a7434c851d0632) (w 0x16c11f4ddf8716 0x378e215860a9bc3 0x37861408de10509 0x23425a9c52116a5)) (q (w 0x740fc4de58556 0x7da0fcc2810506 0xd0435e4de78042 0x57c5184de98692) (w 0x1ad438481f89bd7 0x37b60568d1483f3 0x2b9a6f7c08108ed 0x2a341c74df1814e))) (q (q (w 0x1ad438481f69be7 0x1856221861483ef 0x2f826efc7f31bbd 0x14846124df5884a) (w 0x2c7c5184df78a3a 0x37ee21289c09bf3 0x1c0a6fec6bf01d5 0xb0439748439086)) (q (w 0x15b45ca4dff858e 0x2bd62e78af49c03 0x2d3203bc0770e5d 0x28c2701c7dd065a) (w 0x11642d94e0580da 0xa5467d8e049c0f 0x20446c4e0581de 0x1cba46cc19506d6)))) (q (q (q (w 0x6bc1cc4e0986b2 0xb0c15f872e9c17 0xa42706ce0b1a72 0x34746ca4e0f83ca) (w 0x384668e8ac49b2b 0x47c59b4e13807a 0x385e2f18cd69c2b 0x18943538bd51761)) (q (w 0x386e14d8ac29c33 0x28dc31c8bfd0b09 0x37cc3ad875d15b2 0x386c4744e1d891e) (w 0x1fdc4984e1f9226 0x1cbc2f38649169e 0x19fc31189eb076a 0x1a9435387030cfa))) (q (q (w 0x1a1c1034e21928a 0x29e40a84e2383b6 0x34a402786cb0ce2 0x35346da8e230e5e) (w 0x2b5c5ea869f0c32 0x157c2b08bb1031a 0x387c4a28e191c42 0xf40d6882b110e)) (w 0x252c15c8e1c831b 0x6b401e882b031a 0x18d9226 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,564555065922452710034360025104),(11,24846642993039092099235815724867576662424989868046),(12,58492806812863091455832302524985122830),(30,95),(34,11677712430),(37,62870636635070971071570062),(41,109413823348873),(42,313095504809186272934324138565507451306119),(48,15827639704705904508939),(50,918845935957803149),(52,96768768655499),(59,64684172933940255078326358),(99,963137299094567713750344916998),(117,916177787583101432530488442964),(155,7932816107608877383704),(178,3187019),(192,3166841946426044148032764345845685445198102557),(198,330790021390722644385391236565884501958742),(222,80273610948643),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(239,132506587619501),(241,194621209362531),(250,10846928735012546469894),(251,2069053383298060412922936460328966),(252,411078048925814595148352666896638757109794),(256,95668787273862),(257,8892366596800853442760),(258,69520872336584250657857686),(259,126455112851590),(267,8633913992245169733770),(272,4868293345967603203088656224075916),(274,396364601333694486),(279,2170465435547780508135207559380998),(285,10994520702001000833034),(286,10994736874783114616842),(287,10994736881380184383498),(295,837765199746654346),(296,1053944579064430763),(297,1053937981860438154),(298,1053944578930204810),(302,932325396946477086),(309,18112759891526742782501742838389424141),(349,2271877479334687806636249575604240),(368,1080969475564880016),(369,8634112159971199967296),(381,11289920813158069854226),(382,11289920815357093109778),(385,1099011912291967123),(386,869296994677686418),(387,133052988022930),(388,133053390676114),(394,87421711597622),(395,13873626945170107465812),(397,126034796609696959604080660),(422,1441187618846318617),(430,12886417560),(432,12416557208),(462,1085473625417711761),(468,14794739153262386675778),(480,103375480398456633684475911),(483,12027664488512367419398),(484,6937391252185562137352696987500616),(485,12027736550504451858438),(513,128107669012692),(514,1933429),(518,2028466290842674116885172300431366),(525,12175256455500821782538),(526,12175328513094859710474),(529,123616354697175889837621282),(535,8634067138824709456076),(544,87421308575798),(552,435806883542358030672054009992),(554,8117342099539577962640),(560,67963555842068352477073370509482319890),(564,93696068076206599713513494),(567,14765629643),(586,579421832554398342737652990090),(588,1067478470241165512),(603,12470404365078758055954),(604,12470512451469814947858),(605,12470512453668838203410),(609,1094495670428688586),(610,1090003066923942060),(611,121510397894802),(620,11476811910),(625,959382731456159922),(642,1035924132972388494),(646,109411608748178),(659,1026940026482163865),(662,14564376728),(663,7626468292737746201264895734382658),(671,1288077325875011598),(692,12322888959833657434129),(697,1558296054712582175),(699,3506207),(701,16241762475),(703,869297543963713689),(708,96218408665227),(711,194620672491619),(712,194621209395299),(713,16242262243),(715,15705358563),(716,1859799),(717,15637995687),(722,124806650757288),(725,16242073779),(737,130307833077937),(749,8892398117600668303566),(751,13282160193960348811304),(756,8892393619499203035336),(757,131957033337000),(777,12618090910408166268950),(778,269902968788200383292715319340),(779,1639371844329504812),(781,1085496717980852429),(788,1080994218401956012),(790,508958440845484088),(820,1675403390463148084),(821,958557),(829,1288059732078305294),(834,134706416484532),(853,3473502),(854,1058448728581857422),(855,7895931630504640978999),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,2312442300355490579888528234397714),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,3187027),(864,1896046233139953702),(865,423371354281492522),(866,3514655),(867,3547451),(868,1085497268072218825),(869,1053944579802652841),(870,3350793),(871,14499591230488700059682),(872,3350797),(875,3318031),(877,3514641),(878,3547409),(881,3186967),(883,3318039),(885,3449113),(887,3514653),(888,4169432586702557675537),(892,932341891634380959),(893,2351198),(894,14647165183078376472610),(895,14794739135668052885538),(896,14499591248083033849922),(897,3539038),(898,3187043),(899,7896048724098979774550),(900,3186983),(903,3350823),(904,134156593750236),(905,11031603344631304355874),(906,2150183021712667094620374800023562),(907,28413151358205853459415069),(909,3350827),(910,1103514963975757970),(911,282280555275775397087943393298),(913,2482270),(915,34155991687194967395319822),(916,12618090910408166268998),(918,3186995),(919,963869287847886934),(921,3187015),(922,2892087),(923,132506990739537),(924,132506722107441),(925,1085481323139809415),(927,3547447),(928,134706416525492),(929,1657386792192180272),(930,157236001693727),(931,34156139261147557071765518),(933,96218677321870),(936,11695686131284848214050),(938,80273610948709),(943,3547457),(944,3219787),(945,2028448957264014187361744988487686),(946,14647165200672710262850),(947,3285347),(948,3318099),(949,14942313105852063088706),(950,15052993570294320398402),(951,711649014735487006),(954,5903674258397220945966),(955,1035908187906162790),(956,12212194965348715659298),(958,3023183),(959,87971601760395),(960,529900602323420399103912361998),(961,3514703),(964,932333094467477639),(966,1089951383434608754),(967,3383639),(968,515045625596326953935000232018),(969,34760085716187645571948566),(970,3514711),(972,3383643),(973,2842911),(974,3514715),(975,247616118703174372530829410332),(977,1080944184179867760),(979,11879637135),(981,28413151371721600211050538),(982,8043483057952845250653),(984,1053922586415644778),(985,414381198463459350),(988,1053944579131490446),(989,1414193508939948087),(990,3449191),(991,16309256373),(992,8486466158589753508040),(995,1657454966879428688),(996,8560226104488653357120),(997,1080959577744744497),(1002,396364600662482975),(1004,3088753),(1005,7969714103204348854407),(1006,51681073520690),(1007,1657386792527913033),(1008,684627416971264024),(1009,1630433364417462346),(1010,1802349),(1011,1630424018568429610),(1012,51681006338090),(1016,409872651369660447),(1018,8855301942176215605295),(1019,157235464626193),(1020,109412615340170),(1021,423386197420032025),(1024,157783945601074),(1025,1026919683100868776),(1026,1441187618846343197),(1027,13466573562360965169186),(1028,134706416681140),(1029,3407966),(1030,3440734),(1031,259998541189180248672323338274),(1032,4243215057748501389391),(1033,128654538801323),(1038,2629726),(1039,16309387445),(1056,16616688732438838669006218255830958086),(1057,51681073520682),(1071,4280068011299847987225),(1072,72846340947973834312122568),(1085,8486488679886492393677),(1086,1026941675883823304),(1094,810742502202261534),(1099,134703127896224),(1100,113813011087441),(1102,66499000662541577908961344),(1104,8634121175970641477738),(1106,14765727957),(1108,3416427),(1110,1040449725315760270),(1112,936862535503962271),(1113,16376012973),(1114,1085485721589465289),(1116,15839207605),(1118,508950193568473105),(1120,12953518129),(1122,70730683825120790760251596),(1123,716150961269555246),(1124,16175161437),(1127,4169450601101067157521),(1129,932333094467453073),(1130,1062978718233125003),(1131,869290946491195534),(1132,777512789361363354184267030559),(1133,5940567715208625569808),(1154,837768498281513018),(1179,7084265876919165763648),(1192,13651108586233153658962),(1198,1035926881885814886),(1200,1053941280395296874),(1211,1639370194860736556),(1212,91282533492991351870316558),(1213,113652309221987349571502152),(1214,196819561537571),(1215,1026940026280878284),(1216,113813010628689),(1217,113813011112078),(1218,11142049619144025038865),(1219,1860114746121437222),(1220,3383583),(1221,2629919),(1222,1400645325454360590),(1223,126454038577241),(1224,51681409073200),(1225,131951596798041),(1226,6420237140058287759494),(1227,1058459725644046478),(1228,238048629948464),(1229,2941215),(1230,157784281120816),(1231,3449209),(1232,4169428079802851983407),(1233,522474735742156848),(1234,35062317153057660687605785),(1235,3468402265405987979312),(1236,3383599),(1237,8855301946026721869968),(1238,48383880585238),(1239,522469239996219448),(1240,4169428083102393499673),(1241,522469239727718456),(1242,193519952723999),(1243,1693417239149863000),(1244,2892063),(1245,3383390),(1246,468422193693638681),(1247,231454982996024),(1248,114363102478471),(1249,63777983365176),(1250,2891870),(1251,6308954192),(1252,106114684551225),(1253,3383611),(1254,1080990364070625361),(1255,1080950781651853342),(1256,1026942225639661710),(1257,2028448957264014187371642338213922),(1258,3481959),(1259,4243233078744483151910),(1260,63778654502968),(1261,522479686094930008),(1262,226507180802104),(1263,1058466873409683663),(1264,8338838154005971812416),(1265,125359158419656),(1266,3022942),(1267,1026937277300465809),(1268,130303873360014),(1269,3547423),(1270,13614057440757258764296),(1271,269902968788123804504984715298),(1272,1058448728514674830),(1273,11142297321521979711530),(1274,1058442130840731787),(1275,1441214007528063023),(1276,1080983767806247005),(1277,3506270),(1278,2547806),(1279,2482463),(1280,8855139778499468304443),(1281,14765433011),(1282,1914089222441615402),(1283,1585329197550338065),(1284,12987489730268841107536),(1285,932356186829086879),(1286,11142315338119512449038),(1287,2028466291749516060052333485178886),(1288,13577312593941759467568),(1289,15200626075176979144752),(1290,1094477525801844870),(1291,8043712770668483002454),(1292,282280554095039643588122443794),(1293,1396151622304153638),(1294,206720602112104),(1295,166582320095246),(1296,157236269932566),(1297,16375980203),(1298,2629947),(1299,132506923630800),(1300,7490080713748104462364),(1301,132506923581642),(1302,869297544836251801),(1303,968361891486441614),(1304,963850593868234838),(1305,869296444452053046),(1306,5866722219609307922478),(1307,3514721),(1308,2892097),(1309,28413151322177056440451101),(1310,3481935),(1311,3449143),(1312,157786227572816),(1313,119861130018911),(1314,2892123),(1315,2842939),(1316,3416379),(1317,981864992377716826),(1318,864771402066083904),(1319,837749804301860922),(1320,837756952402509882),(1321,14564376781),(1322,120959232483488),(1323,106114952986776),(1324,1085496718115152076),(1325,3481903),(1326,1445681871819423758),(1327,8412701704141342359691),(1328,990912329109119178),(1329,8634058125577939419334),(1330,8486466091509342396455),(1331,61146779980865764650456421484267634754),(1332,68916852360327530240622734),(1333,3383607),(1334,2629943),(1335,2398324453952576495638),(1336,1292563883072208918),(1337,1876188),(1338,3449175),(1339,2810143),(1341,262474119589653374185372729350),(1342,2547999),(1343,117658348609670),(1344,80273610948662),(1345,1053937981860438159),(1346,423364756406321166),(1347,3547439),(1348,423388946870272025),(1349,106114617548960),(1350,117660629778489),(1351,1026941125658230984),(1352,14362026038),(1353,2892119),(1354,1058466322915647686),(1355,14315123807345938333762),(1356,648548036309671951),(1357,229),(1358,102815008604250),(1359,783705503623798799),(1360,1062978718233223343),(1361,132504104665263),(1362,124807925784691),(1363,1094504467595583658),(1364,3416411),(1365,968388282987126926),(1366,123616539322239865447612450),(1367,132504104575136),(1368,120958024523918),(1369,8486340029205837258813),(1370,8929061886975671803965),(1371,8929206021953145167936),(1372,1612350795918393382),(1373,108207716004290062392279070),(1374,28412155089901337339674638),(1375,14832533653),(1376,927821796849270862),(1377,51681409032240),(1378,6308986968),(1379,8633787858466026315806),(1380,51683221266506),(1381,1612345298024587305),(1382,1085497268072095913),(1383,932347939015483531),(1384,28411527860064937010446350),(1385,8892393619499202773160),(1386,51679127060494),(1387,132505715417264),(1388,3481969),(1389,117269494144196338226946082),(1390,131955691233424),(1391,134702590853272),(1392,106115221397657),(1393,1085481872358973600),(1394,50583642505298),(1395,1040445877024571527),(1396,1414189110893436975),(1397,1441187618644942865),(1398,869282149324431502),(1399,972895730300797011),(1400,3481963),(1401,3449203),(1402,132502963200105),(1403,1639371844329545772),(1404,12886417581),(1405,963853888912826423),(1406,132502963167313),(1407,423388947876667414),(1408,113650834045464181847105561),(1409,1035947767102824487),(1410,1802357),(1411,1558304301117038671),(1412,3039543),(1413,968387732895285383),(1414,864777993699385374),(1415,134702725243050),(1416,113812742193233),(1417,14429339750),(1418,7651246166),(1419,968380033428299918),(1420,176475643273266),(1421,1657386792527921231),(1422,7896039728446677811286),(1423,13960339595),(1424,8966054482357339447430),(1425,2028404384168011861222355525255174),(1426,1693416687716180024),(1427,206715971100697),(1428,3416435),(1429,262466865186225991416331452422),(1430,1860050425496748082),(1431,55616823422433217888854151),(1432,133053457793194),(1433,1053947873034969143),(1434,7651115062),(1435,14351864145614343323654),(1436,8486466158039661658246),(1437,1396146123604959254),(1438,936862532081139847),(1439,8892393607395178717240),(1440,129207784562893),(1441,176475643273258),(1442,716156463458951310),(1443,122105197422654854925770786),(1444,11806425149669825175577),(1445,423369154989801494),(1446,6308487190),(1447,1085492868750647503),(1448,16175038669),(1449,193520355369033),(1450,1292563883072307222),(1451,869295894494970001),(1452,13208332681418425950255),(1453,16242229475),(1454,932333094467453063),(1455,15772434571),(1456,129207784259693),(1457,1058466322848465038),(1458,8892393606303452627088),(1459,98967590600758),(1460,11437373169657520209951),(1461,175926222970928),(1462,1612350795918622790),(1463,1657386792259018769),(1464,132506923581610),(1465,157236269932558),(1466,12322848430735546228806),(1467,13651108582383788974135),(1468,15838650461),(1469,6308986960),(1470,51683221266514),(1471,129757003481244),(1472,50033685315613),(1473,262467771954377678683050688518),(1474,12322934004626561294410),(1475,1049465718582927530),(1476,119859250954375),(1477,12953452601),(1478,12953321521),(1479,2332724719933924086383570313297926),(1480,132504104468625),(1481,12953321529),(1482,51681409073208),(1483,69521130771167260804972683),(1484,4746653365566915466453483746058440),(1485,14765695187),(1486,792729752825897095),(1487,1540278906819895321),(1488,96768768688274),(1489,8892389113699881304268),(1490,16376537261),(1491,2271889873848535090615370251567138),(1492,720663361621205127),(1493,8892380109248801398926),(1494,936862532685258887),(1495,87971601694743),(1496,125359158263965),(1497,106115221397649),(1498,1085496718383251629),(1499,1062978719844114637),(1500,12765628835850292445263),(1501,901329760518984575619112189995),(1502,932356186829086859),(1503,1933405),(1504,129757674537117),(1505,6937420966373282454330931436748870),(1506,481935743771099215),(1507,1035924132972314758),(1508,193521630543951),(1509,132506990485703),(1510,62128715923535),(1511,111838699131638170830815282),(1512,16175161564),(1513,14564368477),(1514,132506990485680),(1515,262466865186225991416331493382),(1516,123616834470152191827386402),(1517,122105197364106410166902818),(1518,8892393618398818992328),(1519,1085495067505336465),(1520,120960977551507),(1521,1630361895557636173),(1522,57180913598520),(1523,869297543158374545),(1524,8929215044004330766538),(1525,1998957),(1526,599233709292125307270466224332),(1527,120952588009528),(1528,13651113095329265180691),(1529,1666452816124461106),(1530,125359158403281),(1531,15772385453),(1532,2028384577127457100133599765872650),(1533,522480785271013458),(1534,893021),(1535,70729023428980979902234762),(1536,1288081174165708825),(1537,129757674610888),(1538,13097638680886774136866),(1539,1058466323519676623),(1540,8929215044004330725581),(1541,8670987639222433071242),(1542,16617053857906804222948496783695994914),(1543,262473514573395310948597170186),(1544,1058460275534053515),(1545,1085463728604979342),(1546,936862535235526815),(1547,12765664864647378591831),(1548,936862535503929483),(1549,9003105611336935686322),(1550,132506923507926),(1551,72846451628437177124905160),(1552,70730204160228680669446282),(1553,16309256405),(1554,247614002861602096447494873094),(1555,995415378108162204),(1556,106115221364881),(1557,869291496448458905),(1558,202866204278864),(1559,1040445326933483655),(1560,13355924648406880313355),(1561,70730204160225930347012234),(1562,133603213615274),(1563,102815008604214),(1564,8670987648019868237962),(1565,106114214731921),(1566,106115020095641),(1567,106114483224721),(1568,15502876726),(1569,932341891634348177),(1570,13356040359),(1571,990879889489027212),(1572,128108541042822),(1573,932325396946477110),(1574,869295894964723857),(1575,1040428282691272873),(1576,12550750355),(1577,8523422699330979070151),(1578,16443400372),(1579,96218677100583),(1580,968388282986668167),(1581,1085481323207401670),(1582,1630433364417462314),(1583,134706416214162),(1584,29922832695026112912244742),(1585,1950085030084952078),(1586,3367548648892260790728930442054176270729756678),(1587,788210208669253766),(1588,72844311567401956903420048),(1589,968361891486351495),(1590,1441187618846277661),(1591,69518621698681120282239015),(1592,1058470171944542378),(1593,2089335797133173826439968242941962),(1594,134155050057884),(1595,13651113095330943262802),(1596,6862837375892594237487),(1597,1080985420631179408),(1598,423364756406353958),(1599,11437499272096421175334),(1600,16242270381),(1601,132504104665261),(1602,1090003058870067217),(1603,1040445877024710791),(1604,1053963823470960778),(1605,13651113095330943262770),(1606,927828394320977935),(1607,100949106390486919353589774),(1608,13577312602188029493265),(1609,423381798836494358),(1610,12617969311018801094687),(1611,1085496717980590253),(1612,7600923336362504347663),(1613,163425616307353245215308726278),(1614,8929021365024385925136),(1615,8929251051358054056050),(1616,8412584591307564245127),(1617,68915892971992665942253714),(1618,106114617442449),(1619,788217906391597191),(1620,788217906391621767),(1621,792729751483662470),(1622,8412526042313250930856),(1623,102816149790893),(1624,517964540790112343),(1625,102816149790890),(1626,16242155731),(1627,8855306452925152616608),(1628,16242278580),(1629,864790096045736000),(1630,815247750492995727),(1631,864793943463739456),(1632,8486466149785069477952),(1633,1094480267869478976),(1634,1657386792527913008),(1635,87421443252359),(1636,133052987973803),(1637,129207784399021),(1638,102816753819818),(1639,131955220422673),(1640,85772108242972),(1641,119856968712281),(1642,837755298839748666),(1643,132506923630768),(1644,8486335536606225973407),(1645,827014676003563426205791600654),(1646,927798153926205494),(1647,513458191578226742),(1648,1035891143395270710),(1649,134156526633132),(1650,9003092074696912765099),(1651,16309248213),(1652,55617118610871343442477204),(1653,71032730812578761746538634),(1654,752189109372567687),(1655,869297544567799968),(1656,1058470170803527855),(1657,423374103060545565),(1658,131957100322997),(1659,9003105606939358675090),(1660,4169450601098382614545),(1661,96768768532615),(1662,8892141388779454971934),(1663,13577312604388663500847),(1664,134705611301043),(1665,65289410719586457463455889),(1666,12064621012759039246370),(1667,1896078671618916402),(1668,14026522716),(1669,321),(1670,16376537323),(1671,1878060425422848042),(1672,8892357580805304320145),(1673,13355929156955920621615),(1674,1058466322915647630),(1675,423374102792110105),(1676,83568857112630),(1677,131957033410728),(1678,14362542169),(1679,86871619870750),(1680,1089954680358510679),(1681,127004197142558),(1682,128104850071694),(1683,8634058125027780444298),(1685,1657386791521091632),(1686,1085473625149415478),(1687,131955220422710),(1688,927771213206642703),(1689,136126905203972540194209550650157849239558),(1690,1103507266723184821),(1691,716156463526002742),(1692,106115020071065),(1693,1080994218401956011),(1694,1582191371073917348503010435743750),(1695,15235178663),(1696,106114684657816),(1697,128657693180107),(1698,129755325571232),(1699,13208386729564038815782),(1700,7121168379410651947062),(1701,927827294809628700),(1702,8744810635517526139046),(1703,130305752514731),(1704,13208337187767973437478),(1705,132506923434160),(1706,224308023345251),(1707,16175112368),(1708,4746653365566915461945481910894726),(1709,69521130766643865874161798),(1710,936862535235526801),(1711,8707921672960638042284),(1712,106115221414045),(1713,1085481323139948679),(1714,542280306608377477140784988298),(1715,1058466322848489614),(1716,1657458810874888240),(1717,1089997561312190569),(1718,564555066033151200969620537478),(1719,8412584591307564245134),(1720,8671005660219421343883),(1721,13355924648408021327914),(1722,129205167063215),(1723,981871590655582346),(1724,8597119600882410184846),(1725,1558304301049831453),(1726,62568368250649270029582479),(1727,16175038637),(1728,13651113095330339184727),(1729,133057081671853),(1730,68915413320611904489603206),(1731,2028392006581302911773276692037642),(1732,8043694749677467713692),(1733,1693417239149862968),(1734,1085463728873414798),(1735,788223404419457159),(1736,18777373889419200718953653516160606242),(1737,12618090910408098652182),(1738,64683139682060754041110545),(1739,118208104022046),(1740,8154375214119725023388),(1741,5829819707764255350814),(1742,986391134543929514),(1743,7600770183740147687454),(1744,11437499272096421175318),(1745,8412526040113959207050),(1746,1035941169227751463),(1747,1085497267870826672),(1748,8486484121854260568154),(1749,8929151935873978343439),(1750,117657944973335),(1751,1053944571010342955),(1752,133051108442204),(1753,66498447125093785481150608),(1754,70729023428980979902242951),(1755,1630433370859986986),(1756,1085495067438088337),(1757,1094476967924981783),(1758,11437373169657520111647),(1759,106114684543121),(1760,1360181098931675174),(1761,1441214007528095791),(1762,1441187618913443865),(1763,968367938397724810),(1764,428),(1765,28412671562706054902177814),(1766,287236849531997331593653321783),(1767,1085463728873529489),(1768,1085496716772778129),(1769,792729753027199111),(1770,7895918079570966880271),(1771,8670956120623251374158),(1772,175926223011865),(1773,7895922622209901772886),(1774,413),(1775,68461732436280820937925705708245229602),(1776,747805852612901954708832616486),(1777,1058470171944239243),(1778,7895990152011029422129),(1779,10847144907794660253719),(1780,15089887043596923011106),(1781,7896048722998931275862),(1782,8670956117324985655441),(1783,114363102445583),(1784,1040445877024596103),(1785,11806880083053258481712),(1786,1058466873409659027),(1787,30226429398163303676043270),(1788,7896143326079433621590),(1789,1058466322915647623),(1790,963229180482502800010052812884),(1791,8892294512816187367510),(1792,35738154893343),(1793,3468258134274456608799),(1794,7895999193299507331158),(1795,108202698242201285848326219),(1796,64684652625860011387723862),(1797,106114684526745),(1798,7896075754493575372886),(1799,792729753094307879),(1800,117657945489500),(1801,14362542172),(1802,963137299869344482792256454666),(1803,1085496718316142761),(1804,1085492866334433437),(1805,97313087823927),(1807,963875885252591702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101e20384010c91 0x29e62af8a431c3d 0xb1c397867f0d4a 0x123c31c4d298582) (w 0xb143ad882b15b2 0x9cc546872f071e 0x1a94353867f0c1a 0x252c53c89130536)) (q (w 0x3ec09e42c59a52 0x13c6da815302aa 0x1cbc6a686cb15ae 0x19fc3118619076a) (w 0x386435286a70cfa 0x3424324404f928a 0x35346da86871892 0x2ec45218bd50c32))) (q (q (w 0x386402785490abe 0x17444ec404f928a 0x27663268b148eb7 0x252c339803d0eb6) (w 0x36423adca8d0d4a 0x1d5c6ef4a79890e 0x276456189bb0ba2 0x1d6c2af8a43151a)) (q (w 0x634162804f1296 0x244c47488ab1286 0xf4679404f8c9a 0x21ac489829b031b) (w 0x2362162c8ff009e 0x1d6e3ab89891396 0xe2a46cc02f1891 0x21ac1bb8a8d0eb6)))) (q (q (q (w 0x13c489803d11fe 0x386a027c2c5110e 0x34744e142c5807a 0x384a3adc03d0ce6) (w 0x1d6c35289bb8a92 0x244c426834513b3 0x37a027c04f11d2 0x1efc3974a43809a)) (q (w 0x34262a7853899e7 0x1ad2694c03d1321 0xf45614d918e12 0x384e4e583689bbf) (w 0x3684010820b03ed 0xdcc1ba82f51436 0x386e17a87dc9c33 0x23fc01e88e9129a))) (q (q (w 0x2b0c6e68e189c3b 0x244c4558943151a 0x2ca432c87030e7e 0x23a44a682f51016) (w 0x23fc352867304ee 0x3736027803d1c3a 0x202a70cc6250e5d 0xda45248e1d807a)) (q (w 0xc2607983089c3f 0x373418486630d49 0xbd4027894c8613 0x13e47488ff05ce) (w 0x21341a2875b0d49 0x133c21a87628eb7 0x46408f805d1b9b 0x15cc29c85830b0a))))) (q (q (q (q (w 0x1e7451b8a2116e6 0xf8c1b487490d8a 0xf42af8bb11282 0x22ac4a28943124a) (w 0x2cda710c549110e 0x65408c811f00b2 0x60c13186b50326 0xda43a486ef0d8a)) (q (w 0xe341c58343067e 0x23a44558943124a 0x21ac58c85491226 0xf444388e91c42) (w 0x47c02d8dcc80b3 0x14e42c185850232 0x64c0ca836d0ae6 0x26244e58799146e))) (q (q (w 0x15ca0c1c7570eba 0x16c02e836d148e 0x65408c811f166e 0x127c52142638326) (w 0xadc415894b035a 0x98c04086b5056a 0x22ac4a18925032a 0x104c2484a438536)) (q (w 0x2f643c3823d056a 0x1db4380871903a2 0x17c26784350ed6 0x15cc29c85830b0a) (w 0x292455487a506da 0xe3c52186f31312 0x25041f18183151a 0xdcc435855f1762)))) (q (q (q (w 0x249402c837506ee 0x23a445589451286 0x1524443891304ee 0x133c6064059807a) (w 0x14e4199858306ea 0x37141a6838f086a 0x2bfc5548a3f0f4a 0x1bcc37a89890306)) (q (w 0x25041f18a210f66 0x250c492855f1762 0xd142a488ab128a 0xddc4008c008307) (w 0x21346d6818310d6 0x13c184803d00b2 0x221c48988e911fe 0x16601e8702809f))) (q (q (w 0x376a0c1cd0b0715 0xc260d081571952 0x342c1c74333809e 0x1bce702819e869b) (w 0x244c47483330eb5 0x25344fe8c7e8667 0xddc5468b948eb7 0x244c47f833310d6)) (q (w 0x16fc2f44333807a 0x190c4988c151796 0xf451d847b0906 0xd1c1c545bf928a) (w 0x16143d7875f0f67 0x1524323847b007a 0x2ec0d386f29003 0x2f2424789311056)))))) (q (q (q (q (q (w 0x21343ae8a370b0a 0x244c5468a890716 0xccc18489ba8de7 0x1c410b4309809e) (w 0x16fc62286190532 0x28ec24189310176 0x152447f8913007a 0x305423a804f0666)) (q (w 0x20ac24189310176 0x11ec02782cd058e 0xccc2a4803d1476 0x244c47f830910d6) (w 0x2c7c0bd45bf8536 0x11d40cf80ef0a86 0x27f40d38d1c93fb 0x120441589310152))) (q (q (w 0x11ec2df894b091e 0x13c01e8a3b0e2e 0xc2443583330a92 0x16fe14d891311fe) (w 0x19246da85c11891 0x11ec30c86251a9a 0x1d7451b85851002 0xf4379838b1296)) (q (w 0xccc2a4804f11d2 0x23fc184886b06ee 0x13e54685bf1226 0xd2c50387351b41) (w 0x21346d68d1d129a 0xb0c4748e0d19e6 0x20ac165894b057e 0x2a5a184c03d0592)))) (q (q (q (w 0x98c29d80cd0876 0x27ac36e87990076 0x42c3d787a502a2 0xee2a78aff0b0a) (w 0x112445e8dd70c51 0x3364a08be90816 0x148428e82f50076 0x26cc6ca894d0a22)) (q (w 0x19fc3418327064a 0x249435286a70ce6 0x123c01e88ab1286 0xdec35a403b9296) (w 0x1e944f58e1304c6 0x24942a785850f5e 0x33417a88ab1286 0x19fc3418349129a))) (q (q (w 0x21ac35286a70076 0xc2c14d88e90612 0xf415f82c30e5e 0x252c164882b091e) (w 0x31ec23a403b8596 0x15245bd40cd9306 0xf4247803b04c7 0xb2c4a582c91056)) (q (w 0x1abc6ca403b910e 0x19cc19283970352 0x98c415803d0d4a 0xb0c397803d091e) (w 0x252c164882b057e 0x23a447f803b0596 0xc94352403b809e 0x89c66b86ca84c7))))) (q (q (q (q (w 0x252c5828d948613 0x98c39783338612 0x6c419e83611056 0xf47068399072a) (w 0x98c1ca4361809e 0x16fe1848e188877 0x155c0ca80c7152d 0x14743628119023e)) (q (w 0x27ec5a68b7b0a42 0x6cc415848f138e 0x22ac4a1892506be 0x2692063c03d11d2) (w 0x31c1ac884d1a3a 0x1a9c33985bf1296 0x21ac21d88e90d4a 0xcf41cc803d06c2))) (q (q (w 0xd8601d804f072a 0xd7a2dfc1a91855 0x6a4357882b0666 0x10ec1cc83951b7e) (w 0x23a401e8361110e 0x3002199c03b009e 0x34742c187af13d6 0xf42a488e9109a)) (q (w 0x10ee5ea8da686c3 0x252a365c9450c4a 0x21ac39786cb018e 0xd84706835706b2) (w 0xec0278399072a 0x6a470840c78666 0xf406388870732 0xccc2a4803b009e)))) (q (q (q (w 0x13e37d87f68077 0x3802063c54f16f5 0x8d42c843339c06 0x6c01182870b72) (w 0x2b6c38286e30252 0xce463f82e905e6 0x1f721b0c1ef066a 0x114c1da46cb85e6)) (q (w 0x20aa36ec64715ae 0xb646dc46f385b2 0x1c5e3398bce8df7 0x1cd61a481e70669) (w 0x16d23eec1191c29 0x79c42048018b22 0x22f6116823303da 0x28c41a581311099))) (q (q (w 0x42c077816f0672 0x8d436149a5833e 0x1aec6aa8aca8d87 0x163a4fec2f31082) (w 0x12da51dc6b50e0a 0xd841c44a438ed2 0x2a1c39f87bd1bb2 0xccc381880d0ebe)) (q (w 0xf44558943151a 0x252a199c8e91226 0xccc47f4a4799ae 0x2a9a199c03b11a2) (w 0x8ac11a89490c32 0x1b9c094801b050e 0xa74174894b03a2 0x286c19c82ab0546))))))) (q (q (q (q (q (q (w 0x2a1c39f8dd90712 0x1c0c70086cb0ebe 0x23a447f88ab1286 0x1d6c01e803b11a2) (w 0x4a601e88e911fe 0x1d7c1c4827906d5 0x23fc40587031492 0x4a401d88d1007a)) (q (w 0xccc4898a8d128e 0x2b1426d86688253 0x1fbc1b08525164e 0xa8c42086bd011e) (w 0xd9414382810036 0x1ef450d833918fe 0x2034543873f133e 0xdcc1ba81ef0e06))) (q (q (w 0xd8634389468667 0x244c0948a8d0666 0x23a401d88d1007a 0x24944a188ab11fe) (w 0x1ae411987e88713 0x202c594865d01d2 0x1d6e11a87e88dcf 0x1ad438286e70b1e)) (q (w 0x31fc39a81ed03a2 0xbd43818b4b0e7e 0x24941998389129a 0x234447488ab1286) (w 0xdcc1ba803d0076 0x2a3448988ff0252 0x173c2e88a468253 0x8c14285b70536)))) (q (q (q (w 0xa6c66b43338036 0x174400f894b050a 0x16442da85b90b9e 0xccc19c8de90f6e) (w 0xdac119822d13fa 0x22ac4a189251292 0xccc591438983de 0xcec119822d0682)) (q (w 0x24941b38735066a 0xcce0f788ab1286 0x252419982f50711 0x2a1c39f87bd15d2) (w 0x1c0c40686cb1492 0x1962199c3611016 0x1ed40e8858f0cee 0xe2619e8d6086cf))) (q (q (w 0x292419987bb1299 0x234447488ff1016 0x2692199c03d0076 0x214443882b0356) (w 0x335a365c081011e 0x173c2e8894b05aa 0x1cbc30c881e8fdf 0x1fbe2e887ef1296)) (q (w 0x14743b387eb0cd1 0x16d434c869d0b22 0x252c1688cd68ecf 0x1fbe2e785d10fde) (w 0x1d9e4cf87bd0ecd 0x21024d2cdbf1055 0x249419c86cb0036 0x1ae24fec8ab1286))))) (q (q (q (q (w 0x37a2523c095011e 0xd943b3828104c2 0x16d42c887b705d2 0xa023b3c7bd03de) (w 0x1d9a544c261045a 0x22ac4a185ed0fde 0x382c2b247678c9a 0x1a8c338845309c2)) (q (w 0x1a743398d1d0d4a 0x21415e4aa78d32 0x176437e88410e56 0xce400d8aa70ba2) (w 0xe144558943124a 0xa6c17482e703de 0x1fb428e8668857b 0x84435c86990d3a))) (q (q (w 0xaf400d89fd0d96 0x1d9c2cb8b8b0672 0xd9414382810536 0x22ac49282e905e6) (w 0x2a244cf864d0b5a 0x1fbc40042bd83de 0x25222ecc64d0bda 0x37a43db85d90eb6)) (q (w 0x1ef454482bd066a 0x1c0c4068a870e7e 0x7bc01e88ab1286 0x23a4199812911fe) (w 0xe5a15ec03b11a2 0x1f742ecc8870d5e 0xd0435a87e90466 0x31fc19d8735067a)))) (q (q (q (w 0x1c0c543873f1512 0xbd44558943124a 0x7bc15e894d0d97 0xec46888e911fe) (w 0xaf61998129007a 0xccc15e86cb1629 0xec468803d0252 0x1fa2199c8ff11d2)) (q (w 0x1af2365c94d05ea 0x163c32d87b70cee 0x2ca41b386e701d2 0xcf42ec46e79016) (w 0x1ae43738b4b0332 0x8cc116827f06ce 0x253417a86cb046a 0xccc0f681e706c2))) (q (q (w 0x27ec40586c51652 0x23fc4558943124a 0xf401d88d111d2 0x21aa01dc2bd0252) (w 0x36b444341299ac2 0xaf627386dc8333 0xcce33880f519ed 0x182a1b0c9ff0505)) (q (w 0x9cc30345d980da 0x127468846cb84da 0x1b7667d8a30893b 0x1972184c2c70611) (w 0x1a45ff46e78b1a 0x1cae1a989ee80d3 0x185a364c49f0d91 0x127c324475b900e)))))) (q (q (q (q (q (w 0x102c239449f8bc2 0x17444f2863a8ecf 0x201e3648bc08fdf 0x163440588a90bf5) (w 0x27f604d8b7293cb 0x36e2544c2a916d5 0x27fc1434aa78bc6 0x2e414b49ff832e)) (q (w 0x9f414b804495ff 0x2c6614d808103ca 0xd0c5c5c2b5071d 0x48c5aa87449783) (w 0x1d463a8838096ab 0xefc5ac4bcf861e 0x30061248d8e97ff 0xee428a847f0449))) (q (q (w 0x303605c82988773 0x333c4148481106d 0x31ee24189329857 0x2112667cd3110fd) (w 0x2122679c34706aa 0x20f2688c3470696 0x34c627a8dad022e 0x26426a6c09b032d)) (q (w 0x346d149918556 0x1e7427b85389aab 0x2ec45a883b49b1f 0x2a160f78a849b2b) (w 0x133c21a80951a65 0x14e429d8b73096a 0x2b1455483eb13d6 0x153c4058b7b0e06)))) (q (q (q (w 0x34ce1db87288e07 0x2d326d1c37f0d79 0x27ee56289fb1b1e 0x363e0f783bf13ad) (w 0x327a6d3c81306e1 0xcbc1424c9f92d2 0x37361a388209b8b 0x375e1c6838b0552)) (q (w 0x20925cac3471729 0x32626edc911011a 0x13c40844e038556 0x113425044f181da) (w 0x38160338178889b 0x382e5e48a3913ed 0x1db2708cb370f99 0x1af2709c5570aaa))) (q (q (w 0x2e5443f4e1586fa 0x386622d853a972b 0x38862d1859f0d2d 0x388e4a0812311d5) (w 0x36f2712c6c516e5 0x9145984a6d94da 0x29b6536838e9c4f 0x2dec55484350a75)) (q (w 0x37aa405c54d1016 0x1c0bc4deb82c6 0x3c0084179800a 0x1c1440040118012) (w 0x200618c87508e0b 0xa1a095c6e50255 0xaac56146e58e46 0x2a9e16b8aa68e47))))) (q (q (q (q (w 0x2b0e16b85e71b71 0x14e24c6c98d0675 0x35425c7c53b171e 0x15243f34d5183de) (w 0xd1c28b869c8fcf 0x38a61df85b89b73 0x354c30c83ff1805 0xd1c4734cd799ae)) (q (w 0x38b61a38b669c57 0x1e8a717c55f0d4d 0x38c60068009001e 0x38ce17a84af0cb9) (w 0x253c457892713a5 0x38d613980d6924f 0xdb271bc4a90ec5 0x153c4334e39846a))) (q (q (w 0x38f60b18a4c9c77 0x219271fc26d1aa9 0x351a720c9091af6 0x79463f4e4383de) (w 0x25ac6c589709c8b 0x241c6c5890a9c8f 0x392e0ee8ce29c93 0x25c26cdcd9b1125)) (q (w 0xb7a726c90b046a 0xe72727c1db03ba 0x26c440439d8366 0x31e44854e5191fa) (w 0x394e046882a98f3 0x1d1e115860d0e8d 0x338a215c42b03a5 0x2d3272ac1dd0cfe)))) (q (q (q (w 0x186456641138226 0x25964b28e309caf 0x212a718c3bf12d9 0x149440a4e598a4a) (w 0x160c2c28e590906 0x39761678dbe9cb7 0x4272fcd5506e1 0x149442340119062)) (q (w 0xb3c16c89649063 0x396424089929cc3 0xe4a731c5830b0a 0x302a732c1b1059e) (w 0x6c45c84e67884a 0x267c26d852e9cd3 0x17444ed848b087a 0x39ae4e38ac5101a))) (q (q (w 0x357a6c1c1dd1b05 0x29dc5104d5f8c32 0x6c461f4a218c26 0xebe1d785309cdb) (w 0x14c649f84831071 0x361600680091b09 0x2f92737c8b319c5 0x33544804e718ba2)) (q (w 0x39d613982de9ce7 0x2d5a5b7c5d116dd 0x7243054b578366 0x287e50f82829cef) (w 0x39e640b848f10e9 0x39ee23d84771855 0x39f6423851911fd 0x20e2127c06d049d)))))))) (q (q (q (q (q (q (q (w 0x111c6a14dab9b56 0x13c619384f09a87 0x4da3fac2770fe9 0xb4c73041378266) (w 0x323e2ba8c8e9cc3 0x64a684c5671a11 0x15e46e5456d8ada 0x15ae2b58b529b97)) (q (w 0x2fe2569cd5715a5 0x7046c34b538382 0x18562d0861497f3 0x1d6a45ec1c31179) (w 0x70c420475b8b42 0x324e2bc8c929083 0x363a3c9c5670f25 0x15e402745758aea))) (q (q (w 0x15be2b78c16809f 0x14ba2bcc5711c31 0x70400b452f9c42 0x159e2b38702802f) (w 0x2e3a15ecd570579 0x120c23145718ae2 0x2e3e23d86488e07 0x205a60bccc512ad)) (q (w 0x397a6c3c82d0a9e 0x2d4469a4d8f9006 0x7844f18d358d4a 0x397e13682529c33) (w 0x254c4168b6f12ad 0x3a0630881d09cff 0x1df631d877d191d 0x20d2647cd9f111d)))) (q (q (q (w 0x367e11a8e4d055a 0x140430983bf12a5 0x33143ec89b69c9b 0x23fe28b88fe8fb3) (w 0x203a203c40700a1 0x9461249b7861e 0xab44194e838b6a 0xa2c23a4e8592da)) (q (w 0x305e60b89529d0f 0x252a5f5cbeb1989 0xb0c1cd4e898a2e 0x3a360f282169d17) (w 0x380e1408e03050d 0x35c2747c0a91689 0x153c3c94e918142 0x219c0af8e3c9d27))) (q (q (w 0x30b6616863a9c7b 0x378a050c0a11821 0x38ec48a4c118496 0x24545dc89109bc7) (w 0x39c59b4bb9923a 0x3a5602680d89c77 0x1af274bc0e90e3d 0x9345b84e9986ea)) (q (w 0x207640e8aea849b 0x3a6e0e181c50cb9 0x317274ec60d0bf1 0x1c460c4c5d8456) (w 0x1b9e25786e69833 0x246c49089d71239 0x2e2e1a98b8a9d3f 0x17a2750cd831abd))))) (q (q (q (q (w 0x11c41d583b10892 0xfec0a843b194c6 0x33044884a6387ee 0x3a965a784709d47) (w 0x2ce263dcc7b1059 0x10b2753c06f00ce 0x16346b9446b88d6 0x11da755c9111d53)) (q (w 0x12cc71b4ead8936 0x3abe05d8c669c6f 0x169e2d385a90c85 0x16a64fb82ab14b9) (w 0x35520cccd310331 0x36243054a5d85a2 0x18e031807a9a63 0x2ea203dc1ef1435))) (q (q (w 0xbac50d4ba98272 0x3ace0998e8e9d63 0x1ee47a807b12d9 0x36406f827100fd) (w 0x1ee03d88dc84e3 0x85c12a81d91889 0x5a40b687a291bb 0x3ade1238bc69d6b)) (q (w 0x29ea75cc0330b99 0x34444714a7b874a 0x14e601e85389d77 0x209250cc0e71431) (w 0x7bc3724ebd859a 0x29043fb46e5807a 0x25f2520c03d0906 0x2aa45834ebf8ba2)))) (q (q (q (w 0x24cc24089569d83 0x3a2e1ac8e8a9d87 0x64e01e8a710325 0x309a762c61917a9) (w 0x12044494c278756 0xd3c35a4ec7910a 0x3b2e0d88ca49d93 0x247a562c03d1589)) (q (w 0x33cc1c74a019402 0x20cc0f788209d9b 0x2e760ff8b9c9d9f 0x32ae0b1815f1955) (w 0xdc2768c48112e1 0x58c50a815f0392 0x11942098ed09da7 0x722768c03d08ce))) (q (q (w 0xa6c6594ed5848e 0x370614d8dc09daf 0x3b664b681ef11e9 0x3532406c03d1019) (w 0x2d12538c03d14e2 0x3b5c1c74edb8266 0x27164e28e629daf 0x398e6718e6f1a81)) (q (w 0x2712737cddd0f49 0xf45be49c5807a 0xb2c6578a2c96fb 0xb5452e4edd9546) (w 0x186460185e894bb 0xf44d74edf9536 0x65e01e8196935f 0x161a27ec03d09f9)))))) (q (q (q (q (q (w 0xf42c14587807a 0x65601e81948b07 0x14ea503c03d140d 0xf429b453b807a) (w 0x161601e85848a6f 0x14022c0c03d0b01 0xf42814501807a 0x13fe01e84fe8a07)) (q (w 0x284a29ec03d0a79 0xf42314a13807a 0x119601e846488c7 0x2b52233c03d08cd) (w 0xf45684ad5807a 0x2af601e8abc95a3 0x26c24d3c03d134d 0xf45a549b1807a))) (q (q (w 0x1fee01e87fa9697 0x1aaa4e1c03d1385 0xf442f46ab807a 0x118601e846090bf) (w 0x2f0a3f4c03d0fd1 0xf45a64bc3807a 0x2dd601e8b74969b 0x233a022c03d0089)) (q (w 0xf41e448cf807a 0x271e01e89c68793 0x275a564c03d1591 0xf45fd49d7807a) (w 0x26ce01e89b297f7 0x345a67cc03d19f1 0xf45bd4d17807a 0x276e01e89da96f7)))) (q (q (q (w 0x1bc266dc03d19b5 0xf43d546f1807a 0x1b0e01e86c28f57 0x2792063c03d018d) (w 0xf463e49e5807a 0x2e5601e8b9498fb 0x2a124fdc03d13f5 0xf458c4a85807a)) (q (w 0x202e01e880a9633 0x396a421c03d1085 0xf40894e5b807a 0x1c8e01e87228227) (w 0x386a4c8c03d1321 0xf47354e1b807a 0x287e01e8a1e9cd7 0x27fa738c03d1ce1))) (q (q (w 0xf472649ff807a 0x1c0e01e87029c9b 0x30b25f2c03d17c9 0xf440e4c2d807a) (w 0x3a7e01e8e9e903b 0x2f325dcc03d1771 0xf43164bcd807a 0x1fbe01e87ee8c5b)) (q (w 0x2fba6a6c03d1a99 0x38946e4403d807a 0x38963ce8dc897df 0x15b2568c1ef15a1) (w 0x1e542804ee193d6 0x36b40cc887e9dc7 0x3b9653b85028333 0xbe14a802f040d))))) (q (q (q (q (w 0x236614988d90529 0x221c4748ad1128d 0x37566ea882a95a3 0x9d2773c2491a61) (w 0x148c3b642758482 0x28e42c3451f8a3e 0x161422186388a47 0x3ba624387a50fae)) (q (w 0x3bae23e854d0b09 0x1aea065c48f0195 0xd840cb4eed821a 0x26243d2858686c3) (w 0x3bc610682809ddf 0x2baa779c9eb0329 0x8d44bb45238a46 0x3bc677881f895d7))) (q (q (w 0x331c77ac1570f19 0x127406c4ef782b2 0x295a77cc103030e 0x327a77dcd6104c6) (w 0x24fa77ec35906ae 0x34c0c74eff88e2 0x3c064f5805881a7 0x3c0e3cb89eb032d)) (q (w 0xf7a782c2350fd1 0x11aa1efc50f0d16 0xfdc54a446b888a 0x291429d4f0787fa) (w 0x26161568984948b 0x2452784c11711c5 0x2cc0e54f0b8c26 0x308423c4f0d981a)))) (q (q (q (w 0x3c3e1248bc69843 0x1ca2788c4af16f9 0x12bc29e4f138f2a 0x232e75e88ca9e2b) (w 0x14f275ec2c70089 0x384430b479b8f36 0x13260b584c89c23 0x1e12216c4470859)) (q (w 0x246b647859de6 0x3a1c1294d6d801a 0x30661368c190862 0x95400280b31ab5) (w 0x146ad425184a2 0x300a541c2531506 0x33345984d5b8b86 0xbe01782929d0f))) (q (q (w 0x11278bc2f51215 0xa640224ba19742 0x8e41188e109e33 0x3c2678488489c23) (w 0x3c6e134825f06d5 0x53275dccf31d75 0x154c54b4f1d8212 0x1e163c284629e3f)) (q (w 0x6523cdc79b16e5 0x2a144704f218112 0x16124bcc979120e 0x300a3aec75d146e) (w 0xb046574f238c32 0x3c96579880c995f 0x15242c24f278cb2 0x23c3ee856c9e53))))))) (q (q (q (q (q (q (w 0x3cb656c86aa9e57 0x24421dec3bd0b65 0x2b645084e2b9c56 0xd32797c6ab069a) (w 0x7142fd4f318556 0x117c2814f338382 0x191a79ac53d032e 0x102c29d4f378936)) (q (w 0x221c6ea81949e73 0x16f45da872e9e77 0x9246ff8293189e 0x281650286aa8b7b) (w 0x37ca5dac15b0075 0x152422a80df0536 0x14444d6858308f6 0xb402381d902aa))) (q (q (w 0x26243d287571bd6 0x2ed4443810b0ada 0x115601d8ae11226 0x252c4a382b91989) (w 0xb822f2c5e70bca 0x10242e1863f13e2 0x244c41585e50452 0x18e44a542298c1a)) (q (w 0x36477c829b08f6 0x2514306822901ae 0x61c5708deb008e 0xd401680330d4e) (w 0x15b437b8ad91bd6 0x51c0c488870216 0x25242098702828f 0x20ac498808b0c3e)))) (q (q (q (w 0x113c22480d908e6 0x6240a383b50d4e 0x251422a8103030e 0xb402381671282) (w 0x1bdc51e8deb006a 0x221c01d810b0ada 0x9845e74147976a 0x244c1c5838f066e)) (q (w 0x1d5c0a3833d06b2 0x15b437a8989147e 0x5fc45589430216 0x23a41b18bb5110e) (w 0x2b820a3c2090076 0x2294295422986b2 0x112170c3f71762 0x6540408f3b1ba6))) (q (q (w 0x61c0a64455910e 0xe422a80d705c2 0x221c4a281950102 0xec6f58047176a) (w 0x51c780821b043e 0x1c0e546869a8bcb 0x654452c6f5133e 0x54c28888870102)) (q (w 0x52c0c486a50ce6 0x37ac02381470bca 0x37ce01d8bb50452 0x1c0e28887f30e05) (w 0x115410c82e10071 0x54c4a287031312 0x52c0c486a50ce6 0x37ac02381470bca))))) (q (q (q (q (w 0x37cc01d8229176a 0x3641fe84988073 0x6243538df30072 0x52c0a98103030e) (w 0x251402381470bca 0x1cba01cc03b1bd6 0x11e08081871c6a 0x3820a3c32506b5)) (q (w 0x1cbc139862712fe 0x8a64a28101030e 0x52c08588a50ad9 0x19cc27481470452) (w 0x2a344cc42298a22 0x160c07087af0536 0x1a942a48bf50316 0x37ac02089450452))) (q (q (w 0x2ed444385111226 0x532114c03b0072 0x15b4040810b008e 0xb40a642e1832a) (w 0x10407080df030e 0x11566f2894a86b7 0x40c023849d014a 0x1da2f2c041128a)) (q (w 0x17940aa818f064a 0x11ec2c285490d4a 0x244c020829b06b6 0x554016804680ef) (w 0x1dc1c7833d02a6 0xb844c487570f4a 0xe45da88870452 0x244c01d8deb0082)))) (q (q (q (w 0x1de0c486a6808f 0x42c1c7898b0ad9 0x1dc0aa814d067a 0x1a8a0c4cdeb0082) (w 0x62c3534147828e 0x26b423d80d90317 0x2ed4443810b005a 0x11c01d8deb0082)) (q (w 0x1dc0a542298a22 0x221c0c481470452 0x37ac0208039176a 0x1de02389130076) (w 0x38413a849d08a9 0x40c08081870e5e 0xa6c6f58041128a 0x8a40a3814a81c3))) (q (q (w 0x1dc0708deb0082 0xec01c8913008e 0xb40c580d68207 0xa6c0708103029a) (w 0xe4489804700ee 0x11e01d8deb0082 0x11c7368d390e5d 0x192201cc1ad0072)) (q (w 0x144456240478bc6 0x42206bc54900ef 0xff478e40e189de 0xafc6594103875a) (w 0xc41ee41098482 0x61e57886aa828f 0x1e2470e8ec11261 0x5c40b689411462)))))) (q (q (q (q (q (w 0x62e0d583968313 0x153c36a8e0b0139 0x21ac4a080c10d66 0x56c0b881bb00b6) (w 0x43c4d4819f0502 0x29bc3ab810b022a 0x22ac4268b49068a 0xe140c88081124a)) (q (w 0x331c38341bb8556 0x5c44a0422982d2 0x20ac24780c704eb 0x6ec5da886b0452) (w 0xec46888e903de 0x16142a781288377 0x20aa094ce6f091e 0x5c44a081290316))) (q (q (w 0x4a601d81bb1226 0x6cc0c5c1991699 0x2a3479841bb872e 0x2bea170c8d11226) (w 0x6640c983970366 0x375417083970366 0x23a40f78129110e 0x654443412991a2)) (q (w 0x213436282290327 0x16a414283450e4a 0x7bc01d89130556 0x2b421adc8d111d2) (w 0x6ac0d981991182 0x23442d6835b072e 0xfcc01f435b8252 0x123c0658727042a)))) (q (q (q (w 0xab414287250db6 0xfc366876c807f 0x541f9814109aa 0x32c50387270b0a) (w 0x24944a1848f1dd2 0x26a43928a370db6 0x7bc41582ad050a 0x1354135401591a2)) (q (w 0x1614064821507e6 0x32c50387270c72 0x28dc36d848f1dd2 0xa144d487d70e4a) (w 0xce419d830d055a 0xa143908a3f002a 0x4a41ad882b055a 0x2494455894303de))) (q (q (w 0x234200ac8d111d2 0x326474803f8e46 0x32e06483971225 0x4a665c860d19f1) (w 0x20ac426829b1c9e 0x18ac0d581a9072a 0x32c00a89470d0e 0x32c01f89128197)) (q (w 0x8ac50f403f91d2 0xab41ca8e4f1662 0x2344315882b1baa 0xec343803f110e) (w 0x221c0dd8015128e 0x107c6294015807e 0xfe4f3847508ee 0x161200ac01505c1))))) (q (q (q (q (w 0x6cc61f40cb891e 0x324489818b145a 0x5060c8803b002a 0xd84343822b1d0d) (w 0x375401d801515a2 0x234441582ad0322 0x8566648e868377 0x8543438a85128d)) (q (w 0x6ec0cc8357145a 0x5044158dd5055a 0x244c00a88d111d2 0x5060c8803b0192) (w 0x34044a4842d0c11 0x1a8c0c4813116ba 0x9cc2a48a3106e2 0x5a40b6868704da))) (q (q (w 0x8541cc817114aa 0x541ab8a2d0352 0x221c01d80c91226 0x123c4d841898282) (w 0x33da0ddc1ab1056 0x1a9472581690bfe 0xc7445c8ccd064a 0x1a1c4a381bb14ae)) (q (w 0x213401d833d0c56 0x17422d8b828377 0x2692135c2830c72 0x22e2170c29b055a) (w 0x20ac0948cf90c1a 0x12d413541299b7e 0x2df429d8a8715b2 0x372402c879d0d56)))) (q (q (q (w 0x17b451889410026 0x5b40b481710a92 0xc9430686a51c96 0x4a410f8e3f1172) (w 0x6ec4a68e870456 0x5431589451156 0x221c1708189109a 0x324489803b0282)) (q (w 0x15245bd401591a2 0x3822094c6a70193 0x39c35b414186ae 0xe2c19a8339061e) (w 0xadc158875f0e7e 0x22ac1b1834d00b2 0x92476b41899286 0x9ae24085868377))) (q (q (w 0xec4748a8d0311 0xc3c36041899226 0x98415b8751101a 0x37743ab838b071e) (w 0xd8c455894302fe 0xc362a7853a85c3 0x14e424584ab0ed5 0x2aa42a7880b0b0a)) (q (w 0x2e744a3435b9c3a 0x6543ee805d13ca 0x5cc0b88a31110e 0x14f21b0c9251156) (w 0xd6c4a043fd8caa 0xdc4036822b06c2 0x1b1419a833905ce 0x20ac4068dc9147e))))))))) (q (q (q (q (q (q (q (q (w 0xae44a481d10d6a 0x9841be829b056e 0x1e941c5838f0376 0x249445589430eae) (w 0x62454682e110d6 0xec47480151226 0x7fc60641899bba 0xd6e0ad819885c3)) (q (w 0x9d21b0c03b1c1a 0x2b457642758a9e 0x2f2406589311056 0x34ac065427584ea) (w 0xb244158455891e 0x90451683950536 0x21ac13a819906e2 0xce4173810b06c2))) (q (q (w 0x54474803b066a 0x2b644068a3f0312 0xd866e48a370d56 0x20ac2478a11140d) (w 0xcf41ca829b0592 0x372456c8a3706c2 0x6260c480150d56 0xe645458cb71639)) (q (w 0x12146b44361872e 0x303437b893115b2 0x19c4438a31032a 0x31444158b0f197a) (w 0xa6c16182c90e5e 0x27c408482930102 0x79401d80150492 0x13c49844858312)))) (q (q (q (w 0x28c40528c0d1056 0xec00a836f01e6 0x221c033818903ca 0xe540a0818a89df) (w 0x13bc1b882410516 0x13be443803b002a 0x1a640cc8ee10ffd 0xb0c1ca833d0282)) (q (w 0x19cc33f85d11aaa 0x221c315894519c6 0x9042428687128e 0x50600a803b06e2) (w 0x3cc1808ca30521 0x544a2814106de 0x13bc0c481e50076 0xa646048d3a8283))) (q (q (w 0x15242a786a71282 0x20ac04580cb1262 0x383443583610366 0x1e943628199032a) (w 0x5046ee8dc9169a 0x54315888709de 0x12140c481e50076 0x18ac0cd83608283)) (q (w 0x21ac6e48a3704ea 0x540a0803b02b6 0x338c19084c4802b 0x384c2438b7a8283) (w 0xdf40e886bd0ed6 0xadc158851d0a42 0x2a346ef862d0716 0x23a449288ab1286))))) (q (q (q (q (w 0x6263ab80151226 0x1d44187835b1695 0x345c1c582b70562 0x21ac01c884d068a) (w 0x23a445589430312 0x54489803b06c6 0xae422a41898eae 0x5448981891056)) (q (w 0x566ee87d70f4a 0x64a0c4c0b5110d 0x11b42e6419382d2 0x7f413ac2970c92) (w 0xd6e3978dff0bc6 0xd8614b863f1831 0x23a2236cb0f0d45 0x9245b844859bbe))) (q (q (w 0x16a645c8cb889df 0x17964e38afd17c9 0xcf476e86099a3a 0xd82359c2cb072a) (w 0x2ec50581710b96 0x1214359891286c3 0x121601d80151296 0xec00a86b31295)) (q (w 0x188c27783608d67 0x1ade2e5847886c3 0x101c0a646c1851e 0x139c3608c430372) (w 0x37ac53f817318ea 0x544a58c2f1462 0xec35281db159e 0xc8c3528d4306c2)))) (q (q (q (w 0xd6c45c8ccd064a 0x252c277835d15f2 0xca21b0c03b002a 0xd6c17f868301fe) (w 0x19243228b4f0c4a 0x25140ff85c11462 0x34744df40ff959e 0xca40a586f50ce6)) (q (w 0x6e453f80ed0326 0x76c6f582ff080e 0x2ec05c835b1462 0xa5c62182410102) (w 0x2a341b080ff0526 0xec00a894b159e 0x3fe35984850536 0x286a0a5c211174d))) (q (q (w 0x11f4328876b17b6 0x15243068b7b0bee 0x147433986a50d46 0x15ac0a58be50d32) (w 0x249445589430616 0x1cfc3f987a50b5a 0x9843558af100b2 0x64e6ee87570716)) (q (w 0xa5c2e683f5028d 0x51e2f181fd008e 0x9040a381930e5d 0x37743ab8ed70456) (w 0x253447480ff1262 0x544a584ef1292 0x244c242829b0076 0x10ea07fc6b3151a)))))) (q (q (q (q (q (w 0x3b5c11585f70c1a 0x3774355875715e2 0x2a3407f89470b1a 0x121414d86b31226) (w 0x13bc4a4894d128a 0x3fe01d80151296 0x64e5468ddd13b9 0x11b217fc7831b91)) (q (w 0x2d6c2de82490c32 0x252c01d80ff0b26 0x11b459840ff802a 0x252c2c986190076) (w 0xb6c762435b802a 0x268a1b0cc03093a 0x191c321829b0b9e 0x25145468361080f))) (q (q (w 0x1a9c27686731226 0x544a586190d46 0x76c30c8cb886c3 0x252c07f83610b26) (w 0xec1ad8245002a 0x2904443435b8b26 0x2d3c613893102e2 0x152430c89451806)) (q (w 0x12142dd8642890b 0xe5416c882b030a 0x1a8c2d4839709da 0xec30c835b0d4e) (w 0x2d6c00a894b0b26 0x21ac70a8e1286b7 0x34742b5838b0072 0x250c151829d151a)))) (q (q (q (w 0xe1446889251156 0x1e943ab88e91bbe 0x11ec4e38b7b1bba 0x28b468e403981fe) (w 0xb64242c3951b06 0xec4e380391226 0xe623d80151296 0x12145bd863f177d)) (q (w 0x622dec47b1296 0x1b341548bc11a2e 0xf9c2de876d1226 0x2dec4e384d5086e) (w 0x20ac046846308ca 0x1b643d287830072 0x24c46ee8dc90eae 0x23a449289430076))) (q (q (w 0x11ec07f88d1002a 0x2a2424289128033 0x25147918c030b86 0xe624d882b092e) (w 0xe2242c1711e75 0xec6ee89c70eae 0x11ec07f88d111d2 0x6600a894b0032)) (q (w 0xa0c1b0808d0de5 0x8ac122829b0446 0xec5b88d53144e 0x23441ad80151296) (w 0x394c141403981fe 0xe2122c29b05b2 0x24c400c8059150e 0xe544098e868073))))) (q (q (q (q (w 0x2c1c4a045bd9b06 0x2c3c35284850a92 0xb54122872f0456 0xec6c185bd05b2) (w 0x2a1c4a480151296 0x37243ce805913d6 0x3fc46889310072 0x2f1432785f4848b)) (q (w 0x1a944a085490826 0xed40c986831c32 0x251c02385e10e5e 0x183431186251c86) (w 0xb1432486470b9e 0x544a5894511d2 0x27544a48019129a 0x24c401c86ab15e2))) (q (q (w 0x91448980ff11a2 0x64e6288df88073 0x9162e687a708ed 0xf6c70c8c190325) (w 0x1cbc3468245079e 0x1924139835b05aa 0x252c32186230076 0x377c4894193802a)) (q (w 0xe447485ed0326 0x544a586490536 0x289c4a440398032 0x6400a894b0072) (w 0x64e20284068073 0x21ac2b38229110d 0x1a944158bb10c12 0x3864341881d1282)))) (q (q (q (w 0x22ac4a186250e5e 0x23444a68945124a 0x244c54681930c7a 0x178c00c80ff0076) (w 0x544a580390bc2 0x191c30c85bc8453 0x3fc00a894b0076 0x1a0c35144858032)) (q (w 0x37546e281968b7b 0x27ac34c86af110e 0x377402c87f3150e 0x190e50e83968c13) (w 0xb4431e85bd0e5d 0xe42f18229090a 0x190a114c0151296 0x10146ee87f30c12))) (q (q (w 0x121414d863d05b2 0x173c07f88d111d2 0x101600a894b0072 0x244c54686230325) (w 0x178411483b5080a 0x6400a894b128a 0x1ef440641938072 0x25344a48e430453)) (q (w 0x354c6e08b70880b 0x18260558476890b 0x101402c8a870909 0x173c0c9894703de) (w 0x252c47480190072 0xd6c07f88d1002a 0x333430c88128033 0x19ec0c440399172))))))) (q (q (q (q (q (q (w 0x1ebc18189eb1462 0x34744d985870ce6 0x270a07fc081109a 0x27620c4cac50cd6) (w 0xb541ca833d06b2 0x64e00a894b0e5e 0x1894168868715a5 0x544a5801903b2)) (q (w 0x306c18184c685a3 0x1a94036861904a6 0xc0433f83710d46 0x544a582d10326) (w 0x306a0c9c03b0032 0xb461818301098e 0x3fa1adc4131409 0x6e456b8483029a))) (q (q (w 0x25042af89e301c2 0x2e4415893106b6 0x374c0528027016a 0x8ac1238a3119f6) (w 0xb443978dff1966 0xc0c30686191292 0x3864a286a50d46 0x1b7420081b90205)) (q (w 0x25040b3817102e6 0x26cc4988d1d06b6 0x192423d8b4f093a 0x183431183b50bce) (w 0x8ac33e8673128a 0x32cc1248949048e 0x37fc21d867f1bfe 0x2a34070867f0e5e)))) (q (q (q (w 0xec00c894511d2 0x38600a894b0326 0x1274415875d1511 0x1a9c203854908f6) (w 0x127432440ff928a 0x2a241c7882b0536 0x40e1da85e71a16 0x19f454680ff0c46)) (q (w 0x252c4a288e90ce6 0x64c4898019002a 0x40a168c0e111a2 0x1a8c3528453128a) (w 0x11c532410391a2 0x1cfc23d829b066a 0xb9c02c8b7b1bbe 0x152408184e11836))) (q (q (w 0x234435186190d4a 0x544a58019068e 0xb440c9891311d2 0x369a081c0e10e5e) (w 0x40c0ed830106c2 0x3840c9803b0032 0x234454680fe81c3 0x2e9465786730cfa)) (q (w 0x252c47480e10c4a 0x244c01d8019002a 0xd5c55140158326 0x38655b8bb88033) (w 0x12bc07fc4130a79 0x23ac47388f30207 0x224408188948327 0xdc2081c8851112))))) (q (q (q (q (w 0x141c1d842d19642 0x111c5cc43038d16 0x296c35543618f82 0xa1c6cf8c788803) (w 0x1743b14405850a 0x14e42b980e9099e 0x65400d879d1016 0xfac5a68dc90d8a)) (q (w 0x106a203cb7b158a 0x2db448d443b886a 0x6c1188b2288a7 0x2d340ca836b00b6) (w 0x38745248dc90d8a 0x144c28a876c86d7 0x1d5c3f98b00890b 0x13865118254898f))) (q (q (w 0x38fa283c5491589 0x14e61cc8397043e 0x160a2f3c54f1589 0x149456246438a4a) (w 0x125c14584768d07 0x17321e6c3cd1d8a 0x184a357c6870b26 0x1ace28c85871526)) (q (w 0x37243ce8bbf0a75 0x144758c330c02 0x11e42058033181a 0x3592360c0bb006a) (w 0x11e436080bb02e2 0x1405d8033006a 0x260c25188b08d83 0x1a9c30f86010c32)))) (q (q (q (w 0x140bd81850346 0x3034360819f000e 0x31b2366c0bb13e2 0x1b5647183771686) (w 0x414330866f0651 0x33456e85470992 0xb2c0d48ca10722 0x218c1ec80d50daa)) (q (w 0x10940ae8b631a2a 0x8ac14d88e10d9a 0x23bc606829713e2 0x2ec360819f000e) (w 0x153c5228584820b 0x11e4475847b0816 0x30540ad886316c6 0xca605d8105006e))) (q (q (w 0x2114264c525138d 0xca40bd81a10cc3 0xdc60a8b6308f6 0x67c0038005020a) (w 0x1a9a082c0bb0d82 0x85c5588db50b86 0x30546108543000a 0x1410b803708f2)) (q (w 0x356a194c1050176 0x2ec14b8d2711de 0x140b88c33006e 0x11ba337c329020a) (w 0x19bc60c847506c2 0xf6c01b8c0d052e 0x5c46198d2707b2 0x2ec00281050652)))))) (q (q (q (q (q (w 0x2f1c2e58298820b 0x1c446e43298176 0x2ec23b84750652 0xca403688dc80e3) (w 0x11be0828c370176 0x1bc540816b0861 0x1c42378479088a 0x1c60828c370176)) (q (w 0x67c3cc87a51411 0x2a0425780ef0a7a 0x102c214847b11d6 0x30545b188f7002a) (w 0xca4343868b08f2 0x1c408280bb178e 0x5ac06388ea88df 0x2a0418a88630cdf))) (q (q (w 0x414038846f0496 0x55c5bf46c188f6 0x3454082824b1502 0x1b0423a86010842) (w 0x1c6038846f0176 0x3722082c2c71ba5 0x11be1df84219dc6 0x364c360c7951b91)) (q (w 0x120c46d46cd908a 0x1b5673785870b06 0x218c4108483018d 0x149442281a1034e) (w 0x1b5603888e70daa 0x120c36dc517138d 0x1bce03888e70dbb 0x3aec4318d0b1009)))) (q (q (q (w 0x68c0b888e111c6 0x1bcc41081a70356 0x23d236ac6d511d6 0x149416686f3979a) (w 0x34dc540884519f6 0x2a40b7819f01de 0x271a381c07111ce 0x1c0c41087078906)) (q (w 0x1c8603888e70daa 0x5ac654816f1501 0x1b543908525108a 0x1c962a78f108e43) (w 0x1cbe18a872790c6 0x1b5439088eb1952 0x67c05a872e8ebb 0x23ac3ae86cd0216))) (q (q (w 0x28d2366c6d50e42 0x67c43188c70cde 0x9dc0998ca9062a 0x1c0c410466f802a) (w 0x161c2a7848311d6 0x149403888e7158a 0x37743d2866f108a 0x19be366831510c6)) (q (w 0x19bc36ac0b518d5 0x3762337c6cd002a 0x2114471870386ee 0x108a390c1a70356) (w 0x31b440282af056a 0x384c42281a911c6 0x120c4e385850a4a 0x1e942b587211042))))) (q (q (q (q (w 0x23944768ddd0eae 0x389458344239136 0x33ac2a788f30e43 0x108c470817111d6) (w 0x19bc03888e70b32 0x1b363668015000a 0x2084397c5250e0d 0x6840d1875d908a)) (q (w 0x239c36688630ec7 0x239a366c66f00e2 0x1d8e33780710ec6 0x218c2118c3711c1) (w 0x239c33786cd0ec6 0x11bc473442380e2 0x1a1c4788b3500e2 0x108c47b86891522))) (q (q (w 0x131c0f289868cdf 0x211447182970c92 0x23d40d381ab059a 0x120c240819f1042) (w 0x2a4413b847b118e 0x1a1c47883bf0d12 0x2cd403888e711ee 0x271c337810b0846)) (q (w 0x108c47b86891522 0x108e30c8aa080e3 0xe2c15782b51d91 0x283c27e466f871a) (w 0x1d8e28d89c28d9b 0x204e0af81630f45 0x17ea426ccf50989 0x388c4444187830e)))) (q (q (q (w 0x23e2452c7290a02 0xd3444148ab868e 0x7540e982dc9183 0x231e3268d8285bb) (w 0x1934468c1dd1661 0x237617a87e891b7 0x1732474c2ab0501 0xd2c40a43d587aa)) (q (w 0x1a8c2ff8370928b 0x1a1c32f866d0b2e 0x25fe0558eda8cdb 0x140428184cf0975) (w 0x25cc11a8c7c8a07 0x1a2c4a64987921a 0x268e1b981d09333 0x26624d2cef300b1))) (q (q (w 0xdcc35a49998246 0x21045a687dd06d2 0x182a4d4c0590d8e 0x26a24d6c4290496) (w 0xdd41a18091012e 0x1d5c1c6838f134a 0xd941c549bf9bba 0x2766105820f066a)) (q (w 0x277624b8c1f169d 0x2d322ecc4250bb1 0xc9464f4a058222 0x283e1cc8397043e) (w 0x289a508c04902a1 0x27c250ecd530446 0x288e12482950432 0x381251acd6b0c75)))))))) (q (q (q (q (q (q (q (w 0x1ac2354a4181e6 0x11ae24089b080d7 0x14fa069c0d501a5 0xaf24d8c1231dca) (w 0xb0440142bd97ea 0x29962c68f26948b 0x29be4498c911031 0x24ec49c86e71261)) (q (w 0x192546c933127e 0x3c2c48940658896 0x2a4e64589548897 0x1812550c5191589) (w 0x16346874ab18492 0x133c6074ab79c3a 0x2b46164839a959f 0x313c2e685ff0d5d))) (q (q (w 0x2b3656681fd0bc6 0x2bb628c81170a01 0x2be605d80ef033d 0x3a9a57dc0371841) (w 0x18fc1724afd800a 0x280c0c28d9885cb 0x356c23a4b0186e2 0x112469d4b1d9306)) (q (w 0xa5c58e8d430d4e 0x111423b4b1d8492 0x6ac469444588f2 0x2c8625284fc91a7) (w 0x247448d8a651241 0x2d0e2ae8b5094cb 0x2d2669d88d10c51 0x2e41ec841f08f1)))) (q (q (q (w 0x2e0e28b858296ff 0x28425ccc5170b0d 0x1040db4ba7826a 0x1cea5dac0dd01b6) (w 0x15242c140a7814e 0x2f6e252842e9773 0x5ac663816f0f61 0xaf66ab82bc9833)) (q (w 0x1f022d3c5a70bd1 0x2a6c60145e9972e 0x1c560e087148f83 0xe20a5c59f0295) (w 0x4cc1ef403983ba 0x229627a88a487bf 0x38da0a3c2c7028d 0x7047084b978746))) (q (q (w 0x2bae12f8aea9807 0x65210ac1dd0429 0xd5c0044c1f9e56 0x26c0224c4f86b2) (w 0x2ee63d28bb898a7 0x10c2635c0b91ba5 0x17444de4c8b8892 0x19b419949bd83de)) (q (w 0x145c4d74c918d4a 0x2c36586887e9947 0x3162657c9eb0e89 0xd2c4d74cbd93ce) (w 0x260c24c84749993 0x2b4e1378ad28933 0x33d629e86551ae5 0x200a67bca9b1b1d))))) (q (q (q (q (w 0x6cc02848039406 0x2a2a67cc151029e 0xd2c4e14d01835e 0x90e121802e9a1f) (w 0x1c7a69bc48316f5 0xae47974d3b899e 0x22ae45588e09ab7 0x359647a8347123d)) (q (w 0x1f1e35387c70729 0x1f1a203c54f080d 0xfd42504d699e5a 0x19143248623093a) (w 0x9ec2fb893a87eb 0x22a436281950136 0x2062250ce1d1b92 0x6526c7c8930572))) (q (q (w 0x26c49e4d9f9dde 0xd2c2354dc19126 0x3716407814a88d7 0x13f2522c2c71489) (w 0x3c3414c4dd3877e 0x37961ec8c209bab 0x1f0e1e487330f85 0x29326f5c3b70b6d)) (q (w 0x321a6f9c16f02d6 0x151423a4df988f6 0x145c4894dff8176 0x11ec4e385110a1e) (w 0x2ec10b803708ee 0x2a3a0cdc19b02e2 0x24640cd84251306 0x2d8c10b419b8176)))) (q (q (q (w 0x2d74702c033006a 0x37cc05d81710336 0x180c33286a88337 0x113e2518c09089e) (w 0x2d3c30184bf16b5 0x85c06a844f0c7e 0xf641ed8037052e 0x15046ff898308f2)) (q (w 0x37cc0b7819b0a8a 0x66e05d891902e2 0x5c46f9816f1c09 0x66e05d819b033e) (w 0x1fe2227c8dd11f1 0x24f22a0c9f102d2 0x48c44746659c62 0x7bc78c47f991e2))) (q (q (w 0x2fd44304dff83ca 0x45c42944e789ce 0x21866e984ff11e2 0x24425fac1230075) (w 0x242a702c91f0902 0x33743fc4e098902 0x323c27f84fd192a 0xfac0c04c9589fa)) (q (w 0x49408e8b228303 0x1a2401d4b238692 0x146c2374cdd8a2e 0x146e41e88870332) (w 0x1df242fc4af10bd 0x14610477d8ba2 0x24745b588f29c17 0x247c3a1891a96d7)))))) (q (q (q (q (q (w 0x38361a689148e87 0x38463558a3d08cd 0x53270ac41308c5 0xdc20a6c1530646) (w 0x2d3408141539482 0x2442191cdc90f3a 0x382520c86906ee 0x1fdc41040e19c4a)) (q (w 0x372409186c511ce 0x8d44214e31969a 0x38de16a80469c6b 0x38fe1d686850d49) (w 0x104c3558af10be9 0x25b2729c915123a 0x25d44ab89710dce 0xaac31c46e79296))) (q (q (w 0x3a0e74185b29cdb 0x271c6a5854f18f5 0x6ac6a54c7b958a 0x24c3724d4b834a) (w 0x129429b4ea78466 0x29ac23484fe9d83 0x10fc2fa4ec58f1e 0x27b431d4ec9886a)) (q (w 0x308a1f8c3ef07e2 0x163448345618ac2 0x338447949ed9212 0x2f1c01b8e0a9847) (w 0x27ca670c0bb0532 0x3c1c1da4e0b846a 0x28144244c07980e 0x16643054edd91c6)))) (q (q (q (w 0x4bc09a8a4c9dc3 0x32a409684d8825f 0xb6a26cce8f1b9e 0x2ffa771cd53143a) (w 0x1b9440685f30f7a 0xbfe1df82ff08ce 0x38422f9c16b126d 0x28c6f949379982)) (q (w 0x37243c1856897ff 0x330602289130ad3 0x2d466086871235 0x17cc5ff88251be6) (w 0x2044d245f38d12 0x26c64d888e297ff 0x17cc660cbff1105 0x18645db8ba28be7))) (q (q (w 0x102c2c589e09747 0x244c49b85b905fe 0x275448886891986 0x8ac0f785ad0d56) (w 0x128444142ff8dca 0x17c448a88f902e2 0x2474209858d046a 0x2484542840b0c16)) (q (w 0x8ac17f85ad16b6 0x1f22250c9110dca 0x38123e4c5cf0ba2 0x1f24721891d16e2) (w 0x2d6c250846308f6 0xbfc115829b1242 0x28f448886e5150a 0xbfe2d686ab13aa))))) (q (q (q (q (w 0x2932250c64d0d19 0x11ec4e3493782ae 0x1a5c327853c93c3 0x2a1414d87c90b6a) (w 0x11c423b840b0102 0x7bc49083b713c2 0x1e7435589d511c6 0x246c6ee87f31b92)) (q (w 0x2d12327c6890d16 0x31fc19d8ebb0216 0x154478f47c985ea 0xbdc2b88867166e) (w 0x344448a833502b6 0x1f2447c8edb02e2 0x24c64c8ddb0132 0x245c48882ff0102))) (q (q (w 0x1a2449088a3121e 0x37243ce88e303de 0x1a2c48d80590e7e 0x102c6f1853a968b) (w 0xf646e484790f3a 0x5c465f815b122a 0x2edc05b8cbe976f 0x1b140ca8882976f)) (q (w 0x159c71e4cc39b92 0x2454451890f122e 0x344644186891242 0xcec1a0811918c9) (w 0x31fc70d827b0e6a 0x344447c844f05ea 0x243c48b8cc3012a 0x220c47181ef1146)))) (q (q (q (w 0x246c02c873f150e 0xd0634489210d16 0x21242938aef0a79 0x246456a810b0222) (w 0x330e6e4879d11c6 0x149c2a68ec10a1d 0x193c1f38c25026a 0x133448f8ab91dba)) (q (w 0x2244128cbd0936 0x11e423b840b1986 0xd0400983d9088a 0x3724355879d13aa) (w 0x13d448b8919122a 0x238c345891b03de 0x4d622b8cc11106 0x247448f85d11c85))) (q (q (w 0xf6462c8b630936 0x11dc24d891e8683 0x275c72183b70ba2 0x246c0f786891242) (w 0x2932327c8e30d16 0x24745af8e6702e6 0x246c2cc83410c9e 0x1a2449088e30d16)) (q (w 0x102c3f1434184ee 0xedc2e784790c8a 0x247474f858d1c86 0x8ac14d87f518e2) (w 0x209404486e5150a 0x1aac4ea8af10682 0x1a244908599026a 0x238c345891b03de))))))) (q (q (q (q (q (w 0xbfa09accc11106 0x1a2c48d81351932 0x175c2db413591c6 0x1aac5a289d50776) (w 0x238c345891b03de 0x2ac3e442ff9222 0x29943488e428683 0xeee490891b123a)) (q (w 0xeec13b85991d41 0x7bc02c873f18fe 0xbd448d86ab13aa 0x4d417f8bb711f2) (w 0x1a2c34488e31242 0xeec5b7891e8777 0x1f5c39f8341104a 0x2edc47c8ddd00b2))) (q (q (w 0x246c0f7813505fe 0x1a2449088e30d16 0x87c1ab895c826b 0x387c45e884285ff) (w 0x180c3a3860a8683 0x193e7918a268777 0x106a3a3cf2d0c75 0x168421c82690ef2)) (q (w 0x1f260448ef28ef3 0x250a3f1ca731005 0x16744a789671b02 0x11ec4e049198b46) (w 0x20dc04488929287 0x251e5cc894694e7 0x20ac40c81131029 0x1f2e3e5834c9057)))) (q (q (q (w 0x2cf25a2c7c900b1 0x1242044b3d805a 0xaac616440987a2 0x235621488d4976f) (w 0x14f429d84d10971 0x202c6e48b2b0f3a 0x140598eb68973 0x30b622c85f89657)) (q (w 0x271a4d5c1db1355 0x362a65ec2ab1e5e 0x6945c44cc19bd2 0x22ea5c4c139033e) (w 0x330e0e081c51ae6 0x17da569cad311b1 0x389a688c1c1038a 0x1e326c0cefd06ae))) (q (q (w 0x67c09c8ddb82da 0x389e20082829bd3 0x3bd271ec3cf0489 0x3ade5d48e9f82b2) (w 0x36c2760c169060d 0x21dc4ac81a90a9e 0xc746b08171072e 0x1fec58a4ec19d82)) (q (w 0x3b6e47b8c7d03de 0x3bf276ece4f0729 0x30a442c4ee5987e 0x3bbe47b8b4d0222) (w 0x3bbc77acb451071 0xc74760889511be 0xe5a760c0f3060e 0x6cc61f8eef9dfa))))) (q (w 0x3c0446f8f211072 0x5a46638dda9df3 0x6a46c083969bb7 0xe626c0cef9112a) (w 0x360476083711cbe 0x3be444a81a902da 0x1b03 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(10,1753174),(11,3033037474736217297269997036726999103628779534),(12,1085473625216508057),(23,1035924683063902376),(28,1085470326950109358),(29,14362820694),(30,14764671032),(31,69823878784447326914224270),(34,1425454),(35,1085494517749383337),(37,62870636635070971071570062),(39,5301854225),(41,109413823348873),(42,313095504809186272934324138565507451306119),(44,432),(48,15827639704705904508939),(49,94568470151309),(50,111611974221965),(52,8633913992795529773222),(53,119860794843279),(56,11745353782),(59,1777756),(61,93700606493212720948060210),(80,1058460275534078091),(83,1085481323139833991),(99,6107562013),(100,1810512),(101,193521630543889),(102,8855432564711244300430),(105,8117508742071639507089),(107,1810649),(112,73148646144809542489923648),(117,916177787583101432530488442964),(127,1558304301049856079),(129,856727655831627959770402185246),(130,1085463728806281351),(132,106115422871725),(137,5838725145),(148,1933392),(149,118477903405421912725274630),(151,7932964726946336424000),(154,118210385412143),(155,968361341193633816),(160,1090003066923933868),(163,72846304045474638944657577),(165,277330306866150144393750085666),(166,7969808679346279465096),(169,8043622682736775626895),(178,3187019),(188,119857371906183),(192,386577386038335467288934415984108815794205),(193,4362567736),(195,58830449360938),(196,720952),(197,117658348617759),(198,35738087718941),(201,104580717454789895864901686),(202,19193389070),(203,157232243326990),(204,117658348617751),(205,8080606254972510920768),(221,11806974655902626881592),(222,80273610948643),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(239,132506587619501),(241,194621209362531),(250,10846928735012546469894),(251,2069053383298060412922936460328966),(252,411078048925814595148352666896638757109794),(256,95668787273862),(257,8892366596800853442760),(258,69520872336584250657857686),(259,126455112851590),(266,133053457834157),(267,8633913992245169733770),(272,4868293345967603203088656224075916),(274,396364601333694486),(276,359),(279,2170465435547780508135207559380998),(285,10994520702001000833034),(286,10994736874783114616842),(287,10994736881380184383498),(289,8671005639326553186472),(290,70126220951338424833982641),(294,1085496717980688523),(295,102266259734699),(296,70730646913613845308473515),(297,1053937981860438154),(298,1053944578930204810),(302,932325396946477086),(305,14765465781),(309,193521630511183),(312,515044717463179285298995609736),(314,596757225156504630374375481510),(349,2271877479334687806636249575604240),(350,132505983983792),(354,11878801463),(360,8966054482357339373702),(366,72542633523834856305410182),(368,1040445325121503367),(369,8634112159971199967296),(370,71636566415978035972210832),(381,11289920813158069854226),(382,11289920815357093109778),(383,69520355904316878819106918),(385,72846414689911934054695119),(386,869296994677686418),(387,133052988022930),(388,1085469777194246313),(390,190221619118109),(394,87421711597622),(395,13873626945170107465812),(397,126034796609696959604080660),(401,73148646144809540208222230),(404,7637848359060278337670),(409,1099011914909589682),(416,30225580730831875955089447),(422,4362534960),(429,486447589735653418),(430,12886417560),(432,579425459774628592790428836040),(435,67133518563449852033142546417290903586),(437,17780452848009836217045239751548067858),(452,106113543675961),(462,1085473625417654417),(468,14794739153262386675778),(471,119310770569368),(472,72846414743955678869184710),(476,47834058006550),(477,581900130225930512271197724686),(478,13208337187768711700553),(480,103375480398456633684475911),(483,12027664488512367419398),(484,846849518089030855946956030024),(485,12027736550504451858438),(486,72846451569883784093753515),(490,8560329705973458714759),(495,534855084482648927517646463110),(504,34155438284886500071055374),(506,72846340947968886107070640),(510,12765664867396090413107),(512,303),(513,128107669012692),(514,747788327911460538984306098190),(515,3689758678594166710301),(516,70125667467950870095929479),(518,2028466290842674116885172300431366),(525,12175256455500821782538),(526,12175328513094859710474),(528,48384350666774),(529,1085496716370075823),(533,8670956114573656211590),(534,995415378242396298),(535,8634067138824709456076),(541,12175256457150223441930),(544,87421308575798),(546,113813212414094),(549,846816881224440323224990384150),(550,995410430440046736),(551,7084387457061372747818),(552,435806883542358030672054009992),(553,108207347222536474969292864),(554,1657518184502525969),(560,8296332496021207130562548075782162),(561,1504246261309063182),(562,1504246261309030414),(563,1504245711217672206),(564,93696068076206599713513494),(565,508963388043747353),(566,129754922918058),(567,463919145969901590),(578,15052993573043837698114),(586,579421832554398342737652990090),(588,8744783628215493673102),(590,1085492868750647441),(591,1085494517279621265),(592,15436791923),(603,12470404365078758055954),(604,56162195279078306484702309517713555462),(605,12470512453668838203410),(609,1094495670428688586),(610,1090003066923942060),(611,15201202598601982222361),(612,655385),(620,8892118861434395500689),(624,1099006964422500490),(625,959382731456159922),(627,8892375604000712237256),(631,1085496717980688559),(632,16442949781),(638,1540279456911474758),(639,1540279456911474710),(640,1540279456911376406),(641,846853145309220564801958363154),(642,1035924132972388494),(643,1810520),(646,109411608748178),(653,7895918115858609201182),(655,15052993573043099418649),(657,3246987280680957108241),(659,1026940026482163865),(662,14564376728),(663,930965367765784113939005112386),(664,1089984369185931345),(667,1558296054712647754),(668,1026926829993549984),(669,190221686366282),(670,190221619183690),(671,1288077325875011598),(672,71031734548770148672716938),(688,16309199005),(691,284756435538732513787516280861),(692,463918595676954641),(693,23622967369),(694,19193389078),(695,1558308699163549783),(696,7017998479299053705295269300813830),(697,1558296054712582175),(698,34760565381070958293868591),(699,3506207),(700,12765561280205943332879),(701,16241762475),(703,869297543963713689),(704,193520221225040),(705,23623073880),(706,23623073872),(707,23623041104),(708,96218408665227),(711,194620672491619),(712,194621209395299),(713,16242262243),(715,15705358563),(716,1859799),(717,15637995687),(722,124806650757288),(723,1085497268005109960),(724,16242278585),(725,16242073779),(734,15839436981),(735,869291496448450713),(737,130307833077937),(748,1058470171944542347),(749,8892398117600668303566),(751,13282160193960348811304),(754,132502963028024),(755,6107627549),(756,8486466158589753491595),(757,131957033337000),(761,1094495118860345408),(772,936862535235395729),(777,12618090910408166268950),(778,32947139713123221101887532),(779,1639371844329504812),(781,1085496717980852429),(788,1080994218401956012),(790,62128313081912),(801,23623073817),(807,1085496718383677640),(816,10201202742),(818,8855473096552094556231),(820,1675403390463148084),(821,958557),(822,16309313723),(823,117277610869221904951296017),(829,1288059732078305294),(833,753689),(834,134706416484532),(853,424),(854,1058448728581857422),(855,1053969871657287846),(856,14499438098204019736582),(857,4243161012353412309014),(858,14315123789751604543522),(859,1040445326933418126),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,3187027),(864,343),(865,481918149437308975),(866,3514655),(867,3547451),(868,1085497268072161425),(869,129206173704365),(870,465522895143708307142464802077541291606022),(871,14499591230488700059682),(872,3350797),(874,968370137890807943),(875,3318031),(877,712784),(878,5839118353),(881,3186967),(882,463901001343385614),(883,7505090788874315469965556129333298),(885,3449113),(887,3514653),(888,508963938403483665),(889,131947301560374),(892,932341891634380959),(893,1085495067438227601),(894,14647165183078376472610),(895,14794739135668052885538),(896,14499591248083033849922),(897,1441187618846122009),(898,117581244339748101895807014),(899,5906227217),(900,3186983),(903,3350823),(904,134156593750236),(905,11031603344631304355874),(906,262473513392659557448776220682),(907,111838699712602522761609266),(909,3350827),(910,1103514963975757970),(911,282280555275775397087943393298),(912,58830046847055),(913,62126769496111),(914,63228026216477),(915,702624769896013878),(916,12618090910408166268998),(917,2211045120312310265058777574506530),(918,3186995),(919,5301805073),(921,3187015),(922,1396146124410445865),(923,132506990739537),(924,132506722107441),(925,1085481323139809415),(927,3547447),(928,134706416525492),(929,111230030877634737438457904),(930,157236001693727),(931,62129386946608),(933,96218677321870),(936,247606446115881701997610811420),(938,80273610948709),(941,33853944681719847509622818),(942,83572548034614),(943,3547457),(944,3219787),(945,63777513340953),(946,14647165200672710262850),(947,936862535235256395),(948,3318099),(949,14942313105852063088706),(950,15052993570294320398402),(951,711649014735487006),(954,5903674258397220945966),(955,1035908187906162790),(956,2211005499581924213504224828604426),(958,34155954825249611701420046),(959,87971601760395),(960,529900602323420399103912361998),(961,3514703),(962,360331405865246734),(964,932333094467477639),(966,1089951383434608754),(967,3383639),(968,515045625596326953935000232018),(969,4243165518152600313878),(970,3514711),(972,3383643),(973,409872651033763854),(974,3514715),(975,247616118703174372530829410332),(977,1080944184179867760),(979,11879637135),(981,3394610777814605455402),(982,8043483057952845250653),(984,1053922586415644778),(985,175926223011895),(988,1053944579131490446),(989,1414193508939948087),(990,3449191),(991,16309256373),(992,15839404232),(993,893896075285153764909821575240),(995,13577794536283472535632),(996,238047421784081),(997,1080959577744744504),(1002,396364600662482975),(1004,4280153591239049674800),(1005,7969714103204348854407),(1006,117570471175457090184601610),(1007,1657386792527913033),(1008,684627416971264024),(1009,120958292951208),(1010,1802349),(1011,1630361895221936170),(1012,3959832618),(1015,62129319837744),(1016,409872651369660447),(1018,1080969473349263407),(1019,157235464626193),(1020,1035914782559625239),(1021,47832447205401),(1024,289708194589033360018655952924),(1025,1026941673333424296),(1026,1441187618846343197),(1027,8892393620048958431377),(1028,134706416681140),(1029,745549),(1030,420),(1031,259998541189180248672323338274),(1032,4243215057748501389391),(1033,1080966725443305584),(1038,35737886384145),(1039,16309387445),(1045,963857191877607440),(1048,102264782659642),(1056,2028404386284037923462673126735878),(1057,4027015210),(1062,1090003066923983020),(1071,4280162589091381567513),(1072,103371643763920228542201935),(1085,8486488679886492393677),(1086,1026941675883823304),(1094,810742502202261534),(1099,134703127896224),(1100,113813011087441),(1102,66499000662541577908961344),(1104,8634121175970641477738),(1106,103371201069098900751310918),(1108,3416427),(1109,105565598990393),(1110,1040449725315760270),(1112,936862535503962271),(1113,16376012973),(1114,1085485721589465289),(1116,15839207605),(1118,247607957310063223079140941863),(1120,864777993632219166),(1122,70730683825120790760251596),(1123,16174653555),(1124,16175161437),(1125,8892195431967533416464),(1127,508966137426739217),(1128,133053457735850),(1129,932351236409311377),(1130,1062978718568669323),(1131,869290946491195534),(1132,1049465168827113642),(1133,102815948423283),(1134,63225878470698),(1140,11142342363015744405542),(1151,117660227149882),(1154,837768498281513018),(1164,1666464917665529957),(1171,539769061058762446553242501160),(1179,7084265882966144630848),(1185,113813010571345),(1186,684626312023171088),(1187,1585393527033741392),(1192,13651108586233153658962),(1198,1035926881885814886),(1200,1053941280395296874),(1202,1080962878159519856),(1211,1639370194860736556),(1212,91282533493061170858680334),(1213,113652309221987349571502152),(1214,196819561537571),(1215,968387730009694353),(1216,113813010628689),(1217,113813011112078),(1218,11142342353119804121105),(1219,73148646000643767215185958),(1220,3383583),(1221,2629919),(1222,16624574905800796888285198),(1223,126454038577241),(1224,62126769537071),(1225,131951596798041),(1226,6420237140058287759494),(1227,1058459725644046478),(1228,8929264525865199591447),(1229,2941215),(1230,157784281120816),(1231,3449209),(1232,4169428079802851983407),(1233,1000285777286429109445917474850),(1234,253966),(1235,414379548592275504),(1236,136123914217843328727649065152280493375494),(1237,1080969475833340048),(1238,1058470171138973835),(1239,63777849147448),(1240,58031649444304682494451726),(1241,63777580646456),(1242,193519952723999),(1243,2129908049421764597128621059309602),(1244,2892063),(1245,14832812184),(1246,4169428079252425007129),(1247,2028436574841048498591740620718111),(1248,114363102478471),(1249,7785349176),(1250,131955221004380),(1251,720976),(1252,106114684551225),(1253,3383611),(1254,1080990364070625361),(1255,1080950781651853342),(1256,1026942225639661710),(1257,2028448957264014187371642338213922),(1258,3481959),(1259,517972787932479526),(1260,792375319292005981896594251817),(1261,63779258556504),(1262,8892389114799460065487),(1263,1058466873409683663),(1264,1712216),(1265,125359158419656),(1266,517972787932512298),(1267,1026937277300465809),(1268,130303873360014),(1269,3547423),(1270,8634112156672665083962),(1271,269902968788123804504984715298),(1272,1058448728514674830),(1273,11142297321521979711530),(1274,1058442130840731787),(1275,1441214007528063023),(1276,1080983767806247005),(1277,50583642497055),(1278,1288079526509010975),(1279,1734183115005848895502),(1280,8855301932278463569979),(1281,14765433011),(1282,3691241497),(1283,193521630511121),(1284,12987489730268841107536),(1285,932356186829086879),(1286,11142315338119512449038),(1287,9039994573341920067698),(1288,65289410679054060817121415),(1289,1855545174252855344),(1290,1094477525801844870),(1291,8043712770668483002454),(1292,282280554095039643588122443799),(1293,1396151622304153638),(1294,132506923434153),(1295,216198623455862798),(1296,4243161012903637934102),(1297,1058448728514699406),(1298,2629947),(1299,132506923630800),(1300,7490080713748104462364),(1301,132506923581642),(1302,869297544836251801),(1303,968361891486441614),(1304,963850593868234838),(1305,869296444452053046),(1306,111230104664568153537904688),(1307,3514721),(1308,2892097),(1309,262474119626695491017844785186),(1310,3481935),(1311,3449143),(1312,7600923335263932358715),(1313,14942268070955837972498),(1314,8892357563211104788655),(1315,122406174417886809864421391),(1316,3416379),(1317,981864992377716826),(1318,864771402066083904),(1319,837749804301860922),(1320,837756952402509882),(1321,14564376781),(1322,120959232483488),(1323,106114952986776),(1324,1085496718115152076),(1325,3481903),(1326,8892357570357997478059),(1327,8412701704141342359691),(1328,990912329109119178),(1329,7416487435122425118868),(1330,73148646198845036336513074),(1331,61146779980865764650456421484267634754),(1332,68916852360327530240622734),(1333,3383607),(1334,26296534905579585715617823),(1335,911196410293036462894704099358),(1336,23878351220449002249248790),(1337,8855148803294063091727),(1338,3449175),(1339,2810143),(1340,18777373889420711876228171802628988962),(1341,32040297801453765893636102),(1342,2547999),(1343,117658348609670),(1344,80273610948662),(1345,70730646913613844503167147),(1346,463901001410535438),(1347,3547439),(1348,1441187618577834001),(1349,106114617548960),(1350,7505090787060779112545627602010162),(1351,1026941125658230984),(1352,14362026038),(1353,916146359274931756155043266610),(1354,1058466322915647686),(1355,14315123807345938333762),(1356,648548036309671951),(1357,229),(1358,102815008604250),(1359,783705503623798799),(1360,6174728217),(1361,132504104665263),(1362,124807925784691),(1363,1085494517682217105),(1364,3416411),(1365,968388282987126926),(1366,123616539322239865447612450),(1367,132504104575136),(1368,1062978719843836079),(1369,8486340029205837258813),(1370,8929061886975671803965),(1371,517973337956999210),(1372,1612350795918393382),(1373,108207716004290062392279070),(1374,2398328957551734079502),(1375,14832533653),(1376,927821796849270862),(1377,1085481323140030609),(1378,753752),(1379,8633787858466026315806),(1380,6174761034),(1381,1612345298024587305),(1382,72846303919362302492926121),(1383,2150183032896596138257680794451978),(1384,869295894897623185),(1385,72846377850444439491027112),(1386,2080555022),(1387,132505715417264),(1388,3481969),(1389,117269494144196338226946082),(1390,131955691233424),(1391,134702590853272),(1392,106115221397657),(1393,1085481872358973600),(1394,50583642505298),(1395,1040445877024571527),(1396,1414189110893436975),(1397,13429720619805338624043),(1398,1540278906014588953),(1399,972895730300797011),(1400,3481963),(1401,3449203),(1402,132502963200105),(1403,1639371844329545772),(1404,932341340871843987),(1405,70730204160208885702017159),(1406,126458200187019),(1407,932341891634348167),(1408,7490220366573608378526),(1409,1035947767102824487),(1410,1802357),(1411,1558304301117038671),(1412,3039543),(1413,968387732895285383),(1414,105563719933982),(1415,134702725243050),(1416,113812742193233),(1417,14429339750),(1418,7651246166),(1419,968380033428299918),(1420,3288653839),(1421,1657386792527921231),(1422,594280135266494881679354937486),(1423,13960339595),(1424,1540347076943732806),(1425,16617114680372280514600235897001795594),(1426,1693416687716180024),(1427,206715971100697),(1428,3416435),(1429,1035941726299480203),(1430,1860050425496748082),(1431,55616823422433217888854151),(1432,133053457793194),(1433,1053947873034969143),(1434,7651115062),(1435,14351864145614343323654),(1436,8486466158039661658246),(1437,1396146123604959254),(1438,114363102060679),(1439,8892393607395178717240),(1440,129207784562893),(1441,16175030477),(1442,3154370577),(1443,122105197422654854925770786),(1444,8929305125893824938171),(1445,30790016974870),(1446,253974),(1447,1085492868750647503),(1448,16175038669),(1449,247605539200129040543652315146),(1450,391843957598208031),(1451,869295894494912657),(1452,13208332681418425950255),(1453,16242229475),(1454,932333094467453063),(1455,15772434571),(1456,129207784259693),(1457,1058466322848465038),(1458,8892393606303452627088),(1459,98967590600758),(1460,11437373169657520209951),(1461,1441280536504778800),(1462,1612350795918622790),(1463,1657386792191909905),(1464,132506923581610),(1465,157236269932558),(1466,1504253408134668358),(1467,13651108582383788974135),(1468,15838650461),(1469,753744),(1470,6174761042),(1471,8080642292017880490119),(1472,50033685315613),(1473,23623073879),(1474,12322934004626561294410),(1475,1049465718582927530),(1476,65894390138245978464043143),(1477,175926222856209),(1478,12953321521),(1479,132506721845329),(1480,132504104468625),(1481,12953321529),(1482,86865781162014),(1483,2332724718724998253256490438705158),(1484,23623032912),(1485,14765695187),(1486,1040428282691068039),(1487,1540278906819895321),(1488,96768432947246),(1489,8892389113700082729166),(1490,16376537261),(1491,65289927264466360981422215),(1492,968361891486376071),(1493,8892380109248801398926),(1494,936862532685258887),(1495,87971601694743),(1496,125359158263965),(1497,106115221397649),(1498,4219216619733198971018831429992583),(1499,4169432583403486060591),(1500,27650662488),(1501,901329760518984575619112189995),(1502,932356186829086859),(1503,1933405),(1504,1441187618577784849),(1505,846853145309220565352855535686),(1506,481935743771099215),(1507,1035924132972314758),(1508,193521630543951),(1509,132506990485703),(1510,7584022607),(1511,247606446115877198397983440924),(1512,16175161564),(1513,14564368477),(1514,132506990485680),(1515,262466865186225991416331493382),(1516,123616834470152191827386402),(1517,8634067138824441004115),(1518,8892393618398818992328),(1519,1085495067505336465),(1520,120960977551507),(1521,1630361895557636173),(1522,6980042808),(1523,869297543158374545),(1524,8929215044004330766538),(1525,1657458810875076656),(1526,599233709292125307270466224332),(1527,6107160590),(1528,13651113095329265180691),(1529,1666452816124461106),(1530,963872578529910807),(1531,15772385453),(1532,247606446115881703097323814922),(1533,63779392733266),(1534,893021),(1535,1171487),(1536,8670811983992216232071),(1537,2271899778879121177442568313651206),(1538,13097638680886774136866),(1539,8670996655769617293516),(1540,8929215044004330725581),(1541,8670987639222433071242),(1542,932341341542989959),(1543,262473514573395310948597170186),(1544,1058470171944280203),(1545,1085463728604979342),(1546,936862535235526815),(1547,111230030877649032968880176),(1548,8634062602235907547242),(1549,9003105611336935686322),(1550,132506923507926),(1551,117578587792400664234311711),(1552,8634058125027579117706),(1553,1053968764360220726),(1554,247614002861602096447494873094),(1555,121510666248348),(1556,106115221364881),(1557,131955220938833),(1558,109411771653773557225807914),(1559,1040445326933483655),(1560,13355924648406880313355),(1561,70730204160225930347012234),(1562,133603213615274),(1563,102815008604214),(1564,8670987648019868237962),(1565,106114214731921),(1566,106115020095641),(1567,106114483224721),(1568,15502876726),(1569,932341891634348177),(1570,13356040359),(1571,990879889489027212),(1572,128108541042822),(1573,932325396946477110),(1574,869295894964723857),(1575,8412584594056007590023),(1576,12550750355),(1577,95662813470735),(1578,16443400372),(1579,96218677100583),(1580,968388282986668167),(1581,1085481323207401670),(1582,1630433368712503394),(1583,134706416214162),(1584,29922832695026112912244742),(1585,1950085030084952078),(1586,3367548648892260790728930442054176270729756678),(1587,788210208669253766),(1588,72844311567401956903420048),(1589,932341891634372743),(1590,1441187618846277661),(1591,69518621698681120282239015),(1592,1058470171944542378),(1593,2089335797133173826439968242941962),(1594,134155050057884),(1595,13651113095330943262802),(1596,8855274904080005603375),(1597,981897978934591576),(1598,26391433527334),(1599,11437499272096421175334),(1600,16242270381),(1601,132504104665261),(1602,1090003058870067217),(1603,1040445877024710791),(1604,1053963823470960778),(1605,1067481769178652810),(1606,927828394320977935),(1607,8486430102296889712670),(1608,134156727574706),(1609,43433863667734),(1610,103371644007153091394330706),(1611,1085496717980590253),(1612,7600923336362504347663),(1613,163425616307353245215308726278),(1614,8929021365024385925136),(1615,1089970077414260850),(1616,8412584591307564245127),(1617,63777849139256),(1618,106114617442449),(1619,788217906391597191),(1620,788217906391621767),(1621,842269899086864518),(1622,8412526042313250930856),(1623,238050106335263),(1624,517964540790112343),(1625,102816149790890),(1626,16242155731),(1627,8855306452925152616608),(1628,16242278580),(1629,864790096045736000),(1630,62127776210991),(1631,864793943463739456),(1632,8296436493866094006271795234439202),(1633,1630431714076123171),(1634,1657386792527913008),(1635,87421443252359),(1636,522468140215885849),(1637,129207784399021),(1638,102816753819818),(1639,927828388281180175),(1640,85772108242972),(1641,119856968712281),(1642,837755298839748666),(1643,132506923598000),(1644,8486335536606225973407),(1645,100953939941839588544659470),(1646,16308977753),(1647,513458191578226742),(1648,70730646931628243079741599),(1649,134156526633132),(1650,9003092074696912765099),(1651,16309248213),(1652,55617118610871343442477204),(1653,71032730812578761746538634),(1654,752189109372567687),(1655,869297544567799968),(1656,1058470170803527855),(1657,10201079865),(1658,7343088965789655503642499542835242),(1659,102816418201768),(1660,4381495708741934918596408827347078),(1661,96768768532615),(1662,8892141388779454971934),(1663,13577312604388663500847),(1664,869290946961055897),(1665,65289410719586457463455889),(1666,12064621012759039246370),(1667,1896078671618916402),(1668,190221619183645),(1669,321),(1670,16376537323),(1671,63777580441625),(1672,199018853261347),(1673,13355929156955920621615),(1674,1058466322915647630),(1675,35737819283481),(1676,83568857112630),(1677,131957033410728),(1678,14362542169),(1679,86871619870750),(1680,1089954680358510679),(1681,127004197142558),(1682,128104850071694),(1683,8634058125027780444298),(1684,4362567728),(1685,1657386791521091632),(1686,1085473625149415478),(1687,131955220422710),(1688,71032730812568315245084828),(1689,12618469225971206258775),(1690,1085492869287444661),(1691,6174662673),(1692,106115020071065),(1693,282280555386464868729455443986),(1694,1582191371073917348503010435743750),(1695,15235178663),(1696,106114684657816),(1697,15705284811),(1698,129755325571232),(1699,13208386729564038815782),(1700,7121168379410651947062),(1701,7600927841617774780444),(1702,1288072927291629590),(1703,130305752514731),(1704,108202698242195238399959087),(1705,132506923434160),(1706,1026919682631098536),(1707,16175112368),(1708,4746653365566915461945481910894726),(1709,508955691529543697),(1710,936862535235526801),(1711,8892389113697733558444),(1712,106115221414045),(1713,1085481323139948679),(1714,131954281152569),(1715,1058466322848489614),(1716,990898033242546256),(1717,1089997561312190569),(1718,8412526041763293757582),(1719,8412584591307564245134),(1720,8671005660219421343883),(1721,13355924648408021327914),(1722,129205167063215),(1723,981871590655582346),(1724,8597119600882410184846),(1725,1558304301049831453),(1726,62568368250649270029582479),(1727,16175038637),(1728,8929093429219520880754),(1729,16242319533),(1730,1026919682631073959),(1731,981870490338172944),(1732,8043694749677467713692),(1733,1693417239149862968),(1734,1085463728873414798),(1735,8855148803290908991518),(1736,10884029392041627942946),(1737,12618090910408098652182),(1738,1085492868750573725),(1739,118208104022046),(1740,8154375214119725023388),(1741,8855148803289835233310),(1742,986391134543929514),(1743,48383880585230),(1744,11437499272096421175318),(1745,1012665177679282908346349535261),(1746,1035941169227751463),(1747,1053945129088696492),(1748,8486484121854260568154),(1749,8929151952371149299727),(1750,117657944973335),(1751,1053944571010342955),(1752,133051108442204),(1753,66498447125093785481150608),(1754,70729023428980979902242951),(1755,1630433370859986986),(1756,1693410640334954551),(1757,1094476967924981783),(1758,11437373169657520111647),(1759,106114684543121),(1760,8855364983772758269967),(1761,1441214007528095791),(1762,18611321801994104493192790222855045154),(1763,968367938397724810),(1764,428),(1765,2914801762269296582678),(1766,79169199742992),(1767,1085463728873529489),(1768,1085496716772778129),(1769,12618036865563303231567),(1770,7637758287067730985106),(1771,1441231049958326319),(1772,175926223011865),(1773,8929066392227184517234),(1774,413),(1775,4362526768),(1776,747805852612901954708832616486),(1777,981890282352779328),(1778,70730204196259672953536647),(1779,10847144907794660253719),(1780,599227965676731286298041630834),(1781,1612398074985766950),(1782,8670956117324985655441),(1783,114363102445583),(1784,1040445877024596103),(1785,986393882181812288),(1786,1058466873409659027),(1787,30226429398163303676043270),(1788,1040445324047474769),(1789,1058466322915647623),(1790,963229180482502800010052812884),(1791,765690008891220007),(1792,35738154893343),(1793,747778050492341194612722188326),(1794,1080977173152145472),(1795,108202698242201285848326219),(1796,1080966170586767418),(1797,91277847448039477437923375),(1798,981890277923291184),(1799,792729753094307879),(1800,43435675926542),(1801,15052993575241854238749),(1802,12322906976431257542670),(1803,1085496718316142761),(1804,132505849626805),(1805,63225945612343),(1806,416),(1807,4027015218),(1808,25233760344),(1809,981902372550991895),(1810,347),(1811,26391433527310),(1812,13208332681419566997542),(1813,113262583201849),(1814,810742502201499705),(1815,15839486109),(1816,113259362050079),(1817,111829881506892948957519927),(1818,58827899101231),(1819,1085494517749522601),(1820,1414189110826254383),(1821,117570471157442691138142214),(1822,70126220951338424834007217),(1823,133055672557748),(1824,104580717310647218387673146),(1825,108203104088588605979025455),(1826,11437733490063571353655),(1827,113647882534899287434543160),(1828,113647882516860699668856888),(1829,134156526633141),(1830,846820508149126327687409426454),(1831,1080963428250927248),(1832,7600896314764337471503),(1833,70730204092622452745166912),(1834,133606770819253),(1835,1085496718316282025),(1836,113259898937422),(1837,1585380328733802588),(1838,106114483216529),(1839,1053939631262097546),(1840,869293696008462448),(1841,1099010266178789528),(1842,869295894763380881),(1843,71032730817082911062605962),(1844,132504104444049),(1845,4206366612195231072322),(1846,13577312604387119996975),(1847,353),(1848,62129319903288),(1849,981886983817895994),(1850,8855504605810728960144),(1851,8670987639219748421766),(1852,1080949682140225564),(1853,1080972771884908625),(1854,963872585039945786),(1855,111230030877649035384799279),(1856,1000289707918863523600560095266),(1857,59485062437019639940397353020015870024),(1858,8855473062466562695215),(1859,133053457834154),(1860,131955757547609),(1861,869290946692645017),(1862,8633913992243559088167),(1863,788217356233130129),(1864,8671005660219421368459),(1865,4243161012903637917718),(1866,62871558931738411075223692),(1867,282280555275775397087943393303),(1868,1012665177679282912195445588002),(1869,203417369329699),(1870,1630433364417265706),(1871,1089958531535257714),(1872,8929309628393403662510),(1873,8486466157489234174016),(1874,8892357580805170086086),(1875,3800385095994014294027),(1876,109412029908202684592807978),(1877,7342742365850772844723108072390698),(1878,1085481322938507406),(1879,7637740263871517638790),(1880,11437499275394888933414),(1881,968370137823649937),(1882,1080966725577523312),(1883,73147944907300122267885682),(1884,8560329705973257265287),(1885,12886147129),(1886,132503030800430),(1887,196820165517347),(1889,1080983771161509969),(1890,1022573837773095336522956595222),(1891,1080977170870444062),(1892,1630361895557537869),(1893,106114617417873),(1894,175932061524016),(1895,1035907082286850064),(1896,100954161428869262558674958),(1897,133603213418630),(1898,842269349062525062),(1899,11806758476523107786808),(1900,1080990361922691111),(1901,73144218169540243649544217),(1902,8855306451275885166736),(1903,132506923614408),(1904,129207046324394),(1905,72846451538350338552987792),(1906,73147133363151419219255410),(1907,71032730812568315580629148),(1908,226506979254320),(1909,193520154042445),(1910,1012654900665982928595003195398),(1911,8929093420972244148338),(1912,411078048925822023393198867443441444667426),(1913,29058392078),(1914,1089950282311655455),(1915,8928940290338106515570),(1917,8117436675131887034520),(1918,8929093428119875035250),(1919,8929160991461878939726),(1920,287),(1921,188568324718606),(1922,58827831918639),(1924,864774697177841687),(1927,8671005645373866885254),(1928,63228093358167),(1929,15827824379233628250182),(1930,1558308699096408138),(1931,8855274888140710928435),(1932,93469629595694),(1933,172630640910381),(1936,157233317142545),(1938,371),(1940,23624130640),(1942,369),(1943,508955691529543728),(1944,62126769504303),(1945,199018785882147),(1946,7018560560291902968519433935642646),(1947,1085497266461343889),(1948,190229135458395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37a2760c11115a9 0x253405581ab02d2 0x32c690893f1072 0x372451b8ac51792) (w 0x153c0b889589bd3 0x3be40ad88769df3 0x283c3524de99bd2 0x3c2e2a48a551e0f)) (q (w 0x37a64ba8d811bd1 0x37a4786ca051129 0x37a66c0885911ee 0x2ac626805301bd) (w 0x3c34029c6090356 0x216447b82d90936 0x31340c881b4989b 0x36c278ecd811bd2))) (q (q (w 0x360478e88951df2 0x2247604ef990ee 0x3be40d288951d83 0x313441c885911ee) (w 0x313646f8d811bd2 0x31347858d811b61 0x324e0888c92989b 0x38542a48bd112e5)) (q (w 0x24fc6d585310b0a 0x36c416c8dbe9b63 0x1e0c51b8c93112a 0x2564626893f1b92) (w 0x360442c88f711be 0x5c47864c4d9bd2 0x360442c88f7189a 0x324e5c98b4a989b)))) (q (q (q (w 0x2a1c1418285117a 0x12e245ecb8d00b2 0x1e2c47b829b1c16 0xe6449788c30006) (w 0x21644cc81b312de 0x6c04781230232 0x2fbc5a68a05150e 0x225446f88f700b2)) (q (w 0x12e64ac8c4d121a 0x12e441c808917dd 0x12e64ac88df112a 0x11dc0d280811179) (w 0x153c23d83b710ee 0x145c5c189c70842 0x28dc47b8967125e 0x145c50349999b92))) (q (q (w 0x2abc77e8d60940b 0x21642a781a910ee 0x23dc4cc81171706 0x25ba4cccdc9146e) (w 0x4ec0f789c71bf2 0xcf477e83391a42 0x67c08580ef072e 0x20e40d580ab187e)) (q (w 0x1cfc4cc8975140a 0x237c6e48059146e 0x2564626890d11ee 0x4ee27a893f0972) (w 0x8cc11a83eb159d 0x2b144058b7d1592 0x25bc2a786e516f6 0x1e340ab868b10ee))))) (q (q (q (q (w 0x2c5c3c480810162 0x24fc47b89670352 0x14947858ac48163 0x1c7c0008c0e9333) (w 0x12242468ac5099e 0x153c56480c71a12 0x6940d588771072 0x2c442c89671332)) (q (w 0x66e4879d129a 0x2b1426782f30e3d 0x3424244848d1e0a 0x21dc41c854f018e) (w 0x23dc4b381a50356 0x25ba058cdc90f3a 0xe6414d89f30d16 0x2a1c00082350162))) (q (q (w 0x25644a688f700b2 0x2c605b8b888003 0x237c25c813b0001 0x34ea000cc4d121a) (w 0x31c6848ac508fe 0x3bac3ce89670a9e 0x3c1a09dcdc9146e 0x38542a4897317ee)) (q (w 0x3adc2988dab16f6 0x37243c18457034a 0x3a40d588bc8973 0x342409d845b0a62) (w 0x21dc2a78ac9018e 0x23dc4b3892f0972 0x25346e4879d08ae 0x1b144fe89588277)))) (q (q (q (w 0x116e46f80011b92 0x153c22e8d4b1179 0x45c5768ac5138e 0x259c49788591a42) (w 0x37243ca845711ee 0x3bf41ce44b98276 0x12042988975187e 0x12e40d486db08ae)) (q (w 0x422d88950276 0x313448688df12b2 0x152452a8eee8003 0x4ec29288588277) (w 0x1e3209dcb7b138e 0x2e444ba445b82d6 0x115c09d84810a62 0x20e439788588277))) (q (q (w 0x4ee09d81ab0352 0x225425cc09b1349 0x399a09dc8df0276 0x22456a471f8bb2) (w 0x23dc76088de8e5f 0x2d8c05b845a9333 0x1c7c5ad85c502de 0x409d893f189a)) (q (w 0x270c26984ba88b7 0xc6908b9f0f16 0xcac0f68085162a 0x261c1418e0b05e6) (w 0x23dc49788c31db6 0x29d44868235027e 0x25cc3558a5b101a 0xd2c06281448657)))))) (q (q (q (q (q (w 0x2c546908117138e 0x31640686eb027e 0x21c042884106d9 0xa9414f80c50dca) (w 0x24bc70e8a490656 0x8d429988f712ce 0x225422d890d12e6 0x462688df1332)) (q (w 0x283c7258c9e818b 0x6ac1cc82cf05a6 0x126c16c80528657 0x4ec49f845b0656) (w 0x3c340628839027e 0x3441cc405391ee 0x2d6c2e28b63152a 0x1b6a062c1b30e3e))) (q (q (w 0x48c5a640d188f6 0x1e340b588950657 0x2c540688df1163e 0x4ec49f88f70b5a) (w 0x3b941cd40d18002 0x3444b789f30536 0x25cc02c8235150e 0x23dc46f81b3018a)) (q (w 0x4ec49f8c4d121a 0x31602988590002 0x6a40cf810b0675 0x21c04288951082) (w 0x8d437280810112 0x25cc51f82a5053e 0x7bc38f880d130e 0x259c497896f16b6)))) (q (q (q (w 0x313448688f711be 0x2164000813b127e 0x216062883900a6 0x21e0b5816f0f19) (w 0x145c58a40d18f12 0x164c31e8e3c853f 0x2f4435383951c32 0x38dc6c18c9f1dfa)) (q (w 0x271c2a4897508f6 0x28dc28b8b83140e 0x2142d68dc9162a 0x2164000813b127e) (w 0x6062883900a6 0x24841aa8f3111bd 0xfb46e240538002 0x2f9418c826109b6))) (q (q (w 0x10f40c1834d1386 0x230c73785830b0e 0x44908355125e 0x14e42c80530a4a) (w 0x271c2a5847f0ed9 0x28dc775851f158a 0xd441a640859b92 0x149429140c58546)) (q (w 0x307c35a413b86aa 0x11ec65e42a58686 0xdfc15288f686a3 0x3724362816710ee) (w 0x24bc79889910626 0x449089671186 0xd4446f42a591be 0x3c121a8c0011242))))) (q (q (q (q (w 0x83435a8b4d1c76 0xd4468a8973130e 0xc4c152890d06ea 0x23c0408f311322) (w 0x3bcc04d893f012a 0x230c155892f00b2 0x237c000892112ce 0x8341978a18854b)) (q (w 0x259c4b989871c72 0xd464868b4d11be 0x2a5c4bb848b1cd9 0x3a45238b370fa2) (w 0x102c2b9853d0a96 0x2d341a885ed08ea 0x37243ce890d06ea 0x387452486ab15b2))) (q (q (w 0x26441898ddd1dd2 0x25404780811e62 0x164779809b127e 0x259c46182ab125e) (w 0xd4646f80011242 0x1c640e8820d1bc1 0x2d34074853c88b7 0x102c22d86b90977)) (q (w 0x37243ce85ed08ea 0x2cd222dc6ab14b6 0x148e5a681190236 0xa0431b85f10a75) (w 0xe0410682130a9e 0x1e7422d897303a2 0x1aac52d8ad91b92 0x20479889910626)))) (q (q (q (w 0x26c49f8095011e 0xaac49780591de6 0x449089671186 0xd441b1875311be) (w 0x102407d82dc8427 0x134288815501be 0x13342a583b5158a 0x8843b6807900ea)) (q (w 0x18dc0d6848b0b9e 0xdfc13488771cda 0x25a44b3892f04ae 0x2b644c8862b00a6) (w 0xaac6ee8ee90d56 0x248446f8f31067a 0x1aec4ac82130002 0x148c5238095011e))) (q (q (w 0x20404d893f054a 0x237c49780591de6 0xfbc54b42139186 0x279c3a389c7099a) (w 0x148c59b821308f6 0x26c0478095127e 0x377402c8ee91de6 0x259c49788c30556)) (q (w 0x449088df12d2 0x37243ce84ba8427 0xa961a388f68443 0x24841a680011242) (w 0x3a744b942dd8002 0x6546a9864704f6 0x1aac57886c511be 0x372414d84750816))))))) (q (q (q (q (q (q (w 0xb7410989750936 0x84c0408ef28427 0x26c779421380b2 0x237c02c8213127e) (w 0xefc28b85008427 0x1e94794854685bb 0x6543c289890816 0x237c1098ef486a3)) (q (w 0xe066c18ee28427 0xfbe0008d291241 0x23da094c6190251 0x102600089210686) (w 0x230c35e85210ed9 0x10241898967125e 0xdd40ad890c8813 0x15342a788770812))) (q (q (w 0x20745bd89c709aa 0x248446f82a907de 0x11ec10988950002 0x225477b805287df) (w 0x31c43b44098426 0x11ec1f788390812 0x14c663808687df 0x21da043c213112a)) (q (w 0x5c40ae890d031a 0x20e41548213112a 0x24841f78959010e 0x2ad21f7c8df0002) (w 0x2ba4486445b82e2 0x25cc02c86c71bb6 0xa6c1548d531072 0xfbc109889500a6)))) (q (q (q (w 0x248446f899112ea 0x36e447b44bb8002 0x248425d8d288a47 0x145c59a44bb8002) (w 0x20e415489c71bbe 0x237c0008921010e 0x3440d0845a8be3 0x248404385f10a62)) (q (w 0x84c44a80530002 0x153c79c40878976 0x56c3c688771382 0x84c44a8b1f02d2) (w 0x37243ce895907de 0x1e2474f40d1810e 0x24840688ab50342 0x12ec109889500a6))) (q (q (w 0x376c55a40d18002 0x14c00089210812 0x14e25d8213112a 0x24fc2988dab1c29) (w 0x37243c1805312b2 0x25cc068808711be 0x25d42478cbc810f 0x14c41c80870702)) (q (w 0x237c000892107de 0x14e28b8bcc8003 0x33c45988b01196d 0x10fc4f740878492) (w 0xa5c6098c6881a3 0x7f416382748427 0xb44f841fd8bc6 0x924587402d8066))))) (q (q (q (q (w 0x2ec0ca88948067 0x191a13ac0010102 0x1a21c0cbd50f82 0x3cd21f7c1d9043a) (w 0x3212204c4b10236 0x44908c9d0596 0xa46115829088b7 0x330225dceed0a3d)) (q (w 0x183c350876d0ce6 0x18d459a860d0c22 0x230c6b585170a42 0x20344cf8967125e) (w 0x13542a48ddd0fae 0x147e4b789c716f6 0x147c14fc5ad053d 0x2c5228fc973138e))) (q (q (w 0x1f5c4b3892f14ce 0x148428b85ed1bba 0x271c5bd84d50a3e 0x147c09489748a3f) (w 0x17c655180008253 0x24841a38b050d31 0x286a2f8c5cf0be2 0x17e42d78437136e)) (q (w 0xd9450d46a18bee 0xa4c65981e5121a 0x19cc34c86a10456 0x377c1c582610d4a) (w 0x449788c3068e 0x1d5c4068a3f133e 0x15243558af11bba 0x1a841ca89208d43)))) (q (q (q (w 0x267c2f886450c1a 0x2dec26a8549101a 0x147c4ba812912e6 0x1f9435045f1938e) (w 0x77c2f88efd1242 0x152414f8b13166a 0x25cc0008b7b09aa 0x253428f89750252)) (q (w 0x271c29288590a2e 0x77e0d78e8a8253 0x4a414d8ddf1669 0x28d214fc9c70a2e) (w 0x248416589750d16 0x428b894d053e 0xa6c4e38ddd0fae 0x377c47b41298252))) (q (q (w 0x147e1f6814a853f 0xedc2e58ab912dd 0x2b4621847703ca 0x1204247893f1072) (w 0xba2f8c47b0002 0x30b449f428f851e 0xa3c14a84770456 0x17042cd896f0b6e)) (q (w 0x1aac5788001043a 0x19242e786470c1a 0x20343de85f112ea 0x3bfa10ec12908f6) (w 0x102c23d83b708b2 0x16dc2918b14851f 0xa4c11585f9051e 0x2bc44cf8001043a)))))) (q (q (q (q (q (w 0x25cc323860d0d56 0x25d432485cf1aa6 0x11ec40687bd0be2 0x87614f829b0252) (w 0xfac28e831913a5 0xe2c5f2869904c2 0x37743ab880d133e 0x17e421a82a5051f)) (q (w 0x79410582930456 0x18344b985cf043a 0x25d43238d530c92 0x259c49788c30be2) (w 0x2bc440687bd0002 0xa6c094847b0d56 0x14945f2421d853e 0x6419e8859053f))) (q (q (w 0x43128c9f072a 0x116c32485cf0c8e 0x4a423d821d1242 0x4a449f848112ea) (w 0x225433d88588033 0x89c04080a9073a 0x25d432480191a4a 0x449f85310902)) (q (w 0x116c23d8dc90d8a 0x4a410e892111ee 0x19242f889748033 0x2b414b84770b36) (w 0x11ec40687bd0002 0x64094821d08b6 0x192413a8d78854b 0x20e424789750002)))) (q (q (q (w 0x87422d8019054a 0x3724362812908f6 0x666bc86488003 0x3002094c3cf18b5) (w 0x188c2d3421d83fe 0x1a440c142758756 0xbc4256865c854b 0x1f343e78b370eca)) (q (w 0x84431786170eb6 0xfa402e801f04ca 0x2a1c6a3828718fa 0x2ca435589d500b2) (w 0x16340c384391c3a 0x116e1c38bea85e3 0x2a5a256c6870001 0x1f82291c54b0a9a))) (q (q (w 0x14c60ac8ba902ae 0x11522cdc6890001 0x377422ac7d70f4a 0x7f434581468b6f) (w 0x164c10a835f098a 0x1e044d28c8e83fb 0x2d3c68e83f5159a 0xd7c113864908f6)) (q (w 0x66464883250cfa 0xe5454d8689002a 0x856659836f0102 0xe5419e87630029) (w 0x35d410a8ce30ce6 0x2b5441e42158212 0x2043448199042a 0x33dc33f8c90842b))))) (q (q (q (q (w 0x8521fac21b06de 0x32cc1fa8297033a 0x8561cc83950212 0xfd6410808b11cd) (w 0xe540848a2d0429 0x30d433f8ce48b83 0xb2c16182bf19ee 0x150423b45c18b82)) (q (w 0x10b40ce8c7515ba 0x2d7c67880870a86 0x128a043c6a5030a 0x17240ba8473184e) (w 0xb846ea81cb051a 0x27d22e4cb5b0492 0x9241b880671a7e 0x185e2888d9e8be3))) (q (q (w 0x188e40c88cf1125 0x30ac0a885110c2e 0x2040ce8027036a 0x72c01681ff13e2) (w 0x2d6c2fe85c90be2 0xdc4628831f010e 0x183430f8249030a 0x170435186a519c6)) (q (w 0x32dc1c882c90536 0x9e16582c319ee 0x3244e38d691d11 0x32dc1c882c91856) (w 0xe461618cf70596 0xe442e4ca9b1639 0x9c587828b0512 0x9e16582c319ee)))) (q (q (q (w 0x35f21c8c6b7052d 0x350c0c28391033a 0x1a340fe83250d4a 0x3a1c1248a2d0732) (w 0xe462e08027072a 0x6d424f8e190645 0x319a191c0150332 0x6740b4829703fe)) (q (w 0xc9435281850646 0x28b4123839903fa 0xe547438249109a 0x1a341c885c1004e) (w 0x90446840278b82 0x20f2013c5c1004e 0x23420c2cb4d1542 0x39d46a041fd8af6))) (q (q (w 0x2852191c1d90d4e 0x309c33e852b0fb6 0x2afc0b883710d46 0xe640b6853904e6) (w 0x2a6c0d4815b14aa 0x328a1c8c1fd03ba 0x9cc2a486a30ce6 0xe5c1cc8a55067a)) (q (w 0x2a7c0ca449f802a 0x1ffc5aa89eb0a57 0x26cc34d8d7f139e 0x15ee65185170a92) (w 0x9bc35385491945 0x542bd82e706e2 0x127c0d98391004e 0x2d54295457b867a)))))))) (q (q (q (q (q (q (q (w 0x17046cd86228b83 0x2e0c28b87af13d6 0x3244306854905ce 0x19cc35186a5174a) (w 0x1140fe80150af6 0x127c0d98391004e 0x1d1429541fd867a 0x273c5bd452b9e02)) (q (w 0x9cc35385490a56 0x6cc0fe83951906 0x9c00a8391093e 0xb3c4dd832283fb) (w 0x7f401383951906 0x7740ec81fd06be 0xb3e61589c683fb 0xc8e5988e871db9))) (q (q (w 0xd7e1cc8e4f14ad 0x21fc44989bd111d 0x32443464391907a 0xe5c52b8325063a) (w 0x19fc1808c90893f 0x198c28386a48a57 0x198c346457b8d1a 0x6645a683908b83)) (q (w 0xe4600a8027008a 0x18042f8cc270d4d 0x11dc23c84450946 0x56c6d38371033a) (w 0x34740fe857b0356 0x15ee1c8849f004e 0x123c0f789450671 0x160a30bc1ab1a92)))) (q (q (q (w 0x1cfc3d2861713f2 0x14044e687970f1e 0x34742bd83b7044a 0x56c00a8027008a) (w 0x5c424f83910356 0x45c47a42258722 0x2dbc429457b90ae 0x2dbc4104617902a)) (q (w 0x3cb430b811711e2 0x9c02282250af6 0x127c1c881ab002a 0x34741c881ab059e) (w 0x15242c04225893e 0x1924331847b0d4a 0xe5466b82271b4e 0x1a342958cf705aa))) (q (q (w 0x39bc0fe80271536 0x23aa112cd1d044a 0x1a1c0008e9302e2 0x5468c815b10c6) (w 0x5046d342cf844a 0xb3c089887e8283 0x218a167c845002a 0x5c40ad88eb0bce)) (q (w 0x5468c82cf0332 0x14041db86ae859f 0xb9c19b873d0f2a 0x21321c8ce171b4e) (w 0x127e6d38ce30cc6 0x17fc2e683b70841 0x127c3438e870b52 0xcf410d82270722))))) (q (q (q (q (w 0x612113c2d3072a 0x6ac19286a50a92 0x1804580418599ee 0x141e2838802893f) (w 0x16f422385430ac9 0x62a24fc49f0d4e 0x3b143d2418b8356 0x345476389b30b0e)) (q (w 0x216c1a58e931112 0x33c06a818b107a 0x6c40a08185072a 0x89c67b852b0002) (w 0xb3c0d58d1d0332 0x7f400a8027044a 0xb6401c8394819f 0x6641138cf7019e))) (q (q (w 0x9c00a81ab1a3a 0x33e167822503fa 0x222442f866b0f25 0x2247814185907a) (w 0x44c42788150c26 0x6d40228167030a 0x33c1678027002a 0x1a92089c0011a3a)) (q (w 0x6163398ec51772 0x89e1a5818b9a1e 0x89c41d8e93109d 0x3474167801502b6) (w 0x5c429581130002 0xe42089c52b0226 0x178c1ca833d0436 0x540898cf705aa)))) (q (q (q (w 0x89416781fd004e 0x278471b41139a3a 0x2a6c2838da6844f 0x5c4658884e8723) (w 0x41c88bd10a92 0x45c1138cf70a56 0x5468e81130332 0xb3c11281fd004e)) (q (w 0x89e4e789c68227 0x27e45038d870b05 0x372451b83918b06 0x3474067822702b6) (w 0x5c40da41138226 0x44e067811302ce 0x36b40c8872f1055 0x33c0898027008a))) (q (q (w 0x26243d28582819f 0x6144d741138e8a 0xb3c00a81710332 0x15242958001067a) (w 0x295c68e83250d4a 0x22220c2c0cf072e 0x143475c42279e22 0x17ac0e480a3033e)) (q (w 0x87c0ad8169184e 0x17fc352803906be 0xc9403683991cbe 0xe5c52b88b9199a) (w 0x87c0898226843f 0x89400a8d1d030a 0x9c2958001059e 0x295c19286a50a92)))))) (q (q (q (q (q (w 0xa12067c0cf072e 0x127c30141138802 0x323408941858c32 0x8040bc8e190e76) (w 0x1e9c10c8cf705be 0xa6c022857f03ca 0xe5c0d481b3072a 0x33c01381fd145a)) (q (w 0x5e41ea8e188227 0x298c2738cf88403 0x18f42e6820114fe 0xdbc501831f08da) (w 0x14ac34681851b4e 0x15fc54d82d519ee 0xe5c08981a9072a 0x33c01381fd145a))) (q (q (w 0xf742518474830b 0x173430f8601132a 0x80634681411662 0x180450f83bb1125) (w 0x10ac69842198456 0x323410c8c510c16 0x2f425184771856 0x87e0228b5f0c3e)) (q (w 0x87c6d385c119c5 0x806100868707c2 0x11e46158c8d0431 0x3144076860114c6) (w 0x18a45af80bd03a6 0x29fc02282010756 0xb7c1118e4f0536 0x2a3c38e86a4817b)))) (q (q (q (w 0x2a6c34683d513c6 0x1a7c2a34201800e 0x18041008c9118aa 0xb7c1118e4f06de) (w 0x6a408980bd02f2 0x6142bf83950366 0x9c0fe8a2d072e 0x366435240bd819e)) (q (w 0xdc4598860b0cc6 0x393c0d4857f017a 0x6cc1ca8027030a 0x33c0fe8a2d072e) (w 0x338c3318140817b 0x9c0fe80bd1b4e 0x198c62f40bd830a 0x309c1da411381e6))) (q (q (w 0x369c3018543088e 0x1a9c35184ed0226 0x7f42bf8a9b017a 0x161205ec0cf004e) (w 0x3234631847b0f5e 0x127c752822b144e 0x15242768b0f1c9e 0x2a6c35386a31972)) (q (w 0xe5414d80450afe 0x28b41cb81a90366 0x506067802703fa 0x50430c85ff0645) (w 0x164c5ad85bb0b8a 0xe5c0d980bd0cda 0x33c01381fd145a 0x36f41078284804f))))) (q (q (q (q (w 0x296c37a8a3f03ce 0xac02840bd8dee 0xae287815114c6 0x2028c40b08f1) (w 0x91432440cf8cfe 0x520a0c5e1079e 0x360c6d341798d16 0x7f63268cb8830b)) (q (w 0x8061bc82ef06d1 0x3cda107c68b004d 0xa2c4c1421985b2 0x210fcc71084a) (w 0x363c46042258cbe 0x2632113cb0d1106 0xb3e0e081c3037e 0x241a16fc453123d))) (q (q (w 0x3692191c90b16da 0x521afcecf011a 0xcec4a28b23162e 0x208417a8c7f045a) (w 0xeee413882f1036 0x8ac1dd8cef1045 0x203451f830b18fa 0xe601c83968777)) (q (w 0x9fc01c88dd1045 0x9dc00080810776 0xeee04688210126 0x24ec1eec23511b9) (w 0x41cb83251a1a 0x9dc01c88fd11ce 0x2b1201ccc8d0776 0x14941ddcd0f0cd6)))) (q (q (q (w 0x23441088150803 0x114e200884a8857 0xe40d4842b11ce 0xa6c13b8c8d1c9e) (w 0x20f476384c88073 0x6cc66784530136 0xe601c82d90356 0x2180c3010001)) (q (w 0x19c4000442b8d02 0x127e2ca800088a7 0x2251c64d0d09 0x19342c944c9942a) (w 0x141e333800089cf 0x132a183c64d060d 0x19f400044cb8c9a 0x12fe25f80008a57))) (q (q (w 0x1c722a3c6630001 0x19345ad45658c9a 0x160632687408aff 0x2fa22c9c64d17d9) (w 0x339c00045958c9a 0x170632688088b53 0x22f1c64d1969 0x193464043338666)) (q (w 0x131632684c48bff 0x22d5c64d0b55 0x193459846179b76 0x18f63268ea08c47) (w 0x3a1a261c4c30001 0x306c000465f8c9a 0x199e3268c5e8cc7 0x40a168c2d10001))))))) (q (q (q (q (q (q (w 0x193460441038c9a 0x19c63268b488cdb 0x299233dc64d1519 0x1934373467d8c9a) (w 0x38632680e08cff 0x2340ced30001 0x337400046858f7e 0x1a263268e3e8d0f)) (q (w 0x22b0c5610001 0x193448c45f38be6 0x1a86326884c8d1b 0x21a10ac2150001) (w 0x207c00040878c9a 0x61632681848d6f 0xe2000ce550001 0x373441240398c9a))) (q (q (w 0x1b9e500890a8c9b 0x23d2375c0b51711 0xf6461946f78fb2 0x3aac48a471d800a) (w 0x2dac6ef872f9236 0x3774355875715e2 0x27c4115829b0e3a 0x1a2c05a8299052e)) (q (w 0x1d060b8859b00e2 0x203a3b1c41319e9 0x21a46a385530aa2 0x70c3b189391246) (w 0x2f8c3ad85f68aa3 0x20b42c682b9056a 0x9840e1855112a6 0x17dc207875a8aa7)))) (q (q (q (w 0x163415c82b50bf6 0x9844a98933105a 0x104440786988f03 0xe8c25586531272) (w 0x1e045be87630a76 0x1e746ee87f30aa6 0x1aac57889d51b92 0x2c1a2a9c2610386)) (q (w 0x383448887639bc6 0x139426547819dae 0x31ec288850f02a2 0x1e1619e8ebb1d1e) (w 0x1e0614a829b0f01 0x132c1d984e31b09 0x10f41f689268767 0x1e942c189c70aa2))) (q (q (w 0x27546e4879d1bba 0x2c9410886ab15e2 0xecc287851117ca 0x9842a98e8f06ba) (w 0x904397834d0306 0x7ec34587810456 0x1e746ee87f30eae 0xb9c3558af11b92)) (q (w 0x1c743c2833505d6 0x56c05a80370052 0x203451f80070272 0x1c43a081e502e2) (w 0x15ac2b8435d8b36 0x21cc49d854f0767 0x70c1ae895f12aa 0x1c38e8785066a))))) (q (q (q (q (w 0x79409c815b0026 0x1e943a08029006e 0x28fc6e4879d1bba 0x5c42cd8071101a) (w 0x27a406a82e486bb 0x1ab46758ab1182a 0x1d0401b81fb06ba 0x67c0b880050b32)) (q (w 0x143a06ac0b50272 0xc9435285e3057a 0x355c10a8cad072a 0x7ec05a8b170596) (w 0x35409c80370212 0x854350839483f7 0x3540fd8109162e 0x44c7314109816a))) (q (q (w 0x7ec084828906e2 0x42605a80d5162e 0x18e20fdcc2b16f5 0x1a9c30689f91e5a) (w 0xa6c61581fb0a92 0x1c7408482970426 0x6ac58b817102b6 0x2d409c819f01aa)) (q (w 0x166408980868213 0x1ab416583710b36 0x3540d581090492 0x21e05a8139033e) (w 0x5b476a81cb06e1 0x2f1a043c08702d2 0x2be00280af0496 0xd3206acd371221)))) (q (q (q (w 0x78469a410999e6 0x24e455b893a8227 0xd6c6d485f683c3 0x241a0fdc6ab15e2) (w 0x344a109c90913ae 0x8564478891158e 0x351a0becc4702f9 0x20458842bd8ba2)) (q (w 0x241c72188e085cb 0x122c53c435d9212 0x238c17a867c8997 0x154672188e289c7) (w 0x24722a9ce731589 0x23f22a8c91b0aa2 0x2d2a2b8c90b179a 0x19cc4e146ad85ea))) (q (q (w 0x178c2cd46638cc6 0x28dc1d945e38a1e 0xece0098dc90f3a 0x23cc55b868b11e1) (w 0x183458780330456 0x35c35286a70b02 0xf5c62584768067 0x2f3424788e71042)) (q (w 0x189c6d3471d88f6 0x296437b46278c3e 0x7741ca8da70536 0xc8430683250c4e) (w 0x1a9435386730b02 0xf2192c51111de 0x144447785271d76 0x1f5c339845a8c4f)))))) (q (q (q (q (q (w 0x26846ee89db1322 0x238c3138b5111ea 0x11434588f1064a 0xce28880d70066) (w 0x381a192c3ab075d 0x8c433b843b101e 0x2adc07585f50472 0x1ef444d88f11846)) (q (w 0x1aac578880d15e6 0x2a5c0b283a90f16 0x5962f688e511da 0x5921d7c6f311cd) (w 0x14444e384f50d16 0x2a541d7443b87c6 0xfdc21d88f314b2 0x14444e3847b11de))) (q (q (w 0x1834192887d11d6 0x153c2ab85550d4e 0x14444778ac50a92 0x218c09f803311c2) (w 0x1c742458164827f 0x11244798be1138e 0x23d4353860d0c3e 0x153c2aa88eb1686)) (q (w 0x37743d280d70b06 0x4fc42285270866 0x23bc27a803311c2 0x1a9a019c8630a22) (w 0x774251413f8c52 0x301c35284e9027e 0x18ac5e688e70cda 0x153c475854911de)))) (q (q (q (w 0x4fe019851110c6 0x1141658b870c91 0x17e42fa8daf1846 0x1834479840b1a9e) (w 0x594530859482cb 0xcc01386ab15e2 0x4fc47a8c1d0d4e 0x153c47585490066)) (q (w 0x14442c3847b10c6 0x10bc26f8592827f 0x17d41228c2282cb 0x100c20583f715ae) (w 0x5945e98595076a 0x23cc27386ab15e2 0x294c3538c1d0c1a 0x23ac2a4803311de))) (q (q (w 0x161c23d88630a9e 0x34a2019c8f50a22 0xd3c26586bd06fe 0x122c709862d06a6) (w 0x161c09f88e30066 0x1444472889b11da 0x1dc73788630aaa 0x1de36086128067)) (q (w 0x3c5209fc1670065 0x2cdc0ca816580ba 0x271c56283e50a46 0x1b1403b811b0242) (w 0x2294122cdc90f3a 0x546e487950807 0x1444472889b11da 0x362219c8eb10fe))))) (q (q (q (q (w 0x311c0c78c4b0292 0x281c473882100f2 0x15245a888f504d6 0x28dc4e38ac508f6) (w 0x23bc21985271b92 0x1a9203cc0330a22 0x63c2758107064e 0x239a06cc033188e)) (q (w 0x43459b809118b2 0x2a040098b4d032a 0x1d4472889b02be 0x1644f5852d01b2) (w 0x211428889c708f6 0xfb429140138066 0x1a9433986970026 0x23b44e38ddd0fe6))) (q (q (w 0x4fc475851111ca 0x4e2888ac50a92 0x160419381dd1b65 0x4c19280d70d4a) (w 0x21fc09f80790066 0xe5c19e803c8027 0x1e647180758a22 0xf2406cc68b0075)) (q (w 0x1af43b8876d09a2 0x23c41c683750d9e 0x23d44ed826b0c66 0x2384472889b11da) (w 0x1e546ee87a50eae 0x1444562843d1b92 0x1a441a9834f07da 0x1db474c838c820f)))) (q (q (q (w 0x210a086c48b0996 0x149a0a4c23106ea 0x229401d868b04ea 0x1db42ac83e50a66) (w 0x52437f86bd0f42 0x43447a871111e6 0xd3c1a986730cea 0x23b434e86971d76)) (q (w 0x5fc47788e51136 0x1fcc3ab88e10066 0x11ec1c28dc90f2a 0x14444da8ac5087a) (w 0x52643f8ddd0f4a 0x1db41ba8aad0699 0x19d433b82a50d22 0x2fec5138c22831f))) (q (q (w 0x1db44bd84d10b5a 0x23b436786bd0f8a 0x1fcc28888e51136 0xe32152c62b1bba) (w 0x41c15283750e72 0x63c4e1834f06a6 0x10f40a485cf07da 0x1e44da8ac508f6)) (q (w 0x23b46ee87570f4a 0x21fc28888e51136 0x4e06b801311c2 0x192a03cccc70629) (w 0x1a2c0cc40d78c1a 0xa967398b7a8293 0x112219c5171589 0x224542443b9952))))))))) (q (q (q (q (q (q (q (q (w 0x116e2cd80148893 0x15246ee87a51706 0x128e31288c70d4e 0xba26fc47b16f5) (w 0x1f1a017c1d90482 0x1aac5bd8ad90a92 0x13ae1658cd689d3 0xcd22acc087004d)) (q (w 0x21fa2c0c3371bce 0x322cac8eb17de 0xe4a006c35706b2 0x3a2c44642d585aa) (w 0x187e28b8e708c27 0x2932313cb9318fd 0x18a60ab81591752 0x246a336c57f1871))) (q (q (w 0x29dc0ca46f3895a 0x1aec35f80911786 0x46c090876d152e 0x2a4436d856b08fa) (w 0x14cc472889b11da 0x372451b859b002a 0x2e0c2688dd28def 0x166c00a8a910dee)) (q (w 0x23c46e48a370f2a 0x166c00a8cdf095a 0x1bfe28889e08def 0x1c7625484db17f5) (w 0x1c743cf83ed0779 0x239447688f11846 0x2b1421e803302fe 0x20343de8511138e)))) (q (q (q (w 0xf2625783c8877b 0x16b447388c5002a 0x1f0c4bd471d8a66 0x1c7239cc4db09a2) (w 0x1ce43cf8a970e66 0x29d421e868b002a 0x20344e386ff133e 0x16b42888a59158a)) (q (w 0x5fc47788e511da 0x1a5a38ec62b0066 0x1e7c09f84db020e 0x5fc47288ed11d6) (w 0x122c21e880d133e 0x6b403a88e30c5a 0x271c24788210a5a 0x23d456285490066))) (q (q (w 0x1ccc1e441078a22 0x23b400a81070a46 0x203453a8ac511ca 0x23d428889c70916) (w 0x23aa083c5ad0d16 0x545b387291c32 0x231c410868b154e 0x1c741f1848d07ca)) (q (w 0x20344e3810714ea 0xca083c51111ce 0xbe41b6413f82b6 0x1b8c0e881270462) (w 0xf9447985230ed6 0x1dc3948a590046 0x149c086801511ea 0x3aec1aa8353069e))))) (q (q (q (q (w 0x23bc472889b11da 0x29d42a6854b138e 0x1d5c70e8a49101a 0x4fc47081911bba) (w 0x238c4758511158a 0x270c1f6818e821b 0x23b4471810d17ca 0x15344e388e51136)) (q (w 0x1444562813f11c2 0x69403a410d91d6 0x2b142a48033021a 0x2964181410d8a22) (w 0x123c24188f511ce 0x6bc0d8852d1042 0x271c01988ef00ea 0x144456285490dfe))) (q (q (w 0xfb40c7880080eb 0x2f944e1821104c2 0x211475d8ecd1bb2 0x238c20180150a4e) (w 0x1d5c086887f00ea 0x37744e3854d14ea 0x14444758ac5101a 0x23bc472889b11da)) (q (w 0x1e7a03ac03302fe 0x3aec5928be507da 0xcc0bf88e511da 0x271c21e880d133e) (w 0x2fea086c511158a 0x308c3cf84db09a2 0x12344738107180e 0x4340d888210906)))) (q (q (q (w 0x239447685270026 0x14cc019817f11de 0x2b144e3843d00ea 0x301c1de410d8a22) (w 0x208424188e7020e 0x542968013035a 0x14cc01988ef021a 0x57428889c700ea)) (q (w 0x4a03ac0750066 0xc9401981ad00f2 0x2d4447a401380ea 0x271c0098821091e) (w 0x1d401985630a22 0xce2a48e5a8027 0x1d605a81ff0531 0x7fc0b68169038d))) (q (q (w 0x41e1248c5080f3 0x41c0e6817119d5 0x9244f880750176 0x2b0203ac07902da) (w 0x2a7478a87b10826 0x2d405d8e2502d2 0x382083c01502da 0xa5c14d81711bbe)) (q (w 0x1e40388075020e 0x346a070c027002a 0xf6c2e686410446 0x5a476a410d990e) (w 0xa6414b80e1021a 0x1e403a84e7020e 0x5bc5274075808a 0x145c316407982d6)))))) (q (q (q (q (q (w 0x132c5bd40e1868e 0x4361568448820f 0x49e28b86c109fd 0x1b6c00a413f910e) (w 0x12940858126831f 0x15943524127802a 0x88e2188478838f 0x341a093c50b024d)) (q (w 0x293c2c6880d05ea 0x3cc2181c7b10eee 0xc964498883161a 0x23ac431854f0195) (w 0x1b921dec8f51042 0x7bc4eb4403846a 0x112654087770f62 0x32b216ac35905a9))) (q (q (w 0x318a285ca9b1a02 0xd7e63e805906be 0x149a1daca9b0769 0x2a6c4f145279536) (w 0x158e54d8a688a5b 0x3a2b2ca9b14bd 0x2a6c004400f9536 0x190654d8bdc8013)) (q (w 0x2ec2360ca9b14b1 0x2a6c4e846e39536 0x1c7654d8a8e8dff 0x2d3a39cca9b1941) (w 0x2a6c6b747419536 0x1e1654d88068f03 0x80a3c6ca9b1aa9 0x2a6c52e42039536)))) (q (q (q (w 0x127654d849c8f27 0x14e23d0ca9b1ad9 0x2a6c4f345399536 0x1efe54d89dc8f4f) (w 0x313a24cca9b0931 0x2a6c6ca47c39536 0x1f6654d8a448f8f 0x193a01fca9b007d)) (q (w 0x2a6c66b464f9536 0x13ae54d84ea8fb7 0x2cea006ca9b0019 0x2a2c12a47e5822e) (w 0xb2c1cc47ff852a 0x160c46489ce9003 0x1aca401c5170b0e 0x1ace41e88870332))) (q (q (w 0x201e44389cf0db5 0x6bc6808d390c25 0x224c2db88188c27 0x16de14d82cb0592) (w 0x1a2c492851709f9 0xe8c1cf8dc90f2a 0x77c69c850a9013 0xa6c3ed41df8596)) (q (w 0x207e1a3838f0a17 0x3c941d183a516ed 0xb2c1c7890e904f 0x11ec2e786490536) (w 0x1e943f985870d3a 0x13f43cb878f0ebe 0x24941d1839f0a2e 0x1e3e41383a38b36))))) (q (q (q (q (w 0x15fc3c784ef11f5 0x16e21d1c8090746 0x13be46681ef0452 0x24a41d2839f0746) (w 0x2a8c48743a39012 0x13bc1d1833d068e 0x202449483a5073e 0x173c16286448747)) (q (w 0xe7c40687bd0b66 0x1aac57885f50c1a 0x24a41d1892b074a 0x243a162c3a11012) (w 0x183432282c50596 0x2bc42d985f50b9e 0xe7c40686ab0f7a 0xe8c49583a50742))) (q (q (w 0x24a427788091252 0xb161d2839f1012 0x1c721d0c49f0e3d 0x1ef45b643a39ace) (w 0x24b41d2839f101a 0xb164048929058a 0x23921cfc37706d1 0x2440ca42c5858a)) (q (w 0x17b41718186874b 0x1e3e24e864689df 0x16cc32e83b715dd 0x20264ce81948f2f) (w 0x1a7434d86770295 0x20ae23e8584904f 0x109423c85090ac5 0x5de5f081768a13)))) (q (q (q (w 0x2b043b78c6718a5 0x12f438e45638102 0xc1a417c3b5097b 0x150c35348399406) (w 0x216624d8c58909b 0x217e2a48d1f1589 0x23d20ecc1d90485 0x41a121c91f1bbe)) (q (w 0x1d442a78107858a 0x5243bc2b1056e 0xf5e1db83d70faa 0x99415582a30eb5) (w 0xa7418786bc8fab 0x2145a58183018a 0x31616283451a2e 0x2b144e3854f1d85))) (q (q (w 0x370c6b2818290fb 0x3cc244acddd0eae 0x1fba460c93d1c56 0x1c8c15588f10902) (w 0x2cda461c3851182 0x24e16280990126 0x8ac1b283711215 0x2b6c04982870133)) (q (w 0x377c17380e7061e 0x3b646b28339066a 0x230c4b188bf11ea 0x296c4068a3f1182) (w 0x230e1c288950d56 0x14ea04cc2e70131 0x1b9c0b8895713f2 0x23140d1819e918b))))))) (q (q (q (q (q (q (w 0x1b9400d8b3700ba 0x1f2c4b680ab0132 0x42c0738e1d1552 0x2b6c76c8d650672) (w 0x203451f807b061e 0x377c4b18385112a 0xb1445f88f504ee 0xc9452381948133)) (q (w 0x39c1878b470132 0x28fc362807b0672 0x20346e488951bbe 0x22fc4b182771db2) (w 0xb141c28d6511ea 0x23d429f817880f7 0x1ad204ccdc90d8a 0xce419a87dd061e))) (q (q (w 0xa8c04c827d011e 0x22546ef8a3f053a 0x23d445f8963101a 0xb1403d83851aca) (w 0x16cc1f3869680f7 0x129401540998bae 0x23162cd802687cf 0x22da466cba317a1)) (q (w 0x7160df81c51c52 0x148a28cc5190b0d 0x1b1423f83a50fba 0xb146e489c7158a) (w 0xcdc53e856c919f 0x237e3d380a091a3 0x52e14e83190295 0x60a472c2c9123d)))) (q (q (q (w 0x31fa477c91f0dce 0x2cdc35a81eb0692 0x2d340ca811f00b6 0x1b1451f837b06f2) (w 0x37244068e1f11ba 0x258c45f80e305ea 0x5cc485816b1126 0x23d44b6816110ea)) (q (w 0xcac4a54161858a 0x23d40b588930b36 0x1a2c4a5416182c2 0x224c47a8b4d0246) (w 0x2b120b0c16b02c2 0x16344b843799d12 0xd641ab896491ef 0x1bb6376818091f7))) (q (q (w 0x24360ab816113f1 0x17c11a848d159d 0x2df45bd880b158a 0x2ec0228ac90dca) (w 0x234c58b88370102 0x243e4b6845712c6 0x23d44858e1b0b35 0x255c48786e71296)) (q (w 0x5840038eb51216 0x1a2c0968157121a 0xde2487c8f51296 0xde6486890f09ea) (w 0x21d427a8e8910f9 0x181c13988fa90fb 0x102c4b883970732 0x1e74115830d160e))))) (q (q (q (q (w 0x252c2cd8dc911ba 0x242c4ab81a910fa 0x21d40b080071d6a 0x24f448688f502ae) (w 0x1bb4063427386f2 0x2b146ee88ef031a 0x2434139891f0dce 0x3ad40ab890b10ea)) (q (w 0x255c4b188bf000e 0x2372139c2c502c2 0x264c56243798456 0x9cc0b0815713f2) (w 0x1bb60f787e484e7 0x1f963d9898b0a7d 0x21f648582f511a1 0x24362098bbb1ae5))) (q (q (w 0xa117c2c5045d 0xb1435c4003858a 0x1aee16286ba8d73 0x1e7a487c2c514cd) (w 0xb143b2479f858a 0xea616283a88ecb 0x2a5a3b5c2c50ed5 0xb143b64919858a)) (q (w 0x1c0616287008edb 0x1ac2490c2c5166d 0xb1423046b1858a 0x248e1628c9a88c3) (w 0x31ca297c2c50a5d 0xb144074925858a 0x249e1628c64901f 0x1f72494c2c5148d)))) (q (q (q (w 0xb1442047dd858a 0x185616286149083 0x159a495c2c51c25 0xb147354567858a) (w 0x24be1628c02925b 0x26a21b5c2c506d5 0xb144df493f858a 0x12161628484929b)) (q (w 0x34f2203c2c5080d 0xb142654959858a 0x60616281808997 0x2121a0c2c50681) (w 0xb1445e4085858a 0xa3e162828e917b 0x148a178c2c505e1 0xb1425d4523858a))) (q (q (w 0x91616282448977 0xb1602c873f0671 0x259647a80451db2 0x1baa4b3c0b30f45) (w 0x36d403446eb810e 0x1d6043807492d3 0x2f1a4b7c2f91e09 0x1421388ad00da)) (q (w 0x386c47149738166 0x172c2c4497591f2 0x2cc4b98b39177a 0x130a059c427000a) (w 0x35c42bf84990ab6 0x1b421385d90c0e 0x12f43a0449980ce 0x144c184751672)))))) (q (q (q (q (q (w 0x208a25ec067084e 0x3c8454f883507ba 0x1146e486c5032a 0x16262cd8afc8987) (w 0x61c3bd860f0835 0x36bc47086bb1a26 0x226c61188f311ea 0x387445481230236)) (q (w 0x5403385648837 0x1b140ca801b0836 0x115c2c48dc9169a 0x2cc02280570a66) (w 0x106e0ba8499097a 0x1afc1e2801b0a05 0xa9c00a86b51082 0xc3c17982610f2a))) (q (q (w 0x37243728c7d0b36 0x7bc1ee87e91c6a 0x223c4408893046a 0x21fc44588791122) (w 0x126425e841b0a66 0x5d4059804500ae 0xf1625680b382de 0x2c38e852d038d)) (q (w 0x109c05988ad1306 0x39da005c3c500ce 0x2c0e6800b1bea 0x248448c40b397c2) (w 0xaa40468282838f 0x8a61148d46878b 0x62e1a581170315 0x106e1a384690d35)))) (q (q (q (w 0xc6a20bc4171861 0xd3c33c80f705da 0x1ac438086cf06e6 0x1e8a07bc1f50e16) (w 0x215c0d081591952 0x248444980e3021e 0x1b9c1b986b50fba 0xe1445f89631216)) (q (w 0x387c1968b4c83eb 0xc6e5aa80d885db 0x1cfc11c89d9127d 0x377402c88dd0eae) (w 0x25c445f89631bbe 0x109c1ba8182884f 0x109e485887d023e 0x15b2234c11111a1))) (q (q (w 0x2b9224cc1110d8a 0xea417e854d0ca6 0x3e436f86e10e5a 0x50c1f980e509ba) (w 0x15b2072c311028a 0x1a7407286e91312 0x11a424c87fd164e 0x1242072c5250222)) (q (w 0x24843c380830122 0x152c2a685230e02 0x2d42fe80cc81f3 0x3360ac8333039a) (w 0x2ca0a1c9210d69 0x3aba0a2cdfb084a 0xb3447242fd99da 0xfce65489368667))))) (q (q (q (q (w 0x2ada1a8c48106a1 0x144c206446985e2 0x12bc20487f10a2a 0x1e743ca86c51022) (w 0x183455b44099b92 0x12661df8e108923 0x12f642b866515d9 0x1eca26ecf1711e9)) (q (w 0x71a281c7bb144a 0x10d402e84ab0a42 0x15cc68485830b0a 0x1b143ce8a37032a) (w 0x79419a44358a9e 0x8ac1ca8293067a 0xbd439e874906da 0x20c466488468957))) (q (q (w 0x1db420c86ba8a27 0x202c29d801b096a 0x1e745f78b4d16fa 0x1b8c08945159b92) (w 0x118c21b8b7a8227 0x118e6e4878308fa 0x18e22b2c2d7008d 0x3b0c23245cb8c2a)) (q (w 0x1ac409544659da2 0x233c28e89188257 0x372436283a50fba 0xdd410582ba8bb3) (w 0x1ecc6ef8a1b06e6 0x19e63428a568bfb 0x166a14fc945053d 0x224a36fc34b0d5a)))) (q (q (q (w 0x2f9473885cf0df6 0x1b9e56880448dc3 0x1ad2374c2f51925 0x8cc32c89210b46) (w 0x31840e082f5045a 0x1cb635887708e17 0x15fa30ec61d1e6d 0x223a3a4cd5f1cae)) (q (w 0x1adc3068d23198a 0x1cd451d86588ef7 0x1ddc5c68a848f0f 0x33a23f8c0450d16) (w 0x3b400785bf06b2 0x2043c487f0801f 0x2cba2dfca2f00ce 0x2fc3e180091ac2))) (q (q (w 0x19c099800f0b7e 0x19e52a800f945e 0x11205fc29b12f1 0x72461c45bf842e) (w 0x373c02247c3839a 0x22b605680448fe3 0x2a02468c2cd0089 0x4dc0858a4f0dbe)) (q (w 0x5640d18ba902ae 0x210c13380728dbf 0x1aec119841500c2 0x21408a810f0da2) (w 0x172a030cdc908c6 0x2f241a0825b0a3a 0x28341418bcd0902 0x1f5c14d8e61050a)))))))) (q (q (q (q (q (q (w 0x15ac02c8a871bba 0x34e46df8dc9146e 0x5fc45e80610a62 0x6f43aa8a810182) (w 0x68c5d4815702b2 0x2a45608a4b008a 0x67c469815d0102 0x55c0ac8a4f0dbe)) (q (w 0xb12030c1a31752 0x42c09b81ef068a 0x1a2c022819f0eee 0x2ea45408eaf0156) (w 0x4dc0628a4a80e7 0x1d540cf815d0216 0x1ec2042c157037a 0xaac11a87a316e2))) (q (q (w 0x7240e68a850dca 0x20404240c58eee 0x55c5608a4f018a 0x1cc54080450d16) (w 0x55c0ac80610c52 0x383a039c1a31752 0x42c39f83390536 0x67c02c83451a2e)) (q (w 0x1cc75980a90a62 0x2a040e480610c52 0x68c5d4815702b2 0x1514218406182b6) (w 0x55c3d8407380de 0x1252042ccc702b2 0x3160028df107b6 0x30fc0068b5712c1)))) (q (q (q (w 0x31c4aa400d987a 0x5a40b687b0821f 0x6a40064115998e 0xf7c0928948801b) (w 0x1142068d03117a 0x3a3c49d80ed0102 0x38c09688d3033e 0x1294267800d0f62)) (q (w 0x37243ce830d1a12 0x257c45d810f07d6 0x24242888cc711e6 0x6a460c8955022a) (w 0x153c562808510e6 0x30644aa808510e6 0x30f42518960801b 0x25c4042c1a905aa))) (q (q (w 0x3441a89c7091e 0x3b6093819e81c7 0x43e34585171291 0x257c08ac521121d) (w 0x32c26a897112d6 0x43c0428971091e 0x377407187a50fae 0x8f2006c00d106a)) (q (w 0x1ae435a87190e6a 0x80402d837b0fba 0x47c08c88dd1c36 0x21617a856d032a) (w 0xd647238aaf12c1 0x22ca071c1af067a 0xd6407189610ce6 0x6bc69c8ae10732))))) (q (q (q (q (w 0x13143c9839481c7 0x7f4311826f145a 0x1141658970825b 0xa6c41a8f2108aa) (w 0xd5c61e83950366 0x21cc0428909025a 0x23cc4af88bb01c6 0x1cfc4f5800d1122)) (q (w 0x37743f980590d8e 0x3bac2ec40858d16 0x37743d280e3969a 0x216042859a825b) (w 0x23cc042832b1291 0x942006c00d1122 0x21646c83ef15a6 0x23ca133c34b0bc9))) (q (q (w 0x3600688550802 0x1fb433483111695 0x16bc2c742838ed6 0x15343a880eb18fe) (w 0x1da43b587b71256 0x25aa075c1d10d7a 0x19642d7810f821e 0x84407582eb1436)) (q (w 0x257c45d866b0d32 0x38745948ddd0fe6 0x147429080590e7e 0x98428b800d123a) (w 0x173c31988a0858b 0xc4623d829b0d32 0x286c32885b5021d 0x20343de80590e7e)))) (q (q (q (w 0x43e347800d123a 0xaec0f7868b12d5 0x43c105828f0912 0xc443478677020e) (w 0x60c13082c516f6 0x147448e8b6b1292 0x257c45d800d0a2e 0x43e6ee87f30eae)) (q (w 0x7e00e801f13ad 0x112120c2410089 0x173c53742c59446 0xd0623d8b3e8623) (w 0x1121a2c3751de1 0x15843a043579dae 0x6ec4c5874486b3 0x106c27f437b808a))) (q (q (w 0xfbe4cf8a3f14ea 0x15242a78efb1075 0x15dc1228f12881b 0x105611c8920848b) (w 0x148a0ddc1bb0089 0x1ca41f283c90e66 0x372456289c70f2a 0x2f0c35f89188793)) (q (w 0x76615f81d887cb 0x11fc6e983a5172d 0x27ac53a8a3d16ea 0x1aac56289c70242) (w 0xefc2378059101a 0x115667880448837 0x202c78a8bd70329 0x11be6e4879d0d8a)))))) (q (q (q (q (w 0x112e53a83ef0895 0x224a24ac29b0bc9 0x133e4418b0d0c5a 0x1aea27fc1231441) (w 0x202c242811b0242 0xba298c3c9169a 0x2f344b6402f8582 0x137433f42c19272)) (q (w 0x271a2a2ce1d1652 0x2bd411445778916 0x16be11581e5156e 0x103c23085d30ed9) (w 0x12042d984b30952 0xefc6e98e4d170a 0x37243ca8783038a 0x11862c6880d0f7a))) (q (q (w 0x1e74298816517dd 0x38745948e9b1b92 0x3874594868d095e 0x2a441d74165802a) (w 0x14c647f85708967 0x24b20c9c7450325 0x27344a345cb8a2e 0x23c4476892c8c53)) (q (w 0x19460678d0c8c67 0x239a335c2cd0f1d 0x62233fc1230dee 0x1b4658686bf8a2e) (w 0x23aa36fcd910b01 0x23b444d8863080e 0x15e62bc8b7a8e67 0x1e142e081db05b5)))) (w 0x186446387db1a1a 0x152478880d885b7 0x2e0c6190d4e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131957100290162),(1,1805962143481282566),(4,98967590600839),(5,14698537099),(6,15705055338),(7,35726917337484127618972396615225180215),(8,810742502202146832),(9,14563565622),(10,1753174),(11,3033037474736217297269997036726999103628779534),(12,8892267506061763010702),(15,517972787932028935),(19,14362878139),(21,4381532852081048213366829793575056),(22,1058448728514551943),(23,1085493966584275117),(25,1585388578694955152),(28,510089633534891659451424956431),(29,14362820694),(30,14764671032),(31,8523382166934332252302),(34,1425454),(35,1085494517749383337),(37,62870636635070971071570062),(39,5301854225),(40,113812742193227),(41,7584014415),(42,313095504809186272934324138565507451306119),(44,432),(48,118208171581585),(49,94568470151309),(50,111611974221965),(51,36558131080049234860222888253406183479),(52,8633913992795529773222),(53,119860794843279),(56,11745353782),(57,128657022091467),(58,8523238031402069811246),(59,517963990832963606),(60,986390583646928954),(61,8855369462080464085023),(66,4888640140846853588850128364896431),(67,118210050777247),(73,14351922699557398528015),(76,13873563895874768879689),(80,1058460275534078091),(83,1085481323139833991),(87,1058472368014614667),(88,65894390201300223350005895),(89,8670960626971927199878),(94,86743637538542289527496718),(95,91282533493061179515723790),(98,70730683825116388485349511),(99,6107562013),(100,1810512),(101,193521630543889),(102,22290576381346827573734106639101071592455291404402),(103,16443154546),(104,269902968788146322503121567778),(105,8117508742071639507089),(106,927847082529128465),(107,1085495067505197165),(108,15503671382),(112,62128245973047),(113,871540014160061324630161637407),(114,247615513059546832161640513561),(117,1247025065784764921687463596482370022770754152382856347098208820068386),(118,116009215451278),(123,312045580809456744458409470840781941983798249218195462),(124,152463117617017165790162741837097605390342),(127,1558304301049856079),(129,856725237389638850566653927454),(130,1085463728806281351),(131,279804675418565555525444313122),(132,10201079856),(134,4169428061659701960721),(135,8633594198733307183159),(137,132504574402717),(138,7464206540633027911432668973793360),(147,1728663),(148,1085494517682487497),(149,212942008510136900825406062598),(150,30226503153611101178183711),(151,7932964726946336424000),(154,118210385412143),(155,968361341193633816),(157,360323707471863825),(159,963857187179053078),(160,8892371099300700741833),(161,247603725516224686323537100806),(162,1058466873409667279),(163,72846304045474638944657577),(164,127004197453847),(165,19442231328228242143259605249863049250),(166,7969808679346279465096),(169,8043622682736775626895),(176,131956093378672),(178,65894352893430876057747487),(187,66499000662538279307149450),(188,1892438),(190,544759510605645776477924458634),(192,47189622319132747471766728703616499741),(193,4362567736),(194,8892384588657092575347),(195,58830449360938),(196,720952),(197,517962341498150937),(198,35738087718941),(199,1753168),(201,856740954015643720688438272031),(202,19193389070),(203,157232243326990),(204,117658348617751),(205,8080606254972510920768),(221,11806974655895244832814),(222,80273610948643),(226,1612415116274950179),(227,247613398103517339262421909510),(228,94018043199622),(229,98416089710726),(230,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(236,1058472369222705325),(239,1085473624813707417),(240,70730646877534465519370282),(241,194621209362531),(250,2676342622983798153822389905472581467275083782),(251,2069053383298060412922936460328966),(252,411078048925814595148352666896638757109794),(253,69521277926230652866912298),(254,15839166579),(256,1414193508872790045),(257,1085493968262267080),(258,69520872336584250657857686),(259,126455112851590),(263,15503728827),(265,70730646787462470421659686),(266,7342811701979354568379362254905374),(267,8633913992245169733770),(268,1085497266461483153),(270,8671010148973494280327),(271,71032730817082912069263535),(272,50032745373715),(273,70730204160229230425260170),(274,16443531378),(275,1080969474289565726),(276,517972787999858726),(279,264949393471234821048244518918),(285,10994520702001000833034),(286,10994736874783114616842),(287,10994736881380184383498),(288,102815948431406),(289,131954281152560),(290,34760307072611281124212767),(294,1085496717980688523),(295,102266259734699),(296,70730646913613845308473515),(297,1053937981860438154),(298,1053944578930204810),(302,932325396946477086),(305,14765465781),(307,1085464273125564441),(309,193521630511183),(312,515044717463179285298995609736),(313,131952066846832),(314,132506587889869),(321,2373324204182447391987775830417430),(327,2109618211271182845205703991558178),(328,792729752825872427),(335,5608458773932340879376),(338,981886983817789498),(349,2271877479334687806636249575604240),(350,13208386732862775025702),(352,1080990368231374936),(354,1058448728111824942),(359,247723820377620494),(360,7674777882601785966706),(362,1085473624411078809),(365,72846451641933129982386291),(366,1540287703248658454),(367,108207716328598165709701184),(368,1040445325121503367),(369,8634112159971199967296),(370,113812741693455),(374,270248417060904991),(376,19109863487005265641663488428377161762),(381,11289920813158069854226),(382,512560072930688757814973808778),(383,69520355904316878819106918),(384,102816485367922),(385,4746653355892999837050313785360439),(386,869296994677686418),(387,98968060182643),(388,1085469777194246313),(390,190221619118109),(392,911196413060111146336152584222),(394,87421711597622),(395,13873626945170107465812),(397,8523233462374520733727),(401,108207716328594867174817850),(402,1080969474288771102),(404,7637848359060278337670),(405,5838921759),(409,797233351043711040),(416,8892393541424011288632),(418,27586980878749665626088987342541916282733447168034),(422,4362534960),(424,8080619722334240235534),(427,11806758473767282212910),(428,1085482423054213234),(429,486447589735653418),(430,886435798775119739300476305455),(431,8486430094597690875946),(432,579425459774628592790428836040),(435,67133518563449852033142546417290903586),(437,2170465433734650055646644197908498),(444,94015962177591),(445,581888338956221946707763904543),(448,16175169712),(452,106113543675961),(456,12987588811659330846808),(462,1085473625417654417),(463,1414166021082071069),(464,71032915284523648158122098),(465,8670956118424497504398),(466,157235464626187),(468,1805998431794724936),(471,131955220480054),(472,72846414743955678869184710),(473,40805489613541234222686242),(474,14228750536),(476,47834058006550),(477,5906030617),(478,12987588811659330846774),(480,103375480398456633684475911),(482,11142189240628413808657),(483,12027664488512367419398),(484,34760380900121621943738446),(485,12027736550504451858438),(486,72846451569883784093753515),(490,8560329705973458714759),(491,8523328116583991533599),(494,517972784979566639),(495,534855084482648927517646463110),(498,56826809262115181792102282274938617926),(499,4381532844222440022505737640083539),(503,127243685661941274161635350),(504,34155438284886500071055374),(505,475421871493868427837397090368),(506,927820691699654671),(510,12765664867396090413107),(512,450585),(513,3948067134974747598862),(514,747788327911460538984306098190),(515,450409992798068765),(516,2332732150294538076734308196016134),(518,58336574470665354613579800),(522,117571983826490480880926726),(523,13355924648407215857675),(525,284757342565237719271223869471),(526,12175328513094859710474),(528,48384350666774),(529,1085496716370075823),(531,4868357717034080327372099071434783),(533,134704470073458),(534,995415378242396298),(535,8634067138824709456076),(537,753751),(538,8701438476402105200263173813452806),(541,720663361822449710),(544,87421308575798),(546,113813212414094),(548,579425457007256649777099096111),(549,8539434249679097091350955622326294),(550,995410430440046736),(551,7084387457061372747818),(552,435806883542358030672054009992),(553,1099002567986659442),(554,1058470170803527726),(557,933974),(560,38219726728870292548245607501775167567),(561,5302231054),(562,827016490425869025852934111246),(563,1504245711217672206),(564,2332742054721878693805620354924578),(565,508963388043747353),(566,129754922918058),(567,2332739575214543080373316411867142),(578,1837523629521952844),(584,1067416340786896938),(586,132497057185841),(588,463918595677175822),(590,132505379938449),(591,129208120270962),(592,15436791923),(593,1974445),(597,129362183934707522983125047),(598,1892466),(601,131955758317622),(603,12470404365078758055954),(604,5301985311),(605,2028461336663004930983957629059078),(606,846823530906807084781516021815),(607,120410819158130),(609,8633913991693937303583),(610,1080992565510373491),(611,15201202598601982222361),(612,842271545871089778),(613,279804675123404139547209375778),(615,1080969474289106974),(620,8892118861434395500689),(622,1080966172868739123),(623,1712220),(624,1099006964422500490),(625,70730646814484620961644603),(627,15705333875),(628,106115221037136),(629,132506923311279),(631,69520318695538267999698986),(632,16442949781),(638,1540279456911474758),(639,4243161012903638130719),(640,1540279456911376406),(641,517949695302524983),(642,1035924132972388494),(643,134705409581170),(644,1058466323385409678),(645,16175161393),(646,109411608748178),(649,6862873406341162418231),(650,2332742053814889271281804646826015),(652,193519885615129),(653,7895918115858609201182),(655,277330306866190676790396420130),(657,1747451637243011144),(659,119311441690777),(661,16443416690),(662,14832853192),(663,113643233369846693596069960),(664,1080981572139040826),(667,1558296054712647754),(668,106114953076896),(669,190221686366282),(670,190221619183690),(671,1288077325875011598),(672,71031734548770148672716938),(674,594281949503914164043687813232),(675,16443138162),(680,886435798775146760898240577583),(681,981886983817855034),(684,106115422871711),(688,14295474290),(689,7600770207383070752783),(690,1085494517749325969),(691,34760307072588737579048989),(692,463918595676954641),(693,23622967369),(694,19193389078),(695,1558308699163549783),(696,1080977172749549626),(697,1558296054712582175),(698,34760565381070958293868591),(699,7584022601),(700,1558296054712623119),(701,1080947480969535511),(703,15436898419),(704,767611684168065468537604784168),(705,23623073880),(706,23623073872),(707,23623041104),(708,126457729867890),(711,194620672491619),(712,194621209395299),(713,579422437386274564424498511987),(714,119857371070478),(715,15705358563),(716,1859799),(717,1761394),(722,124806650757288),(723,1085497268005109960),(724,14698586226),(725,14161436787),(727,72844274655902706757886055),(731,869292046606909470),(734,15839436981),(735,8633913987295756763182),(736,8892389116446512144475),(737,130307833077937),(740,72543186971193615299428494),(741,513472486840238167),(748,2028466289331406148382298843897879),(749,8892398117600668303566),(751,13282160193960348811304),(753,995414279334707350),(754,132502963028024),(755,6107627549),(756,8486466158589753491595),(757,131957033337000),(760,129757003456668),(761,986393881107906624),(766,435612939515515381987260215837213342318608),(767,15772000371),(772,936862535235395729),(777,7121231429258632699934),(778,4021867640762111950892),(779,837732206746263575),(781,1085496717980852429),(782,8892389103251701997713),(783,62129319895096),(785,102816418185331),(787,93698872183985379184402470),(788,12987588818260292927590),(790,62128313081912),(793,1035890594042019894),(798,8892389113697733558387),(800,1085497266998477000),(801,23623073817),(806,105562780409872),(807,132506923630792),(808,132506923212914),(815,102816753729651),(816,10201202742),(817,70730056599773140342210616),(818,8855473096552094556231),(819,134702188085363),(820,1675403390463148084),(821,1085497266796880017),(822,71032878386531350281797747),(823,117277610869221904951296017),(824,8855504637148823773299),(828,990898031632253042),(829,7505070978810781986970028349177906),(830,70730646814484620961644594),(831,8080601708486023438359),(832,102814874386546),(833,753689),(834,14765432946),(835,12483182681),(836,120959769411699),(838,1666451723256750181),(848,1080992565845917811),(853,424),(854,517946396499173398),(855,1053969871657287846),(856,1769933346462318598),(857,64683361205120324451565598),(858,14315123789751604543522),(859,15839174770),(860,1823976541990764550),(861,1841990940500246534),(862,15089887040847405711394),(863,712760),(864,132506923507916),(865,481918149437308975),(866,3514655),(867,3547451),(868,1085497268072161425),(869,129206173704365),(870,465522895143708307142464802077541291606022),(871,14499591230488700059682),(872,105563720179742),(874,968370137890807943),(875,3318031),(877,712784),(878,5839118353),(879,421967084667289578646179748031015021772834),(880,512565512764768045534858903582),(881,14832697501),(882,463901001343385614),(883,869295893890867246),(884,7121163851618144673814),(885,8043748796171866595463),(886,11437445244293988343833),(887,3514653),(888,508963938403483665),(889,105560767512640),(891,8080187358076637274135),(892,932341891634380959),(893,1085495067438227601),(894,14647165183078376472610),(895,121510599188622),(896,1769969634775760968),(897,1441187618846122009),(898,117581244339748101895807014),(899,5906227217),(900,3186983),(901,4125794401421121043079227024865435404541706246),(903,3350823),(904,134156593750236),(905,11031603344631304355874),(906,262473513392659557448776220682),(907,111838699712602522761609266),(909,3350827),(910,120410617757896),(911,8670987648569691291822),(912,58830046847055),(913,62126769496111),(914,63228026216477),(915,702624769896013878),(916,12618090910408166268998),(917,2211045120312310265058777574506530),(918,1472695771055865862),(919,7342801794834034060705374474338346),(921,119857236852767),(922,1396146124410445865),(923,132506990739537),(924,869293696008708231),(925,1085481323139809415),(927,3547447),(928,132505379938511),(929,111230030877634737438457904),(930,157236001693727),(931,62129386946608),(932,596758130448736629617025425523),(933,96218677321870),(936,247606446115881701997610811420),(938,80273610948709),(941,33853944681719847509622818),(942,83572548034614),(943,3547457),(944,3219787),(945,856720400726904492196532707392),(946,1787984033285242952),(947,936862535235256395),(949,1824012830304206920),(950,1837523629186318408),(951,711649014735487006),(954,5903674258397220945966),(955,1035908187906162790),(956,2211005499581924213504224828604426),(957,111227853837531987801669662),(958,34155954825249611701420046),(959,87971601760395),(960,869293696008708238),(961,3514703),(963,33800682136693030283989992985841264343405891518498),(964,932333094467477639),(966,98967590625448),(968,515045625596326953935000232018),(970,3514711),(971,61484056442545548688442607980019204146),(972,3383643),(973,409872651033763854),(974,3514715),(975,30226576990133590396829724),(976,810744151738220686),(977,1080944184179867760),(979,116562259992721),(981,3394610777814605455402),(982,8043483057952845250653),(984,1053922586415644778),(985,175926223011895),(988,1053944579131490446),(989,1414193508939948087),(990,3449191),(991,1085496717511106767),(992,15839404232),(993,8670951612621752713350),(995,132505379864733),(996,238047421784081),(997,1080959577744744504),(1002,32946032782360415232712738),(1004,1085466478256726191),(1005,16175161520),(1006,14351814606019314769930),(1007,1657386792527913033),(1008,684627416971264024),(1009,120958292951208),(1010,3210026235790281138190),(1011,1630361895221936170),(1012,3959832618),(1015,62129319837744),(1016,1085460979356147758),(1018,1080969473349263407),(1019,157235464626193),(1020,1035914782559625239),(1021,47832447205401),(1023,579414275919335899682846130314),(1024,132504104591520),(1025,12987566260675039387678),(1026,1441187618846343197),(1027,1080981568917471262),(1028,292764765326139406),(1029,745549),(1030,420),(1031,31738103172507353634668578),(1032,4243215057748501389391),(1033,1080966725443305584),(1038,35737886384145),(1039,1441284387680821303),(1043,62476048556324865623854287324098953250),(1045,193520221151309),(1047,986406529585987784),(1048,102264782659642),(1052,120958292738163),(1056,247605841542286926641138581510),(1057,4027015210),(1062,15839486155),(1068,1085485721588998279),(1071,121506639314974),(1072,103371643763920228542201935),(1083,18777373906752778862311267744736485410),(1085,8486488679886492393677),(1086,594267438150850183109682651158),(1094,810742502202261534),(1098,1080969468047753263),(1099,134703127896224),(1100,113813011087441),(1102,66499000662541577908961344),(1106,103371201069098900751310918),(1108,3416427),(1109,105565598990393),(1110,113809185431598),(1112,936862535503962271),(1114,1085485721589465289),(1116,15839207605),(1120,8855365002462174388271),(1121,1080990368231071791),(1122,12953542770),(1123,16174653555),(1124,16175161437),(1125,8892195431967533416464),(1126,1085496717980942542),(1127,247615514166455059375844483095),(1128,132503030603822),(1129,932351236409311377),(1130,1062978718568669323),(1131,869290946491195534),(1133,102815948423283),(1134,63225878470698),(1135,1058462474557333643),(1140,11142342363015744405542),(1143,8855301948774091194424),(1147,8855491060922825105507),(1149,8855306451825036828784),(1151,117660227149882),(1154,837768498281513018),(1158,901329760518984575620118863948),(1159,7464206540633027911432668638216264),(1164,1747451636638908488),(1168,1751918947952836614),(1169,17531121683048928624328710),(1170,255045873156951779398740230154),(1171,411077715827796721407849408258558233034758),(1172,14942074387581001416719),(1173,1837523629790265373),(1174,513472486840238168),(1175,277331515976455218006417620998),(1183,16616668450029234759063359579400257542),(1185,113813010571345),(1186,684626312023171088),(1187,1585393527033741392),(1190,247611886540355916106073128991),(1192,13651108586233153658962),(1196,193132550029904561722414415878),(1198,1035926881885814886),(1202,8855473078959908257814),(1203,72543186917134474973069424),(1204,8633913992795529773191),(1207,517972784979501075),(1210,864793390754562108),(1213,113652309221987349571502152),(1214,196819561537571),(1215,968387730009694353),(1216,113813010628689),(1218,11142342353119804121105),(1223,126454038577241),(1224,62126769537071),(1225,131951596798041),(1227,1058459725644046478),(1229,2941215),(1231,3449209),(1232,4169428079802851983407),(1233,1000285777286429109445917474850),(1234,253966),(1235,414379548592275504),(1237,1080969475833340048),(1238,1058470171138973835),(1240,58031649444304682494451726),(1244,2892063),(1248,114363102478471),(1249,7785349176),(1250,131955221004380),(1251,720976),(1252,106114684551225),(1253,3383611),(1254,1080990364070625361),(1255,1080950781651853342),(1258,3481959),(1259,517972787932479526),(1263,1058466873409683663),(1264,1712216),(1266,517972787932512298),(1269,3547423),(1270,8634112156672665083962),(1272,1058448728514674830),(1273,11142297321521979711530),(1275,1441214007528063023),(1276,1080983767806247005),(1277,50583642497055),(1279,1734183115005848895502),(1283,193521630511121),(1284,12987489730268841107536),(1285,932356186829086879),(1286,11142315338119512449038),(1288,65289410679054060817121415),(1289,1855545174252855344),(1291,8043712770668483002454),(1293,1396151622304153638),(1294,132506923434153),(1296,4243161012903637934102),(1299,132506923630800),(1300,7490080713748104462364),(1301,132506923581642),(1302,869297544836251801),(1303,968361891486441614),(1304,963850593868234838),(1305,869296444452053046),(1307,3514721),(1308,2892097),(1310,3481935),(1311,3449143),(1312,7600923335263932358715),(1313,14942268070955837972498),(1319,837749804301860922),(1320,837756952402509882),(1325,3481903),(1333,3383607),(1334,26296534905579585715617823),(1336,23878351220449002249248790),(1337,8855148803294063091727),(1338,3449175),(1339,2810143),(1341,32040297801453765893636102),(1344,80273610948662),(1345,70730646913613844503167147),(1346,463901001410535438),(1347,3547439),(1348,1441187618577834001),(1349,106114617548960),(1352,14362026038),(1353,916146359274931756155043266610),(1354,1058466322915647686),(1356,648548036309671951),(1358,102815008604250),(1359,783705503623798799),(1361,132504104665263),(1362,124807925784691),(1363,1085494517682217105),(1364,3416411),(1365,968388282987126926),(1367,132504104575136),(1368,1062978719843836079),(1369,8486340029205837258813),(1371,517973337956999210),(1372,1612350795918393382),(1373,108207716004290062392279070),(1374,2398328957551734079502),(1376,927821796849270862),(1377,1085481323140030609),(1378,753752),(1379,8633787858466026315806),(1381,1612345298024587305),(1386,2080555022),(1387,132505715417264),(1388,3481969),(1391,134702590853272),(1392,106115221397657),(1393,1085481872358973600),(1395,1040445877024571527),(1397,13429720619805338624043),(1398,1540278906014588953),(1400,3481963),(1401,3449203),(1402,132502963200105),(1403,1639371844329545772),(1404,932341340871843987),(1405,70730204160208885702017159),(1406,126458200187019),(1407,932341891634348167),(1408,7490220366573608378526),(1409,1035947767102824487),(1410,1802357),(1411,1558304301117038671),(1412,3039543),(1413,968387732895285383),(1414,105563719933982),(1416,113812742193233),(1419,968380033428299918),(1420,3288653839),(1421,1657386792527921231),(1423,13960339595),(1424,1540347076943732806),(1428,3416435),(1429,1035941726299480203),(1430,1860050425496748082),(1433,1053947873034969143),(1434,7651115062),(1436,8486466158039661658246),(1438,114363102060679),(1439,8892393607395178717240),(1440,129207784562893),(1441,16175030477),(1442,3154370577),(1443,122105197422654854925770786),(1445,30790016974870),(1446,253974),(1448,16175038669),(1449,247605539200129040543652315146),(1452,13208332681418425950255),(1454,932333094467453063),(1455,15772434571),(1456,129207784259693),(1457,1058466322848465038),(1458,8892393606303452627088),(1459,98967590600758),(1460,11437373169657520209951),(1461,1441280536504778800),(1462,1612350795918622790),(1463,1657386792191909905),(1464,132506923581610),(1465,157236269932558),(1466,1504253408134668358),(1468,15838650461),(1469,753744),(1471,8080642292017880490119),(1472,50033685315613),(1473,23623073879),(1475,1049465718582927530),(1477,175926222856209),(1478,12953321521),(1479,132506721845329),(1480,132504104468625),(1481,12953321529),(1482,86865781162014),(1483,2332724718724998253256490438705158),(1484,23623032912),(1485,14765695187),(1486,1040428282691068039),(1487,1540278906819895321),(1488,96768432947246),(1491,65289927264466360981422215),(1492,968361891486376071),(1493,8892380109248801398926),(1494,936862532685258887),(1495,87971601694743),(1497,106115221397649),(1498,4219216619733198971018831429992583),(1499,4169432583403486060591),(1502,932356186829086859),(1503,1933405),(1504,1441187618577784849),(1506,481935743771099215),(1507,1035924132972314758),(1508,193521630543951),(1509,132506990485703),(1510,7584022607),(1511,247606446115877198397983440924),(1512,16175161564),(1515,262466865186225991416331493382),(1516,123616834470152191827386402),(1517,8634067138824441004115),(1519,1085495067505336465),(1520,120960977551507),(1521,1630361895557636173),(1522,6980042808),(1523,869297543158374545),(1527,6107160590),(1528,13651113095329265180691),(1529,1666452816124461106),(1530,963872578529910807),(1531,15772385453),(1532,247606446115881703097323814922),(1533,63779392733266),(1534,893021),(1535,1171487),(1538,13097638680886774136866),(1541,8670987639222433071242),(1542,932341341542989959),(1543,262473514573395310948597170186),(1544,1058470171944280203),(1545,1085463728604979342),(1546,936862535235526815),(1547,111230030877649032968880176),(1552,8634058125027579117706),(1553,1053968764360220726),(1554,247614002861602096447494873094),(1555,121510666248348),(1556,106115221364881),(1557,131955220938833),(1559,1040445326933483655),(1563,102815008604214),(1564,8670987648019868237962),(1565,106114214731921),(1566,106115020095641),(1567,106114483224721),(1568,15502876726),(1569,932341891634348177),(1570,13356040359),(1572,128108541042822),(1576,12550750355),(1579,96218677100583),(1582,1630433368712503394),(1584,29922832695026112912244742),(1587,788210208669253766),(1589,932341891634372743),(1590,1441187618846277661),(1591,69518621698681120282239015),(1592,1058470171944542378),(1595,13651113095330943262802),(1596,8855274904080005603375),(1597,981897978934591576),(1598,26391433527334),(1599,11437499272096421175334),(1603,1040445877024710791),(1604,1053963823470960778),(1605,1067481769178652810),(1606,927828394320977935),(1610,103371644007153091394330706),(1611,1085496717980590253),(1612,7600923336362504347663),(1618,106114617442449),(1619,788217906391597191),(1620,788217906391621767),(1621,842269899086864518),(1623,238050106335263),(1624,517964540790112343),(1625,102816149790890),(1627,8855306452925152616608),(1629,864790096045736000),(1630,62127776210991),(1631,864793943463739456),(1633,1630431714076123171),(1634,1657386792527913008),(1635,87421443252359),(1637,129207784399021),(1639,927828388281180175),(1640,85772108242972),(1641,119856968712281),(1642,837755298839748666),(1644,8486335536606225973407),(1645,100953939941839588544659470),(1648,70730646931628243079741599),(1649,134156526633132),(1653,71032730812578761746538634),(1661,96768768532615),(1662,8892141388779454971934),(1663,13577312604388663500847),(1664,869290946961055897),(1665,65289410719586457463455889),(1666,12064621012759039246370),(1668,190221619183645),(1669,321),(1670,16376537323),(1671,63777580441625),(1672,199018853261347),(1673,13355929156955920621615),(1674,1058466322915647630),(1678,14362542169),(1679,86871619870750),(1681,127004197142558),(1682,128104850071694),(1683,8634058125027780444298),(1684,4362567728),(1685,1657386791521091632),(1686,1085473625149415478),(1687,131955220422710),(1689,12618469225971206258775),(1691,6174662673),(1692,106115020071065),(1697,15705284811),(1698,129755325571232),(1699,13208386729564038815782),(1700,7121168379410651947062),(1702,1288072927291629590),(1704,108202698242195238399959087),(1705,132506923434160),(1708,4746653365566915461945481910894726),(1709,508955691529543697),(1710,936862535235526801),(1711,8892389113697733558444),(1712,106115221414045),(1713,1085481323139948679),(1714,131954281152569),(1715,1058466322848489614),(1722,129205167063215),(1723,981871590655582346),(1725,1558304301049831453),(1727,16175038637),(1732,8043694749677467713692),(1733,1693417239149862968),(1734,1085463728873414798),(1737,12618090910408098652182),(1739,118208104022046),(1741,8855148803289835233310),(1742,986391134543929514),(1743,48383880585230),(1744,11437499272096421175318),(1745,1012665177679282908346349535261),(1746,1035941169227751463),(1747,1053945129088696492),(1751,1053944571010342955),(1755,1630433370859986986),(1756,1693410640334954551),(1759,106114684543121),(1760,8855364983772758269967),(1761,1441214007528095791),(1763,968367938397724810),(1764,428),(1765,2914801762269296582678),(1766,79169199742992),(1768,1085496716772778129),(1769,12618036865563303231567),(1770,7637758287067730985106),(1771,1441231049958326319),(1774,413),(1775,4362526768),(1776,747805852612901954708832616486),(1777,981890282352779328),(1778,70730204196259672953536647),(1781,1612398074985766950),(1782,8670956117324985655441),(1783,114363102445583),(1784,1040445877024596103),(1785,986393882181812288),(1786,1058466873409659027),(1787,30226429398163303676043270),(1790,963229180482502800010052812884),(1791,765690008891220007),(1792,35738154893343),(1793,747778050492341194612722188326),(1794,1080977173152145472),(1796,1080966170586767418),(1797,91277847448039477437923375),(1802,12322906976431257542670),(1804,132505849626805),(1805,63225945612343),(1806,416),(1808,25233760344),(1809,981902372550991895),(1810,347),(1811,26391433527310),(1813,113262583201849),(1814,810742502201499705),(1815,15839486109),(1816,113259362050079),(1817,111829881506892948957519927),(1818,58827899101231),(1819,1085494517749522601),(1820,1414189110826254383),(1824,104580717310647218387673146),(1825,108203104088588605979025455),(1826,11437733490063571353655),(1828,113647882516860699668856888),(1829,134156526633141),(1832,7600896314764337471503),(1833,70730204092622452745166912),(1835,1085496718316282025),(1836,113259898937422),(1837,1585380328733802588),(1838,106114483216529),(1842,869295894763380881),(1844,132504104444049),(1848,62129319903288),(1849,981886983817895994),(1852,1080949682140225564),(1853,1080972771884908625),(1854,963872585039945786),(1855,111230030877649035384799279),(1856,1000289707918863523600560095266),(1857,59485062437019639940397353020015870024),(1858,8855473062466562695215),(1860,131955757547609),(1861,869290946692645017),(1862,8633913992243559088167),(1863,788217356233130129),(1864,8671005660219421368459),(1866,62871558931738411075223692),(1867,282280555275775397087943393303),(1868,1012665177679282912195445588002),(1869,203417369329699),(1873,8486466157489234174016),(1875,3800385095994014294027),(1876,109412029908202684592807978),(1878,1085481322938507406),(1879,7637740263871517638790),(1880,11437499275394888933414),(1881,968370137823649937),(1882,1080966725577523312),(1885,12886147129),(1886,132503030800430),(1887,196820165517347),(1891,1080977170870444062),(1892,1630361895557537869),(1893,106114617417873),(1894,175932061524016),(1898,842269349062525062),(1900,1080990361922691111),(1903,132506923614408),(1904,129207046324394),(1907,71032730812568315580629148),(1908,226506979254320),(1909,193520154042445),(1913,29058392078),(1917,8117436675131887034520),(1922,58827831918639),(1924,864774697177841687),(1927,8671005645373866885254),(1928,63228093358167),(1930,1558308699096408138),(1932,93469629595694),(1933,172630640910381),(1936,157233317142545),(1943,508955691529543728),(1944,62126769504303),(1945,199018785882147),(1947,1085497266461343889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240c470856b0bb1 0x1da66e48a371dd6 0x1f342ce890d12bd 0x17040c980d88f0b) (w 0x1b1470e8aa908ae 0x1a2c71145c19b92 0x245447583470d5a 0x170625685c11202)) (q (w 0x246420982211241 0x1b141d288ed11e6 0x1f743c246ad9b92 0x152c2b586ad025a) (w 0x330c51b8eeb0af2 0x65404b8b4d074a 0xea2bccdc90d8a 0x1e3e09187858b36))) (q (q (w 0x53c02080f10279 0x1a2c0b240f182aa 0x5562e0813d8b5a 0xdd41058239127d) (w 0x377c46e8c7f023e 0x239c7158b4d0a06 0x24d445388fd1276 0x140e02c873f1222)) (q (w 0x11ec53a8d3308e1 0x1e6c6cf86f50816 0xfba2e0c4af16e6 0x207c091875911fe) (w 0x1d6601d88f911c2 0x268a3c8c79108ed 0x1ae43378b8b06ea 0x20c3af866f9242)))) (q (q (q (w 0x126c5cc88210f5e 0x1704040879108f6 0x23b444d811b0242 0x12bc28b84ff1442) (w 0xbec494873089ff 0x35fc342890485f7 0x11e16380468b83 0x209a0aac1550959)) (q (w 0x145c6dc8b9907da 0xe3c1ba8347115e 0x28dc3ab87f30f66 0xec5b4873d14d6) (w 0xd1c31585ad0d16 0x240447582f5122a 0x1ad20aac4ad02aa 0x148446747318fba))) (q (q (w 0x359443e812d825a 0x55447a88bf12c6 0x1e4636d80d88e7b 0x1cf639e87938902) (w 0x239c3cdc0e101b1 0x55439e87cd927a 0x255c3cd88ea8e7b 0x1cf60aa873d0f37)) (q (w 0x209e15c848f1425 0x36243ec68b11fd 0x22ac31648a18a2e 0x4f622b813c9167) (w 0x21f4459473d8e7a 0x55439e879a917b 0x2d3409688e282ab 0x245448b88a31222))))) (q (q (q (q (w 0x1cf409e89148e7b 0x4b45a6413d82aa 0x7442a5876a825b 0x4f609e84ac82ab) (w 0x242a39eca910c59 0x48c06c479b917a 0x1db474c836a917b 0x202c2a5848b0236)) (q (w 0x23cc4fd86db169a 0xd3c1a988ed1136 0x2e44b348cf868e 0x23962968bd091b3) (w 0x38ac32688c91a6d 0x2d9414d8937869a 0x258609e8b430c32 0x8f611e86b90e31))) (q (q (w 0x1c341b38b090b01 0x186436488e486cf 0x1c364b0813d0d93 0xcdc1b380e91485) (w 0x1a3c075830f0cb6 0xac415b86151636 0x14743eb873f1652 0x1b6c6ef81830a42)) (q (w 0x377402c8e1d16f6 0x227c48187231166 0x16b445588e10902 0x23f42f6813d0a66) (w 0xc6a1b3c70d1216 0xc6e26e88f51aca 0x1dc446e889b0d9d 0x24404b83cb0e2a)))) (q (q (q (w 0xdcc3cf846316ea 0x167c34a8183100a 0xac415b86151636 0x3cbc3ab87d70f06) (w 0x372436d85210a3a 0x2f3465e8b7b1bba 0x14cc2d6831b0902 0xd9c386813d0bda)) (q (w 0x3a433a8bf08637 0x1af4490876d169a 0x23c1ba8b290d6a 0xd4c243848b012a) (w 0x26944c88e1d069e 0x1f321b3cf31197a 0x1b7a18dc70d0636 0xf2e1ba8373056e))) (q (q (w 0x24fa18dc31b0959 0xac415b8091012e 0x512386c94d15aa 0x4a438ac7bf0a5a) (w 0xc6c09e8129884a 0xfbe09183ee8ee3 0x65429680811acd 0xec5c187af13d6)) (q (w 0x1ea3e6c5490d16 0x11ec6178045197a 0x10943e681450166 0x2ce09e831b0ee2) (w 0xc6e345832b0075 0x2ce059877191c6 0x2dea3e6c55f17a1 0x239647e890b0902)))))) (q (q (q (q (q (w 0x10ce34584330075 0xd4c15d493f8a92 0x10bc5cd85928577 0x2cc09e868b1686) (w 0xdf45ec493f927e 0x21f42b8494d9256 0x1c2425c858092c3 0xdd41b9820b0d6a)) (q (w 0x13746ef87b318fe 0x22fc4b188f51aca 0x28fc6ee8757127a 0x168458d4709901a) (w 0x1e4c38449678b3e 0xbd41e547938b5a 0x239c4608e01071e 0x1e4c49a88a71c56))) (q (q (w 0x203451f8ddd0eae 0x1eca384c5ad0e12 0x1c244b043cb8796 0x2443ee4709927e) (w 0x1e4e48c81950ada 0x147a384c7090ee1 0x270c5f282610cee 0x22ac4e38ddf0f66)) (q (w 0x16b444f887d11c2 0x44c1f1897a8a3f 0x218c71686730f8a 0xddc46386a50d9e) (w 0x226c710862b06ea 0x2e1a367c34f06a6 0x191c324862504aa 0x11c3678d290536)))) (q (q (q (w 0x37743f9800b0b5a 0x1f542fc4047807a 0x1b3c5f08d290816 0x20846f88aa71502) (w 0x11c0228daf0f92 0x2c2d6803d069e 0x2e0c2a4843d00b2 0x11ec6ee87f30f4a)) (q (w 0xfbc479889b0db6 0x2034345803b0a2e 0x38743af88a90a3e 0x2cc09e862b00b2) (w 0x12a427e403d8e12 0x388423b879f076e 0x145c774847b0916 0x1fcc3d286db1706))) (q (q (w 0x11e6e487951bba 0xfc26684cb031a 0x1fcc28b8e210a66 0x20845ff86db1bba) (w 0x23d439e8827069e 0x203428b83ef1136 0x1a2c01d879b1bba 0xf6384813d007a)) (q (w 0x14fc23d83d71bdd 0x1a2c01d86db0a2e 0x238c384805913d6 0x201201ec4ad007a) (w 0x37743ab837705da 0x4f608f8196807f 0x65e0df88e9117d 0x1a9431280cf1c59))))) (q (q (q (q (w 0x14ac3e342ed8d4e 0xfbe1bb86a510c6 0x12a64808e4111f9 0x147e25c8a411c69) (w 0x239a0fdc1fb03c1 0x1e7445488eb0af2 0x15fc4668dc91c3a 0x210a295c62b007a)) (q (w 0x1f34431462586ee 0x2dc411588e10c4a 0x191e295803d0afe 0x147e25c851f1275) (w 0x189412c87f70575 0x147c0c688050402 0x1b146ee875710c6 0x239c02c86c71b92))) (q (q (w 0x195a15dc89b11da 0x157c21784a5160a 0x2bcc4708c230576 0x14ac5a18647101a) (w 0x207a15dc62b007a 0xb3449b451f9a16 0x15fc31e87db0536 0x21bc096452b807a)) (q (w 0xfc52081c110da 0x1e7425487bb11ba 0x4b602c86c71b92 0x2b2c5a58259179d) (w 0x1da46ef87b31d52 0x2424455890713da 0x2404481889f11fa 0x20343de8ddd0eae)))) (q (q (q (w 0x5fc01e8e1d1152 0x1e742bc412d825a 0x118c3c944a99b92 0x17f42b586750116) (w 0x22bc4a789531526 0x37743d287570952 0x2bcc51f8dc90d8a 0x100a2bcc2f5101a)) (q (w 0x15e44a989550136 0x22a409685030952 0x20aa201c03d1c3a 0x74435e876b1256) (w 0xc3c32c44a986fa 0x12a42bcc7510cee 0x62456582610a3a 0x27b46ef87b30ad6))) (q (q (w 0x227c47e88ab120e 0x37743d287571206 0x191e4068af30f7a 0x7cc20b81190285) (w 0x2d341b9837503d6 0x21bc3d98a1b0b1a 0x1d5c438887310ba 0xbd44068a3f1bba)) (q (w 0x2c1432d41f3807e 0x2034579842f094a 0x157c0f988688cb7 0x191c17a803f0cb6) (w 0x387445484031686 0x18ac01e82bb0a56 0x2404739853a807f 0x4041f3853683e7))))))) (q (q (q (q (q (q (w 0x1e846e388c91172 0xb1c166828b108e 0x7cc0bf87db01ca 0x1d6440f87570f32) (w 0x240448188e11156 0x18f446a8c9716e2 0x186c30c86c10816 0xf42bf8a2b084a)) (q (w 0xddc3d54101807e 0xf3437142bb8a9e 0xb1e2bf8b7117a2 0x218c16384ff0075) (w 0x8ac31e88eb0576 0x28ac212840b16e2 0x272c1b642bb8afe 0xaec17a881f0eae))) (q (q (w 0x15fc5b8822b0202 0x1452080c03f007a 0x240444f89031ce6 0xaec0bf85788577) (w 0x9842f2851d0a42 0x377c56587b30536 0x227c48188e11156 0x1d7c4f689071212)) (q (w 0x203457987bd00b2 0x20ba15dc03d0202 0xb3620582c7916a 0x23fc1c0860d0bea) (w 0x22ac6ef81890536 0x22a415d8b4311c2 0xf448489ed1c3a 0x24ba15dc101007e)))) (q (q (q (w 0x6c0c385f50442 0x25421e6cb4d17de 0x2dec4e385b30a6a 0x11d423c847b076e) (w 0x2bcc45483cd0816 0x203470e880b0f7a 0x23cc61185950102 0xf40c888f111d6)) (q (w 0xaec080803f0c56 0xf9e1488044879b 0x2fbc71c88dd0102 0x13fe02c86c705ea) (w 0x163428ac68f0f2d 0x43c27f89531526 0x179401d81e50a22 0xa6c08581231436))) (q (q (w 0x2d3451f87bd15e6 0xd1c17a880d1bbe 0xaec1e68101007a 0x13fe17c812a879b) (w 0x218a1cfc39f0e06 0x8e4306839f1c5e 0x6c61181870bea 0x1d5c27a8b4d032a)) (q (w 0x1b1c6e486c51bba 0x17e21cfcf3300b2 0xdd43ad86b5082a 0xd4c090811b06d6) (w 0x38840c48b4d069e 0x1b6c28b8b83087a 0x18ac799839f0076 0x23cc6ee87f30f4a))))) (q (q (q (q (w 0x27045f08a80873f 0x1b6c5c1847b0a92 0xe7c20582c70076 0x37743d2800b1686) (w 0x17e411c8c60873f 0x1834163840b0bea 0xe0408781190076 0x2d345b480210416)) (q (w 0xa6c1b983750312 0x377c3d983471436 0x28fc454839f05ea 0x37744068e1d0eae) (w 0xaec1e68b43007a 0x21da010c03f0202 0x1ecc724851d0cee 0x238445588b31bbe))) (q (q (w 0x24046ee87570fe6 0xfe481889f1216 0x243a080c021007a 0x2f242b5851d0902) (w 0x239c47683af11ea 0x1f5c3d2802111e2 0xa4215dc03d1bba 0x7940ca88dd0102)) (q (w 0x1146ef8a1b0536 0x8415d82f51186 0x203451f8dc90d8a 0x46c2374291807a) (w 0x194c04c8e828577 0x14f43f4854b0caa 0x1fcc02e805b0ae6 0x1ef46e4879d1bba)))) (q (q (q (w 0x1d8420e4099901a 0x256404f82210da6 0xdcc1ba872a813f 0x27c44a8f3119fe) (w 0x209c00d82bb0132 0x17445f78b4d1016 0x23b444d88eb11ea 0xf46ee87d711e2)) (q (w 0x20413e83e68577 0xa6c0f2819511ba 0xaec17a8ddf1436 0x203451f8dc90d8a) (w 0x10dc5eb42bb88ae 0x6c7888f150236 0x8415d8290858f 0x452080c1010bda))) (q (q (w 0x2f3408ac7d70a3a 0x12044818ddd11ca 0x17b415dc90b11fa 0xe7e01e89070042) (w 0x18d4411847b1bd9 0x18346ee87d7104e 0xe7c38f84250c06 0x15fc48589070ba2)) (q (w 0xe7e01e80210202 0x23d426e87f70bf9 0x24f445f89631186 0x37243628ddd0eae) (w 0xf3601e880d147e 0x120449a88a706cd 0xdcc0fb4367997a 0x286c15882b7023e)))))) (q (q (q (q (q (w 0xbd46ef870d0f66 0x24e44ad88b711e2 0x203451f8ddd0eae 0x15ac28e890e83ef) (w 0x259c2408bcd1792 0x41c265890e87cf 0x18b41b9851d0a42 0x239c7158ddf0f66)) (q (w 0x17444be83e7126a 0x17b41e6836703ee 0x1f5c3d287570042 0xe7c40687bd1bba) (w 0x3a245904367807a 0x2c2c38e83b70076 0x23643d18d6716c6 0xf36212800b02c2))) (q (q (w 0x39e220ac8dd11e1 0x34540a280ad0abe 0x10542e8863508f6 0x18341158625079a) (w 0x1c7c21286030c16 0x37243eb879506ce 0x4042bf839f1bba 0x2382080c03d0042)) (q (w 0x23d2096c101025a 0xd9e08080210806 0x246407b87dd1699 0x105c2d98be30786) (w 0x16340df82b1056e 0xaf4797851d0ba2 0x12045e68bc903ee 0x4b4148836712ce)))) (q (q (q (w 0x1e9446185030ad6 0x20343de8ddd0fae 0x840808e1d1152 0x109c47a412d807a) (w 0x8844ac42919aca 0x308423c80570816 0xd9e040845704ee 0x23c467835509fd)) (q (w 0xd9c0228f311c72 0x2d345b6801f076e 0x226c4758c230b2a 0x1ef40c888f311e2) (w 0x209c02c86c7101a 0x3774096803f0522 0x7e010803d0202 0x23740ca823912b1))) (q (q (w 0x6fc08f8119021e 0x1c8c50d83370c5a 0x209c00f82f5068e 0x4b422b803f0522) (w 0x28fc6e486c51bba 0xf40108101101a 0xac4254879e803f 0x377c3d98acb0a3a)) (q (w 0x23842b8856b17c6 0x241c4f688fd11ca 0x240c44f89091216 0x1ef46ee87a50eae) (w 0xdd40fa412d901a 0x60c5658417023e 0x359447a858d169a 0x1ef449e896d12e2))))) (q (q (q (q (w 0x11470e88a9101a 0x3da0fac03d1186 0x2f8c15882b7004a 0x2f243a38b6d082e) (w 0x308c15e856b0902 0x1e9447988e711da 0x17444be88a91bba 0x1e5a07bc80d0f7a)) (q (w 0x42c288810f0b1a 0xcdc148c62d0076 0x3dc17a834701c2 0x4b40fa81f70ba2) (w 0x2bcc3de8a3f1186 0x40470e88a9101a 0x7c299803d0042 0xc6468283c681ef))) (q (q (w 0x392429080250562 0x2b2c6ef87b301c2 0x22ac4598323057a 0x242c48389ed11c2) (w 0x1d5c481889f1212 0x20343de8ddd0fe6 0xd1c39183ca825b 0x22dc47882f51bbe)) (q (w 0x37743ab896d12b6 0x3a320fac80d147e 0x1e8c0228c7f0172 0x58403d8d6511ea) (w 0x586005880d147e 0x13342908be31849 0x1e9c4e386db16f6 0x1de20fbc45708f6)))) (q (q (q (w 0x7a40c38373011e 0x36bc44a89a519fe 0x940fb8d5d008a 0x308c15e8b6d076e) (w 0x1f5c47988ed1042 0x209c22b8e1d1152 0x7d42e8897d1bba 0x7de01e880d0f7a)) (q (w 0xd1c07082911699 0x5842e881f705ea 0x3dc22b812d03ea 0x4044068af30f7a) (w 0x7c299803d0042 0x8c413285f6803f 0x18ec13480d08043 0xd3c1a98387198a))) (q (q (w 0x183c31a40d18ba2 0x87c48a40f79d92 0x1524412857301aa 0x1f6c76f86a70666) (w 0x28ac20586190c56 0x37243ce857f0c7a 0x138a06ac03d003e 0x40647c8ac50d26)) (q (w 0x1ae40e88acb11c5 0x197400d867701d2 0xd945a681950cfa 0x17d455b805f04b6) (w 0x246c47c89171146 0x2bcc3de8dc90d8a 0xb8c70e88a9101a 0x1dac3e8412d923a)))))))) (q (q (q (q (q (q (q (w 0x3b241f58af70a3a 0x2efc0b0cb7b158a 0x245c096860d04d2 0xb8c70e88a90c56) (w 0x35401e8975123a 0x2fbc48a40d5803e 0x4b623b8a950102 0x271c31a84431bed)) (q (w 0x4b423d86db16f6 0xb7c2da83b7004a 0x246c48f85d1122e 0x20343de8ddd0fae) (w 0x152c3b241f79222 0x24541fe87e8843f 0x181420584250456 0x37243ce88f90c06))) (q (q (w 0x2ae458c819484d3 0x18d423d812d076e 0x7dc134860d198a 0x17442bf83e71222) (w 0x1f5c3d2891b123e 0x1ef46e486c51bba 0x17b401e80d5101a 0x1764471412d803e)) (q (w 0x245c45189110ad6 0x281a0fbcddd0f4a 0x248429189590a42 0x8842b982350472) (w 0x1e9448b88a309de 0x1446e4879d1bba 0x3dc47c81f708ae 0x1f5c70e88a9123a)))) (q (q (q (w 0x16d401283b71bba 0x1ef448d85d105c6 0x238a0fbc081101a 0x2f342b5851d0f26) (w 0x9a648b88a31222 0x146040805109dd 0x2c02882350b7d 0x23e40fb891504d2)) (q (w 0x387445480f70f4a 0xb7c1db8ddd0fae 0x247c2e885b503ca 0x2d3440687bd1236) (w 0xb8c48e81950102 0x3540968dc90d8a 0x23fa00fc03d003e 0x7c45581890b36))) (q (q (w 0x1e9c55583b480a3 0x4b664586a681ab 0x239a0fbc3f90b4d 0x3fe47588f301fe) (w 0x2a44405856b0d99 0x226c47383bf0122 0x388c3a287f911da 0x1e940c8859b0076)) (q (w 0x65400d87951bba 0x7c5a68dc90d8a 0x20c3374269807a 0x18640fb8a268523) (w 0x17a41f180f883ef 0x9d42188b831732 0x126c23a847703ee 0x23b444d82911042))))) (q (q (q (q (w 0xec71187450236 0x20400d82690b36 0x1d5c3d286c5032a 0x18ac6ee8dc9169a) (w 0x12ca07cc01f007a 0x7c2cd42698e8a 0x145c31988f48647 0xec19bc7450667)) (q (w 0x14407c801f0646 0x14601e8dc90d8a 0x71a07cc01f0c2d 0x3254048856b09a2) (w 0x2465c181911c56 0xdac1f78ac305d9 0xd4c0488d1511e6 0x11ec2a4843d069e))) (q (q (w 0x2a4436d8b830312 0x23b444d82911042 0x166c01d87450236 0x6c04087950f4a) (w 0x3e46e486c5032a 0x1445a68ddd0eae 0x23d2028c03d003e 0x1d143fc88ed0b96)) (q (w 0x644028859b0076 0x2d346e486c5003e 0x19ac0224051807a 0xb74135896c8123) (w 0x11ec0a240f98a2e 0x5165c18b990a92 0x238a052c0a50089 0x1445a6859b17ea)))) (q (q (q (w 0x172c3c2401f803e 0x2f3408a8b7a80a3 0x104c24c41159bba 0xe9c21e890e8523) (w 0xc8e15b838e85db 0xc8a1aace0911f9 0x25c09e43238686 0x357c13687da812f)) (q (w 0x121420d413d96e2 0xe7e2c68bf284db 0x12e41fa8ecb0089 0x239c475873317de) (w 0x3c21e1c31b074f 0x164c2178a3309ca 0x2d444638dd10366 0x11ec24185491042))) (q (q (w 0x12cc0cc86db1706 0xf0c0c8868b0076 0x239c6ee87a50026 0x3724362856d0636) (w 0xb944e340f1895a 0xc6e1eb82e595aa 0xea1e1c9b90ad9 0x1a2c078831b0a2e)) (q (w 0x594475431b917a 0x6cc041882082cb 0xcf41f6814f172e 0x13cc339869b0d2e) (w 0xed427e84c101fa 0x2a0420f83b7079e 0x204573847508ee 0x2c009889b11da)))))) (q (q (q (q (q (w 0x152421e819508f6 0x59454886db1706 0x64408581210292 0x1fcc3d284570b5a) (w 0x37243ca86c51bba 0xc6c078868b0076 0x10841db82e481fb 0x1a2c01d80fd1522)) (q (w 0x1cca078c31b01e2 0x3c425640fd95c2 0x4861e1814481e3 0x1de480887d00ed) (w 0x11ca0a4cc3b1209 0x2043d3827107f6 0x6542ad852d0aba 0x102c4108e2f02ee))) (q (q (w 0x2adc2fd89850c1a 0x8d44788c2311ea 0x1645438dc90d8a 0x6440788e1d1152) (w 0x1a0a0a7c3dd0016 0x6cc0bb88450a92 0x183420588211c5e 0x23d455b85fb130a)) (q (w 0x2a1c11a88f11846 0x3c470e88a900b2 0x340a7800b0322 0x6520a7c00d07ba) (w 0x53c1ee8191199e 0x53e0068dc90d8a 0xbbc1c186b90ea5 0x3c6c04a808f01ce)))) (q (q (q (w 0x5fc5a68e391c6a 0x226c3998595156e 0x8d40c8838511e2 0xf7407880590d8e) (w 0xea0a7c00d029e 0x1140a7859b0666 0xa84420416581e2 0x1d140b24271854e)) (q (w 0x1140a7859b0076 0xce20a7cdc90d8a 0x382c0f7829b1392 0xa863a2878482cb) (w 0x2b12153cdc90d8a 0x1a9c35d8549090a 0x2794306843900ba 0x13ec5b642e5956e))) (q (q (w 0x1bc44ac431b8cba 0x3dc105826d090a 0xbbc35a85d50452 0x8c449086bb0636) (w 0x1f5c08d82e50472 0x203457987bd1bba 0x65400d8e1d1152 0x9b65a68dc90d8a)) (q (w 0x4ac2a484bb1589 0x10e4073805d0d4e 0x2adc3f485fb0c1a 0x3874454889b11da) (w 0x372436281950036 0x17540a1412b969a 0x19643cb80e90632 0x2bcc3de83690cba))))) (q (q (q (q (w 0x42c02c86c7101a 0x175462b82288287 0x39c177836506d6 0x8ac11c82310286) (w 0x4c136803b0256 0x3c447882771846 0x6c040889b11da 0x2d346e486c5032a)) (q (w 0x23c40a7800d00a2 0x4ae47a88ed01e2 0x197432c84d3096d 0x6bc745895c8287) (w 0x18da118cd391a02 0xd242ee8c7f0416 0x8c443882010d6a 0x16342f7896d10a6))) (q (q (w 0xc3c581430b3a 0x96c0e082391242 0x166c70d82f511ba 0x28fc6ee87d70a66) (w 0x164363880d15e6 0x8c4438426d8076 0x22dc4a98853080e 0x10d40a1423192b6)) (q (w 0xc643a6878b0706 0x19643ee80030b46 0x163412d81c10472 0x2bcc70d82f511ba) (w 0x37243628745101a 0x166c5a6811f0232 0x47c088826d0462 0x1d145a6803b0232)))) (q (q (q (w 0xe140958dc90d8a 0xe0a7800d01e2 0x2dea095c51d1d05 0x18ca0a1c48705da) (w 0x8c647a814f9522 0x70402d825b0479 0x6c70d88dd0232 0x14241f388e68473)) (q (w 0x128211ec5ed0076 0x23c447a823d09ea 0x1b140ca80810472 0x37245a687a50fae) (w 0x9dc2f680f11bba 0x51433f423d8006 0x2d343d2859b0076 0x8f6001823d1bba))) (q (q (w 0x152c29082b30c29 0x32c503863b0c6a 0x115c04c809f091e 0x1f5c3d283a70ba2) (w 0x23b4478801b1bba 0x8e4475880b1136 0x2d346e486c5032a 0x2662f6827701e2)) (q (w 0x26408d840908dd 0x23b444d88f511d6 0x65400d823911e2 0x3c46e48b4d0d8a) (w 0x8f413b80030bda 0x2cd204fc2a70133 0x23c447688f50b96 0x264078809f0237))))))) (q (q (q (q (q (q (w 0xc4c39a870a8133 0x23c116827f18fe 0x386c46e8119023e 0x11417a8b4d032a) (w 0x2bcc51f8dc90d8a 0x1b141508099101a 0x14842bb409f9b92 0x303c11086ba8473)) (q (w 0x35426682390eda 0x23ac40582c70076 0x25404789970e3e 0x65447388210102) (w 0x1e7425c8f21169a 0x17b42bf8dc90d8a 0x226c47680f1008a 0x1e940a2409591ea))) (q (q (w 0x1bdc01d88e71bba 0x158406a423d8b36 0x239c0408a9f132e 0x11425c873317de) (w 0x26404a823d11d6 0x254118809f0006 0x3c40018099013e 0x8ac3f44003969a)) (q (w 0x6540408295012b 0xb2c17a84ab0d8a 0x13e461240998006 0x271c266843907d2) (w 0x2adc0c389d71a8e 0x8ac0f2847b0e82 0xfd414a82970032 0x6543fb80810036)))) (q (q (q (w 0x203436287bd169a 0x23b461188211b92 0x34078809911e2 0x2a8a04cc0030596) (w 0xa5c0f28339067a 0x203451f8ad50102 0xc04c878f0596 0x2145c786da813f)) (q (w 0x3c4165859b0076 0x27c410804f11ce 0x3632027c0030132 0x1b140ca8081012a) (w 0x25616582f50956 0x363204ccaf5156d 0x6540408c130b5e 0x2544788dc90d8a))) (q (q (w 0x6204ac2cb01e2 0xe6204fc49b015a 0x6442cd81990366 0x13c04a8b4d0596) (w 0xa82027c00d0006 0x1146e486c507ba 0x130c10c88e6812b 0x8d455b860d0972)) (q (w 0x3c404a88f1008a 0xc3c17d81948433 0x38d45a686c501ce 0x226c10c8dc91e0a) (w 0x340278045012a 0x13ac001404f8006 0x15fc09e4095809e 0x13c04a80030433))))) (q (q (q (q (w 0x166a118c2a701e2 0x3c400180950432 0xb6430e426d809e 0x3c8407e88211466) (w 0x1b144738199047a 0x9b46e484b9169a 0x25402282310432 0xc0788191009e)) (q (w 0x242415e89068007 0x2adc35c8e80809f 0x1e0411580570616 0x7ac14b8299042e) (w 0x227c481804f03ca 0x20343de8909120e 0x2d3408c811f1216 0x1b140ca808111c2))) (q (q (w 0x166c07880031b92 0x1b1447087450076 0xf1a027c0031b92 0x48c08f81190e5a) (w 0x1ef415e890880af 0x241c47081ef101a 0x30fc0a4409581e2 0x44442381b30002)) (q (w 0x3c4483810d1046 0x13c022809511c2 0x65a680031216 0x13e5a680030c2d) (w 0x173c13b86fb0985 0x3c440687bd06ba 0x25425c88fc812b 0x256001804f0002)))) (q (q (q (w 0x1aea07ec4a300d1 0x2adc2fa892b00be 0x191423d860d16f6 0x351c1f485cf0c92) (w 0x219407e81e50426 0x25402282cb03be 0x47c0888119108e 0x2384483889f1206)) (q (w 0x22a440687bd1212 0x13c4f680011c3a 0x208a02fc00301e2 0x394404485cf0df6) (w 0x256078819106ba 0x79411580991a8d 0x1141658297052a 0x17c56a8081012a))) (q (q (w 0x1ef44848907009e 0x40788003101a 0x202c11c89188003 0x1c7c06a8901099a) (w 0x23c72889970fba 0x43441181950102 0x227c481819104ee 0x13c2bf8001120e)) (q (w 0x3c46e486c51216 0xc47081230076 0x8e402b8ab880bf 0x52204ac80d0f7a) (w 0x2d8c41181f31a72 0x2541db808300ba 0x241c44f84571572 0x20343de879d1216)))))) (q (q (q (q (q (w 0x7644708111108e 0x204000805f008a 0xc6e486c5032a 0x17b448382bb01e2) (w 0x25600180f10002 0x2666ee87d70285 0x20c14b82c91045 0x24643ee81950102)) (q (w 0x8e473884d70132 0x241c44f89031c92 0x37743f9890b0bda 0x1140788dc90d8a) (w 0xcbc0f2800100be 0x2d3400188e1012a 0x39cc212817680bf 0x92c23d8b7b0a92))) (q (q (w 0x65404082950032 0x17c0c882cb03be 0x211c6e486c50002 0x4f400188e10222) (w 0x17c027857f0002 0x13ac000404f81e2 0x12e4022400180be 0xc02788fd0002)) (q (w 0x173c6f58476809f 0x22441186fb0936 0x402281ef1ca2 0x1ef40278ad50102) (w 0x3c44838191101a 0x602f800311c2 0x1b4a001caa30089 0x38ca027c09d0d62)))) (q (q (q (w 0x16b406c812514f6 0x2b416487fe80bf 0x2d8c10d8c448113 0x2b41648c430dce) (w 0x3246fa409584ee 0x2d8c54a825d08f6 0x2d642e2888e8193 0x1ef4022871f0b16)) (q (w 0x3c61db8001101a 0x25600080c9012a 0x234c05581270745 0x87a04ac425012a) (w 0x18343a7853b0fbe 0x182c30283830816 0x8ac11683131126 0x386c46e8c7f027a))) (q (q (w 0x220444583850afe 0x4447804503de 0x340c07d876e81fb 0xed40cc83f707a2) (w 0x42c4cb80d508ee 0xea07dc8df0f4e 0xcd42cd8271024a 0xa6c1198393067a)) (q (w 0x3ec0408a850dca 0x15843d38dd11126 0x37243ce817f01fa 0x37743eb80590e7e) (w 0x1140f788811116 0x3ee000888f194a 0x28401d85991815 0x102c562847b09ee))))) (q (q (q (q (w 0xc34684854f018e 0x37243ce80fb10b6 0x22240008ca51016 0x2232050c001012a) (w 0xb6416988930ef6 0x3ee73283930536 0x11c46e883b71575 0xc34063840b08f6)) (q (w 0x37243ce80fb10b6 0x20343de8ddd0fae 0xcec19c82f5067a 0x1cfc44781ef0142) (w 0x254444888100b2 0x2860008ca5008a 0x17e02f811d01b1 0x1e1c3498b810705))) (q (q (w 0xc4c37e874f05ea 0xc4c0e886b9096a 0xcec6d081ed041a 0x2374116823300be) (w 0x16b46918e1b05ea 0xe1465280450142 0x203457980590e7e 0x220443c888b0bda)) (q (w 0x17e00080951112 0x241c0f78b930671 0x329402288d30216 0x1a2c03b803a8143) (w 0x1cfc0508077895a 0x234c085809500b2 0x2cf463740a180be 0x158419e87a70672)))) (q (q (q (w 0x3a440bd810b1766 0x28437484ad0b36 0x16439f8ca5008a 0x234c077810b012a) (w 0x145c370405f80be 0x5942cd832d0076 0x16439f8a87111e 0x3c1425680011102)) (q (w 0x34000888107ba 0x17c0058089008a 0x271c23d8608812b 0x4c45d480351cfa) (w 0xbfc56f40a180f2 0x39746df839702ca 0x165c05083dd08a6 0x3402c873f150e))) (q (q (w 0x42c0058089008a 0x5ac18288d3024e 0x321c73e89e08143 0xf7403c81311752) (w 0x25446980a1095a 0x340058089008a 0x3294022408980be 0x223c5c68e0a812b)) (q (w 0xcc45c682808143 0x14d43f340fb846a 0x222401d813f1706 0x28dc000800d0d16) (w 0x3ec70e88a91b92 0x220411a8f050142 0x3402c8a870002 0x335426f40a1812a))))))))) (q (q (q (q (q (q (q (w 0x3145278a51163e 0xcf419c81ef120e 0x16439f8901072e 0x3bc08580ab012a) (w 0x3c6c60240c591a6 0x61c2fc859d03c6 0x7402781e700ba 0x59414d8a0d18fa)) (q (w 0x70c17482f31b7e 0x3141ee82351e0a 0x25405088d30216 0x2a1c22b80010112) (w 0x22a402c86c70e7e 0x17c00680c11c3a 0x2dec30c89ce803b 0x197425289df0a92))) (q (q (w 0x8ac30586070b16 0x203457982f511ba 0xea027c4251102 0x28dc2cd805f828a) (w 0x226000804f1b92 0x166c06186db0075 0x2564478e0b0dca 0x444082351032)) (q (w 0x347a060c4ad0143 0x273c44689c7187a 0xe6416582bf0586 0x1922062c3dd008a) (w 0x21623d82cb010a 0xec2e586db1126 0x114256859b111e 0x2a1c06080011116)))) (q (q (q (w 0x22400680c500b2 0x22600e80011102 0x282c28681311d5d 0x115c022877515f2) (w 0x2dc2868b628183 0x5ac0e6878916ba 0x109406082770e3e 0x1ee2060c00b0a66)) (q (w 0x3ee05d8af905fa 0x211c01d8b110a31 0x2d7405b80350272 0xf7407ec0790f12) (w 0x1140068dc9146e 0x2c04480c101f6 0x166c3438662821b 0xcf4506808101da))) (q (q (w 0x3f41cc83970536 0x1645438dc9146e 0x2c06080fb008a 0x34086816b060a) (w 0x5f2044c0890182 0x3b6000861310be 0x216c06384eb139d 0x1f407640fd9112)) (q (w 0x2a2c2bf8b41135a 0x1a2c359407d808a 0x184c27589cf00fa 0x4022888901fa) (w 0x366c6958b7a80fb 0x37743eb89cf1126 0x15fc5df843281db 0x40768619027a))))) (q (q (q (q (w 0x74044807d04ee 0x166c401803a80fb 0x28dc03e800101fb 0x2d6203ec01d1b92) (w 0x8542c681ef05e2 0x22a440687bd111e 0x8d443c888b1c3a 0x40628880821b)) (q (w 0x21436d40c5801a 0x166c256803b100e 0x252042c0450002 0x38da04ac881046a) (w 0x1a1442d888d06b2 0x25421985490a9e 0x16454380ed0946 0x25600088191112))) (q (q (w 0x8d470580c30dc9 0x31404a80848187 0x22400e807d001a 0x72405884a080fb) (w 0x2ec03b8505015e 0xca45de40778216 0x3ec002806d00de 0x67c08586e900ee)) (q (w 0x18e2037c0bb15f2 0x27cc247822b16c2 0x241c09e8c791216 0x1de41180450afe) (w 0x1a2c01d88ff0791 0x240c48080770b5a 0x37743eb8059150e 0x21d45b7881680ef)))) (q (q (q (w 0x7bc63f833d1ac2 0x1ddc0ab8870812b 0x10a473f830d012a 0x93c0588ee10816) (w 0x4f402285ff0942 0x1cfc6e4879d0afe 0x2566ee87d700b2 0x281c2a48bd112ad)) (q (w 0x28dc41685170866 0x145c1e440c59b92 0xec34680c501db 0x1dc04a85ad0d16) (w 0x1bc4068af308ae 0x1de044807d003a 0x12844188c3d001d 0x128c1d8847b138e))) (q (q (w 0xedc48382bd1216 0xd744838b590b62 0xf7440687bd13da 0xf2406c400f808a) (w 0x16b4480890308ae 0x341ee800f10fa 0x7403b806f008a 0x1ada007c07d0112)) (q (w 0x13ac56f8efb019a 0x32a467d87391ac2 0x67c1828c6702f6 0x12b405d8af9015e) (w 0x2fdc47d8ae080df 0x24b42a4840d13f2 0x145c5c186ed1c42 0x16439f8dc9146e)))))) (q (q (q (q (q (w 0x39fc4e68ddd0fe6 0x1de2568ddd0fae 0x25630c82250d45 0x1b6c03b80c5827a) (w 0x1bc022859b0076 0x3c03e8089003a 0x1de2c480fa80df 0x3bc19c838902f5)) (q (w 0x2040cf8afd0216 0x7bc31440cd880a 0x30c2e040cd819a 0x11ec3428ae30022) (w 0x128c5c186db0a92 0x1645438dc9146e 0x1a144ae4011808a 0x2e0c23d854915c6))) (q (q (w 0x3342518011128e 0x1cfc5438dc9146e 0x1dc022800d00b2 0x22400e859b0076) (w 0x12b4007806f00fa 0x1b407d400f801e 0x2e3463e401199c2 0x2bc757401d846a)) (q (w 0x2f2c54a406d95f2 0x1be3df87150c32 0x67a03bc8010c79 0x2ec03682cb19f6) (w 0xec23d851880db 0xd409c884508e6 0x2a043c48b5d016e 0x2c000887f02d6)))) (q (q (q (w 0x61c611811a806b 0x372451b80350816 0x3ec0228daf001a 0x443f80c10016) (w 0x321c0b58a80806b 0x31044e3807d88f6 0x2c000887f006a 0x128416685fa806b)) (q (w 0x2eb2044cc231686 0x5ac5cc8a8108f6 0x1146d78089166a 0x372451b800b01f6) (w 0x21fc0608e1d1152 0x1f45cc40cd8002 0x28dc066868b0076 0x3040068dc9006a))) (q (q (w 0x3c000887f0016 0xc3418a8862806b 0x21fc0388c0b0816 0x42c6c940c18002) (w 0x1e245ae803b108a 0x15fc5af80c10162 0x46c000887f11d6 0x2c66e4879d0f2a)) (q (w 0x16436382ef06d9 0x3364b789248183 0x17ec30884190182 0x22a44768c23156e) (w 0x208206cc8f11c3a 0x18cc2208b6f11a6 0x23c447a800110fe 0x1146d7801d01b2))))) (q (q (q (q (w 0x1f5c058800d0022 0x443f88e11bba 0xf22058c8f511d6 0x12b42d688ed1882) (w 0x23ac22b868b0076 0x2a441e440b18162 0x115c345803b01b3 0x2e0a077c5ad11da)) (q (w 0x3ee6e48a371192 0x21fc0368219166a 0x332036c0b10002 0x1b1c20c80c11e36) (w 0x2adc00e8059030e 0x30647888ed1846 0x11ec3428ae316cd 0xec5c18b990a92))) (q (q (w 0x372451b8aaf0b36 0x1146d780c10162 0x23ac036800d0022 0xd4000887f11c2) (w 0x3bc4754011801e 0x12b400780350022 0x222c08a400f8022 0x223c4498ec70023)) (q (w 0xd62f68001110a 0x241c48583550229 0x30aa036c90311fa 0x2c64e28b7b1d66) (w 0x2b043ba81311cb1 0x1ddc1f387a28183 0x3042928137194e 0x37743eb8dc9146e)))) (q (q (q (w 0x2ea463340c184ee 0x3044e38c2b0152 0x304429984a102d6 0x306007857f0bda) (w 0x97c347869501d5 0x18e41f88e1b0402 0x20cc040835f0e8e 0x2ea4438819f1d0a)) (q (w 0x5ac3bb815d0272 0x164363873f09ea 0x259c240880d15e6 0x2f2426a8ddd0fae) (w 0x251c5e68dc9146e 0x7bc0f3848102de 0x3040228da51db2 0x1cfc0368627037e))) (q (q (w 0x17b46e48059146e 0x15fc03b800f006a 0x55c46e8e728183 0x30e411581c90162) (w 0x3362bf80af0dd6 0x3ae29c81dd049d 0x19b2077c8310ae1 0x15fc06680eb16be)) (q (w 0x2a446b4035806a 0x3c0608034819b 0x3c06088cd0942 0x3b1c3c840358afe) (w 0x1b6a075c0010183 0x336066811b9856 0x1ae435287b50e2d 0x1ba446e811d0466))))))) (q (q (q (q (q (q (w 0x7b417a880d15e6 0x7940df80cd008a 0x2e0c2a485310c4e 0x372402c8a370e7e) (w 0x1e2093c03b0bda 0x16b40934131994e 0x3c01a868b01d6 0x169444b8d0c81d7)) (q (w 0x3ac2518e5700ee 0x3b1c36d4035806a 0x19dc30886bc80ef 0x196426a8b1b0eda) (w 0x174411c8acb17c6 0xbd45638bcd1792 0x2204442888f1126 0x372451b888b10f2))) (q (q (w 0x2bcc3de8ddd0fae 0x3ae70e88a9101a 0x4cc0f781310089 0x241c48580ef057a) (w 0x1f8428883de824f 0x12942358bcd0d12 0x1ddc3d181d71582 0x2c42a486d50606)) (q (w 0x49c1ee804502de 0x34075880d0f7a 0x1284000800f006a 0xd400680eb02d6) (w 0x28ba093c001001e 0xd540778e150102 0x3a0a09bc90111fa 0x17442a6854b0472)))) (q (q (q (w 0x24d4499893d0b1a 0x4fe40687bd1272 0x119431d85b112a5 0x1a4040829b1c2a) (w 0x1e0c24081e5042e 0x50e6ee87d71b92 0x1bac0a182730f45 0x1ba20a1c00101d6)) (q (w 0x4fc0a1877f0216 0x189c0228a8b0162 0x1e0c27a813707ba 0x3ac02c873f1b92) (w 0xb0209bc001001a 0xbd428b867b08c2 0xec2a285310d1a 0x2bcc0068127026e))) (q (q (w 0x49e01a800f101a 0x79406641378d16 0x1cfc1ee8627008a 0x1dc006896100b2) (w 0x3c09b80010076 0x112066c127006a 0x220408681279002 0x1e209bc00d0002)) (q (w 0x2f6c5fd40798daa 0x271c5bd868f0a92 0x2f8c6fe8918827f 0x271c5bd84d50d1e) (w 0x3874454880d15e6 0x17d416c80d68287 0x11ec24184591046 0xd745ac85cf0286))))) (q (q (q (q (w 0x1ef42998079008a 0x240c70e88a9101a 0x28dc2b589ed120e 0xe6a03cc4f51b92) (w 0x19a06bc2cb19b2 0x20c42a48e691a72 0x19e4e38b7b054a 0x11ec22e80bf0c95)) (q (w 0xd745ac85cf00ce 0x8ac30680d7008a 0x24042098ea90bea 0x164543800d00f2) (w 0x3874454880d0f7a 0x27b448388fd026e 0x42c098890080cf 0x15d416e8811008a))) (q (q (w 0x241c033803b11fe 0x37243ca800d11fa 0xf740934067826e 0x19e006806700f3) (w 0x211c71b8c3d1209 0x23fc36d818b08f6 0x19c34584a30076 0xd4007800d00f2)) (q (w 0x444474035819a 0x224c44285ed1a46 0xd400780011d8e 0xe7419e85e48023) (w 0x146c241881905b2 0x166c01d8517138e 0x2214691888f0022 0x4601a800f0002)))) (q (q (q (w 0x24d449c803500a1 0x2462033c00f127a 0x8e4496851d0132 0x42c747857a80f3) (w 0x1b6c07c8bcd1856 0x372451b87950a2e 0x3360078785017f 0x4942688ea7038d)) (q (w 0x374c1aa847d023a 0x3e40e282c11c42 0x1e5428b86db1706 0x20343de8ddd0fe6) (w 0x35e6e48a370ad6 0x3c06680450f0a 0x12b40338011006a 0x13ac0624011806a))) (q (q (w 0x4601a801100cf 0x3b1c062c6db0f09 0x172c49e40cd8002 0x11207cc939126a) (w 0xec07c80bf01ae 0x3c066859b095a 0x7bc00e40bf806a 0x2004482895d008a)) (q (w 0x7625182d5187a 0x176c21783ab0b4d 0x35e4188552819b 0x347456285490cf1) (w 0x12b4006801d0b36 0x4601a8011017e 0x23b4345811511e1 0xebc54888f50bda)))))) (q (q (q (q (q (w 0x440078d2f11ce 0x1d246a28b66803b 0x2abc30c806700e2 0x4400e800110fe) (w 0x82c01081d0803b 0x1e5c3a3876b05de 0x11042e88239057a 0x4c44d88ed0966)) (q (w 0x203457987bd11ea 0x22a45f183af09aa 0x308c6978b7b1c3a 0x12ca010c00d11e2) (w 0x21fc47080210d16 0xbe449040218002 0x16cc48c8797004a 0x2f8c54884410b6a))) (q (q (w 0x2dec4e3813f09aa 0x1ef4009889b11da 0x28dc2b5880d15e6 0x308c20b88f11b92) (w 0x4e4738e1d1152 0x962418b911041 0x944e38c410025 0x4e00688e71686)) (q (w 0x35845198b910eb9 0x23ac209830d10c6 0x2abc6e4879d0026 0x21fc47388e10042) (w 0x4400e800d0002 0x34bc0624013801e 0x15542ab83e48043 0x2a4443183bf1706)))) (q (q (q (w 0x14cc2cd815d0076 0x15ac3ca88f111da 0x21fc2568dc9146e 0x3bea012c8e70002) (w 0x35845198b910066 0x23ac209830d10c6 0x37243ce8a37004a 0x443f88e7155e)) (q (w 0x740098021001a 0x13a007c00f0022 0x2c00081770362 0x2b40784011884a) (w 0x32c6b388190192 0x28dc00885490a5a 0x224c00780011b92 0x100441e40118002))) (q (q (w 0x347a00ec1af0027 0x153c4e78ac50366 0x400e885b018e 0x440008889001e) (w 0x1c7c05d85088023 0x17a010c57f0942 0x37743d280210d16 0x8ac77040258022)) (q (w 0x334c18688dd0816 0x37243ce8d1d19a2 0x372451b839101ae 0x3c0d281ab0352) (w 0xd6345898e8067 0x4600880250065 0x223c56385d11d05 0x13542ab803b0d16))))) (q (q (q (q (w 0x216c0658a071732 0x6cc0d78819139e 0x372451b888b08ae 0x224c11c880d0f7a) (w 0x365c01d40258002 0xd2c3fd8e710067 0x224c012883d1a3e 0x44000888105ea)) (q (w 0x20c45034025801e 0x1be2027c90b1046 0x382a02fc0bb0f02 0x1146898e430c5e) (w 0x19cc72584e100be 0x164543858d0cb2 0x22a44068af30f7a 0x17e17a800b1c3a))) (q (q (w 0x19e01a89cd138d 0x2dc2708dff18fd 0x215c3d186730696 0x163402f865904e6) (w 0x1cfc006868b00ce 0x2c4068af300b2 0x372451b804f05ea 0x940d481ab0022)) (q (w 0x2b9c633405f801e 0x2734022816b033a 0x196446e858d046a 0x11ec2a486a50ce6) (w 0x17c68e89c7158a 0x6a4006804f05ea 0x28dc00780250356 0x444068af31b92)))) (q (q (q (w 0x22c4022404f8016 0x11ec1ee840b00bf 0x334c66880c7061a 0x19e6e4879d01ae) (w 0x372451b804f0722 0x6ac0d48011001a 0x460078025034a 0x222c03b81150065)) (q (w 0x17b476388851126 0x3aa012c0110002 0x44012800d0182 0xf9c4c740258002) (w 0x396468e89930d16 0x1f5c6e48a370bda 0xce61589c71bba 0x23415681ef0509))) (q (q (w 0x21a443a881710e2 0x6ac0d48032809f 0xce008800f004a 0xbd45f9858d0069) (w 0x340d480ef1a3a 0x15244e3880d15e6 0x6ac615803316f6 0x46008800f004a)) (q (w 0x3472012c34b0dc1 0x4402840338b36 0x444788931116 0x388449689cc80a3) (w 0x37743f98033138e 0x3c02881ab0352 0x778022 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953534495),(1,132504104665134),(4,98967590600839),(5,14698537099),(6,15705055338),(7,12953534624),(8,1080970025924190263),(9,86871619592222),(10,1753174),(11,3033037474736217297269997036726999103628779534),(12,8892267506061763010702),(14,7121168378863848710174),(15,12886425631),(16,71032878391035500738895987),(18,4198936680568979829021564071034905),(19,14362878139),(21,4381532852081048213366829793575056),(22,1058448728514551943),(23,1085493966584275117),(25,10201481305),(26,118207701368921),(28,510089633534891659451424956431),(29,14362820694),(30,127006479433759),(31,594280740135255582657244307514),(34,1425454),(35,512550097374003846338891350044),(37,62870636635070971071570062),(39,6125881981042496839604277747245084),(40,8855473089410235613239),(41,7584014415),(42,313095504809186272934324138565507451306119),(43,193140409412957761349448032266),(44,432),(47,936862535503831086),(48,118208171581585),(49,94568470151309),(50,111611974221965),(51,36225661804488668603966404615664771127),(52,8633913992795529773222),(53,119860794843279),(54,8855473096557060767802),(55,132506923524303),(56,11745353782),(57,128657022091467),(58,8523238031402069811246),(59,8855473089410235244599),(60,14315186873685653643364),(61,8855369462080464085023),(62,69823546688981662924677174),(66,579418507418003994566242222126),(67,118210050777247),(68,60152455449407383002261463232330252330),(72,1085497266796634158),(73,14351922699557398528015),(74,132506923589746),(75,1288072927828500487),(76,4169441598850420342861),(79,1085481321462358161),(80,50183022272990490130904799078968123439),(82,79724190687278),(83,1085481323139833991),(87,1058472368014614667),(88,8855405542561912447068),(89,1058472918911500319),(94,86743637538542289527496718),(97,747748126294438480562763456529),(99,6107562013),(102,596757829582493934543131246798),(103,16443154546),(104,7464206540633027911417273931735074),(105,8117508742071639507089),(106,7933054828629254611086),(108,529873097195042879278701723702),(112,62128245973047),(113,871540014160061324630161637407),(114,247615513059546832161640513561),(118,4243210559096877670478),(119,1080977172750073914),(123,111234531356220838533414989),(125,16175161431),(126,106394142933558412637519902),(127,12766200861180406939702),(128,579425458704573266893587611705),(129,856725237389638850566653927454),(130,1085463728806281351),(131,279804675418565555525444313122),(132,10201079856),(134,4746653347429375261962515408871454),(135,8633594198733307183159),(137,132504574402717),(138,4169441598850420310095),(141,131955220938839),(144,8670956116767175598102),(147,132504104468526),(148,1085496718316495055),(149,59485062437019639940410864918409609288),(150,1053963273715146890),(151,7932964726946336424000),(154,118210385412143),(157,360323707471863825),(158,1085496717980680366),(160,8892371099300700741833),(162,1585396276149215319),(163,72846304045474638944657577),(165,19442231328228242143259605249863049250),(166,7969808679346279465096),(167,1035945569690722358),(169,8043622682736775626895),(170,2028471244718340748745637368234018),(176,896302442387436676854827417644),(188,1892438),(192,47189622319132747471766728703616499741),(193,4362567736),(194,8892384588657092575347),(195,58830449360938),(196,720952),(198,35738087718941),(199,1753168),(201,856740954015643720688438272031),(202,19193389070),(203,11142914320168420458531),(205,8080606254972510920768),(221,11806974655895244832814),(222,80273610948643),(228,94018043199622),(229,98416089710726),(230,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(240,70730646877534465519370282),(250,8855473046523644223547),(251,1085496718249296071),(252,411078048925814595148352666896638757109794),(253,579425459663894030720105799722),(254,15839166579),(257,1085493968262267080),(258,69520872336584250657857686),(259,126455112851590),(263,15503728827),(265,70730646787462470421659686),(270,8671010148973494280327),(271,14647165205621519253576),(272,50032745373715),(273,70730204160229230425260170),(274,16443531378),(275,1080969474289565726),(276,517972787999858726),(279,264949393471234821048244518918),(284,925769),(285,10994520702001000833034),(287,10994736881380184383498),(288,102815948431406),(289,131954281152560),(290,34760307072611281124212767),(294,1085496717980688523),(296,70730646913613845308473515),(297,1053937981860438154),(298,1053944578930204810),(305,14765465781),(307,1085464273125564441),(308,10552618591734001754143),(309,193521630511183),(313,131952066846832),(314,132506587889869),(321,2373324204182447391987775830417430),(327,2109618211271182845205703991558178),(328,3948067152569081389070),(335,5608458773932340879376),(350,13208386732862775025702),(354,1058448728111824942),(359,247723820377620494),(360,7674777882601785966706),(365,72846451641933129982386291),(366,1540287703248658454),(367,108207716328598165709701184),(368,1040445325121503367),(369,8634112159971199967296),(384,102816485367922),(387,98968060182643),(388,1085469777194246313),(392,911196413060111146336152584222),(394,87421711597622),(395,13873626945170107465812),(401,1441214007528054825),(402,1080969474288771102),(405,5838921759),(411,10552618600523920760863),(416,8892393541424011288632),(418,27586980878749665626088987342541916282733447168034),(422,4362534960),(424,8080619722334240235534),(426,1080977172749492282),(427,11806758473767282212910),(429,486447589735653418),(430,886435798775119739300476305455),(431,8486430094597690875946),(432,579425459774628592790428836040),(435,318540521099832605864570118345341121191942),(444,94015962177591),(445,581888338956221946707763904543),(448,16175169712),(463,13651581469692189794354),(464,71032915284523648158122098),(466,157235464626187),(468,1805998431794724936),(471,131955220480054),(473,40805489613541234222686242),(474,14228750536),(476,47834058006550),(477,5906030617),(478,12987588811659330846774),(480,103375480398456633684475911),(482,11142189240628413808657),(483,12027664488512367419398),(484,34760380900121621943738446),(490,8560329705973458714759),(494,517972784979566639),(499,13578388967448585756751),(505,475421871493868427837397090368),(512,450585),(529,1085496716370075823),(533,134704470073458),(534,995415378242396298),(535,8634067138824709456076),(537,15503671388),(541,720663361822449710),(544,87421308575798),(546,113813212414094),(548,579425457007256649777099096111),(549,8539434249679097091350955622326294),(550,995410430440046736),(551,7084387457061372747818),(552,435806883542358030672054009992),(553,1099002567986659442),(554,1058470170803527726),(557,933974),(561,5302231054),(563,1504245711217672206),(564,2332742054721878693805620354924578),(566,129754922918058),(584,1067416340786896938),(586,132497057185841),(590,132505379938449),(591,129208120270962),(592,15436791923),(593,1974445),(596,479134189678546691000853255083862912155677),(598,1892466),(601,131955758317622),(604,5301985311),(606,846823530906807084781516021815),(607,120410819158130),(610,1080992565510373491),(611,15201202598601982222361),(612,842271545871089778),(615,1080969474289106974),(620,8892118861434395500689),(625,70730646814484620961644603),(627,15705333875),(628,106115221037136),(629,132506923311279),(631,69520318695538267999698986),(632,16442949781),(638,1540279456911474758),(640,1540279456911376406),(643,134705409581170),(644,1058466323385409678),(645,16175161393),(649,6862873406341162418231),(650,503677390377333134855795681088208059965490),(652,193519885615129),(655,132506922262583),(657,1747451637243011144),(659,119311441690777),(663,113643233369846693596069960),(664,1080981572139040826),(669,190221686366282),(671,1288077325875011598),(672,71031734548770148672716938),(675,16443138162),(680,886435798775146760898240577583),(684,106115422871711),(688,14295474290),(689,7600770207383070752783),(690,1085494517749325969),(691,34760307072588737579048989),(692,463918595676954641),(693,23622967369),(695,1558308699163549783),(703,15436898419),(704,767611684168065468537604784168),(705,23623073880),(706,23623073872),(707,23623041104),(711,194620672491619),(712,194621209395299),(713,579422437386274564424498511987),(715,15705358563),(716,1859799),(717,1761394),(722,124806650757288),(723,1085497268005109960),(724,14698586226),(725,14161436787),(731,869292046606909470),(734,15839436981),(735,8633913987295756763182),(737,130307833077937),(740,72543186971193615299428494),(741,513472486840238167),(749,8892398117600668303566),(751,13282160193960348811304),(753,995414279334707350),(754,132502963028024),(755,6107627549),(757,131957033337000),(760,129757003456668),(761,986393881107906624),(772,936862535235395729),(783,62129319895096),(785,102816418185331),(790,62128313081912),(793,1035890594042019894),(798,8892389113697733558387),(800,1085497266998477000),(801,23623073817),(806,105562780409872),(807,132506923630792),(808,132506923212914),(815,102816753729651),(816,10201202742),(818,8855473096552094556231),(819,134702188085363),(820,1675403390463148084),(824,8855504637148823773299),(830,70730646814484620961644594),(832,102814874386546),(833,753689),(834,14765432946),(838,1666451723256750181),(848,1080992565845917811),(853,424),(854,38881764783980527273555598888438849542),(855,1053969871657287846),(860,1823976541990764550),(861,1841990940500246534),(862,15089887040847405711394),(863,712760),(865,481918149437308975),(866,3514655),(868,1085496718316494993),(869,129206173704365),(871,4192868166082646548943133604822734242083971126),(872,105563720179742),(875,3318031),(877,712784),(878,5839118353),(879,421967084667289578646179748031015021772834),(882,463901001343385614),(886,11437445244293988343833),(887,3514653),(889,105560767512640),(892,932341891634380959),(895,121510599188622),(896,1769969634775760968),(898,117581244339748101895807014),(899,5906227217),(903,3350823),(904,134156593750236),(905,11031603344631304355874),(909,3350827),(910,120410617757896),(911,8670987648569691291822),(912,58830046847055),(913,62126769496111),(914,63228026216477),(915,702624769896013878),(916,12618090910408166268998),(919,7342801794834034060705374474338346),(920,2028377149487147582856308617043978),(923,132506990739537),(925,1085481323139809415),(927,3547447),(928,132505379938511),(929,111230030877634737438457904),(930,157236001693727),(931,62129386946608),(933,96218677321870),(936,247606446115881701997610811420),(938,80273610948709),(941,33853944681719847509622818),(943,3547457),(945,856720400726904492196532707392),(947,936862535235256395),(949,1824012830304206920),(950,1837523629186318408),(951,711649014735487006),(955,1035908187906162790),(958,34155954825249611701420046),(961,3514703),(966,98967590625448),(968,15503671376),(970,3514711),(971,61484056442545548688442607980019204146),(973,8855477592460106407994),(974,3514715),(975,30226576990133590396829724),(976,810744151738220686),(977,1080944184179867760),(982,8043483057952845250653),(984,1053922586415644778),(985,175926223011895),(988,1053944579131490446),(990,3449191),(992,15839404232),(993,8670951612621752713350),(995,132505379864733),(996,238047421784081),(997,1080959577744744504),(1002,32946032782360415232712738),(1004,1085466478256726191),(1005,16175161520),(1006,14351814606019314769930),(1009,120958292951208),(1010,3210026235790281138190),(1015,62129319837744),(1016,1085460979356147758),(1018,1080969473349263407),(1019,157235464626193),(1026,1441187618846343197),(1028,292764765326139406),(1029,745549),(1030,420),(1031,31738103172507353634668578),(1033,1080966725443305584),(1038,35737886384145),(1039,1441284387680821303),(1043,226506979155985),(1048,102264782659642),(1052,120958292738163),(1062,15839486155),(1068,1085485721588998279),(1072,103371643763920228542201935),(1085,8486488679886492393677),(1094,810742502202261534),(1098,1080969468047753263),(1100,113813011087441),(1102,66499000662541577908961344),(1104,15503671385),(1106,103371201069098900751310918),(1108,3416427),(1109,105565598990393),(1110,113809185431598),(1113,7084387455963471814714),(1114,1085485721589465289),(1120,8855365002462174388271),(1121,1080990368231071791),(1122,12953542770),(1124,16175161437),(1125,8892195431967533416464),(1126,1085496717980942542),(1128,132503030603822),(1133,102815948423283),(1134,63225878470698),(1140,11142342363015744405542),(1143,8855301948774091194424),(1147,8855491060922825105507),(1151,117660227149882),(1158,901329760518984575620118863948),(1164,1747451636638908488),(1169,17531121683048928624328710),(1171,411077715827796721407849408258558233034758),(1172,14942074387581001416719),(1173,1837523629790265373),(1174,513472486840238168),(1185,113813010571345),(1186,684626312023171088),(1190,2292159901330677763915275879858205),(1196,193132550029904561722414415878),(1198,1035926881885814886),(1202,8855473078959908257814),(1203,202317723639887),(1204,8633913992795529773191),(1213,113652309221987349571502152),(1214,196819561537571),(1215,968387730009694353),(1216,113813010628689),(1224,62126769537071),(1225,131951596798041),(1229,2941215),(1231,3449209),(1232,4169428079802851983407),(1234,253966),(1235,414379548592275504),(1237,1080969475833340048),(1240,58031649444304682494451726),(1248,114363102478471),(1249,7785349176),(1250,131955221004380),(1251,720976),(1258,3481959),(1259,517972787932479526),(1266,517972787932512298),(1269,3547423),(1270,8634112156672665083962),(1272,1058448728514674830),(1273,11142297321521979711530),(1275,1441214007528063023),(1276,1080983767806247005),(1279,1734183115005848895502),(1283,193521630511121),(1284,12987489730268841107536),(1285,932356186829086879),(1286,11142315338119512449038),(1288,65289410679054060817121415),(1291,8043712770668483002454),(1293,1396151622304153638),(1294,132506923434153),(1299,132506923630800),(1300,7490080713748104462364),(1301,132506923581642),(1302,869297544836251801),(1304,963850593868234838),(1307,3514721),(1308,2892097),(1310,3481935),(1311,3449143),(1320,837756952402509882),(1325,3481903),(1334,26296534905579585715617823),(1336,23878351220449002249248790),(1337,8855148803294063091727),(1338,3449175),(1339,2810143),(1344,80273610948662),(1345,70730646913613844503167147),(1347,3547439),(1348,1441187618577834001),(1352,14362026038),(1356,648548036309671951),(1358,102815008604250),(1361,132504104665263),(1362,124807925784691),(1364,3416411),(1368,1062978719843836079),(1369,8486340029205837258813),(1371,517973337956999210),(1372,1612350795918393382),(1374,2398328957551734079502),(1376,927821796849270862),(1377,1085481323140030609),(1378,753752),(1379,8633787858466026315806),(1381,1612345298024587305),(1387,132505715417264),(1388,3481969),(1395,1040445877024571527),(1397,13429720619805338624043),(1398,1540278906014588953),(1400,3481963),(1401,3449203),(1405,70730204160208885702017159),(1407,932341891634348167),(1408,7490220366573608378526),(1409,1035947767102824487),(1411,1558304301117038671),(1413,968387732895285383),(1414,105563719933982),(1419,968380033428299918),(1421,1657386792527921231),(1423,13960339595),(1429,1035941726299480203),(1430,1860050425496748082),(1433,1053947873034969143),(1436,8486466158039661658246),(1439,8892393607395178717240),(1440,129207784562893),(1441,16175030477),(1442,3154370577),(1443,122105197422654854925770786),(1445,30790016974870),(1446,253974),(1449,247605539200129040543652315146),(1452,13208332681418425950255),(1455,15772434571),(1459,98967590600758),(1461,1441280536504778800),(1462,1612350795918622790),(1464,132506923581610),(1468,15838650461),(1469,753744),(1471,8080642292017880490119),(1472,50033685315613),(1473,23623073879),(1477,175926222856209),(1482,86865781162014),(1484,23623032912),(1486,1040428282691068039),(1487,1540278906819895321),(1488,96768432947246),(1491,65289927264466360981422215),(1492,968361891486376071),(1493,8892380109248801398926),(1495,87971601694743),(1497,106115221397649),(1498,4219216619733198971018831429992583),(1499,4169432583403486060591),(1504,1441187618577784849),(1506,481935743771099215),(1507,1035924132972314758),(1508,193521630543951),(1509,132506990485703),(1510,7584022607),(1512,16175161564),(1519,1085495067505336465),(1520,120960977551507),(1522,6980042808),(1523,869297543158374545),(1529,1666452816124461106),(1532,247606446115881703097323814922),(1534,893021),(1538,13097638680886774136866),(1542,932341341542989959),(1544,1058470171944280203),(1546,936862535235526815),(1547,111230030877649032968880176),(1552,8634058125027579117706),(1553,1053968764360220726),(1555,121510666248348),(1556,106115221364881),(1557,131955220938833),(1559,1040445326933483655),(1563,102815008604214),(1568,15502876726),(1569,932341891634348177),(1570,13356040359),(1572,128108541042822),(1576,12550750355),(1582,1630433368712503394),(1589,932341891634372743),(1590,1441187618846277661),(1592,1058470171944542378),(1595,13651113095330943262802),(1597,981897978934591576),(1598,26391433527334),(1599,11437499272096421175334),(1603,1040445877024710791),(1604,1053963823470960778),(1606,927828394320977935),(1610,103371644007153091394330706),(1612,7600923336362504347663),(1621,842269899086864518),(1623,238050106335263),(1624,517964540790112343),(1625,102816149790890),(1627,8855306452925152616608),(1629,864790096045736000),(1630,62127776210991),(1631,864793943463739456),(1634,1657386792527913008),(1635,87421443252359),(1637,129207784399021),(1639,927828388281180175),(1640,85772108242972),(1645,100953939941839588544659470),(1648,70730646931628243079741599),(1649,134156526633132),(1653,71032730812578761746538634),(1661,96768768532615),(1662,8892141388779454971934),(1669,321),(1670,16376537323),(1671,63777580441625),(1672,199018853261347),(1673,13355929156955920621615),(1678,14362542169),(1679,86871619870750),(1682,128104850071694),(1683,8634058125027780444298),(1684,4362567728),(1686,1085473625149415478),(1687,131955220422710),(1697,15705284811),(1699,13208386729564038815782),(1700,7121168379410651947062),(1702,1288072927291629590),(1704,108202698242195238399959087),(1705,132506923434160),(1708,4746653365566915461945481910894726),(1709,508955691529543697),(1710,936862535235526801),(1713,1085481323139948679),(1714,131954281152569),(1722,129205167063215),(1723,981871590655582346),(1725,1558304301049831453),(1727,16175038637),(1732,8043694749677467713692),(1733,1693417239149862968),(1742,986391134543929514),(1744,11437499272096421175318),(1745,1012665177679282908346349535261),(1746,1035941169227751463),(1747,1053945129088696492),(1751,1053944571010342955),(1755,1630433370859986986),(1756,1693410640334954551),(1760,8855364983772758269967),(1761,1441214007528095791),(1763,968367938397724810),(1764,428),(1765,2914801762269296582678),(1766,79169199742992),(1768,1085496716772778129),(1770,7637758287067730985106),(1771,1441231049958326319),(1774,413),(1775,4362526768),(1776,747805852612901954708832616486),(1777,981890282352779328),(1778,70730204196259672953536647),(1784,1040445877024596103),(1785,986393882181812288),(1791,765690008891220007),(1792,35738154893343),(1793,747778050492341194612722188326),(1794,1080977173152145472),(1797,91277847448039477437923375),(1804,132505849626805),(1805,63225945612343),(1806,416),(1808,25233760344),(1809,981902372550991895),(1810,347),(1811,26391433527310),(1813,113262583201849),(1814,810742502201499705),(1816,113259362050079),(1818,58827899101231),(1819,1085494517749522601),(1825,108203104088588605979025455),(1826,11437733490063571353655),(1829,134156526633141),(1833,70730204092622452745166912),(1837,1585380328733802588),(1848,62129319903288),(1853,1080972771884908625),(1855,111230030877649035384799279),(1860,131955757547609),(1863,788217356233130129),(1866,62871558931738411075223692),(1867,282280555275775397087943393303),(1869,203417369329699),(1873,8486466157489234174016),(1876,109412029908202684592807978),(1878,1085481322938507406),(1879,7637740263871517638790),(1880,11437499275394888933414),(1881,968370137823649937),(1882,1080966725577523312),(1885,12886147129),(1886,132503030800430),(1887,196820165517347),(1891,1080977170870444062),(1894,175932061524016),(1898,842269349062525062),(1900,1080990361922691111),(1903,132506923614408),(1907,71032730812568315580629148),(1909,193520154042445),(1913,29058392078),(1924,864774697177841687),(1927,8671005645373866885254),(1928,63228093358167),(1930,1558308699096408138),(1932,93469629595694),(1936,157233317142545),(1943,508955691529543728),(1944,62126769504303),(1947,1085497266461343889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc42b89930775 0x12b400780510352 0x347c4e340118022 0x1466e881b308f6) (w 0x15fc03bc4eb0279 0x37240288a3701fa 0x146008800f0002 0x14434580fb0075)) (q (w 0x15fc04a40518022 0x193a04ac01100ee 0x16ec03786a7184e 0x3c0d2861900ee) (w 0x2b60288011012a 0x144c3d282f51659 0x34342a486731cb6 0x6a403b858b17a2))) (q (q (w 0x254256800f0356 0x14605680510022 0x7946a3869118fd 0x11432c82cb00d2) (w 0x22040868ac705ea 0x1ef402c873f111e 0x4251880d15e6 0x2a1c050808480ef)) (q (w 0x144006807700b2 0x347c01240858022 0x3c04281b3107a 0x211a012c001111e) (w 0xb2c37c40858802 0x2861ee8044812b 0x128c0058255012a 0xb2c05d8018815b)))) (q (q (q (w 0x161c00cc47b0142 0x28dc04280ad00ce 0x6940d4800d1b92 0x144008800f004a) (w 0x27cc4a2849480cf 0x2a1c4e382350186 0xd2c14140ad80b2 0x15542468d0f022e)) (q (w 0x2b4438883310a6 0x271c3f9843d1c42 0x1140428ddd158a 0xec1288d1d012a) (w 0x3425180670b36 0x6ac0d4801100a2 0x960078025034a 0x1b6c01d80770b35))) (q (q (w 0x3c0d988190906 0x944428051001a 0x2f7a033c0110002 0x2f9423d88190b9e) (w 0x347c1a589c70e0e 0x22140088067107a 0x1c1a033c0250002 0x1de41188fd1062)) (q (w 0x25a410383091545 0x4425182cb00d2 0x1dc00680a100a2 0x3c03381a90356) (w 0x21a203bc02500a2 0x25640b8cd10e0e 0x2865cf88611095 0xec05084a50199))))) (q (q (q (q (w 0x271c63d847b0b36 0x396c2a480770066 0x946e48795146e 0x6940d581a900a2) (w 0x96008800f00ce 0x76000801d001d 0x1a1470c84e70281 0x271c23d8e37111a)) (q (w 0x15242a788891142 0x1e42019c0010866 0x19e44288190906 0x6cc41e8d1f04cd) (w 0x3c019806705b2 0x44251802500a2 0x76000801d10b6 0x271a019c0351a39))) (q (q (w 0x16b400680330032 0x3c0d4808500a2 0x44012801d095a 0xce3458d1c8033) (w 0x2e7c42584831029 0x10bc34584a50076 0xcc63d89c71686 0x28dc00c8e5b0a92)) (q (w 0x6a40288dc90f2a 0x7400781a50356 0x1e5a008c011004a 0x2b1c17a8da10216) (w 0x2bcc3de80590e7e 0xbd45f94019901a 0x961648044803b 0x112019c2490089)))) (q (q (q (w 0x7fc02240358172 0x19e05a804480a3 0x11203bc2930089 0xb2c0224085852e) (w 0x2b613b82528143 0x11205ac2470089 0xa3402240a98152 0x2ee05d80448173)) (q (w 0x11205fc28b0089 0x1ee402240c18512 0x15613b8054818b 0x112064ca0b0089) (w 0x2eac02240cb8e96 0x35e5e38044819b 0x112075ccb70089 0x33f402240f19966))) (q (q (w 0x3f6675804481f3 0x112086c9f10089 0x3054022411d99f6 0x4c66928044824b) (w 0x11209bc9690089 0x3034022413f9b3a 0x50e13b863c8283 0x4f20a4c2770e3d)) (q (w 0x3044022413d84ee 0x596655804482af 0x2a0a0b7cb9d0089 0x1e84022417784ee) (w 0x5f6773804482f7 0x369a0c5c6f90089 0x1c4022419184ee 0x666558804480e3)))))) (q (q (q (q (q (w 0x1120a3c1470089 0x310c022419d9aea 0x70e2118044835f 0x1120e2ceb30089) (w 0xb840224105820a 0x7662e48044838f 0x1120efcb7f0089 0x31ac02241e39d1e)) (q (w 0x66e0cd804483cf 0x1120f5cdd50089 0x150402241ed8fb2 0x7fe13b87ca83e7) (w 0x112100cce10089 0x2cac022420789b2 0x85657f8044841b 0x612016c02d0089))) (q (q (w 0x874022418584ee 0x86676a8044842f 0x112017c02f0089 0x3abc02240af815e) (w 0x21e04380448437 0x11203ac0750089 0x1a4022421d8ab2 0x8c62db804480d3)) (q (w 0x2592119cf0f0089 0xfcc022423d84ee 0x92613b82da848f 0x112125c2770741) (w 0x2c4022409f813e 0x93e1b380448163 0x112128cd5d0089 0x10ec5284045985e)))) (q (q (q (w 0x16646a4818e84a7 0x3c037814911ea 0x44000887f00e2 0x120c0d48660831f) (w 0x20840c7825591ce 0x443f800f0356 0x63e00888f30022 0x23ac12ec54f0d05)) (q (w 0x694431818f04cf 0x21fc00781a9108a 0x19220c7c0110002 0xc5c34285cf1a5a) (w 0x23d43b587ed0112 0x155c2aa847b091a 0x36bc2c38a070a92 0x23b403885250c86))) (q (q (w 0x6ac41081a510c6 0x21fc00781a9108a 0x37743f987a50002 0x63c2f68e1d1152) (w 0x69443182670022 0x21fc00781a9108a 0x1f2044c0110002 0x5447585190016)) (q (w 0x3774345825d0f4a 0x21140d288630112 0x443f800f0352 0x6ac41082550022) (w 0x44000887f001e 0xac418c81d08003 0x1a643d980990ed6 0x1474290838f0646))))) (q (q (q (q (w 0x377473887570fe6 0x4441888b10f2 0x223c58688930ba2 0x3e2f68001003e) (w 0x1a743fe8a3704d5 0x147c44140118ba2 0x3e0078001003e 0x2ae203ec1450029)) (q (w 0x62c30481ef076e 0x11ec247829b104a 0x181430686350c6e 0x1f5c3de83790ba2) (w 0x246c48f8ddd101a 0x15fc007800111f2 0xfe000803e8113 0x7940f780bb0109))) (q (q (w 0x7d439f829b1436 0x26617a80591bbe 0x68c73d89930b0d 0x2140cf80370342) (w 0x1e941c7829b023a 0x26401f418b8eae 0x187c485403f801e 0xfc0444099920e)) (q (w 0x212010c00f0042 0x31fc1a681e50536 0xd1c01fc0590e7e 0x24420c7c0bb0113) (w 0x246c48f8e05022a 0x20a20cfc001122e 0x362c15c85a3022a 0x2a40e48c2b04e6)))) (q (q (q (w 0xa6c01f807700ce 0x230c6ef81f5015e 0x37743f983470bda 0x16439f8a1b03ca) (w 0x17b40cf806d05ea 0x113a010c021001e 0x15fc5b8822b0002 0x208a010c0210a3e)) (q (w 0x20c4391803f838a 0x37747388015104e 0x23e448589070132 0x244a036c0011156) (w 0x245c2e580778b36 0x1c1204cc0011236 0x174440680790f7a 0x404c891e80f3))) (q (q (w 0x38422d41158042 0x23bc0c5821a834b 0x46ee81a504e6 0x45401080bb068e) (w 0x2eba0d4c00f015e 0x23bc11e80ab0346 0xd1c000872303fe 0x4560d48115001e)) (q (w 0x6940cfc5ed033d 0x23ba0d1c021022a 0x19c0008ddd0316 0xd1c0d182730f46) (w 0x3c0578115033e 0x454461819e8317 0x7dc09241158316 0x62c24b87c08317))))))) (q (q (q (q (q (q (w 0x3e00781150c32 0x11ec24188cb1aa5 0x44888517138e 0x145c1a08b988317) (w 0x3c28f818a833f 0x8408a859b002a 0x11ec5cc8076801f 0x1ef42da85cf144e)) (q (w 0x162c6e4880d146e 0x448d81ef027a 0x147c08a800f0042 0x18447f400f822a) (w 0x1de0f28f188043 0x2bb208ac1351225 0x78c423418b8b62 0x79419c810b022e))) (q (q (w 0xa6c15c80851046 0x45e02c873f069a 0x68e2d1859d0cb1 0x45c15c80a91045) (w 0x234404f4117869a 0x6960d38206813f 0x6a6000879b11f1 0x133a0f1c19b1105)) (q (w 0x5ac10d41f78a2e 0x114345801503ee 0x2452022c00b084a 0x1a340c780ed81da) (w 0x3c2d6880d15e6 0x7dc00a84570002 0x2cc0d48045002a 0x3c3458001001e)))) (q (q (q (w 0x14c46ad803e808b 0x447c88b301de 0x2cc44083551216 0x68412340ef8002) (w 0x1a2c007415982b2 0x247c0298910831f 0x46e022811a80a7 0x7dc08d80a90111)) (q (w 0x2cc02280ef00a6 0x63c00a8001001e 0x82c0df86de808b 0xd3463f837506e6) (w 0x68c02c873f0306 0x22617a880d15e6 0x2a640f8a39033d 0x52077c1a104a5))) (q (q (w 0x3ee007868b01f6 0x41924045808a 0x2f340a280ec8237 0x247c48b851700a6) (w 0x5140c78014828b 0x3c2d68ddd0f4a 0x1fd412141458002 0x184477418f8002)) (q (w 0x3c059811b031e 0x51439183470002 0x3a240c440b3808a 0x1141a387230166) (w 0x1822022c0fb028a 0x12b400740b38936 0xaac31b400f808a 0x14442e88018808b))))) (q (q (q (q (w 0x7dc2678893002a 0x7c4478881161a 0x1b400cc00f0002 0x150c1cf8a2880db) (w 0x386c0648ab306ee 0x5ac10d815d006e 0x14cc0cd800b0b7e 0x3c4068af30002)) (q (w 0x32605d845705ea 0x3c06483790401 0x2dec2a48bf28193 0x20345798e0505c6) (w 0x24ec1f3896a81f7 0x37743eb87a512e2 0x2c45c180148237 0x2034579801c8163))) (q (q (w 0x742a480b0803b 0x1e9408d81f50b1a 0xbd406480fb1bba 0x4007801900da) (w 0x7647b896c8033 0x1544705862f1a25 0x246c48f891d05c6 0x2c439189708163)) (q (w 0x3874454801900da 0x164543880d0f7a 0x31fa064c001001e 0x1b0c0f78e0b070e) (w 0x2c406481f505ea 0x1cfc543800100da 0x22a440687bd00b2 0x6600c800f1c3a)))) (q (q (q (w 0x78c34580ed0029 0x1b648b85ad08ae 0xf4036805302f1 0x5e2029c0010032) (w 0xf44558881022e 0x242c02980190002 0x16b41a38088807b 0x6600c8053007a)) (q (w 0x1d5c48588ab13ed 0x6400088f91bba 0x3c1ee891c807b 0x14e00c803d0002) (w 0xf744b882ab16d5 0x40298ddd0eae 0x6601e800f0032 0x209c47f803f1061))) (q (q (w 0x23e400f88b31102 0x1c8c4858ddd0002 0xf600088f91216 0x264070801908b5) (w 0x642cd403f8032 0x10f426d880e80a7 0x2e0c5cc8db91386 0xdcc02980151d12)) (q (w 0x35946ef87b304c2 0xfc45f896d123e 0x1fcc3d28757007a 0x6425680011bba) (w 0x1a475d8e448033 0x23e400788d1034a 0x400f88830032 0xfe05d80c4807b)))))) (q (q (q (q (q (w 0x19f448d82e30a29 0x271c00a85110d16 0xfc48884831732 0x31fc6d081e50216) (w 0x23e46ee87a505ea 0x2bcc3de80590e7e 0x14e000800f101a 0x78c6f184330201)) (q (w 0x1a2c271406d8002 0x2e644e380150d26 0x14c03689110906 0x37743d2801f1106) (w 0x1cfc01e882511f2 0x64251800f00b2 0xfc48840538002 0x31fc29281e50e0e))) (q (q (w 0x14c0ac8ebb1092 0x16439f803d104a 0x7c441800f0946 0xf600088f90032) (w 0x378c24181e31221 0x220c0d28159104a 0x2f940c58338807f 0xfc75d88491e12)) (q (w 0x1cfc3ca86db158a 0x246c28b80591b92 0xf42cd84ad002a 0xf6000801f0032) (w 0x247401e83dd11f1 0x166c01fc001001e 0x2094040804a80a7 0x382c06186e50536)))) (q (q (q (w 0x32ec379847b046a 0x1b6c5c185490d0a 0x128c0d08053002a 0x28dc00f888311f2) (w 0xf402c8a871b92 0xfc0078019123a 0x19444e404b8002 0x69c06f80dd0082)) (q (w 0x1b9414d88250102 0x11ec11a8e0b0186 0x1b66438df28083 0x177c4bd81cf0cd1) (w 0x1c0429787eb0f8a 0x1b4488856b0752 0x378c2aa80411236 0x2e0c23d843d0a92))) (q (q (w 0x14c00a85170db6 0x128c315804b10ce 0x7c441891711f2 0x37743f98dc9146e) (w 0x247401e8059150e 0x401f800f0032 0x246c37681148083 0x212425680590e7e)) (q (w 0x401e803f0082 0x1db42448b7a807b 0x21945c586bd1256 0x71407782eb1046) (w 0x20c428e85211436 0x1a42f281e511fe 0x1d5c39f829b04c2 0x377402c8ddf0306))))) (q (q (q (q (w 0x3c00c803d0946 0x22044558903113e 0x1a201fc001003e 0x286c6ef81e50536) (w 0x1cfc01e84a3001e 0x6401f82f500b2 0x62428b845a807f 0x11ec5cc4041961a)) (q (w 0x1a409b8c490c92 0x37746ef87a50536 0x5425684a3001e 0xf400c803f0b36) (w 0xa6c28b85e4807f 0x541a380191bbe 0x2202025c59b007a 0x400f889107ba))) (q (q (w 0x37a029c03f001e 0x13437281ad0102 0x1f1c24e888f1a3e 0x14c2b084ad0312) (w 0xd3440c885b0536 0x2c3401e8a89100a 0x37743ab8881046a 0x7c00c803f1122)) (q (w 0x2372026c00f0002 0x1792029cc7f04f2 0x13402988230042 0xa6c02c873f103a) (w 0xd1c00c803f1bbe 0x58455b4021807a 0x175c011892b045e 0x84c07382eb0d7a)))) (q (q (q (w 0x24244f6886506ba 0xce450d889f1206 0x3c55981ef18fe 0xd1c0c180190c56) (w 0x20343de80590e7e 0xa8c14e8e1d1152 0x22842f2400f9bbe 0x641a38021001e)) (q (w 0xf401f8ddf0536 0x20c0ca400f8096 0x21fa00cc05913d6 0x86000801f001e) (w 0xf6010800f00e1 0x34201fcd591841 0x22547988ddd0fae 0x23b447a804b91e2))) (q (q (w 0x400788e31136 0x732026c5ed007a 0xf40a4800b02d6 0x1744f2863280a7) (w 0x209c3b6809d0a3a 0x283430786d70472 0x2a1c02286bd03a2 0x7a41b983750fae)) (q (w 0x377402c85d103e2 0x23cc44a82ab18fa 0x23b447a8daf11e2 0x3c47188e11136) (w 0xf4000801f08ae 0x18342d3401f809a 0x1364e0840b0bf2 0x160a034c00f0629)))))))) (q (q (q (q (q (q (q (w 0x20142a780c70302 0x28dc3778377031a 0x1b66ee87571b92 0x238c036806910c5) (w 0x23b444d88e10002 0x3c010805311d6 0x218c1bb8e3480a7 0x238400088e300d2)) (q (w 0x52034c03d001e 0xedc42285010266 0x271c23d8477098e 0x37243ca8ddd0882) (w 0x1a447940838216 0x14e007802100a6 0x11e2034cd631dbd 0x14441ec850f00e6))) (q (q (w 0x20c36d89c7002a 0x13423d8493016e 0x358c0348daf11e6 0x238c70e80531152) (w 0x7c01e800f0002 0x10fc575401f8042 0x196434880450e8e 0xd943db87d30b1e)) (q (w 0x2a1c57981f90d7a 0xdcc1ba83530fae 0x3cc46ee8059101a 0xd12026c2ab1322) (w 0x26447988a8706e6 0x238a029c2ab00b2 0x226c4708001009a 0x552026c00f11da)))) (q (q (q (w 0x8b41b98353087a 0x3cc411c8cbd0866 0x92c47580531322 0x238c2f685ad009a) (w 0x23b444d88e10002 0x3c47a803d001e 0x4a400f404d803e 0x23ac4648cb080a7)) (q (w 0x2284345803b00a6 0x4f2029c00f003e 0x7c01e8053093e 0x36dc353404d809a) (w 0x23ac0058a8117c2 0x22a423d83c9190e 0x38744e3803b0a92 0x16b422b868b0866))) (q (q (w 0x7c450802111da 0x36bc47984ad001e 0x13400f803d001e 0x13626a879e803f) (w 0x7c01e8d2f1979 0x3c47a800111c6 0x1a62408cbc80a7 0x1ce48a8de31e21)) (q (w 0x20d2041c6bd1255 0x1f52044c93b0dba 0x218c402818d069e 0x3aa421c88eb02ba) (w 0x23cc6d78d130bf6 0x1d5c57881431846 0x239c4788ddd0d56 0x447188e11136))))) (q (q (q (q (w 0x7c2bf8053001e 0x1b2404cc021007a 0x1dac5a3409d80a6 0x164c36784cd071a) (w 0x10f42a4834f0aca 0x1b6c5c186bf08f6 0x2642d6803b1522 0x28dc2b58b430fe6)) (q (w 0x239c6ee87571b92 0x4471803d003e 0x3c470889b11da 0x264345809d00a6) (w 0x2dec2b5804c813b 0x1e942318c6d138e 0x23415484830eae 0x23b447388211bba))) (q (q (w 0x3c00088e311c2 0xf4299809d003e 0x1ca422c8f14809b 0x1e5401d8a910db6) (w 0x7c4738dc90f3a 0x92466d409d801e 0x184410808d0906 0x1b451e8863013a)) (q (w 0x23b447388eb0d56 0x447188e11136 0x264010801f001e 0x136026803d00a6) (w 0x271a029c15d0041 0xdcc142813b002e 0xaa45c58483078a 0x23b44108dd7011a)))) (q (q (q (w 0x2a1c6ee86d90eae 0x24c233401780b2 0x13f429184b10a6a 0xec54883bf1706) (w 0x1e542b5801700c2 0x1aac6e487a5147a 0x447188eb1bba 0x239c476889b11c2)) (q (w 0x84029800f003e 0xd3c0414017807a 0x60c56282a3053a 0x271c23f8377031a) (w 0x23b444d859b1522 0x218c01e801f11ce 0x238400088e3002e 0x3c478804d001e))) (q (q (w 0x402684ac8003 0x1dba007c3630003 0x2046288017832a 0xcc2bf81570466) (w 0x20e41b8401f8002 0x182c00f80070a86 0x27ac000857f0066 0x2314000401f80b2)) (q (w 0x79403c891a8043 0x245c48f85f31e32 0x401985ed0042 0x1a545e6401f803e) (w 0x6ec6b28e2b1636 0xe146ee87570fae 0x182c30684250002 0x7c019857f0332)))))) (q (q (q (q (q (w 0x166c03e403b8002 0xf41f38e2a807b 0xe142f681bb1aca 0x37743eb87a50eae) (w 0xd1c0dd403d8002 0xec00f803d11e2 0x7e0008ddd0eae 0x224c6b2837b1295)) (q (w 0x41c288f50b36 0x24f43fb88368077 0x7641188c2b09d2 0xe5405f80250182) (w 0x9600082410d42 0x314401ec66719c5 0x401288db06e2 0x1b6c09589c6809b))) (q (q (w 0xedc07b847108f6 0xb7c11c85d10816 0x247c48d82e309de 0x37743eb891d122e) (w 0x115c3558af113aa 0x1860b3800080a7 0x77c23c86711099 0x5cc0e483d9006a)) (q (w 0x1d6a036c001016a 0xdfc0c3843906fa 0x745658ab70f66 0x22fc4b6887512e2) (w 0x27546ee875711ea 0x1b4250407d8d56 0x117c0ca406d803e 0xb8c277891105be)))) (q (q (q (w 0x275402c89eb1106 0x25345e440838d56 0x371c2938a10811b 0x1c742a4855d138a) (w 0x183420584a50d4e 0x163455b81870cae 0x24e115880d15e6 0x2d341d282b10e61)) (q (w 0x256c49c8ddf0646 0x24c478888f116e 0x72433984f10616 0x5cc3508ce3098a) (w 0x1644f58ddd0eae 0x4115806100fa 0x5407084b28127 0x184041807d0126))) (q (q (w 0x377a049c11b0456 0x1b4049408d811a 0x7c02c89eb009a 0x1b600080b50482) (w 0xaf46ff80810329 0x238c48f88831236 0x275402c89eb123a 0x22b403b40938d56)) (q (w 0x23c44798821057a 0xd5c6b28347104e 0x27546ee87570126 0x1644f5804d0d56) (w 0x1c6c11d40778002 0x1d0c31a892b04ca 0xe9411c85d11792 0x2444702808310ce))))) (q (q (q (q (w 0x245c48f88831236 0x27ac6ee87d70f4a 0x188a041c00f00b2 0x24e000860d08da) (w 0xadc49a8e2b051d 0x24c31a8cc51636 0x1f5c2e8897d01ee 0x1aac57889d51bba)) (q (w 0x2343d940938b1a 0x22dc4ad88711272 0x1d5c11c809311e2 0x40b38ddd0f4a) (w 0xdfc28e84a8811b 0x1ecc565856b0312 0x25b443a8d65003a 0x23d445f8963127a))) (q (q (w 0x37743d28757011a 0x46c04186ab13aa 0x1b403b800102ce 0x7c02c89eb009a) (w 0x1b61808000803f 0x2019c0330001 0x5d400040778992 0x2360b980008107)) (q (w 0x2049c1710001 0xdbc000409982da 0x2c60b18000813b 0x205fc15b0001) (w 0x57c00040c182d2 0x3161b880008187 0x2064c00f047d 0x2d400040dd8482)))) (q (q (q (w 0x37e5168000816b 0x2076ca9d0001 0x314400040ef986e 0x3ee007892281ef) (w 0x2075c0eb0001 0x32fc00040f181e2 0x3f607e80008203 0x2085c10d0001)) (q (w 0x3c5a9410d9b12 0x4a60078bf8822f 0x2095c00f1bc1 0x3c3a84133827e) (w 0x4ee0b28000826f 0x209ec3570001 0x197c000413f9d6a 0x51631180008287))) (q (q (w 0x20a4c17d0001 0x644000415588da 0x566409800082af 0x20adc19d0001) (w 0xb44000415d8386 0x58e162800082bf 0x20b2c1bb0001 0x115400041679996)) (q (w 0x5ae580800082d3 0x20b6c8db0001 0x7cc000415382a6 0x5ce106800082e3) (w 0x2016c02d0001 0x6140004027804e 0x5f610b800082eb 0x20c0c6810001))))))) (q (q (q (q (q (q (w 0xbc00041838432 0x6165f38000805f 0x2043c0870001 0x874000407580ea) (w 0x63610780008317 0x392000c24d0001 0x32c0bd400f801e 0x3a4611865c81cb)) (q (w 0x3ea073c11901ce 0xcac0a7405b80b6 0x52074c59b002a 0x3a447a859b195e) (w 0x253408340e980b2 0x8e46ef851d06fa 0x220c2678b9510b6 0x21fc44988791116))) (q (q (w 0x7c030802101d2 0x27ac19b81f6803f 0x842cd801500b2 0x2c3428b801081d3) (w 0x464498885111e 0x3252083cebd03cd 0x220a7c0150a2e 0xd4083873b1c32)) (q (w 0x98a0bdc01f005e 0xc08e8ad70bc6 0x2092001c3d30142 0x17dc3fb860d0122) (w 0xb8c48e88831222 0x2ed2048c0330456 0x2040458dcd093a 0x34a40ca8e2b0536)))) (q (q (q (w 0x37743ab8b950716 0x2052045c05913d6 0x12a45e08211053e 0x98404a8e5b0aaa) (w 0x308c0db8ecd08a2 0x3a6c32b81510b3a 0x98c2528673064e 0x143c01481e10d4a)) (q (w 0x2b5c042860d0bc6 0x1d5c1158381023a 0x20345798ddd0f4a 0x24404583d307c6) (w 0x1644f586ab15e2 0x38641d684a10006 0x5ec0178b4300fe 0x2d404681c90066))) (q (q (w 0x532014c01f00c2 0x6e46e380490a52 0x2d414d88d10212 0x223c63b88908093) (w 0x1a9425281950ce6 0xa42f1850f0102 0x244024811d15ae 0x38641d683d30006)) (q (w 0x1aac578805913d6 0x7240bd880d15e6 0xcc03080b5011a 0x2242001c01f0942) (w 0x2040ca888f156e 0x1e340fe81050c1a 0x8ac00f802f0006 0x2340e4805913d6))))) (q (q (q (q (w 0xed2001c033016a 0xd43a0873b10f6 0x12fc21584528053 0x166c08380290012) (w 0xe0434f85da8053 0x114c067878d1d7a 0x1e542cd814f094a 0x2340e480291b92)) (q (w 0xbc2cb8003016a 0xe04e8033003e 0x2d9c04083471011 0xa6c07280f91976) (w 0x2e9a014cebd0142 0x1e945628e5b0a22 0x386425085491bba 0x5ec18f802f0fc6))) (q (q (w 0x50c06281450396 0x23409988d11d7a 0x126001801f0106 0x31403681ed01e1) (w 0xe00f80030092 0x7e01a8afb0429 0x245445180e31105 0x1e9447189171222)) (q (w 0x247a024c2391bba 0x259c49a403b8076 0x362c0d7883280c3 0x338c0ed8673188a) (w 0x35dc07a850f098a 0x144400f813b0306 0xd1c6ef862d0536 0x209c3f980dd02e6)))) (q (q (q (w 0x93a03fc0331bba 0x2d345b6801b076e 0x23c44758c23032a 0x1644f5889b10fe) (w 0x52042c6ab13aa 0x209c04280e100fe 0x7a03fc0331bba 0x1f46ef81590536)) (q (w 0x8ac0b9807f11ea 0xc02680530066 0xcc02c89eb0456 0x166c3a28014809b) (w 0x134074405391ea 0x14e0298892809b 0x1f60a2816b01d5 0x14ec128854901a5))) (q (q (w 0x26ac18f8c17006e 0x51414d81eb03ae 0x56c0a480c501ee 0x37746e487d70f3a) (w 0x102c302860d02e6 0x1f62bf860b00fa 0x7ac0eb80b915f5 0x31407b814501e2)) (q (w 0x134001807d02e6 0x271c797874280fb 0xdc23b847b0486 0xa6c03b81eb006a) (w 0x1f5c0ad80c501ee 0x1f401081731bba 0xd457d4037809a 0x31407b807703d6)))))) (q (q (q (q (q (w 0x5cc001807d006e 0x27ac0124037809a 0x239a012c03300b2 0x13647888eb1d52) (w 0x18c434c8b7916f5 0x18346ee87f30c5e 0x255c754893c80fb 0xd1c03e407f92da)) (q (w 0x13403f807d9bbe 0x9408d81fb0e5e 0x1aac578822b0066 0x3f2012c0370006) (w 0x377c441407f96be 0xf4062408590fe 0x9401ec16d01ee 0xc01b857f00fe))) (q (q (w 0xd1c1f388f0804b 0x17b402481651c56 0x1f5c3d280590ebe 0xc010803b1bba) (w 0x8201dc025006e 0x103c48c408b804a 0x17428e87dd12b2 0x46468885f90c5a)) (q (w 0x1aac578807d068e 0x6c6ee88270472 0x174158805a80bb 0x16e00d8ddf0232) (w 0x172c28e880b1d2d 0x23c41d788eb01fe 0x27ac5a6819500b6 0x1846e4879d00b2)))) (q (q (q (w 0x16e11c8ddd0fae 0x3b1c03e85d10c69 0x12402d887f111e 0x14c6ee87d70236) (w 0xdc045805913d6 0x96001803b004a 0x1694072806b1439 0x2dc430c815d02aa)) (q (w 0x9401bc02f0066 0x3c429403b8006 0x23c4447895b12a6 0x8ac0da8ab702fe) (w 0x3c419e80df0c1a 0x8400683950702 0xbc00180a1024e 0xe02007c0250076))) (q (q (w 0xa6c09e822b0922 0x1641a38ddf0ebe 0x1264a98955122a 0x183445a87c10c81) (w 0x13bc55b80538816 0x160202dc91b123a 0x1db438786bd05d6 0x256c4198411056a)) (q (w 0x183455b8d110bf2 0x1484087851d0702 0x1cfc578829b04c2 0x1aac6ef8e010312) (w 0x27c02d834700b2 0x12611580490942 0x2e437f812f0055 0x7ac3f1831f1092))))) (q (q (q (q (w 0x3dc0a18ebd0b56 0x3c406281450802 0x1284017809f02e6 0xd1c685813c805f) (w 0x17ea017c049005e 0x1aac57885f700a6 0x4a41578d288093 0x8ac09e834f022e)) (q (w 0x1643af8b8b0092 0x308c47188210032 0x27c01788ed11e6 0x31741c040198942) (w 0x1d7c578829b027a 0x2b1c02c86ab1bbe 0x223c4488b0d1106 0x3c001801910fe))) (q (q (w 0x66012803b013e 0xbe48a83470d7d 0x158401a873b0f8d 0x2a442f340498302) (w 0x1b42029c86311d6 0x5402480530656 0x3c00180190b36 0x213a00cc025013e)) (q (w 0x49c00784010366 0x9400188eb122a 0x183411581fa801f 0x126006838101e2) (w 0x25c110825f01f5 0x104c7298ea9074a 0x244448d891d05c6 0x1644f5800f11c6)))) (q (q (q (w 0x6400186ab15e2 0x43c0c4400f8076 0x8ac1c0860d03f6 0xd1c02c875f027a) (w 0x13411580f080b7 0x124007805b11e6 0xc3558af1004a 0x3732024c03b0032)) (q (w 0x3c1a68e2b0fee 0x12414d80a111a2 0x6402c89eb004a 0x1f3c10f8160801f) (w 0x3bac2fa890d04be 0x2b1c754856b0826 0x223c4488889110a 0x1e94578800f1116))) (q (q (w 0x18ac0018ddd0d56 0x3e01d8019004a 0x1ab2012c02f11d5 0x15ac2098eeb0782) (w 0x226c47988e71522 0x1e0c6ee87a5002a 0x129c1958dc90f2a 0x37243ca814f004a)) (q (w 0x1b442cd8021002a 0x3c010859b002a 0xe01d80190006 0x2502007c0891291) (w 0x66499882d0dba 0x1282012c5170489 0x1afa01dc003010e 0x2ccc35f40499c56))))))))) (q (q (q (q (q (q (q (q (w 0x16e0498002809b 0x1d0a02ec34702c9 0x49423d818b006e 0x17405780bb02e2) (w 0x1ebc3d4875f15b2 0x1c402d80871412 0x8140608ba10536 0x35c01680cb0282)) (q (w 0x5c4092847b0066 0xb600180af0176 0x1884365842d0d51 0x31403685070b4a) (w 0x1fc0e6806702c6 0x2bc0608ba1005a 0x16c01d80030066 0x17c1b0812c805b))) (q (q (w 0xde05d8d27010e 0x349c01b85c30f81 0x21c05d803f003e 0xc02d802d02e6) (w 0xd6c5fe8b06803f 0x8ac026802f0092 0xde6e4879d002a 0x26405f87ad1705)) (q (w 0x38425e403b8182 0x31ec6f187f1198e 0x37743d285171706 0xdc01d8dc90f2a) (w 0x37743d28071017e 0x7c02d8087002a 0xe001818b005a 0x25044988d7b10d5)))) (q (q (q (w 0x1eb42b7401f9292 0x30404c80bf01da 0xc741ca402d9462 0x6c5a64037860e) (w 0x6e6e486c5032a 0xee04680830eed 0x17341ff81310bd5 0x1441ed803508ee)) (q (w 0x13614d816e807f 0xd42e680cd08ed 0xf5201ac05107b6 0x364475405b8bc2) (w 0x17600a832b11da 0x7dc34584570b5a 0x60c046868b002a 0x63401984e7007e))) (q (q (w 0x1740fb403f8006 0x17600a85ad031a 0x546e486c504d1 0x89c026808480bf) (w 0x60c345805f031a 0x13601f8003011a 0x40a030c68b0005 0x13403080150326)) (q (w 0xfc6e486c50f3a 0x38643c6403f8066 0x1a2c01a805b028e 0xc046818300a2) (w 0xfc01984e701ba 0x48c3938e22809b 0x112a030c015169a 0x1d1409186f50a2e))))) (q (q (q (q (w 0x31042578b8080cf 0x5403388eb10c6 0x2224392885a80cf 0x1a2c00a818d00ce) (w 0xd40c180c3009a 0xc01f803309ce 0x60c028805a806b 0x18400180c30226)) (q (w 0xd434581470f1a 0x139c01f80dd0006 0x40a01fc04d0066 0x1a2c00a803f1c4a) (w 0xd402680330006 0x5a2019c003095a 0x10940468083039a 0x2c40eb8144806b))) (q (q (w 0x2a9423c403f8186 0x3dc0a9810d03d6 0xd401f8149018a 0xd60198003038e) (w 0x23401981cb0189 0x26ac0a2404d8106 0x5f4099805b831a 0x13602680030066)) (q (w 0x1fc0a985c70215 0xcc01a803f009a 0x16c5d040358006 0xc01a800702fa) (w 0xcac00a40078066 0x1a2c540876f006b 0x158c00b403f838e 0x1abc1888884802f)))) (q (q (q (w 0x3c6401880a500be 0x1f5c00b80510d16 0xfc6e48ddd0d8a 0x23404181330536) (w 0x5e00380330006 0x5c345845700b9 0x64c0bc40318006 0xc6e4879d0d8a)) (q (w 0x220c586813c807f 0xcc001818d007e 0xc402c875f002e 0x2c7c0e54007800e) (w 0x55406280f70c7e 0x71c0b680f10052 0x5e01980070006 0x234400a8e310109))) (q (q (w 0x634078868b0536 0x5c0018033000e 0x75a003c003095a 0x12b200bc08d0106) (w 0xe003800300ea 0x326475189b11105 0x9bc2624007802a 0x1c4c095402983fa)) (q (w 0x9f40ca403184b6 0xc6e486c51bbe 0x286c17b89288067 0xfe45d895f168e) (w 0x102c2348479114d 0x8a40c383b70b3e 0x26c01f858d13ae 0x296c37289f30102)))))) (q (q (q (q (q (w 0x203451f8eb10d56 0x13613d8dde807f 0xa1a01fc03f134a 0x2d1c08f822f1252) (w 0x377c104833905ee 0x25ac4ae83471436 0x3ac401f88b712b6 0x1aac52d84a30066)) (q (w 0xce001880d147e 0x14655b860d03f9 0x3ab202dc27f1de5 0x12e477988e70102) (w 0x14402d85b9076e 0x308c47987c91042 0x275402c803311e2 0x23a2019c0030d56))) (q (q (w 0x26444fb83430062 0xc8472540318556 0x15a028c1dd02ae 0x1d9c0c3405b87d2) (w 0x1fbc13f83b708f6 0x1aac4ea82bd16da 0x7bc63e405d8102 0x11dc0408e2680bf)) (q (w 0xa6c1da87411796 0x150c223842d09da 0x8ac35386a30fb6 0x2dc430c80011456) (w 0x30a2000c57f0006 0x186429883301be 0x29cc55c8239078d 0x19e35589d50006)))) (q (q (q (w 0x50c3058bb30219 0x20ec428856680d7 0xe6406f81b1109e 0x8ac02f829b072a) (w 0x1aec3b9806700d6 0x7bc04781190036 0x20400a850900c2 0x3c842bf8167032a)) (q (w 0x48c0888dc90d8a 0xc25c8001169a 0x17c75f88be80bf 0x44435589d500c2) (w 0x37243628b4d1e42 0x15fc0b380030002 0xcfc197892680bf 0x27dc6e182ab0646))) (q (q (w 0x22dc4ad896d1236 0x31c458581c880c3 0x19e5af808d084a 0x17c09a872300f5) (w 0x45a68123002a 0x6cc0c2405f8006 0x370c12d80c880e3 0x1c640388c991c06)) (q (w 0x20a442588a71252 0x23c02f8da51b82 0x44408c8f21032a 0x2d34362875714b6) (w 0x46e48ddd0d56 0x17e2f680030972 0xa6c11580370189 0x28aa03ac285050e))))) (q (q (q (q (w 0x3da03dc619109a 0x7bc37280750456 0x18d45fe853a80fb 0x11e4444847b0816) (w 0x2ae41db806708ee 0x15fc00088930ba2 0x1f5c6e4879d004e 0x223c35589d51bba)) (q (w 0x1ee03d88cc80ff 0x1fc64680710025 0x1aac52d807d0102 0xc02f888f03de) (w 0xc440f88928027 0x1d5c52d8a3f1d62 0x17b46ee86ab101a 0x4c441888b10f2))) (q (q (w 0xc02f888f03de 0x17e2de81fc8027 0x183430089810c69 0x35403585d100be) (w 0x23d4478802700ce 0x17e2bf8b410002 0x238c79880d11321 0x654410808100be)) (q (w 0x239c36287d71e42 0x17b425c8dc91bba 0x23c443f88ed1136 0x4c00088f50006) (w 0x275c2e980568027 0x20d440d805f9c86 0x16c2da406783de 0x275445f801d16b2)))) (q (q (q (w 0x275a00ec1ef0d56 0x24ec4538e4300b6 0x153c061887080b7 0x102c50b87770a76) (w 0x11d423b8b1f0076 0x1c4030849b10b2 0xc49c883310a6 0x170c23a80388077)) (q (w 0xdc0aa83971a86 0x274183831d1072 0xde040817501e6 0x20fc01cc46913ad) (w 0x1c4115885510a2 0x740288067028a 0x44435589d5006e 0x2472030c1ef011e))) (q (q (w 0x206a01fc1ef007e 0xfa423b80570936 0xfc72189d7076e 0xfe0f786ab13aa) (w 0x228a02bc1ef00b5 0x17a02dc1c1032e 0x3ac4018405f83de 0x16c02f895f123a)) (q (w 0x18402b803f003a 0x204047803b03de 0x65400a80e70222 0x2d3479084b90036) (w 0x2a1c6ee87570e8a 0x1e7402c873f13d6 0x203457987bd1b92 0x13401c401b8006))))))) (q (q (q (q (q (q (w 0x8c35c401d83de 0xd1c50d833905ee 0x3ac400e8285168e 0x8dc02c873f150e) (w 0x760f789d70072 0x220c03e80370079 0x7bc01c822b003a 0x223c43c888b1122)) (q (w 0xc02c8a870036 0xaac02e401b8026 0x38641e880168047 0x9d423b84750862) (w 0x23d424d8033163e 0x23c461188e30046 0x239c790882111e6 0x27ac0ca80810972))) (q (q (w 0x21fc009800300b2 0xa40a240178036 0x5c01b802380a2 0x21fc02c89eb032a) (w 0x4e00980030036 0x1644f5874502f1 0x1afc44340178026 0x5c0c68b0d0d16)) (q (w 0x269443f40178026 0x234540401b802e 0x2a441db88a5163e 0x20424d8df108ee) (w 0x37243ca887f1532 0x6c667868b002a 0xa600180170026 0x940238da31255)))) (q (q (q (w 0xd4c65e8b830916 0xc4c15588ed1136 0x23d40018f311322 0x238c6ee87a50052) (w 0x333c345818d002a 0x5c43f801b0102 0x2692009c0130006 0x5e43f8003199e)) (q (w 0x6e6a68a7705b9 0x167c2d0804512c5 0x24446f18bc8804b 0x3c444ab4029923e) (w 0x1a4460403193f2 0x255c4fc83b28067 0xcc46080250f46 0x1f5c6e48a370052))) (q (q (w 0x164543805b1bba 0x4fc3918100804b 0x1cc08a402981de 0x32f44fc85848067) (w 0x193201ccdc9146e 0x3cc40848cc7091e 0x25fc4c9403b8556 0x27e40ff8015158a)) (q (w 0xe401d8d650062 0x30401280290066 0xc04c8093017e 0x1cdc36d40258026) (w 0x9446686190b76 0x1ec58387b08063 0x7343d68dc90f3a 0x2fc04c80ed1582))))) (q (q (q (q (w 0x2019c0930182 0x5201dc0250d16 0x4c049803b0062 0x1afa018c0250002) (w 0x6201dc0151d76 0x55c41c85491e22 0x54251803b198e 0x304001868b0033)) (q (w 0x4c01280330126 0x1d8c48e403b8062 0x7201ec911122a 0x214442a8853107e) (w 0x23ac6bd88f2807f 0xfa022c8e710c6 0xc7c015403f8802 0x5140a185ab03b6))) (q (q (w 0x331c63d851102ae 0x4e404980bf007e 0xcc2518099015a 0x37243ce8045007a) (w 0xec00c8093017e 0x9400180330062 0x6600980930182 0x24c06080990059)) (q (w 0x10c16b80da8057 0x11ec2be8c7b0146 0x37243ce801f0db6 0x7400087b0803f) (w 0x7540de868b12ba 0x4043aa81d303ae 0x264012800301de 0x10c200ec0130182)))) (q (q (q (w 0xf6422284790002 0x26400e80b70d16 0x9400c80130126 0x18643e08ae6803b) (w 0x4c05b8d630002 0xf6c24982228003 0x26400084a115ce 0xac00980b70126)) (q (w 0x4c0128dc90f3a 0x312000c01d0032 0x30404c81cb0392 0x6ac5d440198026) (w 0x1f5c0638e7e803b 0x30ac1de804f1bba 0x28dc2bf80bf119a 0xc02c8a871b92))) (q (q (w 0x6400e868b0126 0x2c1a012c0130002 0x20e45818da50a92 0x8c01b817500ea) (w 0x1645438dc90f3a 0xc3458025001a 0x4c04980c10002 0x7f2006c001004e)) (q (w 0x76c18380c50c02 0x2c5c585847700aa 0x1a2c09c83d9003a 0x40018019016e) (w 0x6600980c1001a 0x2dec1db840b1131 0x3b43d684490a76 0x1e7406080bf0132)))))) (q (q (q (q (q (w 0x7634580931b92 0x6400e80b71bc9 0x4c00180990126 0x60008027001a) (w 0x4256400d8b36 0x3435f80148027 0x2a443f40199d76 0x4010401d8c32)) (q (w 0x369200cc0190043 0x8e5368abd0136 0x25b429f899b16b1 0x964498dc10cca) (w 0x244400384a506a1 0x3012003c0031932 0x29c42c88259067e 0x14fc05e89ff1b96))) (q (q (w 0x3b644b180250246 0x247c6e088bf127a 0x9600180011126 0x1c15583470045) (w 0x4400a80030246 0x17b40068015004a 0x1df400a40078026 0x23c466782ab1a5e)) (q (w 0x238c2cd88f511ce 0x4c0008003000e 0x540918120800f 0x145c4d04011801a) (w 0x220c586888f1126 0x17444a18bb6804b 0x2a4447a88f11502 0x54012801111c6)))) (q (q (q (w 0x1094005808d001a 0x1e0098003000e 0x46488801b1235 0x36e4011814b0d35) (w 0xee41a385170fca 0x1bd44cf809b059e 0x140200dc1231a9a 0xefc6a88a710d2a)) (q (w 0x29d43de801b03de 0x48c0018d4d0dea 0x142c011401b802a 0xc008801b1c56) (w 0x3400a81230c56 0x72008c013000e 0x540088883161a 0xa008c007001a))) (q (q (w 0x5a00dc8e70972 0x1e003806f0022 0x238c48d81ef00f1 0xc2f68001122e) (w 0xc39180118026 0x226c476804a802f 0xc2f68011002e 0xd447a40118026)) (q (w 0x4400088930b36 0x5e00680348023 0xd1c054402391c6 0x12e447340258c32) (w 0xc0068015004a 0x38b412b8136804f 0x28744d38353069e 0x1a9c3a08549167e))))) (q (q (q (q (w 0x443186510ac2 0xae476889b0c32 0xac0bf85f11dbd 0x3454880130c32) (w 0xaa479b88208057 0x54012802b0536 0xc0118027001a 0x1e00880070c32)) (q (w 0x2c3400e800d0029 0x1e00880071106 0x46667829111cd 0x2a0200dc0170035) (w 0x2342d48203014e 0x24b4410847b11ea 0x6c0058b450db6 0x166c47880151522))) (q (q (w 0xc000801711da 0x2b0c5b3400b8026 0x35fc34285610406 0x4447a854908f6) (w 0x14c2e58b830db6 0x20843d2800d002a 0x23ac4788b451bba 0x400b88ed11e6)) (q (w 0x2c00980070006 0x246a003c0010082 0x2d2c19d81ef068e 0x1f0a005c80d147e) (w 0xa2008c0990126 0x1c00c8003198e 0x209424787ee802f 0x6e3fa891b123e)))) (q (q (q (w 0xe4326848f0485 0x1fd4049801b03fe 0xc00380bf002e 0x331c00840178026) (w 0x1c82008c0190182 0x3b43d88ac10f5a 0x30466380bf0132 0x4400380930032)) (q (w 0x19474a4011800e 0x26459c83e103aa 0x25fc05f80b30936 0x331c06080110156) (w 0x4c0038019034e 0x24c0034011802e 0x309c22685a68033 0x6446682250e22))) (q (q (w 0x1c00080bf0c32 0x660098011002e 0x246c41285691221 0xd7c1c386be8037) (w 0xc02c875f1bae 0x7c27b8bc4803b 0x18c0078c7b005e 0x1dc251800b0012)) (q (w 0x264173806d008a 0x741158093018a 0x6c0248e1d1552 0x405f800d002a) (w 0xc0088017000e 0x3b7a004c0130032 0x2fc0378bd1184e 0x1c00b80090026)))))))) (q (w 0x270464486a48017 0x55c0af8547000a 0x1b6c251847b02ee 0xc000859b002a) (w 0x4c003800b0126 0x1080170012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h16 h31 h48 h55 h59 h60 h61 h77 h91 h94 h95 h97 h112 h123 h124 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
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
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z964 u91 91),(R u98 Z1838 98),Z2736⟩,⟨⟨Z300,Z3965,Z300,Z300⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2019 48),Z3001⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,Z1268,(R Z2195 u59 59),Z3491⟩,⟨(R (R Z694 u13 13) u16 16),(R Z1525 u62 62),(R u48 (R Z2457 u16 16) 48),Z3684⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3901 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),Z1881,(R u126 Z2788 126)⟩,⟨⟨Z330,Z3986,Z330,Z330⟩,Z1186,(R Z2059 u112 112),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z530,Z4076,Z530,Z530⟩,(R u82 Z1323 82),(R u60 (R u48 Z2240 48) 60),Z3539⟩,⟨Z804,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3746⟩⟩,⟨⟨⟨Z172,Z3921,Z172,Z172⟩,Z1051,(R u34 Z1918 34),Z2904⟩,⟨⟨Z353,Z4010,Z353,Z353⟩,Z1212,Z2097,Z3333⟩,⟨⟨Z574,Z4114,Z574,Z574⟩,(R u60 Z1398 60),(R u77 Z2309 77),Z3589⟩,⟨(R u18 (R u1 Z836 1) 18),Z1764,(R u123 Z2629 123),Z3791⟩⟩,⟨⟨⟨(R Z218 u13 13),Z3943,(R Z218 u13 13),(R Z218 u13 13)⟩,(R u18 Z1087 18),(R Z1979 u55 55),(R u123 Z2941 123)⟩,⟨⟨Z405,(R Z4034 u91 91),Z405,Z405⟩,Z1232,(R u98 Z2148 98),Z3417⟩,⟨⟨(R u77 Z651 77),Z4144,(R u77 Z651 77),(R u77 Z651 77)⟩,(R (R Z1445 u91 91) u124 124),(R u126 Z2374 126),Z3620⟩,⟨(R u82 Z914 82),(R Z1796 u97 97),Z2679,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,Z1850,(R Z2751 u125 125)⟩,⟨⟨Z308,Z3971,Z308,Z308⟩,Z1156,(R u48 Z2026 48),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R Z510 u66 66),Z4060,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1287 u91 91),(R u123 Z2210 123),Z3498⟩,⟨(R u77 Z704 77),(R (R Z1628 u31 31) u64 64),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3697⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1021,Z1894,Z2802⟩,⟨⟨Z334,Z3994,Z334,Z334⟩,Z1190,Z2067,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨Z534,Z4091,Z534,Z534⟩,(R Z1337 u94 94),Z2258,Z3546⟩,⟨Z809,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3761⟩⟩,⟨⟨⟨Z176,Z3925,Z176,Z176⟩,Z1064,(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z377 u16 16),Z4018,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1216,(R Z2114 u97 97),Z3341⟩,⟨⟨Z606,Z4119,Z606,Z606⟩,(R u60 Z1403 60),Z2329,Z3595⟩,⟨(R u82 (R u65 Z862 65) 82),Z1769,Z2636,Z3803⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3949,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),Z1985,Z2948⟩,⟨⟨(R u1 Z421 1),(R Z4039 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1236,(R u98 Z2157 98),Z3432⟩,⟨⟨(R u77 Z656 77),Z4148,(R u77 Z656 77),(R u77 Z656 77)⟩,(R (R (R Z1470 u13 13) u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3637⟩,⟨Z924,(R u34 Z1802 34),(R Z2697 u124 124),Z3842⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3885,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z983 18),Z1860,Z2757⟩,⟨⟨Z315,Z3976,Z315,Z315⟩,(R Z1176 u95 95),Z2034,(R u60 Z3086 60)⟩,⟨⟨Z518,Z4067,Z518,Z518⟩,(R u18 Z1297 18),Z2223,Z3508⟩,⟨Z724,Z1649,Z2512,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3911,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,(R Z1903 u97 97),Z2875⟩,⟨⟨Z341,Z3998,Z341,Z341⟩,Z1197,Z2077,Z3319⟩,⟨⟨Z543,Z4103,Z543,Z543⟩,Z1355,(R (R Z2275 u112 112) u124 124),Z3560⟩,⟨Z817,(R u98 Z1740 98),Z2604,Z3765⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3932,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1071,(R u98 Z1944 98),Z2921⟩,⟨⟨Z389,Z4023,Z389,Z389⟩,Z1223,(R u34 Z2122 34),Z3380⟩,⟨⟨Z615,Z4126,Z615,Z615⟩,Z1411,Z2336,Z3602⟩,⟨(R u18 (R Z900 u2 2) 18),Z1779,(R u60 Z2652 60),Z3816⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3955,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z447 65),(R Z4044 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1245,(R u98 Z2163 98),Z3460⟩,⟨⟨(R u77 Z660 77),Z4158,(R u77 Z660 77),(R u77 Z660 77)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 Z2396 63),Z3644⟩,⟨Z936,(R u34 Z1814 34),Z2710,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3897,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z997 82),Z1872,(R u126 Z2781 126)⟩,⟨⟨Z319,Z3982,Z319,Z319⟩,(R (R Z1181 u95 95) u119 119),Z2044,(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨Z524,Z4072,Z524,Z524⟩,(R u18 Z1306 18),(R u48 Z2230 48),Z3524⟩,⟨(R (R Z750 u13 13) u31 31),(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2538 u97 97),Z3733⟩⟩,⟨⟨⟨Z139,Z3915,Z139,Z139⟩,Z1043,(R u34 Z1911 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z345,Z4006,Z345,Z345⟩,Z1202,Z2088,Z3325⟩,⟨⟨Z556,Z4108,Z556,Z556⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2299 u13 13) u61 61),Z3575⟩,⟨(R Z827 u112 112),Z1751,(R (R Z2620 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3937,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),Z1959,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z401,Z4028,Z401,Z401⟩,Z1228,(R u34 Z2132 34),Z3392⟩,⟨⟨(R u77 Z646 77),Z4130,(R u77 Z646 77),(R u77 Z646 77)⟩,Z1437,(R Z2354 u62 62),Z3616⟩,⟨(R u82 Z906 82),Z1790,(R u60 Z2656 60),Z3828⟩⟩,⟨⟨⟨Z288,Z3961,Z288,Z288⟩,Z1130,(R (R Z2010 u111 111) u119 119),(R u60 Z2981 60)⟩,⟨⟨(R Z484 u2 2),Z4050,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1254,Z2179,Z3465⟩,⟨(R u77 Z666 77),Z1506,(R u63 Z2402 63),Z3665⟩,⟨Z941,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3868,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z965 u91 91),(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z302,Z3966,Z302,Z302⟩,(R (R Z1153 u31 31) u55 55),(R u48 Z2020 48),(R u126 Z3010 126)⟩,⟨⟨Z498,Z4057,Z498,Z498⟩,Z1280,(R Z2196 u59 59),Z3493⟩,⟨(R (R Z695 u13 13) u16 16),(R Z1526 u62 62),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3686⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3902,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),Z1886,(R u126 Z2793 126)⟩,⟨⟨Z331,Z3987,Z331,Z331⟩,Z1187,(R Z2063 u112 112),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,(R u82 Z1328 82),(R u48 Z2241 48),Z3540⟩,⟨Z805,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3756⟩⟩,⟨⟨⟨Z173,Z3922,Z173,Z173⟩,Z1053,(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z363,Z4011,Z363,Z363⟩,Z1213,Z2102,Z3335⟩,⟨⟨(R Z588 u16 16),Z4116,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1399,(R u77 Z2311 77),Z3591⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,Z2630,Z3793⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),(R Z3944 u91 91),(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,(R u18 Z1088 18),(R Z1982 u55 55),(R u123 Z2942 123)⟩,⟨⟨Z406,(R Z4035 u91 91),Z406,Z406⟩,Z1233,(R u98 Z2151 98),Z3422⟩,⟨⟨(R u77 Z652 77),Z4145,(R u77 Z652 77),(R u77 Z652 77)⟩,Z1447,(R u126 Z2375 126),Z3632⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,Z2680,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z971 18),Z1852,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z309,Z3973,Z309,Z309⟩,Z1158,(R u48 Z2028 48),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z512,Z4061,Z512,Z512⟩,Z1288,(R u123 Z2212 123),Z3500⟩,⟨(R u77 Z706 77),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2488,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3907,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,Z1898,Z2859⟩,⟨⟨Z335,Z3995,Z335,Z335⟩,Z1191,Z2070,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z536,Z4093,Z536,Z536⟩,Z1343,(R (R Z2270 u112 112) u124 124),Z3547⟩,⟨Z811,(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3762⟩⟩,⟨⟨⟨Z184,Z3928,Z184,Z184⟩,Z1065,(R u98 Z1938 98),(R Z2911 u128 128)⟩,⟨⟨(R Z378 u16 16),Z4019,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1217,(R Z2115 u97 97),Z3357⟩,⟨⟨Z612,Z4120,Z612,Z612⟩,(R u60 Z1404 60),(R u48 Z2330 48),Z3596⟩,⟨(R u82 (R u65 Z864 65) 82),Z1770,(R u123 Z2640 123),Z3806⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3950,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1095 18),Z1988,(R u123 Z2952 123)⟩,⟨⟨(R u1 Z426 1),(R Z4040 u91 91),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1239,(R u98 Z2158 98),Z3434⟩,⟨⟨(R u77 Z657 77),Z4153,(R u77 Z657 77),(R u77 Z657 77)⟩,(R (R (R Z1471 u13 13) u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3639⟩,⟨Z926,(R u34 Z1810 34),(R Z2699 u124 124),Z3847⟩⟩⟩,⟨⟨⟨⟨Z88,Z3886,Z88,Z88⟩,(R u18 Z985 18),Z1866,Z2763⟩,⟨⟨Z316,Z3977,Z316,Z316⟩,(R (R Z1177 u95 95) u119 119),Z2040,(R u60 Z3087 60)⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,(R u18 Z1299 18),(R u48 Z2224 48),Z3517⟩,⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z1653 u94 94) u95 95),Z2513,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3912,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,Z1905,Z2878⟩,⟨⟨Z342,Z4003,Z342,Z342⟩,Z1198,Z2080,Z3321⟩,⟨⟨Z545,Z4104,Z545,Z545⟩,(R Z1362 u31 31),Z2276,Z3564⟩,⟨Z820,(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3771⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3934,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1072,(R u98 Z1948 98),Z2922⟩,⟨⟨Z395,Z4024,Z395,Z395⟩,Z1225,(R u34 Z2125 34),Z3384⟩,⟨⟨Z616,Z4127,Z616,Z616⟩,(R u60 Z1412 60),Z2338,Z3603⟩,⟨(R u82 Z901 82),Z1781,Z2653,Z3817⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3956,(R Z273 u2 2),(R Z273 u2 2)⟩,(R u82 Z1115 82),(R Z2006 u111 111),Z2965⟩,⟨⟨(R u77 (R u65 Z449 65) 77),(R Z4045 u91 91),(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,Z1247,Z2166,Z3462⟩,⟨⟨(R u77 Z663 77),Z4159,(R u77 Z663 77),(R u77 Z663 77)⟩,Z1501,(R u63 Z2398 63),Z3651⟩,⟨Z937,(R u34 Z1815 34),Z2719,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3898,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),Z1874,Z2782⟩,⟨⟨Z320,(R Z3983 u91 91),Z320,Z320⟩,Z1182,Z2047,(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨Z525,Z4073,Z525,Z525⟩,Z1311,(R u60 Z2233 60),Z3525⟩,⟨(R u77 Z751 77),(R (R Z1657 u95 95) u128 128),(R Z2539 u97 97),Z3735⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,Z1044,(R u34 Z1912 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z346,Z4007,Z346,Z346⟩,Z1205,Z2089,Z3327⟩,⟨⟨(R Z562 u91 91),Z4109,(R Z562 u91 91),(R Z562 u91 91)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2300 u13 13) u61 61),Z3577⟩,⟨(R Z829 u112 112),Z1752,(R u123 Z2622 123),Z3786⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3940,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),Z1962,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z402,Z4029,Z402,Z402⟩,Z1229,(R u34 Z2134 34),Z3397⟩,⟨⟨(R u77 Z647 77),Z4141,(R u77 Z647 77),(R u77 Z647 77)⟩,(R (R Z1442 u91 91) u124 124),(R u126 Z2361 126),Z3617⟩,⟨(R u82 Z907 82),Z1791,(R u60 Z2664 60),Z3829⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3962,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1132,Z2011,(R Z2990 u62 62)⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,Z1259,Z2185,Z3467⟩,⟨(R u77 Z669 77),Z1508,(R u48 Z2437 48),Z3670⟩,⟨Z949,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,Z966,(R u98 Z1840 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z303,Z3969,Z303,Z303⟩,(R (R Z1154 u31 31) u55 55),Z2021,(R Z3015 u124 124)⟩,⟨⟨(R Z507 u66 66),Z4058,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1282 u91 91),(R u123 Z2199 123),Z3495⟩,⟨(R u77 Z701 77),Z1606,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3688⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3903,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1010 82),Z1892,(R u126 Z2794 126)⟩,⟨⟨Z332,Z3988,Z332,Z332⟩,Z1188,Z2064,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z532,Z4081,Z532,Z532⟩,(R u82 Z1329 82),(R u60 (R u48 Z2242 48) 60),Z3542⟩,⟨Z806,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3758⟩⟩,⟨⟨⟨Z174,(R Z3923 u91 91),Z174,Z174⟩,Z1058,(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z372,Z4012,Z372,Z372⟩,Z1214,Z2103,Z3337⟩,⟨⟨(R Z590 u16 16),Z4117,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1400,(R u77 Z2320 77),Z3593⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,(R u123 Z2634 123),Z3794⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3945,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1089 18),(R Z1983 u55 55),Z2946⟩,⟨⟨(R u1 Z414 1),(R Z4036 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1234,(R u98 Z2152 98),Z3424⟩,⟨⟨(R u77 Z653 77),Z4146,(R u77 Z653 77),(R u77 Z653 77)⟩,Z1452,(R Z2377 u112 112),Z3633⟩,⟨Z917,(R u34 Z1800 34),Z2683,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z972 18),Z1854,Z2753⟩,⟨⟨Z310,Z3974,Z310,Z310⟩,Z1161,(R u48 Z2029 48),(R (R u123 (R Z3068 u91 91) 123) u124 124)⟩,⟨⟨Z513,Z4062,Z513,Z513⟩,(R u18 Z1290 18),(R u123 Z2216 123),Z3505⟩,⟨Z710,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2499,Z3704⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3908,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1025,(R Z1900 u97 97),Z2871⟩,⟨⟨Z336,Z3996,Z336,Z336⟩,Z1192,Z2074,Z3317⟩,⟨⟨Z539,Z4095,Z539,Z539⟩,Z1344,(R (R Z2272 u112 112) u124 124),Z3553⟩,⟨Z814,(R u98 Z1736 98),Z2594,Z3763⟩⟩,⟨⟨⟨Z185,Z3929,Z185,Z185⟩,Z1069,(R u98 Z1942 98),Z2912⟩,⟨⟨(R Z379 u16 16),Z4020,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1218,Z2117,Z3359⟩,⟨⟨Z613,Z4121,Z613,Z613⟩,Z1406,(R u48 Z2331 48),Z3598⟩,⟨(R u82 (R u65 Z866 65) 82),Z1777,(R Z2643 u119 119),Z3810⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3951,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R u82 Z1103 82),Z1991,(R u123 Z2953 123)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R Z4042 u91 91),(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,Z1241,(R u98 Z2160 98),Z3451⟩,⟨⟨(R u77 Z658 77),Z4154,(R u77 Z658 77),(R u77 Z658 77)⟩,(R (R (R Z1473 u13 13) u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3641⟩,⟨Z934,(R u34 Z1811 34),Z2700,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3895,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z986 18),Z1867,(R Z2778 u62 62)⟩,⟨⟨Z317,Z3978,Z317,Z317⟩,(R (R Z1179 u95 95) u119 119),Z2041,(R u60 Z3091 60)⟩,⟨⟨Z520,Z4069,Z520,Z520⟩,(R u18 Z1302 18),(R u48 Z2228 48),Z3521⟩,⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2525,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3913,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,(R u34 Z1906 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z343,Z4004,Z343,Z343⟩,Z1199,Z2083,Z3323⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,(R (R Z1363 u31 31) u59 59),Z2281,Z3572⟩,⟨(R Z825 u112 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3935,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1074,(R u98 Z1950 98),Z2932⟩,⟨⟨Z399,Z4026,Z399,Z399⟩,Z1226,(R u34 Z2128 34),Z3385⟩,⟨⟨Z617,Z4128,Z617,Z617⟩,(R u60 Z1413 60),(R u48 Z2342 48),Z3613⟩,⟨(R u82 Z902 82),Z1782,Z2654,Z3823⟩⟩,⟨⟨⟨Z275,Z3957,Z275,Z275⟩,(R Z1126 u94 94),(R (R Z2008 u111 111) u119 119),(R u60 Z2968 60)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R Z4046 u91 91),(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,Z1248,Z2170,Z3463⟩,⟨⟨(R u77 Z664 77),Z4162,(R u77 Z664 77),(R u77 Z664 77)⟩,Z1502,(R u63 Z2399 63),Z3661⟩,⟨Z938,(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3899,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1000 82),Z1875,Z2783⟩,⟨⟨Z322,(R Z3984 u91 91),Z322,Z322⟩,Z1184,Z2053,(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨Z528,Z4074,Z528,Z528⟩,(R u82 Z1316 82),(R u60 (R u48 Z2235 48) 60),Z3536⟩,⟨(R u77 Z752 77),(R (R Z1658 u94 94) u128 128),(R u34 (R u18 Z2551 18) 34),Z3739⟩⟩,⟨⟨⟨Z158,Z3919,Z158,Z158⟩,Z1046,(R u34 Z1916 34),Z2898⟩,⟨⟨Z347,Z4008,Z347,Z347⟩,Z1208,Z2091,Z3328⟩,⟨⟨(R Z564 u91 91),Z4110,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1394,(R (R Z2302 u13 13) u61 61),Z3578⟩,⟨Z830,Z1754,Z2624,Z3787⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3941,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1082 18),Z1965,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z403,Z4030,Z403,Z403⟩,Z1230,(R u34 Z2137 34),Z3399⟩,⟨⟨(R u77 Z648 77),Z4142,(R u77 Z648 77),(R u77 Z648 77)⟩,(R (R Z1443 u91 91) u124 124),(R u126 Z2363 126),Z3618⟩,⟨(R u82 Z910 82),(R Z1794 u97 97),(R u60 Z2665 60),Z3830⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3963,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1135,(R u48 Z2013 48),(R u126 Z2997 126)⟩,⟨⟨Z489,Z4053,Z489,Z489⟩,Z1260,(R Z2191 u59 59),Z3488⟩,⟨(R u77 Z670 77),Z1512,(R u48 Z2446 48),Z3680⟩,⟨Z950,(R u98 Z1836 98),Z2732,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z967 u91 91),(R u98 Z1841 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z306,Z3970,Z306,Z306⟩,(R (R Z1155 u31 31) u55 55),(R u48 Z2025 48),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R Z509 u66 66),Z4059,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1285 u91 91),(R u123 Z2204 123),Z3496⟩,⟨(R u77 Z702 77),Z1617,(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3690⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3904,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1011 82),Z1893,(R u126 Z2799 126)⟩,⟨⟨Z333,Z3993,Z333,Z333⟩,Z1189,Z2065,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z533,Z4083,Z533,Z533⟩,(R u82 Z1334 82),Z2253,Z3543⟩,⟨Z808,(R u34 Z1719 34),(R u98 (R u82 Z2583 82) 98),Z3760⟩⟩,⟨⟨⟨Z175,Z3924,Z175,Z175⟩,Z1063,(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z376,(R Z4017 u91 91),Z376,Z376⟩,Z1215,(R Z2112 u97 97),Z3339⟩,⟨⟨Z595,Z4118,Z595,Z595⟩,(R u60 Z1401 60),(R (R Z2323 u111 111) u125 125),Z3594⟩,⟨(R u82 (R u65 Z859 65) 82),Z1768,(R u123 Z2635 123),Z3801⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3946,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,(R u18 Z1093 18),(R Z1984 u55 55),Z2947⟩,⟨⟨(R u1 Z420 1),(R Z4038 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,(R u98 Z2154 98),Z3428⟩,⟨⟨(R u77 Z654 77),Z4147,(R u77 Z654 77),(R u77 Z654 77)⟩,(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3635⟩,⟨Z922,(R u34 Z1801 34),Z2692,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),Z1855,Z2756⟩,⟨⟨Z314,Z3975,Z314,Z314⟩,Z1167,(R u48 Z2031 48),(R u60 Z3085 60)⟩,⟨⟨Z515,Z4065,Z515,Z515⟩,(R u18 Z1293 18),(R Z2218 u111 111),Z3506⟩,⟨(R Z723 u94 94),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2511,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3910,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,(R Z1901 u97 97),Z2872⟩,⟨⟨Z340,Z3997,Z340,Z340⟩,Z1196,Z2076,Z3318⟩,⟨⟨Z542,Z4097,Z542,Z542⟩,Z1349,(R (R Z2274 u112 112) u124 124),Z3559⟩,⟨Z815,(R u98 Z1739 98),Z2598,Z3764⟩⟩,⟨⟨⟨Z187,Z3930,Z187,Z187⟩,Z1070,(R u98 Z1943 98),Z2920⟩,⟨⟨Z387,Z4022,Z387,Z387⟩,Z1222,(R u34 Z2119 34),Z3368⟩,⟨⟨Z614,Z4125,Z614,Z614⟩,(R u60 Z1407 60),(R u48 Z2333 48),Z3601⟩,⟨(R u18 Z891 18),Z1778,Z2647,Z3813⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3953,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R u82 Z1109 82),Z1997,(R u123 Z2954 123)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),(R Z4043 u91 91),(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,Z1242,(R u98 Z2161 98),Z3456⟩,⟨⟨(R u77 Z659 77),Z4155,(R u77 Z659 77),(R u77 Z659 77)⟩,(R u77 Z1490 77),(R u63 Z2394 63),Z3642⟩,⟨Z935,(R u34 Z1813 34),Z2707,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3896,(R u1 Z91 1),(R u1 Z91 1)⟩,Z995,Z1868,(R Z2779 u62 62)⟩,⟨⟨Z318,Z3981,Z318,Z318⟩,(R (R Z1180 u95 95) u119 119),Z2043,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨Z522,Z4071,Z522,Z522⟩,(R u18 Z1303 18),(R u60 (R u48 Z2229 48) 60),Z3522⟩,⟨(R (R Z749 u16 16) u31 31),(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2537 u97 97),Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3914,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z344,Z4005,Z344,Z344⟩,Z1200,Z2086,Z3324⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,(R (R Z1364 u31 31) u59 59),(R Z2297 u61 61),Z3574⟩,⟨(R Z826 u112 112),Z1746,(R (R Z2619 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨Z194,Z3936,Z194,Z194⟩,Z1076,Z1958,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z400,Z4027,Z400,Z400⟩,Z1227,(R u34 Z2131 34),Z3388⟩,⟨⟨(R u77 Z645 77),Z4129,(R u77 Z645 77),(R u77 Z645 77)⟩,Z1432,(R u48 Z2344 48),Z3614⟩,⟨(R u82 Z903 82),Z1789,(R u60 Z2655 60),Z3826⟩⟩,⟨⟨⟨Z287,Z3958,Z287,Z287⟩,Z1129,(R (R Z2009 u111 111) u119 119),(R u60 Z2969 60)⟩,⟨⟨Z469,(R Z4047 u91 91),Z469,Z469⟩,Z1251,Z2174,Z3464⟩,⟨(R u77 Z665 77),Z1503,(R u63 Z2401 63),Z3663⟩,⟨Z940,(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3900,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1007 82),Z1880,(R u126 Z2787 126)⟩,⟨⟨Z323,Z3985,Z323,Z323⟩,Z1185,Z2056,(R u126 Z3220 126)⟩,⟨⟨Z529,Z4075,Z529,Z529⟩,(R u82 Z1322 82),(R u48 Z2236 48),Z3538⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3745⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3920,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1048,(R u34 Z1917 34),Z2901⟩,⟨⟨Z349,Z4009,Z349,Z349⟩,Z1210,Z2096,Z3331⟩,⟨⟨Z565,Z4111,Z565,Z565⟩,Z1395,Z2307,Z3579⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,(R u123 Z2628 123),Z3789⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3942,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),Z1971,(R u123 Z2940 123)⟩,⟨⟨Z404,Z4031,Z404,Z404⟩,Z1231,(R u98 Z2145 98),Z3412⟩,⟨⟨(R u77 Z650 77),Z4143,(R u77 Z650 77),(R u77 Z650 77)⟩,(R (R Z1444 u91 91) u124 124),(R u126 Z2365 126),Z3619⟩,⟨(R u82 Z912 82),(R Z1795 u97 97),Z2670,Z3831⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3964 u91 91),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1141,(R u48 Z2016 48),(R u126 Z2998 126)⟩,⟨⟨Z495,Z4054,Z495,Z495⟩,Z1267,(R Z2193 u59 59),Z3489⟩,⟨Z671,Z1514,(R (R u48 Z2456 48) u64 64),Z3683⟩,⟨Z962,(R u98 Z1837 98),Z2733,Z3864⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
