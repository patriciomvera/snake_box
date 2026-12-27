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
private def s2568399 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906250925) (lf 14295916693) (lf 3211591)) (node (lf 96216999387271) (lf 16443154611) (lf 778271) (lf 3219847)) (node (lf 711652314142883974) (lf 56630687948871) (lf 129207851638955) (lf 95668115193886)) (node (lf 811043) (lf 8707854109071898132620) (lf 1999084) (lf 15369453626))) (node (node (lf 10134560903) (lf 62125695688749) (lf 14564384979) (lf 3440987)) (node (lf 3288473615) (lf 3825655849) (lf 133606435250403) (lf 105562780467216)) (node (lf 10671595667) (lf 1035941177416278150) (lf 8855504637150434525356) (lf 1335350)) (node (lf 30239724216359) (lf 113813011087502) (lf 3514795) (lf 14362001475))) (node (node (lf 1138699) (lf 132503030849681) (lf 119311441666201) (lf 3506535)) (node (lf 5570453523) (lf 35738222026805) (lf 1612345848116068390) (lf 10200989720)) (node (lf 837756402579685514) (lf 15638012041) (lf 1990771) (lf 16241279011)) (node (lf 15637749927) (lf 132505178579089) (lf 3326245) (lf 126458199326806))) (node (node (lf 918828892453707914) (lf 63225878470707) (lf 6241869853) (lf 3506545)) (node (lf 47832447000599) (lf 12953518256) (lf 108807456308923179341512744) (lf 95667980976156)) (node (lf 10671538318) (lf 129207314768011) (lf 16443662517) (lf 12885426230)) (node (lf 102816082649227) (lf 133605092925651) (lf 3391803) (lf 128658296356966)))) (node (node (node (lf 1204363) (lf 25841409253391) (lf 16443482325) (lf 3457359)) (node (lf 113811198713999) (lf 31339772796951) (lf 6376054863) (lf 3408255)) (node (lf 5972893719) (lf 98530627489893313900199942) (lf 129207784521898) (lf 10603749406)) (node (lf 1859747) (lf 43435743043599) (lf 3129438) (lf 133053390143546))) (node (node (lf 13355835527) (lf 62126769446959) (lf 972895731106496662) (lf 3342685)) (node (lf 97316511015049) (lf 106115288703129) (lf 827491) (lf 119856431841296)) (node (lf 12550643859) (lf 5973286983) (lf 62129454063665) (lf 12886237248)) (node (lf 56628003266567) (lf 62127843434569) (lf 3211535) (lf 16107044931))) (node (node (lf 1155211) (lf 106114751733905) (lf 12765570287955625001034) (lf 3359083)) (node (lf 14161207443) (lf 35738221977629) (lf 15504007335) (lf 113259898847256)) (node (lf 981886983818330250) (lf 58829174317131) (lf 1666395641519816786) (lf 105564793733166)) (node (lf 15637881001) (lf 1728595) (lf 3359023) (lf 15369715802))) (node (node (lf 25840603750411) (lf 133602810945683) (lf 12839352759550854397980) (lf 3178869)) (node (lf 30238650327047) (lf 680003) (lf 1049465172316979368) (lf 10469531676)) (node (lf 253969) (lf 6241755211) (lf 1990871) (lf 14630469686)) (node (lf 8633859947400709554314) (lf 120410953375891) (lf 3277117) (lf 133056611369066)))) (node (node (node (lf 1105927) (lf 1360112928808026126) (lf 1761367) (lf 3342675)) (node (lf 96217938911367) (lf 1396146674501828630) (lf 761937) (lf 3539327)) (node (lf 101715094462601) (lf 127007486189767) (lf 59930564993069) (lf 10604027934)) (node (lf 1482915) (lf 12322848423038629232654) (lf 3260675) (lf 119859653066816))) (node (node (lf 7305658333200028598407) (lf 91880723694654925561987088) (lf 729175) (lf 3490145)) (node (lf 114910844559501) (lf 101716906541208) (lf 1876195) (lf 128652524994576)) (node (lf 14698373277) (lf 14564270279) (lf 1657386792259289136) (lf 14362632278)) (node (lf 1035923583082487970) (lf 7583965261) (lf 3490079) (lf 15369617486))) (node (node (lf 13624270987) (lf 8855234388183685070992) (lf 121510733439179) (lf 3244397)) (node (lf 117108257235091) (lf 4362575929) (lf 1908841) (lf 15369175064)) (node (lf 6241624093) (lf 58829979607051) (lf 16443662563) (lf 119858445107246)) (node (lf 58827026571307) (lf 63228026216531) (lf 3522863) (lf 133055537627226))) (node (node (lf 43432789794823) (lf 1482805) (lf 121510733389981) (lf 3252619)) (node (lf 84023517438318590189256710) (lf 1679561) (lf 58830516477995) (lf 10469810204)) (node (lf 532509) (lf 7315628109) (lf 7852597305) (lf 16107044918)) (node (lf 4094009387) (lf 1744981) (lf 3522881) (lf 4094009387)))) (node (node (node (lf 4764917767) (lf 96768768655502) (lf 12617996333166656897094) (lf 3473751)) (node (lf 6420178585566483398790) (lf 35737953558581) (lf 63229100089443) (lf 10939924496)) (node (lf 972861642219094152) (lf 127007083520135) (lf 15906726093) (lf 131951999451166)) (node (lf 1482925) (lf 114363102478534) (lf 3350935) (lf 128655746220096))) (node (node (lf 110511187370119) (lf 106114751783081) (lf 729173) (lf 3342691)) (node (lf 936845489248256136) (lf 172627352576050) (lf 1892455) (lf 86871619387416)) (node (lf 14698143883) (lf 15638077641) (lf 132506990739664) (lf 15704342563)) (node (lf 3825606697) (lf 114912858316945) (lf 3195173) (lf 133054732320846))) (node (node (lf 86321394720907) (lf 63225610018867) (lf 120960977617098) (lf 3375473)) (node (lf 954862087519248530) (lf 12953518256) (lf 7047274569) (lf 133051108442136)) (node (lf 120956816359564) (lf 129206375243915) (lf 7852679253) (lf 128654538260526)) (node (lf 90067113590792198824411146) (lf 102157552558725185994768402) (lf 3359031) (lf 15705350250))) (node (node (lf 87420906365067) (lf 7852204085) (lf 995415378645057692) (lf 3449251)) (node (lf 118208171548823) (lf 1630279) (lf 1630361895557480490) (lf 131951865233436)) (node (lf 10625612833327407104016) (lf 14832771277) (lf 206715971371064) (lf 113262180548666)) (node (lf 7315365933) (lf 7852499029) (lf 3227973) (lf 7315365933))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 14832836821) (lf 3342663)) (node (lf 113809185431687) (lf 12416622741) (lf 6376087639) (lf 3416479)) (node (lf 963853893275631750) (lf 47834057990151) (lf 129758144512202) (lf 10603642910)) (node (lf 1368227) (lf 1695823) (lf 1999068) (lf 126456320278586))) (node (node (lf 13355786375) (lf 35737416622121) (lf 14430134471) (lf 3490139)) (node (lf 5435957263) (lf 3825655833) (lf 1053968771944571042) (lf 9664225296)) (node (lf 10671595659) (lf 1035945575462789254) (lf 1974385) (lf 12482723875)) (node (lf 56628540153895) (lf 1712209) (lf 3547567) (lf 14630469699))) (node (node (lf 2885804043) (lf 106114751766673) (lf 119311374647496) (lf 3539303)) (node (lf 1220755) (lf 35738222026797) (lf 1612345298024710182) (lf 102264782405656)) (node (lf 981871590655541386) (lf 8560262142083443769480) (lf 64329148555347) (lf 16241680498)) (node (lf 12416589993) (lf 132505178546321) (lf 3211559) (lf 128657222615126))) (node (node (lf 1171471) (lf 63225610002451) (lf 51133398294557) (lf 3539313)) (node (lf 30238650327059) (lf 12953518256) (lf 132506789404873) (lf 10469425180)) (node (lf 4362330141) (lf 981897982156300426) (lf 16443416757) (lf 548918)) (node (lf 129205167055019) (lf 118211795902611) (lf 3473723) (lf 131956831289446)))) (node (node (node (lf 1335435) (lf 1360113478899417126) (lf 14832803989) (lf 3490127)) (node (lf 96217938911371) (lf 31339772698647) (lf 6376054815) (lf 3441023)) (node (lf 5973155865) (lf 98531217785703672605851654) (lf 1941613) (lf 113260301500446)) (node (lf 10773348927599370633250) (lf 12322848423588720623686) (lf 3162371) (lf 12885450816))) (node (node (lf 11208417415) (lf 62125695688721) (lf 1777753) (lf 3318163)) (node (lf 114910844559503) (lf 106115288604825) (lf 860261) (lf 9664503824)) (node (lf 14698127507) (lf 7047028807) (lf 1657386792527921232) (lf 1335363)) (node (lf 88859811084653856798556166) (lf 7583965263) (lf 3162391) (lf 16241279043))) (node (node (lf 13624254603) (lf 132504104607913) (lf 1558297154291458130) (lf 3391851)) (node (lf 1466515) (lf 11658617006051033448476) (lf 127008828350631) (lf 117657945423896)) (node (lf 981886983952547978) (lf 58829979639883) (lf 1666395641519816754) (lf 11677491246)) (node (lf 15637749897) (lf 50033618231379) (lf 3408175) (lf 126458467762266))) (node (node (lf 43432789794827) (lf 133603213598867) (lf 14832853205) (lf 3277173)) (node (lf 47830836371463) (lf 811075) (lf 1080992018976014504) (lf 113260167282716)) (node (lf 532511) (lf 7315497035) (lf 1892567) (lf 1876022)) (node (lf 8633913990596238000266) (lf 981902380739747986) (lf 3309885) (lf 133057014022256)))) (node (node (node (lf 1543626759) (lf 97318524510351) (lf 48934106587159) (lf 3359063)) (node (lf 113810124955783) (lf 1396146674501730326) (lf 729169) (lf 83572547584016)) (node (lf 119307280507017) (lf 113812943986823) (lf 13429720636300764741676) (lf 15369224222)) (node (lf 1417385) (lf 114912858300615) (lf 3285391) (lf 12885729344))) (node (node (lf 84122371432583) (lf 106114751783085) (lf 5973401625) (lf 3514795)) (node (lf 792713258540826760) (lf 1531963) (lf 1908965) (lf 131951059927056)) (node (lf 12550660243) (lf 15638012103) (lf 132507057856689) (lf 14631067738)) (node (lf 1035920284480454790) (lf 7583965257) (lf 3522847) (lf 126457662455886))) (node (node (lf 1400971) (lf 8855301943827363070096) (lf 14832853203) (lf 3309933)) (node (lf 117108525670547) (lf 4362575921) (lf 7584161895) (lf 126454038577176)) (node (lf 14832345237) (lf 120410416455883) (lf 16309313715) (lf 11677769774)) (node (lf 32438747488267) (lf 50033618214931) (lf 3244337) (lf 15435874405))) (node (node (lf 43433863536647) (lf 4094074931) (lf 14832853149) (lf 3375481)) (node (lf 87421443301523) (lf 1745097) (lf 1630362445917470794) (lf 15369207836)) (node (lf 204817) (lf 14027432139) (lf 7852466233) (lf 16241279030)) (node (lf 7315234859) (lf 5973385299) (lf 3547567) (lf 7315234859)))) (node (node (node (lf 4765048839) (lf 96218677297294) (lf 12617996333166656897046) (lf 3490135)) (node (lf 7600842263877932630150) (lf 3825655861) (lf 106993846205060452603936802) (lf 95667175669776)) (node (lf 972878684850667668) (lf 127008023109831) (lf 15906726061) (lf 133051511095326)) (node (lf 1876141) (lf 936862535504150670) (lf 3416479) (lf 131954281152576))) (node (node (lf 110511187435657) (lf 97318524493969) (lf 729161) (lf 3359079)) (node (lf 936845489248239752) (lf 172627352576042) (lf 57731273482311) (lf 10200834072)) (node (lf 14698373279) (lf 14027399305) (lf 132506990739632) (lf 15704809578)) (node (lf 7046832169) (lf 132505178595529) (lf 3227941) (lf 119861129461846))) (node (node (lf 95118293082253) (lf 63225878454323) (lf 1810525) (lf 3441009)) (node (lf 1237015) (lf 12953518256) (lf 7047274537) (lf 86871887822876)) (node (lf 1302559) (lf 129207314800843) (lf 7852679221) (lf 131953073193006)) (node (lf 90068884532266470469812234) (lf 102158438002440724053245970) (lf 3424567) (lf 16107044965))) (node (node (lf 96216999387275) (lf 7852236853) (lf 778331) (lf 3473785)) (node (lf 118207768879239) (lf 47834058006599) (lf 130307900334283) (lf 133051376877596)) (node (lf 319523) (lf 15906513101) (lf 206715166064696) (lf 117660227125306)) (node (lf 11879686315) (lf 14564368595) (lf 3260741) (lf 11879686315))))) (node (node (node (node (lf 1204359) (lf 26941189349415) (lf 16443449557) (lf 3359055)) (node (lf 96217938927759) (lf 16443187381) (lf 6376087631) (lf 3359103)) (node (lf 963857191810515078) (lf 56630151012359) (lf 129758144512170) (lf 102265185058846)) (node (lf 1400995) (lf 44535523139655) (lf 1933532) (lf 128655343566906))) (node (node (lf 10134610055) (lf 62125695688745) (lf 14430134423) (lf 3539291)) (node (lf 44533509398537) (lf 4362543157) (lf 1089997568963535010) (lf 113259361976336)) (node (lf 12550660253) (lf 1646665) (lf 62129722695729) (lf 12483584058)) (node (lf 30239724199943) (lf 5436465229) (lf 3383707) (lf 15435874371))) (node (node (lf 5033287691) (lf 132504104607917) (lf 1794139) (lf 3211625)) (node (lf 1237139) (lf 35738222026781) (lf 15638257863) (lf 105563317338136)) (node (lf 981886983952629906) (lf 1663051) (lf 64329148424243) (lf 11677384750)) (node (lf 11879653513) (lf 1080978823360118984) (lf 3260715) (lf 131955757547606))) (node (node (lf 25840603766799) (lf 92487031319405306755432466) (lf 51133398229021) (lf 3391859)) (node (lf 47830836371475) (lf 581699) (lf 132506789404841) (lf 102265050841116)) (node (lf 253981) (lf 1053955576194228362) (lf 1103514964915290292) (lf 13825065014)) (node (lf 129204361715851) (lf 133605361361107) (lf 3506491) (lf 133056342933606)))) (node (node (node (lf 1335443) (lf 1360113478899417102) (lf 16443416725) (lf 3162451)) (node (lf 113810124955787) (lf 30239992635415) (lf 6241853521) (lf 3473791)) (node (lf 84122774184073) (lf 98531217821732469624815622) (lf 62129722712141) (lf 117658348077086)) (node (lf 1384611) (lf 12322848423588720623630) (lf 3187075) (lf 113262583201856))) (node (node (lf 13355901063) (lf 62126769446957) (lf 5973401685) (lf 3375457)) (node (lf 97316510998665) (lf 105565532881064) (lf 893029) (lf 15369109520)) (node (lf 12550643851) (lf 7047094345) (lf 1657386792527921200) (lf 13825761358)) (node (lf 96218610196615) (lf 5436465169) (lf 3293463) (lf 117661569302606))) (node (node (lf 1171595) (lf 132503030800529) (lf 1558297154291458122) (lf 3457387)) (node (lf 1728659) (lf 11658630518499183001628) (lf 15503777959) (lf 119856968712216)) (node (lf 1286173) (lf 50033081278475) (lf 1666395641519685682) (lf 113261375242286)) (node (lf 1400875) (lf 63228026200147) (lf 3440943) (lf 128657491050586))) (node (node (lf 43433863536651) (lf 837768498751226002) (lf 121510733455517) (lf 3309941)) (node (lf 47832447049751) (lf 630857) (lf 1925227) (lf 117658213859356)) (node (lf 237593) (lf 6241787981) (lf 16242229462) (lf 15435874358)) (node (lf 1417261) (lf 1089988771796639890) (lf 3350935) (lf 1417261)))) (node (node (node (lf 2617368583) (lf 96768768688294) (lf 48934106488855) (lf 3408215)) (node (lf 113811198697607) (lf 1396146124410372118) (lf 1585318752055656528) (lf 85771570872336)) (node (lf 119309428007049) (lf 127008023060679) (lf 13429734148748914294828) (lf 126454441230366)) (node (lf 1482921) (lf 114912858300559) (lf 3293443) (lf 15369502784))) (node (node (lf 110510650499207) (lf 97318524526737) (lf 5973401673) (lf 3162467)) (node (lf 936828446616682632) (lf 33539064487979) (lf 1941733) (lf 133050571571216)) (node (lf 14698143891) (lf 13490512009) (lf 132507057660081) (lf 15435874339)) (node (lf 3288670247) (lf 7583965201) (lf 3178785) (lf 128656685744206))) (node (node (lf 1663115) (lf 1466419) (lf 14832853195) (lf 3342701)) (node (lf 99516339658901) (lf 4362543153) (lf 62129454243913) (lf 128653061865496)) (node (lf 14832345229) (lf 129206509478091) (lf 1099011914909499570) (lf 15369355310)) (node (lf 58827831894059) (lf 63227757748243) (lf 3277107) (lf 15436914790))) (node (node (lf 43433863667727) (lf 7852171315) (lf 14832803997) (lf 3408249)) (node (lf 118207768879251) (lf 1745101) (lf 1630362445917470762) (lf 126454307012636)) (node (lf 532505) (lf 14832738507) (lf 206715971502168) (lf 105565599039546)) (node (lf 4094042157) (lf 6241820755) (lf 3178821) (lf 4094042157)))) (node (node (node (lf 79187223900077411688054791) (lf 1450033) (lf 12617996333166656798742) (lf 3539287)) (node (lf 7600842271574514024582) (lf 35737953558553) (lf 106994141352965631956762658) (lf 9664118800)) (node (lf 972878684850667656) (lf 118211393151111) (lf 16175177933) (lf 11677319203)) (node (lf 1026919682631073954) (lf 114363102478478) (lf 3449251) (lf 133053792796736))) (node (node (lf 900812294115631238) (lf 106114751783057) (lf 729113) (lf 3424615)) (node (lf 3422740499) (lf 172627285393450) (lf 1612345848116297798) (lf 10939990040)) (node (lf 14698373267) (lf 15638143177) (lf 132506990543024) (lf 16107044899)) (node (lf 7046897705) (lf 114912858284177) (lf 3260709) (lf 14362124374))) (node (node (lf 112710479126669) (lf 63225475784723) (lf 6241869909) (lf 3457393)) (node (lf 30238650343447) (lf 1581240) (lf 7584161865) (lf 10469269532)) (node (lf 2080563215) (lf 120410416439435) (lf 13724904574675183108148) (lf 133052584837166)) (node (lf 102816082665643) (lf 102158438020455122562727954) (lf 3506487) (lf 16108003440))) (node (node (lf 113809185431691) (lf 93091568025198314593337364) (lf 778327) (lf 3539321)) (node (lf 118208171532435) (lf 56630151028807) (lf 130307900334251) (lf 10603487262)) (node (lf 352291) (lf 14027432077) (lf 16443613405) (lf 119859250413626)) (node (lf 15906218155) (lf 14832804051) (lf 3293509) (lf 15906218155))))) (node (node (node (node (lf 1335431) (lf 26941189349391) (lf 14564368533) (lf 3440975)) (node (lf 113810124972175) (lf 1098979476296319124) (lf 6376087583) (lf 3383707)) (node (lf 1253401) (lf 56630687883271) (lf 129758144315562) (lf 105563719991326)) (node (lf 1466531) (lf 44535523139599) (lf 16376496348) (lf 131953878499386))) (node (node (lf 11208351879) (lf 35737416622097) (lf 14430036119) (lf 3244381)) (node (lf 114908697059469) (lf 4362543129) (lf 1089999767986790562) (lf 117657408552976)) (node (lf 14698143901) (lf 5436416071) (lf 62129722499121) (lf 12885426211)) (node (lf 56628540203047) (lf 5436465225) (lf 3522823) (lf 15704342595))) (node (node (lf 9597722763) (lf 132503030833297) (lf 51133398278219) (lf 3342697)) (node (lf 12013723795) (lf 33539064504349) (lf 128108608413863) (lf 10201096216)) (node (lf 981886983952629898) (lf 50033081294923) (lf 63228563054643) (lf 102266258800686)) (node (lf 15637815465) (lf 1080978823225868432) (lf 3309867) (lf 133055269191766))) (node (node (lf 43433863553039) (lf 133603213615283) (lf 6241755165) (lf 3424627)) (node (lf 47832446984211) (lf 614467) (lf 132506789159081) (lf 105563585773596)) (node (lf 253977) (lf 1053962173263995018) (lf 1990887) (lf 14362001462)) (node (lf 6862972516324592599178) (lf 133605361377491) (lf 3522875) (lf 131957099724906)))) (node (node (node (lf 89070240874630) (lf 1360113478899384334) (lf 9003002018649834406036) (lf 3277139)) (node (lf 113811198697611) (lf 1396146674501828646) (lf 761945) (lf 3506559)) (node (lf 101715094462613) (lf 118211393167559) (lf 62129722712109) (lf 119857371365406)) (node (lf 1417379) (lf 12322848423588720590862) (lf 3195139) (lf 117660629778496))) (node (node (lf 13356032135) (lf 62126769446929) (lf 5973401673) (lf 3440993)) (node (lf 114908697043081) (lf 105565532881048) (lf 958565) (lf 126453501706256)) (node (lf 14698127499) (lf 14027399367) (lf 1657386792527724592) (lf 14362001443)) (node (lf 127005338427527) (lf 62127843434513) (lf 3473695) (lf 119860592590926))) (node (node (lf 11476787339) (lf 132504104607889) (lf 1558297154224275530) (lf 3178861)) (node (lf 86321931657363) (lf 1581121) (lf 1044962122311188646) (lf 10201374744)) (node (lf 6241361941) (lf 58829174300683) (lf 1666395090623021106) (lf 117659421818926)) (node (lf 32438747504683) (lf 63227623530515) (lf 3457327) (lf 131956025983066))) (node (node (lf 25840603750407) (lf 1089970077883973778) (lf 14832853197) (lf 3342709)) (node (lf 47832446984199) (lf 11953940565911115726914) (lf 59930565173291) (lf 119857237147676)) (node (lf 237585) (lf 7315529805) (lf 7852597337) (lf 15704342582)) (node (lf 3288703019) (lf 1089990970819895442) (lf 3375425) (lf 3288703019)))) (node (node (node (lf 4764852231) (lf 96768768688270) (lf 47834326425623) (lf 3424599)) (node (lf 113811198828687) (lf 1515577) (lf 1859683) (lf 86871082516496)) (node (lf 828746454143238280) (lf 118210990497927) (lf 16175177963) (lf 128653464518686)) (node (lf 1876137) (lf 113813078204559) (lf 3326211) (lf 126456722931776))) (node (node (lf 92919001325703) (lf 132503030849709) (lf 5973401625) (lf 3309923)) (node (lf 936845489248256140) (lf 1414163272303001642) (lf 2007269) (lf 85772107743256)) (node (lf 12550660235) (lf 14564335817) (lf 132506789224625) (lf 15436374118)) (node (lf 3825541159) (lf 132505178595533) (lf 3178789) (lf 131955220676686))) (node (node (lf 13624500363) (lf 32439284441139) (lf 14698569931) (lf 3285391)) (node (lf 117108525703317) (lf 1441187618913452080) (lf 62129454243881) (lf 131951596797976)) (node (lf 121506572181645) (lf 129207314784459) (lf 2007157) (lf 126455514972206)) (node (lf 58827026554891) (lf 63228026183699) (lf 3424565) (lf 15704342629))) (node (node (lf 81605370651179753903570950) (lf 4094107701) (lf 14832738461) (lf 3424633)) (node (lf 87421443301511) (lf 125358554317000) (lf 1630362445917274154) (lf 128653330300956)) (node (lf 532497) (lf 15906480331) (lf 206715971502136) (lf 12482797626)) (node (lf 7315267629) (lf 7852433491) (lf 3195205) (lf 7315267629)))) (node (node (node (lf 9597689991) (lf 35737416622125) (lf 12617996332616565440534) (lf 3391835)) (node (lf 1187857) (lf 4362543159) (lf 106994141370980030466244642) (lf 102264245534736)) (node (lf 972878684850651272) (lf 127007486173319) (lf 16175177901) (lf 11678277678)) (node (lf 1368103) (lf 114363102445710) (lf 3482023) (lf 13825065027))) (node (node (lf 900812294652502150) (lf 132504104607919) (lf 119311441764505) (lf 3457383)) (node (lf 5570224147) (lf 12550815914) (lf 1612345848116297766) (lf 95667712540696)) (node (lf 14698373259) (lf 14564270217) (lf 132506722107568) (lf 16107462768)) (node (lf 11879653543) (lf 132505178595473) (lf 3309861) (lf 15369683030))) (node (node (lf 112711552966797) (lf 32439284424723) (lf 6241869901) (lf 3482023)) (node (lf 47830836387863) (lf 1581232) (lf 7584161833) (lf 10940022812)) (node (lf 1288081172555022350) (lf 129206509461643) (lf 16443662549) (lf 12482723894)) (node (lf 129204361732267) (lf 120410953392339) (lf 3522871) (lf 16242221170))) (node (node (lf 87420906365063) (lf 12416622771) (lf 778319) (lf 3187075)) (node (lf 118208171532423) (lf 56630687899719) (lf 130307900137643) (lf 10940039198)) (node (lf 417827) (lf 15906611405) (lf 16376496348) (lf 12483076154)) (node (lf 11879686285) (lf 16443416787) (lf 3342661) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8be115822f0e91 0x8bc34d82290d41 0x1fb623f838a845f 0x60425f47ef8756) (w 0xcdc17b47f182f6 0xe84197839c8fe7 0x1fde343863a8feb 0xe723fcc6790b99)) (q (w 0x168c2f847fb8772 0x1ff633c86768be3 0x196e33b86790cb5 0x18ba3ffc44105ed) (w 0x15d2317c6770cf2 0x1a142c4480189a6 0x1a1c33948038b4a 0x201e343862c900b))) (q (q (w 0x18b4404c6870d09 0x1fdc339480b8b12 0x1c641da86968fef 0x203e2cf863e901b) (w 0x202433948118986 0x2004409c5891013 0x201640285d8902b 0x116240bc35b08b1)) (q (w 0xdcc3f943e787ce 0x206e34386589033 0xef417b481d8d0a 0x18bc2bc481f8772) (w 0xe5419d80308c5f 0xcee2d185b28063 0x144c2fc86710ca1 0x78c10d451385de)))) (q (q (q (w 0x20860d3820a8b67 0x208e3e784610df1 0x1a42412c68f0b11 0x1c12413c5890b46) (w 0x582414c70103c6 0x11f43dd482b81ee 0x1204387482d88f6 0x754106482f88f6)) (q (w 0x61c135800e9063 0x20ce14f828e84d7 0x131e19984c709d1 0x18ee295881b0c75) (w 0x1602136c27f04d9 0x145c29c483583fa 0x20e6154819c906f 0x3a41dc0f902c1))) (q (q (w 0x18cc318483d8e62 0x182632f8608907f 0x176a305c6330c15 0x4bc00748418b3a) (w 0x16842f248438256 0x211634185e08bcb 0x1df22f2c5e50c45 0x3a423c7251086)) (q (w 0x4a409688498e66 0x3a423c8470262 0x1c9400747298e52 0x213609081231097) (w 0x177a345c68b0b11 0x80416f4827904e 0xaac41c484f8b0a 0x1ffe21f87fe9073))))) (q (q (q (q (w 0x21463a880970f5d 0x214e424808d0f5d 0x1cc43d6808d001d 0x51242ac47f08fa) (w 0x3a0a2c1470012 0x11ec3e441478272 0x17762d085dc90af 0x216625a84b70afd)) (q (w 0x184a30bc6790c2d 0x168c33146138d0e 0x31408246638a62 0x216e390800e8d0f) (w 0x173c42ec65f0d19 0x217e10785cf8b12 0xb7a430c5a30ba1 0xa7c3b348638466))) (q (q (w 0x11bc17b48658f1e 0x21a6218876690cf 0x16c2309c6130c59 0x25c10b45a18b42) (w 0x9942c985d48b63 0x1cc40ce42658b7a 0x17d417745938f7e 0x6140c382be8bab)) (q (w 0x12d425b858090d7 0x21ae435883910db 0x16660c585990b81 0x1ca22e0c47d0ef5) (w 0x22c3a6486f811a 0x4cc4244871811a 0x1e32439c13b026e 0x78c283486f90de)))) (q (q (q (w 0x21de11f82da90eb 0x187a250c4a10a09 0x21e630a861f8d06 0x21ee2ce863d0981) (w 0x176a43ec80f0c31 0x91416f47f98ff2 0x22061ae845890ff 0x220e3c182c50de9)) (q (w 0x22163c883d10f39 0x3a443c4d30981 0x54c06c48898e3e 0x3a445c0c30816) (w 0x1204386488d8e5a 0x120438a488f88fa 0x224e24c87169123 0x1c4a44ac4810e36))) (q (q (w 0x120437f48978902 0x14ec19c84e89133 0x18cc347489b8a7a 0xcdc19e853e8d1f) (w 0x167e2cf865c913b 0xf1a44fc4310e9d 0xb7a450c2f305ea 0xa1415782b10386)) (q (w 0x14ac32d857a855f 0x3dc07981468cb7 0xc7c1cf48a382c2 0x229e0ea82ba914b) (w 0x9ba454c3c90851 0x199a455c2bf0196 0x24c00746678cf2 0x1da40d387ca915b)))))) (q (q (q (q (q (w 0x22c63ff8428915f 0x20c459c1770d2d 0x22d6240847f0e16 0x8ac285853d0e31) (w 0x192410784f3043a 0xf7c17b45c98b92 0x10ac26884290686 0x169433985790aee)) (q (w 0xd141a983950b92 0xd0a2bbc1a700c6 0x3f400741c98392 0x15a43f245c981fe) (w 0x159c3e346498ad6 0x51a324c6490f82 0x51e0b080c501fe 0x75410887f9051d))) (q (q (w 0x19fc2c547f984c2 0x62c00085b7116f 0x7460e881d71173 0x1a7a45dc5590af1) (w 0x22f63bc8705010e 0x199245fc43d0af1 0x4d444648c18d06 0x21c4428874d0122)) (q (w 0x23160ea82109187 0x362461c8c30e15 0xa7c3cc40d9880e 0x16342c58000880f) (w 0x163619783228b17 0x231e00180090205 0xe7a464c2a30525 0x20142bd48cb805a)))) (q (q (q (w 0x16341ce48cd8526 0x7ec0f5458d8742 0x234634185ca919f 0x233e10d88cf0431) (w 0x234e0c181850435 0x60c0d848cf919e 0x1d1414f87488363 0x235e23f87b891ab)) (q (w 0x1eba46cc47f0ec9 0xbda46dc47b08fe 0x98415e48dd8776 0x23860d3821091bf) (w 0x22fa2d1c5a30bcd 0x15a43e845e78546 0x69c26148bf905a 0x62425884a491c7))) (q (q (w 0x239e049816091cb 0x23a602980550a11 0x1eb2475c35b0741 0x20b41ad88ed88fa) (w 0x8ac29848ef88fe 0x145c28248f1876a 0x181640d860491e7 0x134c10e853f0f9d)) (q (w 0x17342bd820f09a2 0x176c2d2859d0ce6 0x1204385459d8bb2 0x20bc1ad85a588fe) (w 0x33445886cc8bb3 0x215c3b488490546 0xd6c1aa8093072e 0x11ec2ec805511de))))) (q (q (q (q (w 0x7c3ff811c8bb7 0x4d4151800f0d92 0x236c46c87b106ae 0x23bc2e481610bb6) (w 0xa5c23f85d900aa 0x1cb41ad87328bb7 0xa3c215859c8e5b 0x1df406682610852)) (q (w 0x21444398849034e 0xe5c3b488bf0f96 0x15ac1ad8093072a 0x17240b080630bb6) (w 0x15423d847f0e5a 0x1a922cec5d911de 0x3c375807f02de 0x167446d8135024e))) (q (q (w 0x11fc39685c902c2 0x1764477805508f6 0x17662ab85828b3b 0xf1a2edc5170afd) (w 0x120435c472d8a2e 0x22c614f87069037 0x3a477c4810e05 0x4ec09a81e70122)) (q (w 0x61428d8147009e 0x15ac47285090a06 0x9842a748f58ad2 0x23e614b82dc91ef) (w 0x79a47dc1890949 0x584049809710e6 0x11ec0c280530b92 0x146c28488db105e)))) (q (q (q (w 0x15ac2b488fb0a06 0x215e2ce8857105a 0x1164433c46b10cd 0x23b623f88ec91fb) (w 0x146422c846b05ed 0xe842818423061e 0x16942b5856911f6 0x215c2ce888f112e)) (q (w 0xb423e883c91ff 0x23d44764901884e 0x4d448083a11207 0x167447f81610272) (w 0x167448148ff90ae 0x4d442a490390ae 0x1674481809311ea 0x1c1a42ac8ff10ae))) (q (q (w 0xa1416e8481116a 0x10a422985830aca 0xe641e388a1066e 0x215c18e8083004a) (w 0x146428b88ff0b4a 0x15a444b88fb0a06 0x167442a888f0ad6 0x22d644c800e878f)) (q (w 0xc3c1cc83370851 0x116423588f585ee 0xf1c45a83e9018a 0x1424281804f0a32) (w 0x16942b5856911f6 0x23fc42a888f112e 0x20d21e3c59d10ae 0x15922cec1990aca))))))) (q (q (q (q (q (q (w 0x10a40cc8835080a 0x15a409e80c503d6 0x4f445a485587d2 0x10a247dc82f10af) (w 0x161247fc7ff01ea 0x5bc34b49038a42 0x210c24089058db6 0x1694044882f1132)) (q (w 0x1fe60d387f89087 0xa8c3fc88430e01 0x1c5c381871b0e0a 0x23ec47f881b0902) (w 0x225c1e38353072e 0x15ac44885690b4a 0x22d444783e900c6 0x11bc47a4397905e))) (q (q (w 0xe5c22c80c508d6 0x20bc44788b507d2 0x1fca1cbc5a5112e 0x11641cc846b08de) (w 0x210e22a882e8ff3 0xafc45582810b05 0x22ac0fe81e89157 0xa8c2bb48f58b0a)) (q (w 0x1c5c38186970e02 0x22542c185570902 0x15a41e3856b1122 0x210c00f80250106) (w 0x1fe41a987ff1036 0x169404a8897063a 0x20bc4478421072e 0x238446886648843)))) (q (q (q (w 0x1c0413081d50a9e 0x1c5c381871b0e0a 0x7a22bbc8950902 0x114c45546658b3a) (w 0xf241ef85770cca 0x25401284210852 0x20bc1e38397063a 0x15a42d28899112e)) (q (w 0x18c447856b1122 0xeec2904397809a 0x10862b282f70afe 0x17622bbc4810e01) (w 0xc7442b466588b6 0x20bc447839f0ff3 0xe8240dc3970b4a 0x1694417888f0ff2))) (q (q (w 0x115447a47f9872e 0x20bc44c85690ff2 0x20bc09f83c7111e 0xc3c43388808ff3) (w 0x210e1ae83a10846 0xe8422c830f10cd 0x2206240871690af 0x178c326c65f0c99)) (q (w 0x178e0ea88df09f2 0xd14240871b0e0a 0x169444b882f10ae 0x15a42b58891112a) (w 0x220444788ef072e 0x12063fc8577078e 0x6c40c981950841 0xd4c22882f70062))))) (q (q (q (q (w 0xf7c1d0839f116a 0x1204212842307d2 0x210c2b4856b078e 0x20bc44b85a5072e) (w 0xeec4814031911e 0x8042bf41b185ee 0x6642ce8565042e 0x11440d8c39f0362)) (q (w 0xd4c2b4842307be 0xbdc18781b087d3 0x80410b41b18ad2 0x10a2187c58503fa) (w 0x22d40158583080a 0x14d410b821910aa 0x22641c985850a42 0xd4c0d883e91086))) (q (q (w 0x223c44b85a5105e 0xe5c018830f078e 0xe4e0df82168363 0xc7446781eb0366) (w 0xc3c0d8839f1036 0xc4421856b1132 0x20bc44b85a5072e 0x6ca018c3c7111e)) (q (w 0x85c10d81bf0056 0x20bc22a80308363 0xe8421188568063 0x225c2d283970062) (w 0x1cca018c88f105e 0x109c0b041bf88f6 0x14c10d43978062 0x1612210c8cf07d3)))) (q (q (q (w 0xd9422a842386ee 0x120602a83c711b6 0xf1c1b383750845 0x15de13082b88847) (w 0x10a440c84050b05 0x216401880ff080b 0x115422b8481073e 0x16961cb80550846)) (q (w 0x1cce00788d31111 0x15421181350b4a 0x172420245a58062 0x16942f18725080b) (w 0xe7c42c80310276 0x108c22a84570902 0x16961cb834500aa 0x16942f1c73b0809))) (q (q (w 0xe7c42c8031078e 0x108c22a84570902 0x10122d2c39700aa 0xc42b584990e6e) (w 0x115c240839f10b2 0xe5c02a842308aa 0xc41e385e30b4a 0x115c240839f10b2)) (q (w 0xe5c02a842308aa 0x15a43a184048b4b 0x12041cf88590062 0x154211845508ae) (w 0x1c8420245e3872e 0x12041cf85e30b4a 0x108c22a845710b2 0x10161cb803100aa)))))) (q (q (q (q (q (w 0x192a211c47b0ed1 0x11fc44644578d06 0x120400381468903 0x236c0188139026a) (w 0x51e1cb84050742 0x11621cbc5570b01 0x582202c46b07ca 0xc409a81391202)) (q (w 0x51c41688ed0742 0xffe1ff83ec8903 0xc229ac5350a41 0x16960a3882d0276) (w 0x13dc2f1c50b0b09 0x14d42c2464b8c96 0xc3c10b802f073e 0x7340ea874f0842))) (q (q (w 0x1d9a187c7bf0f86 0x155c45186cb0bce 0x192c2cd86750b06 0x4d422a800f061e) (w 0x1f0c39885a50b82 0xd141a9835d08fa 0x51c41688ed0902 0xada0a3c031078e)) (q (w 0x138c29c430f8b46 0x24c09a800e8903 0x23b43988535811a 0x16960a38031105a) (w 0x1c8446c808d1159 0x51c026800e8b83 0x6fc09d87248bcf 0x11ec42941bf8062)))) (q (q (q (w 0x192e46d83830126 0x179c23f80930ef1 0x4ec0df81470062 0x6fe0a380310c96) (w 0x1df22f3c50b09e5 0x192e09a813308f6 0x19d601881d5037e 0x11fc3e685350f69)) (q (w 0xf1c33a873b08f6 0x14e21e3c1470062 0x11ec3e545358a16 0x237c23d88be8ceb) (w 0x23842e5859b0bc2 0xc409a86750846 0x16942b5814700c6 0x108e018864b078e))) (q (q (w 0x1674325c4090b09 0x66e0cd883503fa 0x172c470847f0f65 0x235c46f85e10b36) (w 0x15ac031800f0126 0x51c0df85c10ad2 0x1340a3459d8062 0x166c2f088de8ceb)) (q (w 0x1cdc3a188e10b96 0x17040df86750b3a 0x18c01883c70846 0x16942b4856b028e) (w 0xf1e33f860c837f 0x24c04b81351111 0x11fc461885110e2 0xc40ad81bf08f6))))) (q (q (q (q (w 0x134425e4031828e 0xc623e8030828f 0x6fe04980971111 0x6fc3a680911119) (w 0x5840268851026a 0x11ee049882a8847 0x1aca2cdc53f0f35 0x80c114875b044e)) (q (w 0x169633c863c8b3b 0xbda2e0c31b0741 0x24c43745cb8806 0x66412945e18f1a) (w 0x14f40e384e884a7 0xcc417b460d8a72 0x19d628487988c7b 0x1a0e3cb84990f31))) (q (q (w 0x13da390c1e50435 0x25c1d047258c9a 0x174633185d08e63 0x17d2331c6bd001d) (w 0x17d61778001116e 0x22e2136c26d05b9 0x3a35ec25704be 0x70c158418d831a)) (q (w 0x1d42158c2df05ba 0x128a3dfc74f0906 0x18cc33044a38962 0x1fe61ad83988cc3) (w 0x2392132c2650315 0x20242bc48198996 0x187c34448098b12 0x20ae2c484491037)))) (q (q (q (w 0x12962b4856b0949 0x20b61a3834d0be9 0xd9622c805506c9 0xfa417c24b0a75) (w 0x17d201fc023066a 0x11322fac3d30796 0xa0415f48438696 0xe4e1c9821a90a3)) (q (w 0x214e02a804d0739 0x14aa318c6610c61 0xbda330c4d50766 0x209c14848558abe) (w 0x17762ee861a90af 0x216626985170eb5 0x1b82437c3ab0a55 0x59c0b687010246))) (q (q (w 0x190442c84bc90e3 0x216612482e08c83 0x186a440c1670d7d 0x1074347c5890d1e) (w 0x1a263448588911f 0xbba448c45b0b05 0x217431f45ff8bfe 0x1d6c26984bd0b12)) (q (w 0x18ee31d84bc8c7f 0x262396c0870e59 0x16bc0af4099809a 0x134c295865d0cbe) (w 0x3b404c83bf0eb6 0x18c3ab850b0e02 0xbd43a2872d0746 0xc8c1cc83a10e9e)))))))) (q (q (q (q (q (q (q (w 0x196a04cc5690f7e 0x12522d7c4d30756 0x18ea32dc685100e 0x186a31dc4d30756) (w 0x1074320861b8c66 0x1574400464181da 0x197c33f867b0cd2 0xa6c24f865d0c6a)) (q (w 0xeac2d7863b0a56 0x1c743a5875b09a6 0xfc428584ed0ea6 0x18ee076888e8b5f) (w 0x227c3a285170b5d 0x16be3a783010a82 0xaf432ec5a30d21 0x20e4170465f8b12))) (q (q (w 0x1d342b485ae8cd3 0x116204cc7570132 0x3a04cc09908d6 0x1554474871f0196) (w 0x26604c84fb0abe 0x215a27dc5f30bbd 0xe622d7c0e10546 0x1d34014c39d0052)) (q (w 0x14ac31884948bbf 0xe8c1d585de8c63 0x1d6c26988910c62 0x157c28b87570a16) (w 0x15a444f87bf0132 0x19040b087008bbf 0xbe40168637093e 0x20c2fe839f0c56)))) (q (q (q (w 0xed41d8869b05de 0x1c743a583a30766 0x1d143ab84ed0ea6 0x134c31846418eb6) (w 0x1d5c285875b0c82 0x190614b82e08c63 0xd8c44885170c61 0xbd42a0889f0bbe)) (q (w 0x157c3a7800307e2 0x2662b487bf0132 0x3dc0b0801f0231 0x10162028098803f) (w 0xeac3f786050a55 0xc04285875b09a6 0x145c2b4874f0e9a 0x264202834506b6))) (q (q (w 0x13ec14a40998eae 0x2662b38098880b 0x177e34d80870e01 0xa61cc80290645) (w 0xbda302c3ab0a5d 0x2663aa80990a32 0x19b2318c81d0b11 0xbbc2ae85fd0c56)) (q (w 0x15d42bd83b104f2 0x196433986610a56 0x134c25e466189a6 0x1afc12786688d0b) (w 0x5a40b387490d36 0x19a63aa871f02d6 0xbba396c3450a11 0x200c33045f98bf2))))) (q (q (q (q (w 0x142c3a9874b113e 0xf943df87570eb6 0x1d5428c82f707e2 0x15a42b380990a82) (w 0x220438040998a2e 0x3c2e480f50cc3 0x184c24a47bf8e3e 0x17f41774613883a)) (q (w 0x201e22d857e8bfb 0x177a40ec1f70a25 0x16222efc16b02ee 0x1fc007465b8cb6) (w 0x48c2e481610242 0x5dc38086e10d36 0x172638f816b02e2 0x5a43a4824f0d35))) (q (q (w 0x18cc311471f82d6 0x18ce32e85888c47 0x1d6a32ec0ed0521 0x18fc3ab4839902a) (w 0x20e641c87568c7f 0x15fa207c0d7081d 0x15c1b1485d88d6 0xae2440c5050a06)) (q (w 0x3b43a246338c66 0x1c7c0c9889a911f 0x112a38fc7550cd2 0x160240dc5891036) (w 0xc041c548918132 0x225e18087ee912b 0x225c3a6835510a9 0x200433b86790c0e)))) (q (q (q (w 0x181e1a285570eaa 0x1d6c306837310a9 0x1544281889f0c0e 0x1d5c04c87551122) (w 0x2662b385690e9e 0x128a303c04d02c1 0x12dc2b244a38312 0x129e0c484a6896f)) (q (w 0x79a137c18704dd 0x6140f541e7830a 0x7a60c281e883d7 0x131a0d9c1830365) (w 0x12d429044c78966 0x13ae25984ea8a43 0x6fa274c4b309d1 0x62425241bf811a))) (q (q (w 0x138625584e0894b 0xc322aec4af0ab9 0x5f40ed430d85ca 0x1456256851483b7) (w 0xf621eec2e907b9 0xba41ed43d985d2 0x7660be81d887b7 0xc2a0d5c17b0355)) (q (w 0xb94184430b85ca 0x12760c0849c8613 0x127a24dc1810935 0x22c390449f8302) (w 0x6c646981b08acb 0x742136c18704d9 0xb9c41641d182fa 0x17d617485f48cef)))))) (q (q (q (q (q (w 0x2309c47d0c25 0x165c00045958b2a 0x163e2c780008b2f 0x72000c5910001) (w 0x16dc0c5401d8b4e 0x169e2dc818a8b23 0x62a2dbc5bb0315 0x16fc0c545b98b7a)) (q (w 0x9f62eb827c8317 0xbba2ddc5f705dd 0x1a442c442ef8bf6 0x162634685888b7b) (w 0x7213ec67904f9 0x19fc31a401d8be6 0x16ae33f85aa8b7f 0x169a2c7c6810b1d))) (q (q (w 0x1a042dd45a78d02 0x16de33885b68b77 0x17122ebc6710bf1 0x195c00045c58cae) (w 0x16e632b85b88003 0x16b2177c65705dd 0x18ac2ca45ad8c56 0x17ce31585fc8b2b)) (q (w 0x3a2cbc5ed0b2d 0x64400741838306 0x6260c4800e8323 0x3a0c2c185001d) (w 0x63c0074187830e 0x17b6395800e831f 0x3a2fbc6ff001d 0x1d0c00745f98e6e)))) (q (q (q (w 0x17f639f800e8bf7 0x3a315c6df001d 0x1a6400746358e76 0x1e003819c801f) (w 0x672005c00b0339 0xbac24e400d801a 0x126e175849a833b 0x67224ec2eb093d)) (q (w 0x12a424d419d8952 0x1276254849c8937 0x131a24fc4b1094d 0x122c31d44a78382) (w 0x18ee1a58894898f 0x195e0058007030d 0x7a2338c37f0a79 0x1441b3467980a6))) (q (q (w 0x18e233fc39f0732 0x1c44446818b2e 0x914346c00b001a 0xb7416f82ab0552) (w 0x87416f46918eaa 0x1b7e182838e8d33 0x113437fc3d70ced 0xe7a390c4850896)) (q (w 0x1cae02880030646 0x60a39bc0e10835 0xbec33b473b804e 0x165c323473f8606) (w 0x1d0e28b88808c8f 0x1382416c56b0ead 0x126a42ac5a70c8a 0x1fc0b046818d02))))) (q (q (q (q (w 0x1d1c13087449123 0x3ec44448958262 0x36c0b0489791fe 0x14c2451c0631133) (w 0xa5c2b882e1043a 0x15d432c86730af6 0x228c20e48ab8ce6 0xf443a748a3871e)) (q (w 0x22d61a28458915b 0xe4245bc3750a05 0x7cc28a48bf80c6 0x1a32461c4f909e6) (w 0x116c2c2468d8eaa 0x19dc45f816091a3 0xf2c06d80ef074e 0x106420e88a307a6))) (q (q (w 0x131c30b860b0e02 0x1c743a9868b104a 0x1d143ab874f0602 0x228e3ae85670ad2) (w 0x113a45fc7510e9a 0x19dc22748d38696 0x1a2430f88d291af 0xf4446885170eb2)) (q (w 0xd2c41548d98e9a 0xc3600b830c9057 0x236e1d5838d0fde 0x126c33284470a91) (w 0x180431b88db0696 0x134c26e85bb0be6 0x117c3a587530a56 0x1a2c33383ab08ba)))) (q (q (q (w 0x200c32c88250c16 0x116c20885e30ccb 0x196e1d5865a91bf 0x15d4270c1bd09c1) (w 0x1ff424c85431012 0x194446188e18d16 0xf342dd85d70c8a 0x1a2422b834b1056)) (q (w 0x1d1407388d691db 0x106420d82fb0606 0x1d4c46f874f07a2 0x1a2c30b845d0e3a) (w 0x13ca46bc6890c3e 0x145c3ac834b0932 0x23443ab88df8a16 0x1d6c46c874f0ad6))) (q (q (w 0x1d34344845711ae 0x134446a857a91af 0x145c29e8539049e 0xeb4476869b0eb2) (w 0x12541d183a7074a 0x1a2c41287fd107e 0x196c3ad874b0ea6 0x1d443a688bf11ae)) (q (w 0xe2c24c830c917f 0x1d641a584f3071a 0x142c332875b0a2e 0x209422b860b11a2) (w 0x12342dd86010d12 0x10ec3a5875308be 0xbda332c4390862 0x161446bc47508ee))))))) (q (q (q (q (q (q (w 0x23663aa81650dc2 0x874477c2df0e91 0x23ee29885c911eb 0x1c82480c3ab09a6) (w 0x1c0441d80630dbe 0x1d6c46f88d90926 0x19642b587571202 0x200c30f84570c16)) (q (w 0x1c743a98689104a 0x1afc21c843b0e9a 0x125c2a746df887a 0x1d3433286de8e43) (w 0x227a36fc89f0ea2 0x1b7c46cc75d0ad2 0x1fbc25d852a8dbf 0x182c32c84f311b6))) (q (q (w 0x1a24412880308ae 0x1fbe2b4875c8977 0xf862af83e1081d 0x1952207c6df117d) (w 0xe5c2ba46558b32 0x12541d1853909a2 0x2094345883f0ffa 0x1b7e46f882c872f)) (q (w 0xe341c586010619 0xc3621d848d0b76 0x12541d383a511d9 0xf44223830c917f) (w 0x156c15285491012 0x17cc31b818b0936 0x134c26f84dd045a 0x182c1d5852b0a5e)))) (q (q (q (w 0x167c3458667104a 0x8b622e845f0b12 0x103a152c1211111 0x20b2186c4450706) (w 0x237e1d5852b09a6 0x1d64476c4a51101 0xbc422283830eaa 0x188c421850b113e)) (q (w 0x227c46f8825061a 0x237e2c4859f0cb6 0x8b447a46658cca 0x167c2c2850b0a5e) (w 0x237c22d83ab0b12 0x8b63a9874b0e3a 0x14c42ad81b50315 0x134c24c8801097e))) (q (q (w 0xeac25d88db0a1e 0x167c34587fd0b4a 0xf4422741b58b12 0x1994116834b036a) (w 0x11742dd85f30c02 0xc3419288df08be 0x1d4c412860b0c46 0x23b20dac71d0e96)) (q (w 0x1d54207851705e2 0x1a443a4422d913e 0x8b2207c5c9061b 0x210c3ac875b0706) (w 0x209431181b5088a 0xe5e28b8396845b 0x1d6225dc4d10a69 0x20fc1168397117e))))) (q (q (q (q (w 0x1d6c3a58753104a 0x93c16f422d836a 0x5cc3a4869b072f 0x126c2a5453582ea) (w 0x1b7e36f85848ccb 0x161428b88d30eb1 0x115c36f874f07a2 0x116c41286890c46)) (q (w 0x6d60da875b045a 0x2362116c9010ead 0xaa434646df836a 0xcbc29c468d8556) (w 0xce429d48bf8666 0x4c1c848d98a7a 0x1d2246dc303083a 0x237e29e824f0b92))) (q (q (w 0x15d42bd82790ab9 0x23d612782e291db 0x24063ae85670ead 0x1d62481c5670eb9) (w 0x241e285851709ee 0x6d636f81b51145 0x145c36fc51d06c9 0x116c3a888a38706)) (q (w 0x1a2c30b84190792 0xda41c549098602 0x4c2cb490b86da 0xe2e1c7838b008a) (w 0x116c0da89090b09 0x1d12484c89f0e9e 0x153420d890d8512 0x243e2ac83f51176)))) (q (q (q (w 0x14d435f81710619 0x10741ea838a9223 0x18a42eb82fb0832 0x243c314c4690c4e) (w 0x1c743a587531202 0x1a2c3fe86670c2e 0x243e41289110c16 0x191e1ea864711c1)) (q (w 0x23860ae81270e01 0x10c48086470836 0xe3446d890709e6 0x1b8448782ed06d2) (w 0x1d2c28b87591222 0x185c29187510e3a 0x182c34484570d16 0x1842176c8250a16))) (q (q (w 0x107405f83dd0716 0x1244176438b8832 0x242444f874f036a 0x13842bc42ed91a2) (w 0x16ec32284e18aea 0x5c416e87488c23 0xb5417187488c8f 0xdc4468c52f043a)) (q (w 0xa5c3238629120f 0xeac38e874b0ea6 0x1afc0f6868c9213 0x5b4323818b0e92) (w 0x1d4c31485f302e2 0x1d12314c71d0e96 0x238420d85450522 0x119c1b486e1071a)))))) (q (q (q (q (q (w 0x119c26e862888cf 0x20242bd855b09be 0x16f427d87511212 0x182c34587fd0c2e) (w 0xeac41285890b3e 0x227c176875b1206 0x11a2233c1b50e9e 0x241c234c5d70c4e)) (q (w 0x119c3ab46278c8e 0x10642a1838a88cf 0x12e418088010c7e 0x6d438e874b08ce) (w 0x185c1d5889f0e9e 0x2094305868b0ffa 0x15321c5c2ed0eb6 0x20244818467921a))) (q (q (w 0xfd41fc841b1072 0x1a2c30b86670716 0xbb63a7889f05da 0x152c2a480c107b1) (w 0xd2448884688717 0x12642a484f30ab2 0xbdc192856b0eae 0x1d641b283c907be)) (q (w 0x161428585170a3a 0xe0c3a587530eaa 0x1a2c33382ed08b6 0x6d43a8868908ae) (w 0xa5c26e862687eb 0x1d2c3a988090aea 0x16242cf868b0ffa 0x1d2434686be88d3)))) (q (q (q (w 0x189e0b8816d0c8e 0xeac22d85d908d1 0xa5c28588d088d3 0xeac23488bb0b0a) (w 0x1ff422d83f50eb6 0x6d42c4859f0d16 0x3fc07d866087eb 0xfd43f744698f7e)) (q (w 0x20b417643f585da 0x14c41b8881c8c53 0x161231fc4d30a56 0x18fc3ad86618a2e) (w 0x116c3a5875309da 0xf1c2ec838a8f7f 0x12643a587530baa 0xdc41b484f2903b))) (q (q (w 0x199c208881c86d3 0x12641b487590d16 0x167c31487bf0eb2 0x116c344858908ae) (w 0x10e421d81b505da 0x15a43ae83f5091a 0x176430842ed85da 0x22ea1fac74b0ea6)) (q (w 0xc041fa855908ce 0xd941e484190836 0xe942c285170a3a 0x1ff441f8495074e) (w 0x1a2c41286170cce 0x1d3c0da87510706 0xfd6176865b0eb6 0x119e23989110dc1))))) (q (q (q (q (w 0x1d6c0da875107ea 0xe421fac2ed0cb6 0x191c37088e1116a 0x155c451857e891b) (w 0xf2424682971012 0x24041808419083a 0x2094305868b0c2e 0xfd4233865b0eb6)) (q (w 0x1d443a7865b0eb6 0x16121fac2ed036a 0x145c46f448d8dbe 0x153c44a86e08c23) (w 0x123624683c91222 0x1232314c51f0b01 0x18443ac849908ce 0x1a2c333856b0eae))) (q (q (w 0xe8c1d6869b0fde 0x1d6c412883f092a 0xfd417683830cb6 0x10a2176c1b50ea2) (w 0x161443388bf112e 0x11442c243f58eaa 0x140c1ab836107ea 0xd5e28b856b11ca)) (q (w 0x16441a4851109e5 0x144402181d886c3 0xd241c684f309f2 0x183c2e282ef074a) (w 0x1d4c2a5838b04c2 0xd842ea41d98e96 0x98c020858a85df 0x3d407d88571112)))) (q (q (q (w 0xd2638e874b01b6 0x13cc28584530b09 0x153c131858b069e 0xbbc1a484290792) (w 0x12fc17c83050346 0x15bc2b9855b097a 0x1d5c24c874503b2 0x199c22b860b0ad6)) (q (w 0x1a2c34488250b4a 0x1d4c3ae83570eb2 0x10ec215871d0e96 0x1afc44f84390862) (w 0x6d43a882ed087a 0x6d6176889f0ad2 0x8b4176856b113d 0x16242cf82ed113e))) (q (q (w 0xb720dac1b50eb6 0xcf441b41d990d6 0x3341f6422d866e 0xbbe180841885db) (w 0xbda1a4c5d91011 0x152a1a7c47108da 0x213c3a443578bb2 0x1fca1b0c62702e2)) (q (w 0x11621c5c40306f2 0x146c2c242ed85da 0xfd610e82e087db 0x9be15f80cb04dd) (w 0x10e634586670a91 0x1bfa21dc4d1106d 0xf4417743cd879a 0xde417b42ef8d1e))))))))) (q (q (q (q (q (q (q (q (w 0x119e02d80b288a3 0x11b60b881310dc1 0x21c4043846902c1 0x59c0b987010d36) (w 0x1c0409386e088d3 0x12360b3816d08e3 0xbb2288c3d11035 0x7f40f3454986a6)) (q (w 0x20c03e88888adf 0x184628d85808b8b 0x1522313c4330e6d 0x64185454985ea) (w 0x112a185c41b0832 0x16ec300464787a2 0x15ec47c87488dbf 0x134c40186730b92))) (q (q (w 0x1afa37fc7570eb6 0x1d34234840f881e 0x1bfe2b586ff036a 0x23ea23cc2f308f1) (w 0x134c40186590926 0x15ac3ab86ff0eb6 0x136c0d184be8e6f 0x1d660e682be8e8b)) (q (w 0x1bfc39b843d081d 0x1bfe2a28290881f 0x235221dc3a30875 0xb7239bc29705ba) (w 0xb0c3a3468d8d1a 0x1a343a482d708da 0x14a42ad818b03da 0x15ec2bc85f309be)))) (q (q (q (w 0xec41d987371176 0x1d4424684950d7e 0x14442f7862d0ce6 0x1d2c3a9875b1006) (w 0x154152446d8e3a 0x1b84380839d08f6 0x1d240b8816b0bbe 0x14d41d186bf0d22)) (q (w 0x1d34236880b092a 0x227c3a7875d036a 0xa1425b440f881e 0xb7c121886a88db) (w 0x188c226451185ba 0x58444787008a53 0xd7c1ce471d81b6 0x1d4e1aa87fa8e8f))) (q (q (w 0x23723dfc3550731 0xbd422143b7876e 0x1541d047ef85e2 0x1fee09086e08fe7) (w 0x1fea272c4e5105d 0x1c0434d81bf02de 0x1d2446c871f049e 0x204c2bd41bf8bbe)) (q (w 0x15a444f87370e3f 0x159c3ab875b09a6 0xeec0df839e8e6f 0x159c28b8099117e) (w 0x6fe2af85828133 0x19a4488847106cd 0x1834395851f0a3a 0xc32014c7550052))))) (q (q (q (q (w 0xc3629a86bf02ee 0x1b84025812706cd 0x5c405a839d0e02 0xbc401d85df02d6) (w 0xefc34880290e92 0x14d435f830d0d36 0x159c2b487370132 0xa60da874d081e)) (q (w 0x12fa025c5f30cd9 0x111c461409989a6 0x103e28e85848777 0xe62238c37b05ed) (w 0xf4420d451d86ee 0x1c763a7871d0cd3 0xd1418d88ad089d 0x1cae311839d073e))) (q (q (w 0x161428586990a5d 0x196439585df0e92 0x124422d88251006 0x1d440da874d0052) (w 0x23ba395c75d0eb6 0x1c72055c5df0156 0xa4247868f0ad6 0x1d740da874d0156)) (q (w 0xb72055c7510e56 0x5dc3a4858308da 0x1cac055869b1142 0x1a32055c02908b6) (w 0x1d2435f846d909e 0x113a234c5c908d2 0x106417c8399068a 0x116c234874f07a2)))) (q (q (q (w 0x6d43a68029091e 0x172641286230c36 0x186c24784690e39 0x1d74014845b104a) (w 0x11a60da874d0ea2 0x171405380d302b1 0xee41de82f708d2 0x1b843ae87550b92)) (q (w 0xa422d875108c2 0x14c2053c1b50e9a 0xb7c10e80d389a6 0x29c34d81770e92) (w 0x2ac3ab88030cb2 0x1cdc3ad80290922 0x1c0423d82a4814f 0x1a443a4816b10a6))) (q (q (w 0x29c1df85350d7e 0xa43a884610dc2 0xc3434d81b50e9a 0x11b43a440a7814e) (w 0x1afc093870102d6 0x29c1b086e1091a 0xb72014c02908b6 0x8b433f40a78556)) (q (w 0x160a055c2f10662 0x15842c041b58ac2 0xc362d182ba854b 0x16021b0c28505b9) (w 0x21c0b04469850a 0x12360e384ea88db 0x1b0229ac12110b5 0x14c0c245c581f2)))))) (q (q (q (q (q (w 0x21a421e85c48b93 0x177e11e82188b8b 0xe7229ac1230a69 0x88c2c8468d877e) (w 0x2c42d468f843e 0x1a46003876b001a 0xe8234dc0810431 0x6cc10d471d811e)) (q (w 0x150440c472b8726 0x1d2606684588e6f 0x8623a6c1eb0429 0x15542b647518482) (w 0xdcc1b347558946 0x1fee13382be8eaf 0x1424282837706c5 0x12e02588ec9017))) (q (q (w 0x1c0a348c76b0d21 0xaa4360853502ce 0xb7c0e182430d22 0x2c4465481385ba) (w 0x21c0ac881302c2 0x59c0b687030dc6 0x1a4415482830d82 0xb7416f81c30486)) (q (w 0x1b0423d85349033 0x5ac0ba86e30e06 0xaac170481d82e2 0x204c3b0482d8492) (w 0x17143094813903a 0xe841d1846105f2 0x4e402a88530ed2 0x36c079876710b6)))) (q (q (q (w 0x1c0c04381611076 0x1b8c0b681650d82 0xaa416e45c59026 0x204e12182de8c27) (w 0x1dac4168613000e 0x20be2e2881d0ec2 0x2064412845b0a51 0x1da401683a1068a)) (q (w 0x1c0c371812702c2 0x20bc360816702da 0xc43b085c50106 0xdd431e4529903a) (w 0xfa2e2c39d073e 0xfe05a80b7038a 0x18f62bd87f70981 0x40a3b4c0c302b1))) (q (q (w 0xafa081c02d084e 0xaac34847f78196 0x20c1cf48198552 0x2184106481d863a) (w 0x17462e8820e905f 0xe7a063c0c7030d 0x7c445c47578eae 0x6140c1821a9073)) (q (w 0x1fce04687f290e3 0x222607f80fd1091 0x15be284856f0a05 0x223e36580fd0cc5) (w 0x142244ac1a70bf1 0x8ac34f489786b6 0x2286130854c913f 0xc22451c50b0a0d))))) (q (q (q (q (w 0x82a36fc2e50dbe 0x98414748ad90c2 0x22fe0d3849a916b 0x230e07980f71091) (w 0xc8a468c3330645 0xddc28443318662 0x1d434b43778a0a 0x19435248d580ce)) (q (w 0xe3a46ac8d50e16 0x3b420d48dd8602 0x1c1c0b486a091bf 0x23be05d816b11c3) (w 0x16f247dc3ab0719 0x1d4383430f861e 0x8f43ce49018f1a 0x1c2fd49038d6a))) (q (q (w 0x1a483c7df0016 0x212a484c2390466 0x24363c0800b000e 0x3dc487c09102c1) (w 0x6140c182149223 0x245600580071227 0x85c10a804d0e75 0x2436006890c8e77)) (q (w 0x245248bc7f70e75 0xff41f74915801a 0x2c2fb491988a6 0x1c4c0068713000e) (w 0x160420484b69237 0x2c0068728923b 0x1ca248fc795000e 0x1ca2490c08b0122)))) (q (q (q (w 0x1e3a491c133026e 0x15a4492c7970602 0x24741f649278ace 0xff41f543ed8a36) (w 0x146e32584b687d7 0x462325c83503fa 0x9fc15f40398072 0xeb41da87b6906b)) (q (w 0x1b840b686be923b 0x24a623086e48dc3 0x1344495c5170a75 0x24be31c819c925b) (w 0x3a498c05303d5 0x24ce04880850116 0x2cc05c837d00c1 0x47406c8116926b))) (q (q (w 0x17d206cc0f7006e 0x14821a3c34d068e 0x16040f1893786fe 0xa1441a89398b06) (w 0x24f60f1880a9277 0x142249fc02b02c1 0x159c3aa494183c6 0x160449b85828eab)) (q (w 0xb724a1c285126f 0x114c1f5493b9276 0x8621f5c5550ad2 0x6b434d4453835e) (w 0x7840c2891b035b 0x1ec0c1494583ba 0x251410b82150102 0x20403d85f6928b))))))) (q (q (q (q (q (q (w 0x940158218928f 0x114620484509293 0x252e03e80830bed 0x246a4a6c4d30a59) (w 0x4624a7c247049a 0x11442c249518076 0x182c1c644518b02 0x254e242834b104a)) (q (w 0x13d24aac5170b01 0xf0c17b495788ae 0x256e0ea84f492b3 0xe724aec0550295) (w 0x20442c4495f86b6 0xce427548118932 0x258e21e86ca92c3 0x60e09a81390305))) (q (q (w 0x1b524b1c43112c5 0x10cc36c49658866 0x864027821492cf 0x92c122891a809f) (w 0x25ae2b3871a92d3 0x7060e381c10431 0x22ca01ec3350079 0x178c29748b382d6)) (q (w 0x200c32d865908b6 0x924348496d8756 0x35408f46918486 0x3cc07b885a92df) (w 0xcf41a0811e92e3 0x12c4252433d89d2 0x24660668918894b 0x252a459c8b311c1)))) (q (q (q (w 0x157c42e48e1810e 0x121e243844c90bb 0x237a32bc00d0cad 0x120c334448b8916) (w 0x237e07b88908cd3 0xf82421c4851085 0x121431d43e1887e 0x2ae19b80aa8c77)) (q (w 0xbba19bc19907d9 0x56c47742ef890a 0x171620185c487db 0x362477c1991275) (w 0x122446d40d9832a 0x24ee23f896c91b7 0x189a1f0c47507c1 0x11fc47d462788fa))) (q (q (w 0x36600280d891f7 0x20aa23fc47f0cb5 0x19c1c7465b890a 0x11f623e8301075a) (w 0x20ae02a845506cd 0x5023c0c7811219 0xb7a486c003000a 0x126425f494b847a)) (q (w 0x15c0fe81ea92db 0xc0426041fd89fe 0x25ce28b853c89ff 0x14ea4bac6390939) (w 0x1b9a4bbc4b3096a 0x2241cf497982da 0x140c02b81e692f7 0xbfc2fa497d8a0a))))) (q (q (q (q (w 0x25404785f692ff 0x260e1ad87f49303 0x2c4c2c00d10e1 0x242611982391212) (w 0x261e001835f0b19 0x245a4c4c34b09f1 0x129c1cf498b83c6 0x146c31444a78432)) (q (w 0x340c4451b8a3e 0x12c625880070016 0x50a2f4c5b90bd1 0x85a314c7f700aa) (w 0x20410d498d8482 0x26460cc8942931f 0x1cea4c9c56b0e29 0xc043854995827a))) (q (q (w 0x10dc07088cc932f 0x98414849998546 0x104407f888e8523 0x2c0068662911f) (w 0x266e36880070da2 0x3400580070c69 0x7743fb47d98fb2 0x340038184933b)) (q (w 0x2c003888c933f 0x1d923d8c7b1001a 0x1f2a4d0c7b3034e 0x37436549a38932) (w 0x118442449a581da 0x3400389a78c56 0x5bc00749a98016 0x5b434949ab8c56)))) (q (q (q (w 0x37c3b349ad82de 0x3a06fc9a50d82 0x1c2fc49a58016 0x1f563ea800b001a) (w 0x16f2483c00d120d 0xefc29f48ad915a 0x26c60768292935f 0x83c10580431071)) (q (w 0x26ce12f82949073 0x12bc0db82790315 0x3d407d8184936b 0x20960188824936f) (w 0x160a450c3d11141 0xd2c3f049b988e6 0x26ee1c7838d0602 0x8be2ce822f0f35))) (q (q (w 0x1dbc2cec1a70fc1 0x26324dec20f1062 0x48c41e49bf810a 0x200e01888029383) (w 0x270e150829b0b31 0x144a4e2c0831149 0xd6c3a4437186e2 0xc3618685bc8a27)) (q (w 0x184c11c82330b25 0x3a42c549c785be 0x272e13086329393 0x21144e6c0310d11) (w 0x5ac38649cf8572 0xc42de49d18f1e 0x48448889c093a7 0x1f1c41388b49383)))))) (q (q (q (q (q (w 0x27560b8878e904f 0x27444e081750d95 0x5c437649c18f1e 0x1b2a4e0c78f1382) (w 0x8f435389c702e6 0xa142c149c79382 0x271c16f89c093a3 0x130c0ea849c9383)) (q (w 0x3c400980190422 0x97c34785bf0b56 0xa3c14988b504ae 0x97c31945ab834e) (w 0x22741bf82f68c67 0x93c4d7437f8a7a 0x19962ab86648d1f 0x271e15081a1051d))) (q (q (w 0x12fa4e4c0e31391 0x68435e49d7893a 0x27660e781d3034a 0x1d12187c1d5061d) (w 0x97c35e859712ea 0x5d42d582d693b7 0x17c443084fb0b4a 0x21940b585bd0d16)) (q (w 0x1e3c018872f0f7a 0x24ac3e249dd8ece 0x1d3c4ee877a93bf 0x145c25049dd9382) (w 0x8440e681d50f86 0x62c2d680f10026 0x88c10f82570f8a 0xb5c41982930452)))) (q (q (q (w 0x17c443084fb02ea 0x1ef42de816b0c66 0x1d3c3b3877b0e5e 0x1dec41380311382) (w 0xaea078c0310ece 0x21142f882d7040a 0xc43bd86890b7a 0x1f0407889c10e9e)) (q (w 0x3c64ee878f10ca 0x1af403481750b55 0x84410580130446 0x16944198293056a) (w 0x16f4345886109f6 0x1f02250c2c3034e 0x219425085ab8ace 0x1d3c018878f01e2))) (q (q (w 0x1cbc3bd87671382 0x197a2d6c7a10f7a 0x153c05f859503a6 0x197a3e0c6891182) (w 0x1f0424d882783aa 0x6940c585910b7e 0x215c27d88b5138e 0x16b43e382610b7a)) (q (w 0x1cbc3de87a10942 0xc44e0874f0ece 0x1dec07882c10586 0x277a078c8650f1e) (w 0x130410e84d109a6 0x12860098019041e 0x1f14107821d1255 0x130c26884d3002e))))) (q (q (q (q (w 0x270c31c849d097e 0x73c4ed84a10526 0x1e843e182bb03a6 0xaee0d3872f0f7a) (w 0x73c14d84a11171 0x271c147829503a6 0x1cbc3de87a1056e 0x98415d44a1834e)) (q (w 0x169445387c30942 0x18cc422886109f6 0x16ac34485bd0d16 0x126c2ad854a8577) (w 0x1f1a250c6370316 0x1a2442282bb0aee 0x27043a787670ef6 0x92c49542bb8062))) (q (q (w 0x15de26884d30f8a 0x1f142c985170549 0x24aa2bbc4d30aee 0x134c2bb87c5048a) (w 0xa6c2c8457789a2 0x1a42ca45ad9392 0x73c105463380de 0x1a64105486583ea)) (q (w 0x275a15ac1a7056a 0x15de2a084ed0aee 0x18e42bb88270f85 0x219415a828f1386) (w 0x1a2c43084fb0b4a 0xc439787bd0b7a 0xaec078877b034e 0xad64e0874f0ece)))) (q (q (q (w 0x13ec15dc8f91169 0xad43e385778b7a 0x1d3c3b3877b034e 0xad607880311382) (w 0x3c415a85770c91 0x15de3bd87670062 0x16f63e382610cbd 0x153431c855b0b31)) (q (w 0x12843e080bf0936 0x215a05fc6891182 0x12842ca80bf11f2 0x16f40ea81d3039e) (w 0x6842d587c704c2 0x1a244608577034a 0x1dec39787bd0f42 0xc44e0874f0ece))) (q (q (w 0x1c3205fc2b501e2 0x100c1bf40f181be 0x155406683ea856b 0xfae029850886ff) (w 0xada1e0c3c112b1 0x12642a742b783aa 0x13e027874c8937 0x1202250c45b0bb5)) (q (w 0x195428a44818786 0x138c1e1853e8a9b 0x138e1a2839a8787 0x15de26986310a61) (w 0x562089c1130169 0xba420f45ab80b6 0x25422945bd85ca 0xb2e2f482ca88a7)))))))) (q (q (q (q (q (q (q (w 0x263a2f4c30111c5 0x25410d463183c6 0x1a941d586b28c93 0xa9c3604655923a) (w 0xa8c36242a7853e 0x38435c4689853e 0x267a397c41101be 0x103c17b474d8016)) (q (w 0x69c42f474f91ae 0x1ef633c82be8ecf 0x1a723e0c7df120d 0x139c29f4827853e) (w 0x1816114860490bf 0x11320a1c04d0285 0x12ac2ba4387870e 0xe8c05a4865895e))) (q (q (w 0x1c00689a4914f 0xe043b4895c9173 0x173e2e782108703 0x139e12684e7135d) (w 0x1a52483c0590169 0x112a48ec17102ee 0x13fa1e6c44d079a 0x10c42bd44ff834e)) (q (w 0x102c08c4959853e 0xc04261495d8806 0x145c19c8450931f 0x18aa4cfc92b12e6) (w 0x26960058007001a 0x17f24e0c0d70235 0x275e0058007001a 0x153a4edc1710dd5)))) (q (q (q (w 0x2da4eec26107a2 0x18d24efc21d00c6 0x25fc20e49e18246 0x594373497f8836) (w 0x27960ea82bc93c7 0x1ca24f3c4610dcd 0x7ec3a649e9825a 0x27b60b286e493d7)) (q (w 0xb6a4f7c1a712d9 0x134c27f42db90d6 0x5940b4869490d7 0x6540cc825093e3) (w 0x24164f8890493e7 0x27c63bc80750e09 0x1a9244fc89f0f0d 0x24da4fac7b70456))) (q (q (w 0x1e6a4fbc1990ac2 0x1b124fcc6d702ea 0x27f60b589fb82ce 0x27fe0b581750d71) (w 0x3400580071091 0x1a4c121899a9093 0x1ada4cdc16902ce 0x1b6a500c16702ca)) (q (w 0x280e50086b902da 0x275a272c51709c9 0xc043f147dd8fba 0x1f263e4884893af) (w 0x22e2424c74d057d 0x5cc34a4a058d5a 0x1ae234ac9ad0d6e 0x1a4a4d6c16902e6))))) (q (q (q (q (w 0x26b64d6869702ce 0x1bae364816d0dd5 0x281e36b816d0df1 0x282636481730d49) (w 0x15ba505c24305b1 0x66428d4a0d86b6 0x25f628b897c8a37 0x283e3dc83ad0d69)) (q (w 0x1df2508c4d30e3d 0x184c45c49299252 0x942356c1690d5a 0x134c47848b98402) (w 0x284e0c2850891e3 0x1f0a4d2c6f31349 0x10cc3bd496592ca 0x14c0f34a158d86))) (q (q (w 0x281c23f86ea942f 0x17e450885fc8dd7 0xdd61ba882a9433 0x8ba415c0971301) (w 0x3e4447422f8406 0x26060bd89b4911f 0x27f2244c48911b9 0x25dc44d48dd9336)) (q (w 0xdc625683709137 0x15324cdc17f13b1 0x120c4dd454d895a 0x1af60bf86bc936b) (w 0xe1a323c4830c8d 0x120c4bf4387890a 0x12e432804a8907 0xf3215ac9770569)))) (q (q (q (w 0xeb41c643cd890a 0x121632b8848875b 0x195e34f81730d85 0xb7a0f4c1fb03d1) (w 0x265c38a48499172 0x265e18087ca92ff 0x1dea2dec5bd0f41 0x6c36f477b8862)) (q (w 0x8ac357401b897e 0x180c18449bb8fc6 0x180e21885928613 0xb824ecc4310f89) (w 0xeac4554a1b8472 0x287e1d58488943b 0x27f64fe89ff0e0d 0x24ca510c1730d41))) (q (q (w 0x1b0a490c92102ee 0x582499c77502ea 0x1f44c34a23810a 0x1b9c09489e8944b) (w 0x248c4f4c70702ca 0x4cc092862a944f 0x1d1e03e87469453 0x45a515ca210d89)) (q (w 0x278c3834a2d819e 0x279e4f3879093c7 0x278c0b8816b0db5 0x1e340b5870a8db7) (w 0x1e5c0b5871493c7 0x1e44469878c945f 0x5ac2fb48d38f32 0x1b6c51381291463)))))) (q (q (q (q (q (w 0x28c651887289467 0x126a51ac50b09ed 0x20443cc449b87a2 0x25f251bc7970f3a) (w 0x24943c64a398a36 0x154026858c9477 0xd8e1ca8362947b 0x1a4e0bb81750d25)) (q (w 0x289c09b81711451 0x1b6c0968a32944f 0x28ce0b8862a9453 0x2474373816f0d41) (w 0x1c4c0b58794947f 0x21c604b88709483 0x12ce25984b50a71 0x1422078c72f01e1))) (q (q (w 0x69c41944b58c52 0x224607f88909487 0xd9617a83e506c9 0x1f8a522c4370d91) (w 0x182521c7711486 0x291e05a80b903fe 0x17f23adca430eb5 0x1caa521c133026e)) (q (w 0xac2674a4983c2 0x1a0617586809497 0x1c5a526c6890ec1 0x293e387870b0cb6) (w 0x1e62225c0310895 0x5ac3c84a5182d6 0x1e340bb86a494a7 0x1aa40bb87908d4b)))) (q (q (q (w 0x29560bb86b08d53 0x1c5a529ca530e1d 0x5d436a4a5794a2 0x69c2e74a598f32) (w 0xde433845cf8062 0xa840d1829286f3 0x19c603c86348347 0x286a52dc1770d5d)) (q (w 0x215c3b04a1b8556 0x46252ec031149a 0x236252fc0cf01ea 0xbc423c4a618a2e) (w 0x1c2c1d5871888f3 0x1e440b886ee94c7 0x299e11482d694cb 0x2692515c6931455))) (q (q (w 0x29a63098863105a 0x1e32535c94b1359 0x5c437c49db93b6 0x11fc537c79b14db) (w 0xe5c4d64a7193b6 0x1abc0d3869c94e7 0x29de2e7876094eb 0x244a34dc1af0d35)) (q (w 0xafa489c12d0252 0x4b41358129030a 0x7860f0818494f3 0x29ee3f181a70ee1) (w 0x1c0a345c0310d15 0xc440d4a7d82d6 0x106601884189037 0x11320afc03102bd))))) (q (q (q (q (w 0xc4224444d8062 0x125601884948893 0x107a20ec0310839 0xc420d441f8062) (w 0x113e018844e8837 0xe3a1c6c0310719 0xc41c8438f8062 0x215e01888568723)) (q (w 0x20222d7c0310b5d 0xc42c448098062 0x197e018865e8b13 0xa2485c0311215) (w 0xc418540298062 0x204601888108617 0x205221cc0310871 0xc418748158062))) (q (q (w 0x22b601888ac861f 0xc323b3c0310ecd 0xc44e5430d8062 0x28460188a109397) (w 0x28621d6c0310759 0xc438f4a198062 0x16f601885bc8e3f 0x234a51bc031146d)) (q (w 0xc42bb48d38062 0xc601883488aef 0xa21a4c6231049 0x186c20e4a7f842e) (w 0x37c07887029503 0x85c01381b281bf 0xd2c4da87c2804f 0x6ce0f184b481e3)))) (q (q (q (w 0x17ea25ac2f9071d 0x48c0b080ff01fa 0x26d646b81588f87 0x48c46f81210bf5) (w 0xa6416082d69507 0x73c0e985950316 0x83c10681a1034a 0x17ea14cc5f110c2)) (q (w 0x1ad2542c07f00f2 0x5c437d81771506 0x5ac38d81750db2 0x209441f8494950f) (w 0x17ea545c4311513 0xac2546c0f701e6 0x116c547c2dd13a2 0x56405889c49523))) (q (q (w 0xac450882830fca 0x1fac16e829705be 0x1fac23f87b9072e 0x1f0c3e38967072e) (w 0x2d41d18a888163 0x259c54880b102aa 0x17ec3e180210f8e 0x1ad4543879d150a)) (q (w 0x48c54686d902e6 0xe8c54540b1818a 0x1f024b3c0b70f87 0x90c544c2490c26) (w 0x1f44024846112ce 0x2a3403c87c70272 0x5bc36c86b501f2 0x1e7405886fb02da))))))) (q (q (q (q (q (q (w 0xfdc40040b1950e 0x430783db07e6 0x1f940d3829504be 0x1d403787b90b82) (w 0x168427d867302be 0x20944e988030822 0x1eac3b986871036 0x638d80db0e82)) (q (w 0x446059811105c1 0xf6e35a879d1206 0x2cc50582490f81 0x436086810f01aa) (w 0x1fac000845b02b1 0x1e7436c810d049e 0x1f441ed875d0222 0x4b409780550f12))) (q (q (w 0xc0208059009a 0x635a86d90f3a 0x47c087c2a90f81 0x5641c582430492) (w 0x1f7c08680b50166 0x1bec02d8a888167 0x43e155810e821b 0x2cc02d810d05b2)) (q (w 0x42fd80250042 0x1ad436c879d018a 0x59c0b481650df6 0x654380b10e36) (w 0x1ad4409810f05b9 0x86543879d02d2 0xd140e688a30fd1 0xeb410688310a5e)))) (q (q (q (w 0x8ac30588610cb2 0x1fac41289d31006 0x283c16e810f10fe 0x244049875d0f72) (w 0x2a0c2fd87890d6a 0x1340318121024a 0x10ac23f40b182c2 0x43c47a811b0fd6)) (q (w 0x4d43e884611026 0x21c54287b90186 0x2c437d816f0d6a 0x1e74010871b02c2) (w 0x582010c001150e 0x1ad437d8121150a 0x59c0b9816d0e36 0x600080210db2))) (q (q (w 0x274a010c1550169 0x241a058c15f0676 0x75432f40b380fa 0x43e25a8428821b) (w 0x10a4088c56b0641 0xd8e1b983628457 0x1e421edc0e10ec1 0x23c0c344b58cd2)) (q (w 0x187c22745fb8c92 0x1a1e3ab83a08c1f 0x1ad607f80fd0e51 0x113a36cc3d11035) (w 0x1c4c246fb87a2 0x20d413747418016 0x9e01382148eaf 0xa210ac2610f0d))))) (q (q (q (q (w 0x86c014473b8e76 0x1dce199867e8ebb 0x16121ebc3d7089d 0xf6c362478986f6) (w 0xa9e1538a4c87b7 0xa23d5c2610529 0x11942ea47c18362 0x1e0c3b3875e88cb)) (q (w 0xf4420f47c7937a 0x1f7e333868a8fa3 0x167c2c447e58a96 0x23d617f84bc8fd3) (w 0xe42481c61b083d 0x241e305815f082e 0x13e2078c0f10719 0x57a4b3c17d0302))) (q (q (w 0xe2420f498580ea 0x14f21c4c44f02be 0xcc05c49bd877e 0x4cc41e4a0f8102) (w 0x1c3241ec8df0246 0x5b40b386ed024a 0x2fc16e82a90d96 0x164c12482de949b)) (q (w 0x27542c9c813149a 0x1c96392858893ab 0x5ac365883d0e19 0x1e3c4ea86ed02ea) (w 0x2fa2c9c593017e 0x5a4376870d024a 0x164e2c986a702de 0x46206cc2ab01b1)))) (q (q (q (w 0x18c45346a7804a 0x229e3268588907b 0x1d5a4eac08712bd 0x1184226464b8c96) (w 0x19260d78648949b 0x23ca428c8510b01 0x6ec42a4a8383c6 0x2a16305882490ab)) (q (w 0xe7a543c5a50d15 0x145c33c4a89810e 0x1c9233cc469106a 0x13ec4e947258696) (w 0x221644288d2951b 0x1c6c1e8834b089d 0x1c6e385870f0e2e 0x122c14885731141))) (q (q (w 0x185c31284fb01da 0x15ce1e886210cce 0x18ea310c2f10ee5 0x70c4f54625950a) (w 0x23ca31dc2df05ba 0x7044b04773894a 0x209229bc4cf0a6e 0x2092469c3011502)) (q (w 0x2b44da49eb8c36 0x145c43a40ad8076 0x26d62fa841890eb 0x6a624e81a90985) (w 0x1dd227cc8a709f1 0x10144e948a7853e 0x146e2a0851a880b 0x197a540c19904dd)))))) (q (q (q (q (q (w 0x8a41054a9184c2 0xc6618c84ce9527 0x128c2c084fd057d 0x154e2b385510aa6) (w 0x107420f83f307b9 0x11e023806087bb 0x20da1f5c35b07d5 0x50a1f9c973038e)) (q (w 0xcfc2e540cb8196 0xd8a0a1c1170236 0xe2c15a405180a2 0xcfe24c87e4856b) (w 0x1ed43d9849b0f59 0x1b4a1b1c7af0f72 0x1f422e5c71502ce 0x12d43c747ad8602))) (q (q (w 0x255a3d7c79d096b 0x10723dcc9cd0932 0x5823e8c43301c2 0x1a1a3f2c097018a) (w 0xc51e4957805e 0xe841b9839e92e7 0x1e7424d879086e7 0x28f63cc87970f1e)) (q (w 0x1e643cb833f0f39 0x11be2378548867f 0x18d22a4c4311001 0x200609a88df0272) (w 0xad2310c3390c41 0x12cc30642b592ee 0x114643684508967 0x19e2306c4ab10a9)))) (q (q (q (w 0xbcc1e246798332 0x66432543c585ea 0xaac15480068c97 0x25de06d841a90ab) (w 0xdfe2c1855306fd 0x20722a9c8b10e05 0x11c41ce48b1903e 0x151c4c444718fea)) (q (w 0x265c3dd4547889e 0x221a078c0f1071e 0x1c3438c871512fe 0x121643684848f77) (w 0x5624cbc0670d65 0x5160a581450092 0x9a54ac2a31011 0x229c3af41df83be))) (q (q (w 0x2a5e07a8a2c914f 0x14e252fc7ff14bd 0x1eda0e3c53d038e 0x106254cc71900ea) (w 0x17ec10d4a9b8602 0x2a7630989ac8bf7 0x2a7e09c81350e51 0xb4550c8eb119d)) (q (w 0x4ec54f81390056 0xaf2551c09702c2 0xf44130844f0bca 0x1e6c1df8a20857b) (w 0x1e5c15384371422 0x1dd415e879d0ace 0x86c2d9878f039a 0x3dc01580ff0d8a))))) (q (q (q (q (w 0xe7c3f983450e52 0x1f9455187910e62 0xaf604b81610ec2 0x159439584cb0a11) (w 0xb4394805500a6 0x25c0b087e5057a 0x132e5488774857b 0x16122f2c9d70f6d)) (q (w 0xeac3c645198a32 0xeac3c349d78f36 0x8d411d891a954b 0x2a9e4a589fc8477) (w 0x8ec36d81291289 0x64c11d8aa705b6 0x37c21b88d285b7 0x65416d44378e1a))) (q (q (w 0x25164a586da85b7 0x155c21585531011 0x250c143c287023e 0x36c42b49438332) (w 0x9fc3818553022e 0x250e06a894304aa 0x17dc08b802b0c61 0x80c41487f7106a)) (q (w 0x90405689430566 0x354096894b0e26 0x244c0198286815b 0x252c06a8281050a) (w 0xa064c58199126e 0x283c09489b70209 0x235c15a83c112a2 0xa1e06a871308ea)))) (q (q (q (w 0x158c2fb83c1141d 0x245c14385830252 0x4b438980ad0502 0x2040198466815b) (w 0x8ec48d899d0bee 0xb6c4a2812d015a 0x10dc35c40ad954e 0xa0600186868477)) (q (w 0x34e3cd80d30f2d 0xa1e2b484b70b01 0xad62c486090721 0x1a1216dc34b0719) (w 0x46221bc3010932 0xafa141c11d0506 0x11c05c40cb8196 0xd261a48884808f))) (q (q (w 0xc322b1c5a1120d 0x1764450482983aa 0xa743c845d99182 0x158c307429d8d9a) (w 0x1d41a589cd104a 0x1f9c24d87e28ac7 0x183e3e287eb0f9e 0x12f23f5c2290a5d)) (q (w 0xeec1ec401b8036 0x3041e3865309a6 0x152c2ea85f30036 0x115c46085a506d2) (w 0x126421c89cd0d16 0x19a443c844a8037 0x1b42e740c187a2 0x39c4d9436983a6)))))))))) (q (q (q (q (w 0xf661e484488777 0x6de0de81b7097d 0x1b120dec475037d 0x1e0a0dfc6b702e2) (w 0xa02329c7850932 0x25c10d872b005e 0xa060ea8820805f 0x16e41d981b90a61)) (q (w 0x1c9c3c988ed0cd6 0x16c40b487068373 0x87410280290462 0x16dc3c685310ba6) (w 0x6dc17e8327039a 0x12644b6868509f2 0x1ff439387930372 0x16242cf868b0b4a))) (q (q (w 0x284440a827909a6 0x26044b641b98a1e 0x1e4c0dc804b0be6 0x1a2c2d287fd0f16) (w 0x143c40a8a1109a6 0xa2c3b041b98a1a 0x22b42938a8a840b 0xa2e07687608463)) (q (w 0x8c40148aa30e0e 0x1e3410284bf09de 0x15a43c78a9b0836 0x1564224879d0f22) (w 0x187c0dc83f707f2 0x1a2c2d28617139a 0x1e5c508881509a6 0x3d407d87288373)))) (q (q (w 0x244407985c8840b 0x17a2118ca23137e 0x173c34584f10b4a 0xc9e1808a850722) (w 0xad2224c1350bc1 0x1fc54f44ef924a 0x2094305847c89e3 0x1e5a293c0290f1e)) (w 0x2a7c04885270ace 0x15a422484f10d42 0x893 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1982578),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,157910128074227728678077305893009108828226),(14,130868802688602808906743815),(15,972864940955304071),(16,8154397715623509606536),(19,1035924683063902376),(20,1425454),(23,70730646931628243079741599),(24,14764671032),(28,7969898747490334834823),(30,896308694488260742),(31,7674741834561635860620),(35,515044718053547159299254493320),(37,930965367765784113939005112386),(39,8633913992795529773222),(40,119860794843279),(76,1612350795918622758),(83,12953395353),(85,1085487371528036553),(86,842269348190101534),(88,2080555022),(89,7674777866107433869448),(95,14362820694),(96,4243165518152600313878),(99,98416425255046),(101,8043622682736775626895),(105,111230030877634737438457904),(108,7121204408210557182087),(111,117658348617751),(120,827014676889565655717609332750),(129,109411608748178),(134,58827831918639),(135,827009236169939003693645553678),(136,968387183005720710),(137,65591900248762061748813964),(161,68916926097749931902288020),(162,8117549279416155275410),(163,1612416766616289350),(175,157232243326990),(193,120407731724422),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(205,16241762475),(206,194621209362531),(209,1396172513025007638),(212,886472062269703258505560317959),(213,10847144907794660253702),(214,792729753027223687),(216,1035924132972388494),(217,71032730812568315580629148),(218,16309256373),(219,1612345298024603689),(220,569510450680071540501503361088),(222,16309199005),(223,105563586494488),(224,128104850071694),(227,132506990543017),(228,65289669010057027776749704),(232,2170465435547780508135207559380998),(236,106115422847129),(237,10994736881380184383498),(239,8671005639326553186472),(240,842269349062525062),(243,837765199746654346),(244,1053939631262097546),(245,1053944578930204810),(254,130305752514731),(258,7932964726946336424000),(266,8855274888140710928435),(277,65289927305010855409795206),(278,132506923507913),(279,1080969473349263407),(280,1085463728135282833),(285,7895918115858609201182),(297,8855301946026721869968),(306,2312442300355490579888528234397714),(309,1094477525801844870),(310,106115355795602),(311,133053457793194),(318,127243722429311588778786836),(320,91277847448039477437923375),(321,972877035583225992),(323,129756802220212),(325,864738961506164759),(328,11437499272096421175318),(332,589385676195812714046778662438842814054414),(334,8043645190834743615543),(338,16309387445),(339,12886147129),(343,16443187352),(344,12953485464),(346,43435675926542),(347,11585037196439035723823),(349,11437850583653882978342),(350,8670902065331216572480),(357,247606446115881701997610811420),(365,12322906976431257542670),(374,8929215044004330766538),(375,4243215057748501389391),(388,15052930516600733884422),(389,846849518089030855946956030024),(390,4027015210),(391,481918149437308975),(396,8560329705973458714759),(403,32342566095827116572925966),(408,1035947225669755014),(411,16242270381),(413,3547423),(414,8597218667429291565204),(415,73148646198845036336513074),(419,2028466291749516073564784185065478),(420,73148646144809542489923648),(423,1026942225773822109),(427,1666452816124461106),(432,16443252917),(433,7505090787060779112545627602010162),(434,8966171583096624423118),(436,3800385095994014294027),(440,32947139713123221101887532),(441,113813212414094),(442,15705284811),(443,129207784546474),(444,132505983885488),(447,134156727574706),(448,4787193425973211725244648909938828),(451,12765561280205943332879),(452,7018560560291902968519433935642646),(453,125359158403281),(454,1504246261309063182),(455,1504246261309030414),(456,1504245711217672206),(457,96218677321870),(459,16174817425),(470,1504245711217238030),(475,1085492868750647503),(477,11437373171306787553299),(480,1085492868750647441),(481,1085494517279621265),(482,131955691233486),(483,3187027),(486,7017998479299053705295269300813830),(491,1558308699096301587),(492,1558361475721683018),(493,864774697177841687),(494,846853145309220564801958363154),(496,1094492921246490777),(499,1094495670428688586),(500,96218408665227),(501,1058470171944542347),(502,7674710322558048206879),(505,132506923434153),(506,12953518129),(511,1103514963975757970),(514,30239925518358),(515,1053947873034969143),(519,16175038669),(524,1540279456911474758),(525,1540279456911474710),(526,1540279456911376406),(527,1540278906820018198),(528,1053944579131490446),(529,716154810164428846),(539,108203104115611853010952271),(540,63779392733266),(541,132506922590289),(548,8966104013705023971392),(549,190221686366290),(550,190221686366282),(551,190221619183690),(552,15839404232),(553,1040445325188653191),(555,3416427),(562,960671697062449730511476113437),(563,6494033123002691993736),(564,15839207605),(566,113810125013137),(567,1089991520709894349),(568,8744783628215493673102),(572,121510666248348),(573,113810125037703),(574,12322888959833657434129),(575,62128581705807),(576,1085497268072161425),(577,465523393786755840861655188370248951742470),(578,102816418201768),(579,1558296054712582175),(580,12322888959833724805134),(581,12617969311018801094687),(582,131957033337009),(586,193520221225040),(589,111829881547431942942285874),(590,194621209395299),(591,16242262243),(592,134156593750109),(593,15705358563),(594,1859799),(595,8597119600882410184846),(600,124806650757288),(601,1085497268005109960),(602,846816881224440323224990384150),(603,134706416484532),(605,132505110683753),(611,396364600662482975),(613,7084387457061372747818),(624,113652309221987349571502152),(625,936862535235256395),(626,1085496718316282025),(627,1085481323140030609),(628,128108541313192),(629,131957033337000),(631,69521130699039289364709390),(636,58830449360938),(637,3547447),(639,108202698242195238399959087),(648,106115422691473),(649,1058466873409659027),(650,1639371844329504812),(652,15772385485),(653,16174653555),(654,1067467474789310662),(656,1080994218401956012),(659,64684615682789930628022289),(660,13892722742),(666,87421711597622),(667,571996610170284746407102693518),(675,7343088965789655503642499542835242),(676,1693417239149862999),(678,33853944681719847509622818),(681,105563719933982),(686,1675403390463148084),(689,3948013107173992554527),(690,1058442130840871051),(695,8670987639222433071242),(697,104878558012581432909029407),(699,62129319837744),(708,424),(709,14351864145614343323654),(710,8486466158039661658246),(711,14499438098204019736582),(712,14315123789751604543522),(713,1753174),(714,14942159955973048975366),(715,15089733908562725388294),(716,15089887040847405711394),(717,8560226104488653357120),(718,8634112112688173015079),(719,3481969),(720,3514655),(721,3547451),(722,3449191),(723,14499591230488700059682),(725,990887036314615953),(726,16616688727487078253592262427055153162),(727,47832447205401),(729,1058448728514674830),(732,14794739135668052885538),(733,14499591248083033849922),(734,188030850195478),(735,3187043),(736,1040449725315760270),(738,8412710712440176369806),(741,126454441640038),(743,463901001343385614),(744,34155991687194967395319822),(746,14315123807345938333762),(747,14647165200672710262850),(748,126038633780181514431455287),(749,134156593750236),(750,2810167),(751,869290946491195534),(752,7084265876919165763648),(753,1802349),(754,8855473096552094556231),(755,1630433364417462346),(756,108202661326189092844003375),(758,80273610948675),(760,3547457),(761,14942313105852063088706),(762,2028466291749516060052333485178886),(763,711649014735487006),(764,1035908187906162790),(765,7637758287067730985106),(766,1080944184179867760),(767,15052993570294320398402),(769,963869287847886937),(770,13577312604387052888111),(771,10671538315),(772,3481935),(773,3514703),(774,277330306866150144393750085666),(775,7505090788874315469965556129333298),(776,16376488109),(777,12953493657),(779,3449175),(781,3514711),(783,3416411),(784,1053970420540760265),(785,3514715),(786,3948067152569081397327),(787,1540278906819895321),(788,8043694749677467713692),(789,702641815480746012),(791,194071587651640),(792,8670811983992216232071),(793,122406174417886809864421391),(794,1053922586415644778),(797,125357279051947),(798,3837386686476415598630),(799,61146779980865764650456421484267634754),(800,12953452601),(803,1558308699163549783),(804,1040445325121503367),(805,133053457834157),(806,3481963),(809,8634112156672665083962),(810,131955220938833),(811,102264783110202),(813,481935743771099215),(814,11437373169657520209951),(815,3959832618),(816,16175161564),(817,684627416971264024),(818,111838699712602522761609266),(819,3449203),(820,12618090910408166268950),(824,70728027169676516144496746),(826,8338838154005971812416),(827,2028466290842674116885172300431366),(828,1085470326950109358),(831,8634058125577939419334),(832,32040297801453765893636102),(833,8634112159971199967296),(834,1612350795918622790),(835,8634058125027579117706),(836,105563317280823),(837,420),(838,1085481323206942862),(839,1085495067438227601),(840,869293696008462390),(841,10201727041),(842,10470228112),(844,1581105),(845,1040428282691068039),(850,113262583742542),(851,7969682571958972121223),(852,119859653509210),(854,7121217923957040218143),(858,7932964730244871307328),(862,2028404386284037923462673126735878),(876,63228093358167),(877,12886196380),(879,247614002861602096447494873094),(880,95667981844526),(885,8855364982675931365464),(893,1558308699096408138),(895,93696068076206599713513494),(909,856727655831627959770402185246),(910,932356186829086859),(911,6980042808),(912,1666456664415027250),(914,486447589735653418),(916,864771402066083904),(917,1035924132972314758),(918,129207784259659),(919,711652309847171095),(920,932356186829086879),(921,657603620183785518),(923,124807925784691),(925,96768432947246),(927,2028466291749552967052931537059858),(928,8412526041763293757582),(929,8892389113699881304268),(930,1612345298024587305),(931,1058460275534078091),(932,120960977551507),(934,1026919682631098536),(935,1085492868750573725),(936,1085463728604979342),(937,1058459725644046478),(938,9003105611336935686322),(939,133053457834154),(940,12550815787),(941,93700606493212720948060210),(942,93469629595694),(947,463901001410535438),(948,120956816351372),(953,132506923491498),(957,117660227149882),(960,837768498281513018),(964,14765662413),(981,11437499272096353927190),(982,103367400792108542871592982),(983,846824134927031085112714854422),(984,927840490828922958),(988,517973337956999210),(989,886437612163975312065207517214),(990,1053945129088696492),(991,1058460275534569670),(992,1035921382918176814),(993,14026506327),(995,91282533493061170858680334),(996,981883686357368922),(1000,1540278906014588953),(1002,1035926881885814886),(1004,1053941280395296874),(1006,1080962878159519856),(1007,371),(1010,113811198828691),(1012,369),(1013,13577312604387119996975),(1014,1504246261309063238),(1015,14564376781),(1016,196819561537571),(1017,113812742332555),(1018,113813011112078),(1019,12550750355),(1020,1058466322915647686),(1021,133603213615274),(1022,3449209),(1023,1026940026482163865),(1024,8634062602235907547242),(1025,413),(1026,3088695),(1027,16376496221),(1028,7785349176),(1029,8670987648019868237962),(1030,1080950781651853342),(1031,3481959),(1032,517972787932479526),(1033,12953428113),(1034,63779258556504),(1035,1058466873409683663),(1036,869296444452053046),(1037,6174761042),(1038,968388282986668167),(1039,1026937277300465809),(1040,11142297321521979711530),(1041,1080983767806247005),(1042,428),(1043,79169199742992),(1044,58827899101231),(1045,932341339932188702),(1046,106114214731921),(1047,1950085030084952078),(1048,11142315338119512449038),(1049,1396151622304153638),(1050,102816753819818),(1051,132506923630800),(1052,3367548648892260790728930442054176270729756678),(1053,118208171548814),(1054,653098920910135311),(1055,3514721),(1056,3449143),(1057,1558304301117038671),(1058,3416379),(1059,86320656105530),(1060,8855504614606821982352),(1061,837749804301860922),(1062,837756952402509882),(1063,14765531309),(1064,129754922918058),(1065,13960339595),(1066,8412584594056007590023),(1067,30790016974870),(1068,106115221495953),(1069,80273610948662),(1070,133606502260949),(1071,1085481872895901865),(1072,3547439),(1073,12953444525),(1074,25233760344),(1075,125359158419656),(1076,14362026038),(1077,108203030283588565171888175),(1078,229),(1079,1657386792527921231),(1080,7637740263871517638790),(1081,102815008604250),(1082,1085496716370075823),(1083,132504104665263),(1085,1896072624640409638),(1086,2941271),(1087,16174817453),(1088,8707921672962785788108),(1089,8486340029205837258813),(1091,1612350795918393382),(1092,8043748777478558138458),(1093,14832533653),(1094,927821796849270862),(1095,968361341193633816),(1096,118208171483271),(1097,8633787858466026315806),(1098,69518621698681120282239015),(1099,1058470171944542378),(1100,10671472663),(1101,1085497268004847784),(1102,132505715417264),(1103,8855274904080005603375),(1105,129206173646957),(1106,1040445877024571527),(1107,105565598990393),(1108,972895730300797011),(1109,15200986373594140049488),(1110,26391433527334),(1111,1035947767102824487),(1112,8412683688093565460615),(1113,12886196368),(1114,11437499272096421175334),(1115,1062978719844114637),(1116,8855504605810728960144),(1117,1693416687716180024),(1118,6862832853051513225232),(1119,13060772240176380764199),(1120,3416435),(1121,8043496572600890507354),(1122,11142315338119445266446),(1123,117657945956491),(1124,1396146123604959254),(1125,936862532081139847),(1126,3837319114888812216342),(1127,8633913992245169733770),(1128,1049465171377447046),(1129,463919145969901590),(1130,927828394320977935),(1131,125359158263965),(1132,132506990485680),(1133,103375480398456633684475911),(1134,810745250981281823),(1135,87421443252359),(1136,932325396946477086),(1137,13208332681418425950255),(1138,16242229475),(1139,113810125013127),(1140,15772434571),(1141,1058466322848465038),(1142,13873626945170107465812),(1143,1080970025991839919),(1144,1657386792191909905),(1145,132506923581610),(1146,13208337187768711700553),(1147,13651108582383788974135),(1148,1581113),(1149,1504264403250921486),(1150,1026941125658230984),(1151,68916704763853643288092819),(1152,7600923336362504347663),(1153,1932092074401251350),(1154,10604478608),(1156,8412584591307564245134),(1157,1504253408134668358),(1158,102265185861767),(1159,96217938968711),(1160,96217938993287),(1162,8412526042313250930856),(1164,16242155731),(1165,810742502202261534),(1166,10470162497),(1167,864790096045736000),(1168,864787346394071183),(1169,864793943463739456),(1171,1094480267869478976),(1172,981886983817895994),(1173,132506923630768),(1174,132506923171945),(1175,224308023312483),(1176,128655344107691),(1177,105565599760442),(1178,53199082445646305766228104),(1179,134156526633132),(1180,9003092074696912765099),(1181,62128313196592),(1182,71032730812578761746538634),(1183,91819892392071),(1184,1058470170803527855),(1187,6457072074813548388382),(1188,96768768532615),(1189,12953444497),(1190,1657386792527913008),(1191,8892141388778314014750),(1192,7969898747490334834833),(1193,481935193277063182),(1194,16376537323),(1195,70730204160208885702017159),(1196,1693410640334954551),(1197,13355929156955920621615),(1198,995412625906122888),(1199,1058466322915647630),(1200,131957033410728),(1201,14362542169),(1202,1053959970750283865),(1203,199018785882147),(1204,8892199937224012447774),(1205,127004197142558),(1206,13208386729564038815782),(1207,7969822201690302128264),(1208,716156463526002742),(1209,126458200187019),(1210,224308023345251),(1211,1540314091594899538),(1212,105563585773593),(1213,936862535235526801),(1214,8892389113697733558444),(1215,8486430102296889712670),(1217,1058466322848489614),(1218,1288072927291629590),(1219,8671005660219421343883),(1220,13355924648408021327914),(1222,1085463728873414798),(1223,13208332681419566997542),(1224,131957100322997),(1225,118208104022046),(1226,986391134543929514),(1227,8855085735304879267855),(1228,468422193693638681),(1229,247607957310063223079140941863),(1231,132506923598000),(1232,1035941169227751463),(1233,8486484121854260568154),(1234,810742502202245148),(1235,8043483057952845250653),(1236,68916815309192502525001821),(1237,702641815883432070),(1238,10604445840),(1239,1085495067438088337),(1240,11437373169657520111647),(1242,465522895143708307142464802077541291606022),(1243,968367938397724810),(1244,16376357021),(1245,8855473062466562695215),(1246,1085497266461343889),(1248,7969952807728763314326),(1249,15089887043596923011106),(1250,1040445877024596103),(1251,1396146124410445865),(1252,117570471175457090184601610),(1253,63225945612343),(1254,416),(1255,4027015218),(1256,14765465781),(1257,432),(1258,8670956117324985524369),(1259,1080977173152145472),(1260,131955757547609),(1261,113262583840846),(1262,111829881506892948957519927),(1263,936828446481719311),(1264,8633792385158283837546),(1265,113262583857230),(1266,1414189110826254383),(1267,981890282352779328),(1268,864793943396630592),(1269,343),(1270,102265050841119),(1271,108203104088588605979025455),(1272,7600896314764337471503),(1273,1080963428250927248),(1274,8855364976073895190575),(1275,133606770819253),(1276,131954281480304),(1277,105563317338143),(1278,12886196376),(1279,10604445761),(1280,10470227999),(1281,10604478616),(1282,810742502202146832),(1283,131951865561200),(1284,113259899387982),(1285,106115221528721),(1286,71032730817082911062605962),(1287,7674638264415126954119),(1288,62129319903288),(1289,8670987639219748421766),(1290,963872585039945786),(1291,102266259734699),(1292,72544035336753077767831608),(1293,106114617516185),(1294,15200986373594140049487),(1295,12322934004626561294350),(1296,105562780467225),(1297,96217938968721),(1298,8671005660219421368459),(1299,105565666926726),(1300,105565666918534),(1301,12886147216),(1302,6789108968389319221384),(1303,126456723390566),(1304,864777999672754310),(1305,702641815480746049),(1306,1630433364417265706),(1307,73148646198845033249505318),(1308,8929309628393403662510),(1309,8486466157489234174016),(1310,7505090787060779112545626662371378),(1311,12886179984),(1312,15369502878),(1313,1080966725577523312),(1314,927825092095434830),(1315,62871669594184056575180936),(1316,8486344543253510054022),(1317,8560329705973257265287),(1318,190221619118109),(1319,70730204155700334916419614),(1320,128655746220063),(1321,119859653623898),(1322,128652524994625),(1323,128655746646122),(1324,128655746596970),(1325,126453501706305),(1326,864774695634223126),(1327,68916704736806203980669064),(1328,132506923376816),(1329,1080977170870444062),(1330,119859653607514),(1331,11806425149670160793647),(1332,7121231428158852571164),(1333,106114617426072),(1334,131951865233473),(1335,131954281513072),(1336,8855365002467409100888),(1337,132504104452248),(1338,1035907082286850064),(1339,7084013630253613531150),(1340,133603213418630),(1341,1080990361922691111),(1342,10603733046),(1343,96768432914478),(1344,133053457735850),(1345,1085496717980688559),(1347,359),(1348,936862535235395729),(1349,6174728272),(1350,311),(1351,14765531288),(1352,63225878470698),(1353,11142342363015744405542),(1354,63777580441625),(1355,7932928700348475007112),(1356,8855364983772758269967),(1357,12618036865563303231567),(1358,106115020079248),(1360,542280306423910036403689472138),(1362,1080966170586767418)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178435085690a4d 0x1e5c002809100fe 0xa2c05844f18ace 0x1e3c278870700c6) (w 0xcec0af428b8ad2 0x134095872889e3 0xa2e22486db0516 0x1e443cc834b09dd)) (q (w 0x145c45b87428893 0xd1424b86748a4f 0x1e3c27784c3064e 0x203c3c68569124e) (w 0x7340d384b90b12 0x4c436d43278b9e 0x7543c887750276 0xd1428487990696))) (q (q (w 0x73419384b911ca 0x166a277c78d0b9e 0x275a2cdc4d109a6 0x166c4f7879911e6) (w 0x2394277838d0746 0xc9c0e6821d0f3a 0x18243c685cf0ece 0xc9e25c8589101e)) (q (w 0x270c38f84150525 0x203c25f849d0c72 0x13be4e984fb0b12 0x29da2d8c5410ad9) (w 0x14241d081cd00c6 0x24b43cd45b78f2e 0x117422f863f0096 0x1726276878b0f26)))) (q (q (q (w 0x17243c8828b11d5 0x16c43ce84311516 0xbfc1d1821d05f2 0x19cc2c4859f0f1e) (w 0x22ca145c7971006 0x14aa2e4ca3f024e 0xefc3cd84d30372 0x1e5c1d083450b92)) (q (w 0x6e61d185890b3e 0x17841e4848b0e0d 0x6e41ca874908b2 0x1d84412861b0706) (w 0xe8c545845b0862 0x1e6c0de83b68373 0x117422f804b09a6 0x2a2c0dc879113ce))) (q (q (w 0x1e2c3ca879d0862 0x19cc17f83a305f2 0x28d20dcc7971006 0x162c2bf81d706a2) (w 0x19a421c80bd0aae 0x175424c849b07a2 0x1e4c18382ff0372 0x162432687270f16)) (q (w 0x116c4e688c10c36 0x20fc24a845f08ba 0x1e643cb83a3104a 0x642b882928373) (w 0x27bc19586df0036 0x15a43b0879d034e 0x1e4c3cc81b90f1e 0x162440783830f16))))) (q (q (q (q (w 0x117c22e89d309f6 0xe8c412883f092a 0x4a451c40198f2e 0x18fc008879b0e52) (w 0xe0c3c587930dbe 0x270200dc4ed0746 0xa5c15382050ffe 0xc9426c82f70e3e)) (q (w 0x16dc1aa835f0036 0xa2c20884a50ad2 0x80c3ca87970032 0x117c22e85890b3e) (w 0x20fc24a844513ce 0x6617c83a3104a 0x239c00dc1210e51 0x36c07687070fe6))) (q (q (w 0x15ac3d7878f0ec2 0x186c17c80190ace 0x20fc24a844513ce 0x1b1200cc3a3104a) (w 0x1a840b988b31076 0x34c3b383bf00c6 0x167c3b083a30032 0x662b587970b12)) (q (w 0x12fc2ba8543089d 0x18c3b3821d0b36 0x641cc839f068a 0x1d840d3879d05f2) (w 0x20943118589101e 0x15ac3cb88030ce6 0x226414a40198ad2 0x118c23240d384c2)))) (q (q (q (w 0x98c1e686e70b16 0x1a243c8828f024a 0x34c3ba883b0276 0x18c036890100e6) (w 0x1e2c3c9878d064e 0x69c2b4879d0e4e 0x13ec41286230ec2 0x6e62b5879713a6)) (q (w 0x188c1a289e70899 0x1e4418e88250742 0x75e09d8923024a 0x75e0eb80931245) (w 0x22d44e385ad0529 0x1d9c27d81ef03a6 0x1dd413089d30b9e 0x1e74393878b0f26))) (q (q (w 0xc9c3cb41ef834e 0x81603187610ad6 0x81451480831165 0x1d842b4806303de) (w 0x816383856b0f2e 0x1c1c3b08a2903dd 0x7be2b587970ad2 0xa5414d80e31071)) (q (w 0x22d44e58207138e 0x27a43ba84cb04c2 0x1e2c3c981ef00de 0x1c1c3b081a70e4e) (w 0x1e5c4e984fb10c2 0x7be2b4879d0ad6 0x1b143ff88a9089d 0x1e5405880db01ba)))))) (q (q (q (q (q (w 0x37641286230ec2 0x1ffc22f83d90851 0x6419486df01f6 0xfc43cd888713f6) (w 0x19435088b1077e 0xe841cf834501ba 0x7bc008831d06e6 0x20942c48623101e)) (q (w 0x10443c987950f22 0x1d842b58797034e 0x661c182050e0e 0x1e643cd84d313dd) (w 0xc7440e88eb077e 0xe7c1df879a81bb 0x20444f782f909a6 0x1e5c0d385690f3a))) (q (q (w 0x1ca20f7c7610ad6 0x1e644748a0d027a 0x1e5c25280dd03de 0x15a43ce87610ad6) (w 0xd142f340dd8406 0xbe426883a10a76 0x1e6451b849913de 0x73410e822f112e)) (q (w 0x1a8403285cf0ece 0x1624407864d01ba 0x15a43ce84a50032 0x1d842b58797034e) (w 0xc9a00cc2050e0e 0x15ac3cb80191202 0x136426040198ec2 0x16240dc880f05fa)))) (q (q (q (w 0x1d842b58797034e 0x21c06940658f1a 0xcfc2b889ee81a7 0x3763ce87970f32) (w 0x37410184a51471 0x69c4e984fb116a 0x9843cb8589101e 0x6403281d70eea)) (q (w 0x15ac2b487610f3a 0x374478879a81bb 0x196427d80d30d42 0x75c3ba880313a6) (w 0x1e5c0d3801900ca 0x15a43ce87610ad6 0xf442b9844a8033 0x24341a7881680cb))) (q (q (w 0x462069c2f307ca 0x15dc51740dd87f6 0x5ac38c41b98452 0x106a0dcc1b903af) (w 0x9446541ef8c36 0x37620080dc840b 0x65c42e83b7038d 0xc0478a48832f)) (q (w 0x6560ca8252838f 0x72e1a081cb09d5 0x3fc4478173001d 0xe8c25d420781fa) (w 0xa2e47c885684a7 0x2184106820f1336 0x2832153c69913a6 0x10c420e431d87d6))))) (q (q (q (q (w 0x140429b43278602 0x6bc32488a50742 0xca604a8453063e 0xcfe46c84510a79) (w 0xe221a0c4470fd9 0x1a1a072c3d301ca 0x14fa02bc3a100ae 0x6bc3184351894e)) (q (w 0x9741e7854e86ab 0x193c328858b0bae 0x6ec29285150a9a 0xcac022801703ee) (w 0x21844b68211115a 0x23042c4880f13a6 0x126427c836b139a 0x6ee2b38000802f))) (q (q (w 0x10bc24983470fd9 0x182c18088d3083e 0x112a0fbc8250c36 0x175212ec48f0826) (w 0x107a195c45d08be 0x9761808a9b04ba 0x104c244807303ed 0x186c311825d0926)) (q (w 0x125212ec8250c16 0x6a41a343418682 0x16fc1c383910696 0xe9c1d284910baa) (w 0x188c41f880f0682 0xf2c1e888250b12 0x440fb41a98602 0x4840b0866301b6)))) (q (q (q (w 0x1b3c35d8123010a 0x1a4c4ff82cf037e 0x209430581a883ef 0x1b1c35d81f70d7e) (w 0x484331435f8d9e 0x1b2c1b5c8910246 0xb3c0df835f070f 0x1b2a1afc69313fe)) (q (w 0x2140fb8161111e 0x6fc4ff86930246 0x9741c341f7859e 0x1aec1af81f70d7e) (w 0x27fc16781bf0d9e 0xdac0df41f78d26 0x97634989ff059e 0xd7e22f83a50929))) (q (q (w 0x40fb85670da5 0x7de12e86cb07a2 0xdac0b089770d95 0x209440d861b091e) (w 0x484331807f13fe 0x6fc0fb89ff0246 0xfa0fbc693059e 0xfe1dc837300ba)) (q (w 0x107436982ff0c7d 0x13b4000848f0ace 0x1b5c1f886fb089a 0xefc40f834506ce) (w 0xfc10283a10746 0x111436886cf0d8e 0x1b2c331802d01b6 0x48c1b581610242))))))) (q (q (q (q (q (q (w 0x209432c861b0c46 0x7dc36480871006 0x1a4c4ff82cf037e 0x6fc09389fe807f) (w 0x6fe01f86cd059e 0x23720fbc5690001 0x160c124c2850492 0x97623982dd05be)) (q (w 0x92616e824905bd 0x1b141b5825d0d71 0x49c4d6425d837e 0x4d4331425d84ba) (w 0x280c34a81391122 0x43435f425d84ba 0x129447481b10daa 0x1b0400082610ad6))) (q (q (w 0x4dc361805302c2 0x2244331856900f2 0x182c215810e86cf 0x1b5c1d588250dd6) (w 0x21c06686c9072e 0xd9c07e816100c6 0x1b1435b8a0308c2 0x43e12e86cd037e)) (q (w 0x198c29780351079 0x142c46b8155041a 0x160c09681cd0252 0x1b5c41a821d08d2) (w 0xb7c15882490d7e 0x26b4535839705ba 0xd60ad86d11402 0x24e20aac0630161)))) (q (q (q (w 0x8cc24287fb0ac2 0x92616f823f0472 0x8fc11c88ef0909 0x774540425d85be) (w 0x2a02124c24904ba 0x664158419b8336 0x110c00f826a84bb 0xafc2c084790abe)) (q (w 0x18ec100888b0276 0x49442782df026e 0x7e0cd819910da 0x1a742bc88050cb9) (w 0x12520cdc1690862 0x66c40684310c5e 0xafc2c082550aae 0x18ec14b820108b6))) (q (q (w 0xb7c43f8813109e 0x664436859305ba 0xac200fc25d003e 0x15b20cdc2df13e6) (w 0xac4142827f06fe 0x99c1bf425d85ba 0x4ec501427f8ac2 0x1b6438743678262)) (q (w 0x5840818a4a86d7 0x11e4275818500fe 0x66c0e181250266 0x7a427e85830cf2) (w 0x20d4142805305be 0xdce16e82b108d2 0x72c4b081550041 0x22b40144155899e))))) (q (q (q (q (w 0x235a0e5c2df043a 0x55426281850632 0x280c09481cb033e 0xd9c1b980df06d6) (w 0x70c12e886d0b26 0x66c13f8001039a 0x9240f484fd0cf2 0x11a441a805305be)) (q (w 0xac4142858308b6 0x7c0ec40df85ba 0x185c241401f81be 0x9640e840df8b9a) (w 0x1584000415584c6 0x7a62b585928397 0x926163825b0571 0x176212dc56b003d))) (q (q (w 0x1544000425d88b6 0x14c416a871e84ff 0x200c32c84dd0752 0x3840df83da850b) (w 0xb560df86c4858f 0xe3218cc6ad1235 0x82420243678e7e 0x26821b5ca9104c2)) (q (w 0x1eda1b9ca7500ce 0x754548437f932e 0x99e1338000870f 0x2134c2690001) (w 0x150425b43898aaa 0x9ae13580008723 0xfba1cac541093d 0x157c00043a98a82)))) (q (q (q (w 0xf362a083fe8757 0x21e7c54111c9 0x150417643d987c2 0xf6e2a0891885db) (w 0x9ba19bc541066d 0x150451c426f8a82 0xd961b2800087c3 0x1d5a1f2c3e70001)) (q (w 0x1d5400043e78a82 0xfc62a0864a87df 0x28f21fdc5410e35 0x15041b143ff8a82) (w 0x10062a0846e86c7 0xd22202c5410c1d 0x29e400043498a82 0x6d60da80008827))) (q (q (w 0x20dec1bd0001 0x34c0004197832e 0xa96152800081a7 0x1a82000c9f70001) (w 0x754425441f904e 0x18c02682110c6a 0x5d4510421182c2 0x110e0908a3e885f)) (q (w 0x582223c34b0a8d 0xafa048c09101fe 0x4cc09b81e1030e 0x79439540918122) (w 0x13d2045c0030116 0x162432687251346 0x1e14408878283cb 0x1c5c449895a8897)))))) (q (q (q (q (q (w 0x1da40a544518e2a 0x1176269896c88a7 0x1e143c189ef0ebd 0xfe0ba803e88c7) (w 0x1e5c3cc89ef0ec1 0x11be130885688cb 0x11e637b81650e2d 0x2022242c5ab1031)) (q (w 0x7da249c3ef0aae 0x1db21edc42907b6 0x178c279449b8ad6 0x129e4f58668893f) (w 0xaa4242840d0721 0x1a740fb82dd0b06 0x5a43b086e30d82 0x1c0c53e816502ce))) (q (q (w 0x235c0b686e2881b 0x2a2c0f444858ed6 0x2a220f4c45b0746 0x7a423f87650622) (w 0x1dc421e8a110eda 0x1a7416e8397052e 0x5d40b987030ec2 0x1b04242845b02ce)) (q (w 0x204c40c82dc83d3 0x10f40b7869c887b 0x12160b8876103d2 0x2a2c2bb849b0b25) (w 0x21fc10e8771076a 0x1d8416e881905be 0x126e0f4845b02ee 0x48c4a880cf10b5)))) (q (q (q (w 0x12dc0918970896f 0x254225bc76b11ae 0x235c25b80f702a6 0x1fc01041538ed6) (w 0xec0a9838b0a6a 0x1d82010c76b11ae 0x8453e8153887a 0x1214371849b0d3a)) (q (w 0x21a4404402183d2 0xa5c2c1840d0aae 0x8453e876105ba 0x7a446f853483d3) (w 0x1b8c0b8815283d3 0x2744348415383d2 0x1d820f4c2dd05be 0x1b0401081e902ea))) (q (q (w 0x213c40c415382a6 0x8416e81730d82 0x1d82010c1530d3a 0x54c34e802102ee) (w 0x54e31684948043 0x15e20f4c0670ecd 0x164c34587fd0862 0x103628f85810aae)) (q (w 0x103421ec51b03ed 0x1e5c0518766881b 0x107c01481771516 0x116c10e8247046e) (w 0x146c2c2833f0376 0x147c43f843d0b26 0x5c437240a3881a 0x2444014440d8eea))))) (q (q (q (q (w 0x10f654384be883f 0x12164d888b50e09 0x9e0c981dd004d 0x1bd43cb82c51395) (w 0x98c18281d083bb 0x1d14147881104b2 0x154c38481a71312 0x13ec38887151126)) (q (w 0x193434585a513a6 0x14fc37c42c58b12 0x1d9c22e84d1043a 0x1bd41d189ef034e) (w 0xb1403a816305b6 0x1624304868b0b4a 0x1bdc0b18716858b 0x18c0b04163858a))) (q (q (w 0xb143ac85ce858b 0x22d412a80db0f0a 0x1f840d388330526 0x101e4e984fb080e) (w 0x12643a281551065 0x5564f784ab034e 0x11760e68255057d 0x130c172830502a9)) (q (w 0x13ec24c81a71312 0x193434585a513a6 0x14f43ad41558b12 0x874114850b0746) (w 0xb1410681e505b6 0x1624304886103a2 0xa3c0d289c7088a 0x215c06d89d309f6)))) (q (q (q (w 0x53c42141e5853e 0x7942ad82c904fa 0xd2c1eb829f0d16 0x111a0a7c9cd0c3e) (w 0x7740a7878308ba 0x101c0aa87a50fa6 0x187c0a682cf02c6 0x53e2c4864d139a)) (q (w 0x7a0b1c23f133d 0xec424a40918122 0x79654e88b283bb 0x164c21580db094d) (w 0xa9454b896f145a 0x294213ec03b08d2 0xb164f18a4f0cb6 0xf241e8826907dd))) (q (q (w 0x9f428b857d058a 0x164c2398a5308b6 0x290446b803b14be 0x9a623b89fd1166) (w 0x3405580c50505 0x139c01d84730a3e 0x11a4006427d91ae 0x26f429c8247067a)) (q (w 0x235c273827d0902 0x11d44598a410782 0x9a613489fd019e 0x91e123805b0175) (w 0x91c006824d10bd 0x235c1e0803b04d2 0x11d44598a4113fa 0xaa4155800c84d3)))))))) (q (q (q (q (q (q (q (w 0x314436827d8286 0x28c1cb89ad019e 0x9a623b82690042 0xb1638981650de5) (w 0xf0417b803b0175 0x145c44d42c9849e 0x1941f7882d0376 0x324376801f0dca)) (q (w 0x2400280c701ea 0x34413e4065849e 0x102423586ef00ca 0x2422d80610592) (w 0x326127837880cb 0xb14501816500c9 0x8405189050192 0x24aa032c2690db6))) (q (q (w 0xfbc4b5882d09d2 0x3d42c984310182 0x9f438780db018e 0x3441fe840908d6) (w 0x19450182c905e6 0x28c16280c900c2 0x1b6c482824f0042 0x116c002800904d2)) (q (w 0x2154019811e80cb 0xaa4155800a8183 0x17dc068c2d9018f 0x9a6201840b0182) (w 0xbdc164803b008d 0x19450182690782 0x2414064824f058a 0x11e36d80210146)))) (q (q (q (w 0x24d2134c1650c55 0xcc164895d004a 0x280c068806104d2 0x32401080a3008e) (w 0x1b6c48282c5049e 0x5a4007404780ca 0x32612582d880c3 0x76423980650295)) (q (w 0x52e01080a3008e 0x52c0ecc0c705b9 0x52e53980210146 0x278c4a884410891) (w 0x18c5188083004a 0xfb405c815700b2 0x11cc03283c314c2 0x22cc4fe803b008e))) (q (q (w 0x158c4f1426982d6 0x11040558a510b26 0x28ba13ec9fd045a 0x4141498315034e) (w 0xd0c4e9802d09f6 0xb1623480db0a66 0x47c08c8021052e 0xa448f80d504fa)) (q (w 0x5ac1348241049a 0x91c032847314a6 0x11c45989fd0076 0x52c45982f70782) (w 0x47e023847708ea 0x1914336855d09c1 0xf2c0d485bb0be6 0x293c33983a507a2))))) (q (q (q (q (w 0x200c545860b13c6 0xa413888250156 0x1c442918241129e 0xc9438786fd0e12) (w 0x164c116842b1166 0x116c44e89fd0882 0x11d423b82f708e6 0x272055c11f008e)) (q (w 0x16447089470d4e 0x27605d80b902ae 0x25bc01085530589 0x9044a780290506) (w 0xf0401d80ab013a 0xbdc03288b313fa 0x11c23a8477023e 0x2763098968808f))) (q (q (w 0x34416c88550bed 0x29cc01080a3013a 0x21b4032811f008e 0x19650d891a808f) (w 0x284204ec86314d6 0x7dc2c980ab8862 0x25ac38a82dd052e 0x79404e40d18e32)) (q (w 0xaea04ec7011296 0x264c4e984fb034e 0x47c36c8592823f 0x47e387845b0e0a) (w 0xf9c0e688211325 0x7c16f82dd043a 0x2744e98861023e 0x11cc010804701a2)))) (q (q (q (w 0x3461b580b0813b 0x7342b583cf0a11 0x279454883450daa 0xd43618261090e) (w 0x21842d186590c46 0x1b344e98803104a 0x84239845b02ce 0x28044fe8a6b0052)) (q (w 0x1b64366403582b6 0xd42c98167023f 0xd622d8a0108e6 0x1df20a5c32910e1) (w 0x10cc42b84a704c2 0x7c01080e111f2 0x116c2398593023e 0xa7408584a682af))) (q (q (w 0x164c1638a8d0522 0x164c08f89330042 0x42e0ab845b08e6 0x42c0ab812513f9) (w 0x48c44887288217 0x27f416a842f0242 0x15ac2fc411f8216 0x274c27d88b5034e)) (q (w 0x224401481251096 0xa5c090894b0246 0xf843f0415785ba 0xa40cd83870ece) (w 0x84c40589908353 0x18c0d4823f1056 0x5820d4c2b1043a 0x15ac0d44207840e)))))) (q (q (q (q (q (w 0x49432b8207094a 0x11cc09082df006a 0x42c010815705ba 0xd601a809d0246) (w 0xd416a8175023d 0xb540ba8978806b 0x82085c035013b 0x1b9408fc2610516)) (q (w 0x164c00f80e102af 0x4241cb86ea8353 0x18c04286e1054e 0x3f4372846d02c2) (w 0x5b437486f10266 0x4dc06d815681fb 0x3f4315807902c2 0x6a40b680211122))) (q (q (w 0x280c010845b02da 0x1baa07ec10b006a 0x215c06d896308da 0x98416e8397052e) (w 0x3f4087801f0d86 0xd4501802108b6 0xd601a86950216 0x3f6502816f1349)) (q (w 0x1a7a084c2dd147d 0x1ac2085c6e502de 0x98408686f702de 0xcdc1f880290216) (w 0xaac15480fd10c6 0xd451f80210212 0x684112820e81fb 0x4260ae89c90b22)))) (q (q (q (w 0x9ec45a88bf0a95 0x1654084863704ee 0x272c54881cf03a6 0x34407480e3021a) (w 0x1a2c43084fb0cce 0xa2087c26113a6 0x1b9437c810f14d2 0x59436e86f10dd2)) (q (w 0x1b6a087c5110042 0x246a0abc0350c26 0x43c41681571026 0x3f401a80470db6) (w 0x55e46f8728821f 0x23d20d4c8a30a5d 0xf441854207865a 0x1f244d486d88427))) (q (q (w 0x91e0708290845b 0x1ca2126ca330e51 0x45a007c00f02ee 0x17c416b4037806e) (w 0x4e4425426993a6 0x1f45184271826a 0x27ac20d407d9166 0x9f638682778862)) (q (w 0x9da145c9031049 0x9de2c983c901b6 0x9da14ec3cd0b05 0x1842fb4277884a) (w 0x1c140b386c280c3 0x204c309800a854f 0x1341d042c590da 0x1540018105084e))))) (q (q (q (q (w 0x7160e282e280ab 0x2c442b82610e09 0xb7406d829703ee 0x840018105025a) (w 0x85c11981d88593 0x235416441d990da 0x14c02a81d90052 0xb140018101009a)) (q (w 0x1560018101014e 0x2452064c2ab0191 0x20ba080c86d10c6 0x76645689d306e6) (w 0x1ffa10bc86d05ed 0x21b443342c590da 0xb5643688fe8593 0x2a006c86d0019))) (q (q (w 0x21b4003400b90da 0xb5e436838a800f 0x235a171c86d069d 0x21b447e42f790da) (w 0xc5643683b6860b 0x1d32192c86d1211 0x21b41e0432990da 0xcf64368740865b)) (q (w 0x18ea1a1c86d0b89 0x21b40a1434f90da 0xdae436881e8287 0x21521b9c86d08e1) (w 0x21b43a7437990da 0x34e43680d28717 0x58a1d2c86d133d 0x21b452f416390da)))) (q (q (q (w 0x30643680c0876f 0x8b2063c86d018d 0x384464422d90da 0xf0e11f82de8783) (w 0xd1c1c280ef0839 0x12441d3881b089a 0xe1641286230c36 0x1921b3c367071d)) (q (w 0x1062032c8630c26 0x15ac3d0838f8862 0xba417288250c36 0x286c3098100879b) (w 0xbac47b4101847e 0xb9c22743d785d2 0x1f7c1eb43e785d2 0xefc11f8a2a87af))) (q (q (w 0x17b423d82051292 0x22c04b87e502c2 0x34c18a43ed879a 0x1e8c1ad895f0b1a) (w 0x1a8a069c5b307ce 0x67c069808902d2 0x185427d861f1362 0x1c2407685bd0c3a)) (q (w 0x34e3d083cd07da 0x203c3f6843b0979 0xb9c17286190c12 0xb94174838f05d6) (w 0x1e943d080d30f3e 0xf5c069c1f7079a 0xba4541877685d3 0x34e1e680d3079e))))))) (q (q (q (q (q (q (w 0x1d2c0d38a870985 0xbac17280d305d3 0x1e2a069c3cd0f4a 0x34c14b829f10ee) (w 0x1e9417582e505d2 0x94c27940d3879a 0x182432684bd0fda 0xb9434585890b4a)) (q (w 0xf343d282eb05ce 0x1a8a129c0d30f4e 0x134429c83bf02ee 0xb9434585a5097a) (w 0x162432684f30a16 0x1e9406987a705d6 0x94c3cf82e7079a 0x94c11f878a84a7))) (q (q (w 0x13cc268850b0a76 0x16242d2864d097a 0xbac17382e50d16 0xf343d280d30f4e) (w 0xb941e687a505d2 0x169434240d385d6 0x1ea417582e50d16 0x1d8c1e687a501a6)) (q (w 0x94e196853c81a7 0x502172c3490f1d 0xf7c18241418e92 0x77e0c981de85cf) (w 0xbe418d84c70b25 0x1cc036858a85d3 0xe8c271407381a6 0x7dc00f42eb889a)))) (q (q (q (w 0xd2629386608637 0x113a1c7c4d30af5 0xf4421a842d0cee 0x6044c78734879b) (w 0x75c3cd43d782f6 0xf7e11e879a83af 0xf9e37c81650e31 0x1f721f6c1350256)) (q (w 0x208a1f7c2ab0552 0x1aca1f8c12107da 0x3cc37c816f08da 0xe140a943fd8242) (w 0x10444ec81539006 0x1edc3e787db0e7a 0x141c10083ee870b 0xd143f382dd05be))) (q (q (w 0x188c0e68a4d1086 0x1f140fb88251522 0x290c3c387cf070a 0x48437c83ed000a) (w 0xff43db83f10ee2 0x1c82100c12114de 0x48450343858792 0x69c1e042018402)) (q (w 0xabe157838887e3 0xff638c8a990161 0x16520e8c0d303a1 0x34c2cb440381a6) (w 0x102606985fe880f 0x162a205c0d30b75 0x34c2c7441d81a6 0x12e069804a884b))))) (q (q (q (q (w 0x18ca213c0d31071 0x34c35e442d81a6 0xdc60698370885f 0x5a14cc0d30531) (w 0x34c195401781a6 0x34e06981088657 0x29ec4e984fb0525 0x152084c7710052)) (q (w 0x289c51440558012 0x1704029872a8867 0x10ee047800306ba 0x163438e84cd07d1) (w 0xd74001808f0876 0xcc416b839a811f 0x1a5c47887148663 0x11ac1f2439b8e32))) (q (q (w 0x141c4c383cf06e6 0x134029835d07d6 0x1634173831486e7 0xd7400187f5073a) (w 0x7dc4b942e7809a 0x1354184881087cb 0x1c8c23181a7080e 0xc261c387870f06)) (q (w 0xf1c183801307b9 0x8942c98591085e 0x9cc12f81f50c36 0x20942e788ad03ee) (w 0x69c1c3865f1052 0x1c54382871903aa 0x1c0c38886fd0e2e 0x3444f64225888a)))) (q (q (q (w 0x894010859301da 0x4e4020808f0052 0xdcc1f2812f05ce 0x98c14a4273827e) (w 0x1e1403781a70612 0x13ec06880b10f06 0xf1e34585a513a6 0x1bdc110824901a5)) (q (w 0x1f1c39c87d70f0a 0x38c074815d0612 0x16941398411078e 0x274c34588610b46) (w 0x89401083e707ca 0x1041c1837305ce 0x4fc097808f0052 0x23e0dd80418272))) (q (q (w 0x2418282c90539 0xd7402085c10fea 0x284a020c08f009a 0x1040c480410a26) (w 0x15140f7408f8e92 0x38454a8857104a 0x1bfc2bc40d38546 0x5cc36940e3853e)) (q (w 0xa8c36440e98d5e 0x89649f887083df 0xc62124c24107bd 0x26b443f86130192) (w 0xf24171881684e7 0x6e488801a853b 0xb263ba816b0e09 0x1ee20a5c7e50295)))))) (q (q (q (q (q (w 0xc0415a42e7802e 0x85610a8770856b 0x22ca182c44105ed 0x192184c2350466) (w 0xb7c11e83090d5a 0xcc14140659436 0x254417b428381f6 0xc664f687048613)) (q (w 0x7dc1aec035151d 0xf1e54688b486e7 0x16421eec21d1275 0x74c2a5841d095e) (w 0xf7e0be8261039e 0x10ba1f2c2a31421 0xae418681cf03a6 0x2c2186c9d30b46))) (q (q (w 0xf1a1f3c0d113e2 0xa414b8781034e 0xca44a582dd04de 0x184c409882d0faa) (w 0xdcc010856b03ee 0xfa63098372878f 0x3ec1bc8037000d 0x3d402a8060806f)) (q (w 0x1561e3890506e6 0xde01b81ff05bd 0x71615581c5022d 0x17c1db803d05a9) (w 0x18406681c5001a 0x564024803700aa 0xfa41e3890506e6 0x110407d8038806f)))) (q (q (q (w 0x110419a83da8073 0xf1c482837305ee 0x46201ec055006e 0xdcc02a803d060a) (w 0xf601b83c7120a 0xdc01e803905ed 0xde1e3890506e6 0x9144b481691409)) (q (w 0x2c03040398496 0xb64155803d800e 0xfa401c80210146 0x24141b98037019e) (w 0x22e41434039878e 0xaac032804985be 0xb7406b83e90072 0xdcc01b83c7120a))) (q (q (w 0x17e434c8766806f 0x15601480398ad6 0x17e06181c50019 0x134031847b00a9) (w 0xde416e40559076 0x3e402f80550136 0x213c02ac83b009a 0x21fc23a804880c3)) (q (w 0x18402a80fd0326 0xdcc01b86130042 0x1cb431a404983ee 0xed4305895311f6) (w 0x4043e483ef104a 0x12c4031812705ba 0x218c50d8a050652 0x26ac04b888d0c26))))) (q (q (q (q (w 0x124431891100be 0x184c41d804d01f2 0xe2024c373006e 0x2244409802900be) (w 0x8430980491446 0x20ec026806301f2 0x6201bc373006e 0xe601b856b14b6)) (q (w 0x12601080630ece 0x6401c815514a9 0x28c0f3877303ee 0x1a940018049045e) (w 0x8401b86a90052 0xdc51f8127024a 0xe049807f1222 0x58201cca5b0f2d))) (q (q (w 0x28aa001c0ff0006 0xe00180371122 0x722024c8cf0051 0x16c10b8007062e) (w 0x70c156400780ba 0xcc141811d0176 0xdc45980fb006e 0xc01b89fd0006)) (q (w 0x15601b89fc809b 0x35c003405f8006 0xcc141811d0232 0x13402f80fb1166) (w 0xdc36d8003006e 0x1d9c01040078006 0x874014856b145e 0x2d405d80630102)))) (q (q (q (w 0x1b6c459803300ba 0x1c0018037058a 0x1e001803713fa 0xc026c0371165) (w 0x17c01989fc80bf 0x6202fc003006e 0x70c0d680290372 0x47414183a3055a)) (q (w 0x46406b832d0ad6 0x1b6c4fe805f01f6 0x1c01b80031166 0xb1416b878880bf) (w 0x27f402f800700c3 0x1b6a001c0370006 0x28c2003c0370256 0x1b6c0018007025e))) (q (q (w 0x49c1264007806e 0xdc00381350272 0x53c37b40078006 0x15ac1e7880b0032) (w 0x734014803714ca 0xa40038a91070e 0x3e4511840d0042 0x27451f808713b6)) (q (w 0x3e40b081f7006e 0xe7202fc037013a 0x1e40b0408186d6 0x27451f80f900be) (w 0xfc35a405f806e 0xfe01b80f91112 0x1e60c481851015 0x11b401fc123007d))))))))) (q (q (q (q (q (q (q (q (w 0x2254108409b800e 0x274c430856b1016 0xc0c28189000e 0x840908a230052) (w 0x1c01f81230136 0x484007403f80be 0xfc09180370006 0xb44237403f80be)) (q (w 0x3341d4405f9396 0xcbc00181108137 0xdc03089fc816b 0x1ec3a84061807e) (w 0x20cc0cf81a70052 0x274c27d856b145e 0x22cc01081f704c2 0x36c23740c3806e))) (q (q (w 0xf141d4829f0852 0x30c010800703ee 0x2d403080031462 0x30e01f80370592) (w 0x10a40fb83e30135 0x2d403080c301ea 0xdc01f89fd000e 0x2544066822a80c3)) (q (w 0x26e06780f50006 0xb1416b837d02b1 0x1b6c4fe80cf0136 0x26e01f80371166) (w 0x5142c380d50721 0xfc4fe80070db6 0xb5c04d81f7006e 0xfc4fe82c506f6)))) (q (q (q (w 0x1ec0d840c3806e 0x6421481cd0052 0x7dc1d48a910ad6 0x28c406180b50042) (w 0xb2445980030136 0xfc01b8061000e 0x23a44218a5680c3 0x294c004814508b6)) (q (w 0xfc01b89e3000e 0x28c41f182d48013 0xf3c41286230012 0xbd417980030642) (w 0xdc36d89fd01ae 0x1841ec856b007e 0xfc01b89fd0db6 0x56405783b68013))) (q (q (w 0xef400382f7028a 0xee436d836b01ae 0xfc00489fd1166 0x2240144009806e) (w 0x12cc0fe898c80c3 0x2a44294407b8112 0xb2410d81cd03ee 0xfc0268089006e)) (q (w 0x1ec0eb8887033e 0x2241ce839f05f2 0x24026868b0b4a 0x1ee01b803f145e) (w 0x840d388b503ed 0x3d4067811b052e 0x1b6c001807d0137 0xdc51789d309f6))))) (q (q (q (q (w 0x26c014407d8052 0x87414080208137 0x1643a380b714ae 0xa403e809b1462) (w 0x274c43084fb00f6 0x1b6c004804d0006 0xdc01f8a2f0592 0x2cc1db8a3080b3)) (q (w 0x1b6c02c82f10076 0x240268003006e 0x125c1bb4059807e 0xbe42e784c3039a) (w 0x16943a987bf00c6 0x231203dc1a70d16 0x1ec52b828113be 0x274c4308021034e))) (q (q (w 0x17451782c90052 0x134220843f042e 0x16401b86db0012 0xd0c229407b807e) (w 0x1c429807b0112 0x110421f821700ba 0x16436d8009009a 0xdc4fe803f006e)) (q (w 0xfc02a404d807e 0x15642cc840880ab 0x9843a2854b0ab6 0x143c34282fd0042) (w 0x134c3f884990a1a 0x166256868b0b4a 0x26dc19080cd0851 0x14141ac82f11462)))) (q (q (q (w 0xdc00185031102 0xd2c02c84f280f7 0x142c43740598932 0x134c02c8a5700f6) (w 0x200c32c8a53079e 0x28bc4e688c108ae 0x15401b82c913c6 0x75c003803f009a)) (q (w 0x127a02cc03f006e 0x1d0c52b84990696 0x294c1e78047081e 0x278c51789cd08ae) (w 0x13cc285838080f7 0x294c52b84990696 0x1b6c459805d13c6 0x110416282f70a32))) (q (q (w 0x273422b807b00b2 0x1c01b86db145e 0x1540268009007e 0xa2003c56b03ee) (w 0xdc21940098482 0x1a2a001c0070006 0x18d2003c4ef10f6 0x1bdc46f81230242)) (q (w 0x295c52c8a5502e2 0x19c408240378f32 0x184c3ec4025804a 0xfe01b882d00b6) (w 0xe7a012c0250225 0x2a438b833105d2 0x9408b846d0066 0x412012c3750ede)))))) (q (q (q (q (q (w 0x282c060811b13c2 0x9423f87b4809b 0x116c026842b05ae 0x93c06a87e702b2) (w 0xc50582d90fb2 0x9601f8037105a 0x13616b81150175 0x9415488130fb1)) (q (w 0xc22012c037105a 0xaa43ec8243009a 0x1fbc08d404d905a 0x1da4062804d0286) (w 0xc01f8025019e 0x34c2494025806e 0x38414b885704aa 0x189c1e482dd0ede))) (q (q (w 0x1b544b288250c36 0xdc3b78593004a 0xb7401b40258006 0x218c4248586807f) (w 0x1f9c1da849508b6 0x10c42bc887f0aae 0xa5c15582a90fb2 0x1b5441f8673007e)) (q (w 0x1ac40b988251006 0xc01b8593004a 0x31c42c87d8804b 0x5b436a86131026) (w 0x1bdc01b816f0d62 0x54c3da4037804a 0xdc31a80f308da 0x164c3eb873911be)))) (q (q (q (w 0x1f3423080030ede 0x1ac40b686d51002 0x9437b847902de 0x9600185930862) (w 0x58201bc7e50051 0x51a01fc09704ee 0x25d4103404d892e 0x106a02ac347080e)) (q (w 0x1ff4420861701c6 0x16e54385e880b3 0xa202ec23303bd 0x1ac058407b9282) (w 0xa840d585c3084a 0x13ec1308291052a 0x16425a407d93a6 0x3b43d5409b8c2e))) (q (q (w 0x9e11b80268153 0x273446082150809 0xf6006803c815f 0x255205ac23503bd) (w 0xc041a040b78396 0xe435286a91536 0x182c401862d0caa 0x18e205dc8250c36)) (q (w 0x1dea060c49d080e 0x10c425340c38ad6 0x8407680030b26 0x5ac3c880030b26) (w 0x100c2e340c78376 0x20942d08984819b 0xc441de8398819f 0x35e01980dc81ab))))) (q (q (q (q (w 0x205c04782ed04ee 0x23e1ad80d505c6 0x56c36d84730cc1 0x35c51840dd818e) (w 0xd14176874908b2 0x2404067838d01b6 0x182c0ad88b313fa 0x33e001878d104a)) (q (w 0x122c18183d500f9 0x33c01080ed098e 0x3744eb88250c36 0x12e43c68473025e) (w 0x1b6c3ba8727018e 0x5ac00185930862 0xc063808f02b6 0x56c45989fd0db6))) (q (q (w 0xe1c03e408f8376 0x122c26383d50606 0x164c412861b01da 0x164c21880210006) (w 0x1dd43cc878d0006 0x23c25c816b0e4e 0x2540d788ce80fb 0x15d42ab89b8819f)) (q (w 0x1b6c0cf84cf09a2 0x19cc3b082e90152 0x274c401843109f6 0x5ac3ba856b017e) (w 0x31c0ad839500fa 0x1cf203ec1bb011e 0x20da063c17b1526 0x176a026c349009a)))) (q (q (q (w 0x9044de40d78756 0x1eb407583cc81bb 0x186c2d082ef01ca 0x17d2071c8250c46) (w 0x1c403588d3086a 0x164c22782b502ba 0xd2c485806b8006 0xc2c983011086)) (q (w 0x14341b6852a80e3 0x164c21a828481cb 0x15424440f58006 0x234c1a6815d01d6) (w 0x188c30583d700e2 0xf4c34585a5104a 0x2a6c03580030b26 0x164c21880e306be))) (q (q (w 0x186c401862d0006 0x2a2a02ac8250c46 0x92429f406b85d6 0x1a40eb8029077e) (w 0x12c24184d109a6 0xc1c1e5806b08be 0x122c03182f905fe 0x3b404d80b1098e)) (q (w 0x188c02a89e30ec2 0x209434586730c36 0x1e4c39387911006 0x56c459807d0f2e) (w 0xc2c9816b0862 0x10c4263802080ab 0x1f40018a3b0b26 0x224550407182d6))))))) (q (q (q (q (q (q (w 0x2a40cf81a70052 0x56c45987970eea 0x1d8402080030b26 0x38e17c816b00fa) (w 0xa403181a71189 0x1fe44bd839f0f32 0x3943cc40eb877e 0x11cc025881703ba)) (q (w 0x1e6c269881507ee 0x122c1e480e301d6 0x210443082f905fe 0x18b432c86730c36) (w 0x209434589d3098e 0x1e5c36d87751006 0x164c218815b1166 0x1c43b080550006))) (q (q (w 0x1de202ac16b00fa 0x7ec1d24071954a 0x24ba071c8f312fa 0x7544b384f9080e) (w 0xa42072c9cd08ae 0x1a2c42080ed11f2 0x3ae01080030b26 0x1a7c2c288130a41)) (q (w 0x3ac18c816908e6 0x3e6001815b0802 0x123207dc43105d1 0xa5c26782e10c42) (w 0x3b40548291033e 0x30c25340fd872a 0x3ec07e80ff8efa 0x164c345884101da)))) (q (q (q (w 0x3e607c80210006 0xf5413c83df1521 0x153c2a581a50342 0x215c42086670152) (w 0x2a607682610d16 0xba44758083108d 0x30c18c81690d3e 0x20e222802102b6)) (q (w 0x8400185930152 0x3e4014831d092e 0x3b407580fe8153 0x2a400185930042) (w 0x8cc0f2803c8153 0xf61708239047a 0x98442b80c3852e 0x164c01080ed02b6))) (q (q (w 0x3ee05480f98006 0x20c18c80cf108d 0x1114054815b01f6 0x11cc08740838082) (w 0x3fc0618290819f 0x3b40ad868b1082 0x2a400185930042 0x56c1f340838106)) (q (w 0xc2c9802101da 0x252c34f40838106 0x20c01480f902d2 0x2a606986c28107) (w 0xefc4e2812b1095 0x26143bc40c38082 0x19401480ed0186 0x20c0b4869f054e))))) (q (q (q (q (w 0x3ac18c88250b42 0x84001859302b6 0x194253877c80cb 0x1dec2c9802101da) (w 0x342032c00301d6 0x84001859301da 0x119c1bc82d88107 0x1940dd40c38066)) (q (w 0x346320885680cb 0x19fa069c3c90925 0x3e61df89bd0a3a 0x87407dc6410525) (w 0xb3207ec281034e 0x6740b2895b0a1e 0x3f431b85eb0fc6 0x21044308457085a))) (q (q (w 0x2c40bf825704be 0x20a434589d3139a 0x164c01080ed021a 0xb3c01480830006) (w 0x1f5207fc02500ca 0x184c43181019436 0x43e50d87b0820b 0x4460ad81050b95)) (q (w 0xf436b886307dd 0x44c14b80aa8227 0x164c0b38111007a 0x1940ad80ff0006) (w 0x3060c080c081ff 0x2aa041c0830051 0x44e001859311f2 0x186c08883270f6e)))) (q (q (q (w 0xc2c980ed104a 0xa7414541118042 0x23ac2c682f9121a 0x44408ac35b1306) (w 0x3b40ad80b100c6 0x19401080030b26 0x30404c411181fe 0xff43d989a10776)) (q (w 0x1a2c2d2884102b6 0x1bc41285a1130a 0x26607680b100d2 0xa40588063022a) (w 0x13b40ad80eb0222 0x164c076806501fe 0x3ea088c0210006 0x1a2c4208219033e))) (q (q (w 0x8f454e8324822b 0x2c4031815b022a 0x84001859301da 0xcac26e88ec822b) (w 0x1ac216841d0cda 0x106c17c83d30796 0x1f8c3e58431098e 0x200c33987d30e6a)) (q (w 0x18c41286230c36 0x3b4058806900de 0x1ae01080030b26 0x10bc08bc1f5084d) (w 0x10f40db84ab061a 0xeec0bf82570182 0x1ac0d382950526 0xa404c806f00d2)))))) (q (q (q (q (q (w 0x218407580b1022a 0x1a2c4e988410b4a 0x3b403280ff09da 0x44401080030b26) (w 0xefc044835080d7 0x3b411f80d08113 0x20c01080030b26 0x20e035802104c2)) (q (w 0x1abc3d983450d19 0x1bc03480fd01ca 0x2c44c2825f00c6 0x16844208861021a) (w 0xa4412868b13a6 0x19403580250786 0x84001859301da 0x3ea04cc08302d2))) (q (q (w 0x210446a89a1049e 0xcc19140d18d16 0x1a3c1cf80b90666 0x172c357824f077e) (w 0x45c18640338006 0x10f421684ab0316 0x3040bf8257036e 0x69c1dd82950526)) (q (w 0x1bc03480d10066 0x1694430806300ea 0x1a2c4e980b11082 0xc2c980ed02b6) (w 0x13b41e180290042 0x1940b480830132 0xc1c0e8403380d6 0x135c131825905ce)))) (q (q (q (w 0x69c23182950896 0x1d7c3c187230efe 0x1a2c2d288410f0a 0x1e0c089878680d7) (w 0x3ea03ac0650066 0x1a7c014824f034e 0x164c0b483c301da 0x1a2c42080750006)) (q (w 0xcc3af80650f06 0x1964a580288067 0x1ecc0f78a45071d 0xf0436140758f6e) (w 0xf943614083834e 0x16a204cc7830f0e 0x4c03bc077084a 0x3bc34089dc8163))) (q (q (w 0x69c47c829281a3 0xa423680db0f06 0x81444a40e59296 0x6f414b836b0526) (w 0x1b32075c0db05ba 0x3ee45788c30782 0x21c207ec0eb0291 0x1f94398810301ee)) (q (w 0x3fe1c180290846 0x239c049810311d5 0xc7409a818908f6 0x11141ad80ff0406) (w 0x89421040938082 0x238a07fc0970fca 0x114424c81a7002e 0x115c34585a50e2a))))) (q (q (q (q (w 0x75437e8711139a 0x145c13f8580802f 0x14c07f411181c6 0x1a64456402f805e) (w 0x22c438405383aa 0xf0c1f041138fca 0x17f448886d6822b 0x66450b411787da)) (q (w 0x2142ef4119869e 0x160c31b86648237 0x2a4407381d30806 0x9843458667023e) (w 0x227c1a281a8823b 0x9c4031807f071a 0xd844aa411f82c2 0x28c27281150962))) (q (q (w 0x155c4318936822b 0xe1c24c80290a96 0x199c3bc87b304c2 0xf0c014412b8d16) (w 0x43e309810e825f 0x2664504819f0235 0x134c02e810f0d92 0x40202ec7b70f66)) (q (w 0x58c08841018c26 0x46e309891a8223 0x1c2c38a823b0192 0x69c02941438066) (w 0x1e043ea8029028b 0x28c06486130786 0x1de44d080528193 0xa944b4833e828f)))) (q (q (q (w 0x1b3415182468293 0xf3c0b180e2829f 0x25b42b888b482a7 0x152c11f804f033e) (w 0x5c44982610052 0x274c27d87150e0a 0x28c34586670b4a 0x167415d40178066)) (q (w 0x5564e984fb070e 0x1e1c3c184d308c5 0x55634585a502aa 0x28143e483af0c49) (w 0x41408787d90fba 0x2620acc8631436 0x97436c4099942a 0x58e130835682bb))) (q (q (w 0x1e1c3c1886b0ef1 0x3040e981d882cb 0x13fc21e830713ea 0x1a2c2d284d3110e) (w 0x274c27d81a70776 0x294077801c82cf 0x17a424487670182 0x17941bf86b306d2)) (q (w 0x13ec0d383bb0f6e 0x209430589d302ce 0x30200ec68b0b4a 0x134c36b40a581de) (w 0x10dc2fc40c187e2 0x244408b888d0c6a 0x16940aa80290272 0x59e09a81070d16)))))))) (q (q (q (q (q (q (w 0x7a20b4c23d0051 0x5ce3bc869f113e 0x1c5a095c12b0f69 0x1b0a00bc033002e) (w 0x1e1446980c901c2 0xfc436a40e18ef2 0x13ec0d3808300a6 0x2854054405393a6)) (q (w 0x5740a74083817e 0x274c4e684fb0106 0x78c01440a9817e 0x25604a8028817f) (w 0x79a0a7c1af0051 0x8e4014415d8406 0x21604280288303 0x94204bc0970051))) (q (q (w 0x108401441858406 0x6662b280288327 0x15ba0cec3930051 0x24f401441a98406) (w 0x6be2d98028835b 0xa20d8c1c10051 0x80c1f041b7932a 0x706101831c8373)) (q (w 0xa2071c20301c5 0x1a6c01441c590c6 0x72e19e80288393 0xa20d9c1b30051) (w 0x283c01441cd9436 0x77e10187bc83bb 0xa20f1c8750051 0x288c01441e58c92)))) (q (q (q (w 0x2b6056802883cf 0xa20f4c5fb0051 0x8c401441ef857a 0x71e0e3802883eb) (w 0xa20cdc2030335 0x78401441fb86aa 0x9e013802883c3 0xa2045c08b0051)) (q (w 0x24401441fd9242 0x13e02780288123 0xa2084c2030211 0x243c014401b8036) (w 0x52e0a5802883ff 0xa201fc03f0051 0x80c08c410f821e 0x17602e80288233))) (q (q (w 0xa2044c0890051 0x44c01440ff81fe 0x45e08b80288227 0xa205ac0b50051) (w 0xf4014402f805e 0x4060808028807b 0xa206ec0dd0051 0x5640144105820a)) (q (w 0x56600185928053 0x14b2101c0030b61 0x574282850b07ea 0x1eec21e8a25092e) (w 0xf430881a70736 0x19642d282970aae 0x200c34580ab102a 0x1c54001871909a6))))) (q (q (q (q (w 0x5760ac80330862 0x57428b81530291 0xfd414041498066 0x1c640558297007a) (w 0x274c43087170e2a 0xcc382814902b2 0x504061858c82a7 0x18c05083450d2e)) (q (w 0xfc446284f70d72 0x4bc0d381d50502 0xc02081970a16 0x218438b87150e0a) (w 0x273422b89d309f6 0x6d448d896902b2 0x11c0a180a30066 0x54c00b80030146))) (q (q (w 0x19413940178292 0x2e401188d08187 0xefc07c868f0047 0x87403180a10d2e) (w 0x30c0d38281118a 0x218438b87150006 0xcc382814913a6 0x26d205cc01702a6)) (q (w 0x236c09783a700da 0xd2c1af8625056a 0x1c3c05c870b12fe 0x1bf42188153002e) (w 0x18b438b87150e22 0x182c34586171006 0xcc0a48159104a 0xb742d882ae802f)))) (q (q (q (w 0xe84280800304da 0x11ec015802d0eba 0xdc01f811302c2 0x1a7a016c017012e) (w 0x196427d88f101ca 0x1e0c00b880313a6 0x113201bc02d0f0e 0x3ec0758345134e)) (q (w 0x11b4512858d01e6 0xb7a01fc47b010e 0x48c0c6818f030a 0x26aa04bc47b0242) (w 0x18c4c3816101e6 0x25c16f821d0ece 0x13ec001847b007e 0x5644e6861f13a6))) (q (q (w 0x289406280fc807f 0x66a05cc09308da 0x24c00180b9007e 0x13ec01b81a70576) (w 0xde00b802d13a6 0x1bd201fc08d130d 0x3a4357809702de 0xdc2d880b9011b)) (q (w 0x274c27d80170006 0x10c4469402d805a 0x2e608280e8806f 0x18c0b080db006d) (w 0x2e401bc1590912 0x209430580650caa 0x11cc54740c3802e 0x172075c69501cb)))))) (q (q (q (q (w 0xb400b81590186 0x17a41b480a480bb 0x13ec15d801c814b 0x760d389d302e6) (w 0x4e409a88df0bf1 0x5b407286f48187 0x200c50e40e58da6 0x180c3ee87b109a6)) (q (w 0x204c0018613105a 0x1d406084fe81f3 0x1a2c33984fb0b4a 0x7203ac80313a6) (w 0x760ac807501f2 0x1ecc21883dd05bd 0x56402e801d0fc6 0x44200ec02d09da))) (q (q (w 0x7600e80030b62 0x181c46386130015 0x3dc138400b8006 0x18c3e881610d86) (w 0x1e1c3bc8a1f0602 0xbc02080fe805b 0xd424c8162805f 0xc0b380e50132)) (q (w 0xd60ac868b0cce 0x29fa016c02d0f05 0x40202ec169010a 0x45c30188ab09a6) (w 0x3ac32a8107039a 0x200c01a800100ba 0xc0e2812f03d6 0x4e400e802f004a)))) (q (w 0x107c4d54035802e 0x10dc095405d8d2a 0x1d634585a5015e 0x1d40008029151d) (w 0x1954545845b0172 0x940ac800300ca 0x740978035005e 0x29802e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131957100290162),(1,215),(3,18943649132875699966899021046912172066),(4,132503030603822),(5,869289297358086283),(6,98967590600851),(7,864771402468769926),(11,1035934029650837559),(12,118210385412143),(13,58034306113266903421550638),(14,1058472369222795319),(15,14362878139),(16,54),(17,576949579437758370963937960078),(18,1917034),(19,1085493966584258606),(20,1035934029649993774),(22,465561778085015661746351893801482878140471),(23,8634112168222302396462),(24,14764671032),(25,12953534495),(27,1504289693629022287),(28,126456723275878),(30,106115221405742),(31,8671005660219421483147),(32,14698537099),(35,16175046814),(36,8633913987295756763182),(37,113643233369846693596069960),(38,886437914579915671960839577670),(39,8633913992795328397358),(40,119860794843279),(41,579414275919227773704470978607),(42,12886425631),(43,8634058125027579355278),(44,127243685661941274161635350),(45,3800470679781707800623),(46,5866767257255520845870),(47,517949695235383318),(48,113809185431598),(50,12953198638),(53,4746653355891856026301910760153110),(56,1080977172749492282),(57,14351922699557398528015),(59,193128923104871765245213884422),(60,8670951612621752713350),(61,1058470170803527726),(62,127006479433759),(64,954876934013198478),(65,7896044216648980709431),(66,87420906364974),(68,1085481321462112302),(69,1058472366940708910),(70,594280739729431701793801027631),(71,1058472918911500319),(72,106115422740526),(73,1058466322848366751),(74,113809051148334),(75,594273787889306960125941121071),(77,8539434249679097091350955622326294),(78,12886179992),(81,16174653495),(82,487303293079914274662962598292387327565842),(83,12953395353),(84,8043744288722404663351),(85,62129319895096),(86,842260001468039198),(88,193128923104894284342929514506),(89,7674777866107433869448),(90,1058472367880282158),(91,132506923212914),(93,594280740135318636352508723287),(95,129205167022126),(97,8486488649646231134310),(99,11142914320168420458531),(100,72846267003352307102212151),(101,8043622682736775626895),(102,1346594981489491974),(103,121510733004915),(104,4125794409231288888138392282597397246993645578),(105,70730056455622766149394488),(106,1040445326933696657),(107,1085496717578248306),(108,7121204408210557182087),(110,1085497266461089838),(111,412439344547089440561368749610893110755334),(112,328071086296125686041578781222287593390135),(113,1085496717980680239),(114,1035948323771711590),(116,126454038921318),(117,120409476497552),(120,827014676889565655717609332750),(122,62127709167681),(126,28319159105744696706272557921476727859269943615535),(127,8634008573884188672046),(129,109411608748178),(132,8855473044871289626646),(133,102265051545658),(134,58827831918639),(135,7600927847664686055470),(137,8671005656367909355566),(138,72846451641933680543162423),(140,106115355729967),(141,7121217923957375836190),(142,299480552848563737482292457641984957628422),(143,275400804022428012474652776247920823020037042281594927),(151,16174817326),(162,7120925154240824270895),(163,69520835555696535726047279),(165,8671010159967536758830),(167,127004801294382),(170,594281949503801558655075541039),(171,58034306095248657091739712),(172,86),(175,157232243326990),(178,7261696918846990518421976760377391),(192,106114751733806),(193,120407731724422),(194,8855234387083904811055),(195,98416089710726),(196,124804368777350),(197,14905419600110310195234),(200,99515601338502),(201,1053944578527313966),(202,1080969475833340048),(204,1058437182568620078),(206,93469830922286),(209,1396172513025007638),(212,8670987639222432776239),(213,10847144907794660253702),(214,71032730812578761746235438),(215,1058448727910498350),(216,128104447197230),(217,71032730812568314439761966),(219,986391134543888430),(220,8892389113697733074991),(221,1892466),(222,14295474290),(223,10201079832),(224,8670987648569691291695),(226,12953428014),(227,1035941726299185198),(228,1040428280677720110),(229,810742502202130478),(230,106114214731822),(232,264949393471234821048244518918),(235,131954281529456),(236,8486430094597690875946),(237,10994736881380184383498),(238,7674638252319962095662),(239,1053945129088679983),(240,842267148361449518),(241,1085496716370075694),(242,1040445324785672238),(243,87421241925678),(244,7637758284318683316270),(247,8670902065330142052398),(250,1085454931639541806),(251,1761394),(253,8671010148971480932398),(254,864778549428609070),(255,87421241843758),(256,131952066846832),(257,1884275),(265,6937391256114866212516770131591240),(267,14228750536),(278,65893098771575330814451799),(297,1085497266796888209),(301,15503728827),(306,2312442300355490579888528234397714),(307,102816485367922),(308,35738154893360),(309,842271545871089778),(310,106115355795602),(311,102816418185331),(315,1728663),(318,963857187179053078),(320,91277847448039477437923375),(328,11437499272096421175318),(332,71946493673768975580257750110984880142),(344,12953485464),(347,11585037196439035723823),(349,11437850583653882978342),(355,864774697177767959),(356,105565599809594),(357,247606446115881701997610811420),(365,12322906976431257542670),(369,121510733349021),(370,70730204191755526925606976),(389,846849518089030855946956030024),(390,30225359365397192252915718),(391,481918149437308975),(394,132505379938511),(397,12953542770),(403,1540287703248658454),(405,1747451637243011144),(406,132505379938449),(411,15772000371),(413,3547423),(427,1666452816124461106),(430,12953256051),(433,7505070978810781986970028349177906),(434,8634067138824910782578),(435,55497297290311987246705503494408912910),(437,116562259992721),(440,4021867640762111950892),(450,1666456670857748530),(451,517972784979566639),(452,1099002567986659442),(453,132505379864733),(458,15705333875),(459,16174817425),(466,16175161520),(469,16443416690),(470,1504245711217238030),(477,11437373171306787553299),(487,15436898419),(504,11437445244293988343833),(505,132506923434153),(509,856725237389638850566653927454),(511,7505070978810781986962331767668786),(517,1769969634775760968),(518,105565599793210),(521,102814874386546),(524,1540279456911474758),(525,1540279456911474710),(527,87421443170350),(531,411077715827796721407849408258558233034758),(534,14942074387581001416719),(535,247605841542286926641138581510),(537,12886433926),(540,63779392733266),(542,57181517660198),(545,105563787780240),(555,3416427),(561,886435798775119739300476305455),(562,886435798775146760898240577583),(566,113810125013137),(573,113810125037703),(574,12322888959833657434129),(575,62128581705807),(578,767579045237236939775961128998),(581,12617969311018801094687),(585,70730056599773140342210616),(590,194621209395299),(592,134156593750109),(593,15705358563),(595,517963990832963606),(600,124806650757288),(602,846816881224440323224990384150),(611,396364600662482975),(629,131957033337000),(632,238046347968526),(637,3547447),(676,1693417239149862999),(681,105563719933982),(686,1675403390463148084),(712,14315123789751604543522),(713,1753174),(719,3481969),(721,3547451),(722,3449191),(723,14499591230488700059682),(727,47832447205401),(728,15436791923),(732,14794739135668052885538),(740,14698414224),(743,463901001343385614),(744,34155991687194967395319822),(749,134156593750236),(750,2810167),(756,108202661326189092844003375),(760,3547457),(764,1035908187906162790),(766,1080944184179867760),(770,13577312604387052888111),(773,3514703),(774,277330306866150144393750085666),(777,12953493657),(779,3449175),(781,3514711),(783,3416411),(785,3514715),(786,3948067152569081397327),(788,8043694749677467713692),(798,3837386686476415598630),(803,1558308699163549783),(809,8634112156672665083962),(810,131955220938833),(811,102264783110202),(816,16175161564),(819,3449203),(820,12618090910408166268950),(833,8634112159971199967296),(837,420),(841,10201727041),(842,10470228112),(876,63228093358167),(877,12886196380),(893,1558308699096408138),(911,6980042808),(919,711652309847171095),(921,657603620183785518),(923,124807925784691),(925,96768432947246),(947,463901001410535438),(957,117660227149882),(960,837768498281513018),(982,103367400792108542871592982),(992,1035921382918176814),(993,14026506327),(996,981883686357368922),(1002,1035926881885814886),(1012,369),(1013,13577312604387119996975),(1019,12550750355),(1022,3449209),(1025,413),(1027,16376496221),(1028,7785349176),(1029,8670987648019868237962),(1033,12953428113),(1035,1058466873409683663),(1040,11142297321521979711530),(1042,428),(1046,106114214731921),(1048,11142315338119512449038),(1049,1396151622304153638),(1051,132506923630800),(1056,3449143),(1058,3416379),(1061,837749804301860922),(1062,837756952402509882),(1064,129754922918058),(1067,30790016974870),(1072,3547439),(1074,25233760344),(1081,102815008604250),(1086,2941271),(1089,8486340029205837258813),(1091,1612350795918393382),(1107,105565598990393),(1110,26391433527334),(1113,12886196368),(1114,11437499272096421175334),(1117,1693416687716180024),(1118,6862832853051513225232),(1126,3837319114888812216342),(1129,463919145969901590),(1135,87421443252359),(1137,13208332681418425950255),(1139,113810125013127),(1140,15772434571),(1145,132506923581610),(1165,810742502202261534),(1166,10470162497),(1172,981886983817895994),(1176,128655344107691),(1177,105565599760442),(1179,134156526633132),(1190,1657386792527913008),(1191,8892141388778314014750),(1194,16376537323),(1195,70730204160208885702017159),(1196,1693410640334954551),(1197,13355929156955920621615),(1205,127004197142558),(1209,126458200187019),(1235,8043483057952845250653),(1237,702641815883432070),(1239,1085495067438088337),(1240,11437373169657520111647),(1245,8855473062466562695215),(1249,15089887043596923011106),(1254,416),(1255,4027015218),(1257,432),(1258,8670956117324985524369),(1259,1080977173152145472),(1262,111829881506892948957519927),(1265,113262583857230),(1276,131954281480304),(1278,12886196376),(1292,72544035336753077767831608),(1300,105565666918534),(1303,126456723390566),(1309,8486466157489234174016),(1311,12886179984),(1315,62871669594184056575180936),(1321,119859653623898),(1323,128655746646122),(1326,864774695634223126),(1329,1080977170870444062),(1331,11806425149670160793647),(1334,131951865233473),(1336,8855365002467409100888),(1341,1080990361922691111),(1348,936862535235395729),(1349,6174728272),(1352,63225878470698),(1353,11142342363015744405542),(1357,12618036865563303231567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x291c10b803b0205 0x2041b583531512 0x49c09c83890756 0x11b413b8135010e) (w 0x128c09a826d0b62 0x51406180e4806b 0x7400b8029004a 0x1dec07087828077)) (q (w 0x1a2c2d2803b02ca 0x5c0ac8003006a 0x26aa01ac01d0052 0x3ac09a847b012e) (w 0xd401480170082 0x32402980e48077 0x9401481590076 0x26ec0ec403b803a))) (q (q (w 0x32401681d5028a 0x209430b860b01d6 0x5c0ac803b0d16 0xd400e80250052) (w 0x11f40a2869e805b 0x3f201ac8250c16 0x3144e984fb12e6 0x324041403b88da)) (q (w 0x42a020c38702aa 0x5640298145012e 0x14c0744075811a 0x10401d80750192) (w 0x740128029005a 0x5e0018159002e 0x5143ea882d0561 0x1a2c2d281650002)))) (q (q (q (w 0xa400b80030082 0x204c00e802502b2 0x19c1d64001872e 0xd43e586af0696) (w 0x182c00b81470002 0xa40ac802d104a 0x46a000c01d004a 0x215c39781c5039a)) (q (w 0xf414b826102b2 0x40dd80330e0a 0x7620f884c802f 0x172014c6570216) (w 0x202a016c127026a 0x3403c40358312 0x52c0e6841f0c26 0x6ec016835d038a))) (q (q (w 0xaec0cf819900ca 0xa40dd89d309f6 0x36000801700ca 0x184c08782db0f91) (w 0x18c016835d038a 0x2c07f80490caa 0x4bc0cf804f0302 0x13ec0dd81c50576)) (q (w 0x194412860b13a6 0x5c0328029004a 0x246a006c001001a 0x16bc35c8613014e) (w 0x1c141308159066e 0x5e019800112d6 0xa60e08385102d 0xb8a016c151139d))))) (q (q (q (q (w 0xa6014835b01aa 0x201dc3870049 0x1c1400b803b0376 0x212a00bc033001a) (w 0x1e1c09a811f01ee 0x4e4041877900e2 0x209430588030cb2 0x62422a81a88067)) (q (w 0x58403f8135023a 0xb7414b829101b6 0x5ec09c84ed0972 0x46401982bb034a) (w 0x4544e984fb0006 0x56404980010376 0x26aa019c00d002e 0xb7c09a818501b2))) (q (q (w 0x45409380330d2a 0x6ec09c800d066e 0x212a019c0170002 0x29c3c0403d91be) (w 0x10600180830c26 0x11b403f81210069 0x36c005818502c2 0xa5c16f82910386)) (q (w 0x29c116400b85ba 0x10400580a90c26 0x3408c8337022a 0x6ec00189d309f6) (w 0x56401980170002 0x42c09c803c8017 0x1de2019c135024e 0x24a41a5884d11ce)))) (q (q (q (w 0x129c06d86d90df6 0x20c01981590efa 0x273430f83870ef6 0x2c01280170006) (w 0x600081bb001a 0x82005c0450161 0x2ac0ac40018002 0x1c542a98719001b)) (q (w 0xce0008055002f 0x6e41d280091165 0xd60198001079e 0x22cc05b894f04a5) (w 0xd402380d70a2e 0xce00080550066 0x363c1800d0f0d 0x7fc0f38135001d))) (q (q (w 0x4453800c801f 0x24cc20f8112801b 0x14c201ac0330002 0xbe42cf839f0746) (w 0x256445e863d0cf6 0xc0ac81770ef6 0x134c01a81a70452 0x1e0c3c38775114e)) (q (w 0xd61c1800100aa 0x82a01ec00103dd 0x1c43081cf0442 0x1e0d384d313a6) (w 0x1e5c3cd803d02b2 0x13b400087270f26 0xf601a80330406 0x44c20f8175037d)))))) (q (q (q (q (q (w 0xc2a020c03d0066 0x19ac300855d07ee 0xb0c16085b90b4e 0x137426f8a670e6a) (w 0x11625584310156 0x114100847b0bf9 0x1c7c404861b0bde 0x10c41c188251006)) (q (w 0xa7c0ba81bf02b2 0xcc0208003007e 0xd601e80350406 0xde412860b006d) (w 0x43cb89d70f1a 0x4d40f380ba807b 0x107c0008a1901e6 0x1060fe8732807f))) (q (q (w 0x5d4218803f037d 0xd401e829f02b2 0x1e6a01ec0330116 0x1c9c3c98797000e) (w 0xdc2003c0010eea 0xb0c302847f07f2 0x10c426e8a67008a 0x4241dd80a4807f)) (q (w 0xfc3f18a7b0f6e 0x17bc32c84fb0b4a 0x1a2c38f88090c36 0x34412880313a6) (w 0x5640038431053e 0x13b41018035007a 0x44c23d8692800f 0x132006c0dd03de)))) (q (q (q (w 0x169406d83a3001e 0x10c434588d3006e 0x22c3cb878d1476 0x3410181f70b26) (w 0x401980070a2e 0x24740908040801b 0x5d40df81f5083e 0x22c000800d001f)) (q (w 0x1282006c033000e 0xe8c18a8a8b0756 0x1e5c21e84d1106e 0x16c3c640338002) (w 0x43cb81a70066 0x3407184970406 0x1f0a006c159000e 0x13442ed883708b6))) (q (q (w 0x10c4404871f0aae 0x564003829f0067 0x3bc1864007801a 0x274c27d81a70526) (w 0x3614f82690446 0x105400cc0190f1d 0x274c27d871f0526 0x169426981a7110e)) (q (w 0x107c2fe40358d16 0x12bc254854a806f 0x76c05e80cc807b 0x10c009817d03e2) (w 0x208445a828f0526 0x8a453381a70ece 0x24cc00e840c8027 0x74c548401d8002))))) (q (q (q (q (w 0x1260048088807f 0x1363c185e90ef1 0xae200dc1230035 0x6ac2e185a70586) (w 0x3bc26f855b090a 0x1c7c404884509f6 0x9844e689d310ae 0x56425c80538862)) (q (w 0x1c1c38287190aa6 0x1c04787110dfa 0x6c373405b8002 0x16bc54586c5005a) (w 0x1760ac81ef13ae 0x6640f384430081 0x6fc0cf80db083e 0xa7c2d7883310ae))) (q (q (w 0x9844e984fb02b2 0x400e826100ba 0x11c330404180b6 0x297202ec04100b7) (w 0x3c0ac801b058e 0x7d404e400f8246 0x74130800f147e 0x3e02e80410002)) (q (w 0x22d414c82091521 0x215c0ac84fb01ce 0x1c44114826113a6 0x1c6438287070dfa) (w 0x342020c0010aa6 0x1e4425a80e7007e 0xfe39381590006 0x2a2c53883a313a9)))) (q (q (q (w 0x10c43738a3f005a 0x10c401f812702b2 0x186c130815909da 0x1dd43458667104a) (w 0x23c00780410972 0x1df201fc001000e 0x1de424880290db2 0x7e414686050fd6)) (q (w 0x3bc07382cb084e 0x199c02c827b09be 0x202438f865910c2 0x274c34582690d3e) (w 0x8a40bb81711006 0x1dfc3c3877b081a 0x3c00080070e46 0xfc14f81590006))) (q (q (w 0xb4c10482988053 0xf40bd89cf1522 0x13ec33380e7116a 0x5644e9868b10ae) (w 0x3c014804184c2 0x2a22014c03f053e 0x229c019403f877e 0x2552019c1590002)) (q (w 0x1a2c333854b0aae 0x3c071849704c2 0x1a007c0290066 0xb22003c00f0376) (w 0xd5a007c001003a 0x9844ee8a53019e 0x295c517800f0932 0x1a2c333800102b2))))))) (q (q (q (q (q (q (w 0x17c0ab401d800e 0x58409380db013a 0x4e409a81fd0b92 0x58406d805e8053) (w 0x21432a80f08067 0xffc1b1803300c6 0x1a2c33388250c16 0xbc01482610006)) (q (w 0x1c000801d001e 0xa04292895a803b 0x1e6c3cc868308ca 0x218400087750f2e) (w 0x115c34585a513a6 0x17600e8007139a 0x7442a782750871 0x3bc0738a93082e))) (q (q (w 0x1ac0d388e309ae 0x194c23187850f0e 0x274c430877f0f06 0x1c34586670b4a) (w 0x4a02fc05d003a 0x17bc3f387e1053e 0x274c27d88611006 0xe1c02e801d000e)) (q (w 0x4e00e815900be 0xb436c80290f21 0x16bc362801b0dce 0x1dd4130807d0e0e) (w 0x6e00981590002 0x154c37e80530e31 0x4c25c800100fa 0x98401e81590036)))) (q (q (q (w 0x4e3458667001e 0x76042844303f9 0x3c00980298066 0x31a009c01b0002) (w 0xe1c3cc401b82fa 0x1c00980010eea 0x13dc302800a805b 0xb2c0e8850f041a)) (q (w 0x137c2ad80ef01ce 0x2564533857900b2 0x1a2c00088a70ef6 0x200c33986590bde) (w 0x273422b89d310c2 0x8a400387850efe 0xce46f884c8017 0x56c0b881770015))) (q (q (w 0x56400180010592 0x2184016801b0f0e 0xea005c01313a6 0x2e009800b000e) (w 0x4e16581ed126d 0x202426f855704f6 0x229c3bd895904d2 0x8a4001877f0e46)) (q (w 0x1dd40b88787001e 0x1c00088030ce6 0x36c193401b82b2 0x7401781610f1a) (w 0x15400387970e0e 0x2aa016c1590002 0xbe0ac87150aa6 0xa7c149819f0325))))) (q (q (q (q (w 0x186c01689d309f6 0x58406d8007104a 0x402a802f003a 0x27e40918036805f) (w 0xbc53687190402 0x154412861b005a 0xfdc20d402f8002 0x19bc086855d0512)) (q (w 0x10c414d82211386 0x1e5c01a85490502 0x200c33987270f26 0x209430d89d310c2) (w 0x11fc2858806806b 0x20242ab80450c0a 0xd44ac8431053e 0x19cc32c85ef0016))) (q (q (w 0x4412861b1006 0x9400d802f02b2 0xb4c1404035800e 0x1f6c3f1879b001a) (w 0x564012802f006a 0x400d89d310c2 0x2e00581bb000e 0x106200dc0e700e5)) (q (w 0x124c30683c905f6 0x87c15b825504ae 0x1c7c0ac800305a6 0x215a017c9d30b46) (w 0x6e21785910036 0x60c14a85dd0969 0x36c0c9819f0056 0x56400e81610862)))) (q (q (q (w 0x1dd400382610006 0xae00080550e0e 0x6ec412861b0059 0xe1c3ba402b8056) (w 0x400387990056 0xefc0118a88805b 0x1cc3c68023935e 0x28435081790b6a)) (q (w 0x173c1dd821d00c6 0x1c9c3cb81a70502 0x56400181d50e0e 0x13ec430814d0376) (w 0xa24069403593a6 0x8c3c688d31536 0xa042e7821d00c6 0x9543cc81d50f2e))) (q (q (w 0xd451f810d0376 0x41c00181590862 0x186c3ba80550e0e 0xac4e98861104a) (w 0xb4003800b0f32 0xfc400c40358002 0x6ec4e984fb0f2e 0xac01680350d8a)) (q (w 0x2402740198002 0x13ec419819f1166 0x4003800b13a6 0x2c00c80a304c2) (w 0x4014402b801e 0x3e015800f0032 0x294c31281bb145d 0x14fc1d1832d06ca)))))) (q (q (q (q (q (w 0x1244f1871f09a2 0x22cc02384310012 0xa601281590aa6 0x740b089310f81) (w 0x28c00380290376 0x3c005800100aa 0x11c2188030801f 0x154005855302b2)) (q (w 0x21c011401d8002 0x1a7c17c803e8047 0x194c0bb88e3009a 0x56400580410f06) (w 0x87c4564029800e 0x2f4077826503a2 0x136c419829304ea 0x1dec4ac81a71012))) (q (q (w 0xa7c391877f0f06 0x274c27d88030ce6 0xe4355800c8057 0x9a410e82270046) (w 0x8e14f81590006 0xcd418980b30bf1 0xefc544838b0242 0xb4c0de82810072)) (q (w 0x274c43080010046 0x1a2c2d280290056 0x564005801d053e 0x1c01280190006) (w 0xbc3d9402d801e 0x19cc0ac8865001a 0x5fc14f82691006 0x940ac8431061e)))) (q (q (q (w 0x1b40d0801a801b 0x1cd43e987b3002a 0xb041408831115a 0x56400682d30586) (w 0x7544e98861053e 0xa04441400d804a 0x34011802d05a6 0x21842d280290056)) (q (w 0x20944e9868b0c36 0x7400585230002 0x1c01281590006 0x1e00c829f001e) (w 0x10340bb80330d3d 0x400e80191266 0x402081ba8003 0x3c00c829f000e))) (q (q (w 0x1e15980018042 0x2005c31b0001 0x3e36d800d8262 0x200ac2670001) (w 0x9ac0004019817e 0x7609f80008037 0x2011c13d0001 0x4dc00040298276)) (q (w 0xb609680008057 0x2017c1250001 0x4a400040318266 0xd615f80008067) (w 0x201bc8730001 0x6b400040398fee 0xf60d780008077 0x201fc6290001))))) (q (q (q (q (w 0x1c1654041836e 0x1365148000808b 0x2027c26f0001 0x214400040538366) (w 0x1660ef800080ab 0x99202ec1e30001 0x1ec000405f800e 0x19e056800080cb)) (q (w 0x2035c0cb0001 0x7c000406d838e 0x1c60fd8000803f 0x203ac4330001) (w 0x78400040798826 0x9e013800080f7 0x203ec0910001 0x1c009400184b6))) (q (q (w 0x4e0ce81ca800f 0x1fe001801f001d 0x15a040c003003d 0x131c0af82f900c6) (w 0x5c218801901da 0x56401082030016 0x15e03f89d30676 0x6c0f4809512ad)) (q (w 0x4a00dc0350072 0x3b42534015802a 0x840ac8a53002e 0x5642188003003e) (w 0x2d400a8034802f 0x2e00588b300c2 0x5c005807f0035 0x2e03f806d00ae)))) (q (q (q (w 0x19a00ac8e90075 0x22cc2188301098e 0x7c0ac8a2f13c6 0x2e00580030042) (w 0x12c4009805107e5 0x23cc28b805d00aa 0x1fc00580270032 0x12409788b28027)) (q (w 0x1eb403c40178016 0xe8c076861b03ba 0x18940048067104a 0x27f436d88b313c6) (w 0x940978a2f14a6 0x4c00b81590042 0x1d2005c07f0016 0x1f4017809d083e))) (q (q (w 0x191a005c00b0027 0xac0178037134e 0x6c427540178062 0x2541cf84cf0672) (w 0x1b6a00dc14f063e 0x1ec019800b0002 0x641ca800b0036 0xfec0b582e48037)) (q (w 0x5640018001001e 0x6c012c8250c46 0x1ea00cc0190016 0x22cc01980090392) (w 0x2c00c812f0db6 0x19200cc00b0376 0xd6c011801d0312 0xb40c8804e8037)))))))) (q (q (q (q (q (w 0x1cdc1d040278066 0xe4035803f03d2 0x6c0138053006a 0x6e00c800b03ca) (w 0x8c00c81870069 0x654027401d803a 0x1c402080238002 0x7600e800b0032)) (q (w 0x5403584c90079 0x6400d8027003a 0x8c39d40158016 0x2c00a800500e2) (w 0x402640058032 0x6400581e50016 0x60058005004a 0x1b6c00480330e75))) (q (q (w 0x64000812f1166 0x6009800b0376 0x1d8421880ed0135 0x69c45640058b26) (w 0x7c00180048013 0x5ac03f80030d16 0xcac0398366800b 0x10c454588bb01ce)) (q (w 0x19cc2a9827d01ea 0xf4441288030c16 0xc010800f0e1e 0x1c1c38886fd02b2) (w 0x298c38580010e32 0xec4205400b800a 0x84c0fc86010a5e 0x9ec0078a53008a)))) (q (q (q (w 0x15e445d84df09ba 0x842a9895914ce 0x8a40b887110dfa 0x17c4412861b0e0e) (w 0x200c339865913a6 0x56421883830002 0x1c6425c800b000a 0x39c3344013800a)) (q (w 0x443238077091e 0x3402680430e1e 0x1bf401087670012 0x1c1c11481770db6) (w 0x1c6441286230c36 0x4c38a81590002 0x260058383000a 0x155c005c0470b05))) (q (q (w 0x19cc21885530af2 0x140ac80091006 0x5a001c003003e 0x27441288df0c46) (w 0x564014802f147e 0x6ec001c0810006 0x27f4017809c800b 0x13c432140098102)) (q (w 0x270c31c849d097e 0x12c1fb848a801b 0x17343fe86170a92 0x174410783b30762) (w 0x2334001800d0442 0x10c400081a709a6 0x21f4245400d81da 0x10b424e83d3097e))))) (q (q (q (q (w 0xc4e1818b0c72 0x69c466829b0542 0x2082008c0ed0002 0x14c40f9836f01be) (w 0x4411087e9129a 0x134c006806f00d2 0x294c000843101da 0x1e4c0028a2f001e)) (q (w 0x75c0ac84ed0e4e 0x36010816b00b6 0x83c410804300ed 0x3bc073830110c2) (w 0x2564466863d0cfa 0x8a421881a709a6 0x1c1c4b587150aa6 0x16c0eb800d0dfa))) (q (q (w 0x22cc04f80030002 0x162006c1590042 0xa6c12a805f03da 0x69c0d189b1052a) (w 0x122c1e98005145e 0x3b439387930862 0x434586171082 0x294c0ac8021001a)) (q (w 0xe0b58003001e 0x299c26f827b000d 0x1bf436d814d03ae 0x200c2f787070e22) (w 0x154c38f88090aae 0xc218800d0002 0x20242ab800b02b2 0x56400184310aa6)))) (q (w 0x2446f80748003 0xbc51f40038002 0x4080010006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h16 h31 h48 h55 h59 h60 h61 h77 h91 h94 h95 h97 h112 h123 h124 h125 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1115 82),(R u98 Z2152 98),Z3644⟩,⟨Z332,(R u82 Z1323 82),(R u63 (R u48 Z2392 48) 63),Z3868⟩,⟨(R Z559 u91 91),Z1763,Z2745,Z3963⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z116 65),Z1186,(R u123 Z2199 123),Z3737⟩,⟨(R u16 Z361 16),(R u60 Z1403 60),Z2525,Z3903⟩,⟨(R u77 Z645 77),(R Z1795 u97 97),Z2802,(R Z3984 u91 91)⟩,⟨Z922,(R (R Z2010 u111 111) u119 119),Z3337,Z4081⟩⟩,⟨⟨Z194,Z1218,Z2258,Z3791⟩,⟨(R u1 Z426 1),Z1501,(R (R Z2619 u55 55) u59 59),(R Z3923 u91 91)⟩,⟨(R u77 Z665 77),(R u98 Z1841 98),Z2912,Z4011⟩,⟨(R u82 Z1000 82),Z2053,Z3496,Z4118⟩⟩,⟨⟨(R Z298 u66 66),Z1248,(R u48 Z2333 48),Z3831⟩,⟨Z522,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2670,Z3943⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1898,(R u126 Z2998 126),(R Z4035 u91 91)⟩,⟨Z1063,Z2093,Z3591,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1141,(R u98 Z2160 98),Z3684⟩,⟨Z336,Z1344,(R u63 Z2399 63),Z3882⟩,⟨(R u16 Z572 16),Z1768,(R (R Z2752 u119 119) u125 125),Z3967⟩,⟨(R u82 (R u65 Z866 65) 82),Z1971,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4062⟩⟩,⟨⟨(R u65 Z127 65),Z1191,(R Z2218 u111 111),Z3749⟩,⟨Z385,Z1432,(R u34 (R u18 Z2551 18) 34),Z3908⟩,⟨(R u77 Z650 77),(R u34 Z1801 34),Z2878,Z3988⟩,⟨Z936,Z2017,Z3384,Z4095⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z1225,(R Z2297 u61 61),Z3801⟩,⟨(R u65 Z447 65),Z1512,(R u123 Z2635 123),Z3928⟩,⟨(R u77 Z669 77),Z1855,(R (R Z2933 u59 59) u61 61),Z4019⟩,⟨(R u82 Z1011 82),Z2064,Z3536,Z4126⟩⟩,⟨⟨Z314,Z1271,(R Z2354 u62 62),Z3842⟩,⟨Z529,(R u34 (R u1 Z1668 1) 34),(R Z2697 u124 124),Z3947⟩,⟨(R u48 (R u16 Z786 16) 48),(R u34 Z1910 34),(R u127 (R u123 Z3056 123) 127),(R Z4040 u91 91)⟩,⟨Z1072,Z2103,Z3602,Z4159⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1155 u31 31) u55 55),Z2170,Z3706⟩,⟨Z343,(R (R Z1364 u31 31) u59 59),(R u48 (R u16 Z2450 16) 48),Z3886⟩,⟨Z599,Z1778,Z2763,Z3973⟩,⟨(R u82 Z903 82),(R Z1984 u55 55),Z3323,Z4069⟩⟩,⟨⟨Z139,Z1203,(R u60 (R u48 Z2229 48) 60),Z3762⟩,⟨Z395,(R (R Z1444 u91 91) u124 124),(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨(R u77 Z654 77),(R u98 Z1827 98),(R (R Z2884 u55 55) u64 64),Z3996⟩,⟨(R Z965 u91 91),(R u48 Z2025 48),Z3465,Z4107⟩⟩,⟨⟨(R u65 Z233 65),Z1231,Z2307,Z3813⟩,⟨Z489,(R u16 Z1618 16),Z2647,Z3933⟩,⟨(R u16 Z687 16),Z1872,(R u123 Z2940 123),Z4024⟩,⟨Z1027,Z2076,Z3543,Z4130⟩⟩,⟨⟨Z318,Z1288,Z2364,Z3854⟩,⟨Z534,(R u98 Z1735 98),Z2719,Z3953⟩,⟨(R u48 (R u16 Z793 16) 48),(R u34 Z1922 34),(R u60 Z3086 60),(R Z4046 u91 91)⟩,⟨(R u18 Z1081 18),Z2117,Z3619,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1180 u95 95) u119 119),(R Z2191 u59 59),Z3721⟩,⟨Z347,Z1395,Z2499,Z3899⟩,⟨(R Z613 u80 80),Z1782,(R u126 Z2787 126),Z3977⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),Z3328,Z4074⟩⟩,⟨⟨Z176,Z1213,(R u60 (R u48 Z2235 48) 60),Z3774⟩,⟨(R Z404 u80 80),(R (R (R Z1470 u13 13) u31 31) u61 61),Z2594,Z3919⟩,⟨(R u77 Z659 77),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z4007⟩,⟨(R u18 Z981 18),Z2041,Z3489,Z4111⟩⟩,⟨⟨Z275,Z1239,(R (R Z2323 u111 111) u125 125),Z3826⟩,⟨(R Z510 u66 66),(R (R (R Z1653 u80 80) u94 94) u95 95),(R u60 Z2655 60),Z3937⟩,⟨(R (R Z723 u80 80) u94 94),Z1888,(R u60 Z2968 60),Z4029⟩,⟨Z1044,Z2086,Z3572,Z4144⟩⟩,⟨⟨Z328,(R u18 Z1303 18),(R Z2377 u112 112),Z3861⟩,⟨Z545,Z1746,(R (R Z2726 u55 55) u61 61),Z3957⟩,⟨(R u16 Z798 16),(R u98 Z1942 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4053⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3635,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,(R u98 Z2154 98),Z3651⟩,⟨Z333,(R u82 Z1328 82),(R u63 Z2394 63),Z3875⟩,⟨(R Z562 u91 91),Z1764,(R (R Z2747 u119 119) u125 125),(R Z3964 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4059⟩⟩,⟨⟨(R u65 Z118 65),Z1187,(R u123 Z2210 123),Z3739⟩,⟨(R u16 Z362 16),(R u60 Z1404 60),(R Z2537 u97 97),Z3904⟩,⟨(R u77 Z646 77),(R Z1796 u97 97),Z2859,Z3985⟩,⟨Z926,Z2011,Z3339,Z4083⟩⟩,⟨⟨(R u1 Z206 1),Z1222,(R (R Z2270 u112 112) u124 124),Z3792⟩,⟨(R u77 (R u65 Z437 65) 77),Z1502,(R (R Z2620 u55 55) u59 59),Z3924⟩,⟨(R u77 Z666 77),Z1850,Z2920,Z4012⟩,⟨(R u82 Z1007 82),Z2056,Z3500,Z4119⟩⟩,⟨⟨Z300,Z1251,Z2336,Z3832⟩,⟨Z524,(R (R (R Z1658 u80 80) u94 94) u128 128),Z2679,(R Z3944 u91 91)⟩,⟨(R u16 Z780 16),(R Z1900 u97 97),(R u126 Z3010 126),(R Z4036 u91 91)⟩,⟨Z1064,Z2094,Z3594,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),Z3686⟩,⟨Z340,Z1349,(R u63 Z2401 63),Z3883⟩,⟨(R u16 Z584 16),Z1769,Z2753,Z3969⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1979 u55 55),Z3317,Z4065⟩⟩,⟨⟨(R u65 Z128 65),Z1192,Z2223,Z3756⟩,⟨Z389,Z1437,(R u34 (R u18 Z2557 18) 34),Z3910⟩,⟨(R u77 Z651 77),(R u34 Z1802 34),(R (R Z2880 u55 55) u64 64),Z3991⟩,⟨Z940,(R u48 Z2019 48),Z3422,Z4097⟩⟩,⟨⟨(R u65 Z227 65),Z1226,(R (R Z2299 u13 13) u61 61),Z3803⟩,⟨(R u77 (R u65 Z449 65) 77),(R Z1525 u62 62),Z2636,Z3929⟩,⟨(R u77 Z670 77),Z1866,(R (R Z2934 u59 59) u61 61),Z4020⟩,⟨(R u82 Z1012 82),Z2065,Z3538,Z4127⟩⟩,⟨⟨Z315,Z1280,(R u126 Z2361 126),Z3847⟩,⟨Z530,(R u34 (R u1 Z1669 1) 34),(R Z2699 u124 124),Z3949⟩,⟨(R u48 (R u16 Z787 16) 48),(R u34 Z1911 34),(R u127 (R u123 Z3061 123) 127),(R Z4043 u91 91)⟩,⟨Z1074,(R Z2112 u97 97),Z3603,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1158,Z2174,Z3716⟩,⟨Z344,(R (R Z1366 u31 31) u59 59),(R u48 (R u16 Z2453 16) 48),Z3895⟩,⟨Z600,Z1779,(R Z2778 u62 62),Z3974⟩,⟨(R u82 Z906 82),Z1985,Z3324,Z4071⟩⟩,⟨⟨Z172,Z1210,(R u48 Z2230 48),Z3763⟩,⟨(R Z400 u80 80),Z1447,(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨(R u77 Z656 77),(R u98 Z1828 98),Z2898,Z3998⟩,⟨(R Z967 u91 91),(R u48 Z2028 48),Z3467,Z4108⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z1234,(R u77 Z2309 77),Z3816⟩,⟨Z492,(R u16 Z1620 16),(R u60 Z2652 60),Z3934⟩,⟨(R u77 Z704 77),Z1880,(R u123 Z2953 123),Z4026⟩,⟨Z1037,Z2077,Z3547,Z4141⟩⟩,⟨⟨Z319,(R u18 Z1293 18),(R u126 Z2365 126),Z3858⟩,⟨Z539,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3954⟩,⟨(R u48 (R u16 Z795 16) 48),(R u98 Z1932 98),(R u60 Z3087 60),(R Z4047 u91 91)⟩,⟨(R u18 Z1083 18),(R u34 Z2119 34),Z3620,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1181 u95 95) u119 119),(R Z2193 u59 59),Z3722⟩,⟨Z349,(R u60 Z1398 60),Z2511,Z3900⟩,⟨(R Z614 u80 80),Z1789,(R u126 Z2788 126),Z3978⟩,⟨(R u82 Z912 82),(R Z2006 u111 111),Z3331,Z4075⟩⟩,⟨⟨Z185,Z1214,(R u60 (R u48 Z2240 48) 60),Z3784⟩,⟨(R Z405 u80 80),(R (R (R Z1471 u13 13) u31 31) u61 61),Z2597,Z3920⟩,⟨(R u77 Z660 77),(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128),Z4008⟩,⟨(R u18 Z983 18),Z2043,Z3491,Z4114⟩⟩,⟨⟨Z287,Z1242,Z2329,Z3828⟩,⟨Z512,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u60 Z2656 60),Z3940⟩,⟨Z724,Z1892,(R u60 Z2969 60),Z4030⟩,⟨Z1048,Z2088,Z3575,Z4145⟩⟩,⟨⟨Z329,(R u18 Z1306 18),(R u63 (R u48 Z2385 48) 63),Z3862⟩,⟨Z547,Z1751,Z2732,Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4054⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3637,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1130,(R u98 Z2157 98),Z3680⟩,⟨Z334,(R u82 Z1329 82),(R u63 Z2396 63),Z3880⟩,⟨(R Z564 u91 91),Z1765,(R (R Z2748 u119 119) u125 125),Z3965⟩,⟨(R u82 (R u65 Z862 65) 82),Z1959,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4060⟩⟩,⟨⟨(R u65 Z125 65),Z1189,(R u123 Z2212 123),Z3741⟩,⟨Z372,(R u60 Z1407 60),(R Z2538 u97 97),Z3906⟩,⟨(R u77 Z647 77),Z1799,Z2872,Z3986⟩,⟨Z934,(R u48 Z2013 48),Z3341,Z4091⟩⟩,⟨⟨(R u1 Z207 1),Z1223,Z2276,Z3794⟩,⟨(R u77 (R u65 Z443 65) 77),Z1503,(R u123 Z2628 123),Z3925⟩,⟨(R u77 Z667 77),Z1852,Z2922,(R Z4017 u91 91)⟩,⟨(R u82 Z1008 82),(R Z2058 u112 112),Z3522,Z4120⟩⟩,⟨⟨Z308,Z1260,Z2338,Z3835⟩,⟨Z525,(R u34 (R u1 Z1663 1) 34),Z2680,Z3945⟩,⟨(R u48 (R u16 Z781 16) 48),(R Z1901 u97 97),(R Z3015 u124 124),(R Z4038 u91 91)⟩,⟨Z1065,Z2096,Z3595,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1153 u31 31) u55 55),(R u98 Z2163 98),Z3697⟩,⟨Z341,Z1355,(R u48 Z2446 48),Z3884⟩,⟨Z593,Z1770,Z2756,Z3970⟩,⟨(R u82 Z901 82),(R Z1982 u55 55),Z3318,Z4067⟩⟩,⟨⟨(R u65 Z129 65),Z1197,(R u60 Z2226 60),Z3758⟩,⟨Z391,(R (R Z1442 u91 91) u124 124),(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨(R u77 Z652 77),(R u34 Z1811 34),(R (R Z2881 u55 55) u64 64),Z3994⟩,⟨Z949,(R u48 Z2020 48),Z3428,Z4103⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z1227,(R (R Z2300 u13 13) u61 61),Z3806⟩,⟨(R u77 (R u65 Z450 65) 77),(R Z1526 u62 62),(R u123 Z2640 123),Z3930⟩,⟨Z671,Z1867,(R (R Z2935 u59 59) u61 61),Z4022⟩,⟨Z1023,Z2070,Z3539,Z4128⟩⟩,⟨⟨Z316,(R Z1282 u91 91),Z2362,Z3848⟩,⟨Z531,(R u34 Z1719 34),Z2700,Z3950⟩,⟨(R u48 (R u16 Z790 16) 48),(R u34 Z1916 34),(R (R u123 (R Z3068 u91 91) 123) u124 124),(R Z4044 u91 91)⟩,⟨Z1076,(R Z2114 u97 97),Z3613,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1177 u95 95) u119 119),Z2179,Z3718⟩,⟨Z345,(R (R Z1367 u31 31) u59 59),(R (R u48 Z2456 48) u64 64),Z3896⟩,⟨Z611,Z1780,(R Z2779 u62 62),Z3975⟩,⟨(R u82 Z907 82),Z1988,Z3325,Z4072⟩⟩,⟨⟨Z174,Z1211,(R u60 Z2231 60),Z3765⟩,⟨(R Z401 u80 80),Z1452,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨(R u77 Z657 77),(R u98 Z1829 98),Z2901,Z4005⟩,⟨(R u18 Z971 18),(R u48 Z2031 48),Z3469,Z4109⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z1235,(R u77 Z2311 77),Z3817⟩,⟨Z497,(R u16 Z1623 16),Z2653,Z3935⟩,⟨(R u77 Z706 77),Z1881,(R Z2963 u125 125),Z4027⟩,⟨Z1038,Z2080,Z3559,Z4142⟩⟩,⟨⟨Z320,(R u18 Z1297 18),(R u126 Z2374 126),Z3859⟩,⟨Z542,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3955⟩,⟨(R u48 (R u16 Z796 16) 48),(R u98 Z1936 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4050⟩,⟨(R u18 Z1087 18),(R u34 Z2122 34),Z3632,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z113,Z1182,(R Z2195 u59 59),Z3724⟩,⟨Z352,Z1400,Z2512,(R Z3901 u91 91)⟩,⟨(R Z616 u80 80),Z1790,(R u126 Z2793 126),Z3981⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2008 u111 111) u119 119),Z3333,Z4076⟩⟩,⟨⟨(R Z190 u66 66),Z1216,(R u60 (R u48 Z2242 48) 60),Z3787⟩,⟨(R u1 Z420 1),(R (R (R Z1473 u13 13) u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3921⟩,⟨(R u77 Z663 77),(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),Z4009⟩,⟨(R u18 Z985 18),Z2044,Z3493,Z4116⟩⟩,⟨⟨Z288,Z1245,(R u48 Z2330 48),Z3829⟩,⟨Z518,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R u60 Z2664 60),Z3941⟩,⟨(R u16 Z729 16),Z1893,(R Z2990 u62 62),Z4031⟩,⟨Z1051,Z2089,Z3578,Z4146⟩⟩,⟨⟨Z330,Z1311,(R u63 (R u48 Z2388 48) 63),Z3864⟩,⟨Z551,Z1752,Z2733,Z3961⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),(R u126 Z3220 126),Z4055⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3639,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1132,(R u98 Z2158 98),Z3683⟩,⟨Z335,(R Z1337 u94 94),(R u63 Z2398 63),Z3881⟩,⟨Z565,Z1766,(R (R Z2750 u119 119) u125 125),Z3966⟩,⟨(R u82 (R u65 Z864 65) 82),Z1962,(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4061⟩⟩,⟨⟨(R u65 Z126 65),Z1190,(R u123 Z2216 123),Z3745⟩,⟨Z383,(R u60 Z1413 60),(R Z2539 u97 97),Z3907⟩,⟨(R u77 Z648 77),(R u34 Z1800 34),Z2875,Z3987⟩,⟨Z935,(R u48 Z2016 48),Z3349,Z4093⟩⟩,⟨⟨(R u65 Z221 65),Z1224,Z2281,Z3800⟩,⟨(R u65 Z446 65),Z1506,Z2630,Z3926⟩,⟨(R u77 Z668 77),Z1854,Z2932,Z4018⟩,⟨(R u82 Z1009 82),(R Z2063 u112 112),Z3524,Z4121⟩⟩,⟨⟨Z310,Z1268,(R u48 Z2344 48),Z3837⟩,⟨Z528,(R u34 (R u1 Z1666 1) 34),Z2692,Z3946⟩,⟨(R u48 (R u16 Z784 16) 48),(R Z1903 u97 97),(R u127 (R u123 Z3055 123) 127),(R Z4039 u91 91)⟩,⟨Z1070,Z2102,Z3596,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1154 u31 31) u55 55),Z2166,Z3703⟩,⟨Z342,(R (R Z1363 u31 31) u59 59),(R u48 (R u16 Z2448 16) 48),Z3885⟩,⟨Z594,Z1777,Z2757,Z3971⟩,⟨(R u82 Z902 82),(R Z1983 u55 55),Z3319,Z4068⟩⟩,⟨⟨(R u65 Z130 65),Z1202,(R u48 Z2228 48),Z3760⟩,⟨Z392,(R (R Z1443 u91 91) u124 124),(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨(R u77 Z653 77),(R u98 Z1826 98),(R (R Z2883 u55 55) u64 64),Z3995⟩,⟨Z962,Z2021,Z3464,Z4104⟩⟩,⟨⟨(R u65 Z232 65),Z1228,(R (R Z2302 u13 13) u61 61),Z3810⟩,⟨Z486,Z1606,(R Z2643 u119 119),Z3932⟩,⟨(R u16 Z684 16),Z1868,(R (R Z2938 u59 59) u61 61),Z4023⟩,⟨Z1025,Z2074,Z3540,Z4129⟩⟩,⟨⟨Z317,(R Z1285 u91 91),(R u126 Z2363 126),Z3849⟩,⟨Z532,(R u34 (R Z1729 u2 2) 34),Z2707,Z3951⟩,⟨(R u48 (R u16 Z792 16) 48),(R u34 Z1917 34),(R u60 Z3085 60),(R Z4045 u91 91)⟩,⟨(R u18 Z1077 18),(R Z2115 u97 97),Z3614,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1179 u95 95) u119 119),Z2185,Z3719⟩,⟨Z346,Z1394,Z2488,Z3897⟩,⟨(R Z612 u80 80),Z1781,(R u126 Z2781 126),Z3976⟩,⟨(R u82 Z909 82),Z1997,Z3327,Z4073⟩⟩,⟨⟨Z175,Z1212,(R u60 Z2233 60),Z3773⟩,⟨(R Z403 u80 80),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3918⟩,⟨(R u77 Z658 77),(R u98 Z1836 98),Z2904,Z4006⟩,⟨(R u18 Z972 18),Z2040,Z3488,Z4110⟩⟩,⟨⟨(R u65 Z239 65),Z1236,(R u77 Z2320 77),Z3823⟩,⟨Z498,(R (R Z1628 u31 31) u64 64),Z2654,Z3936⟩,⟨Z715,Z1886,Z2965,Z4028⟩,⟨Z1039,Z2083,Z3566,Z4143⟩⟩,⟨⟨Z322,(R u18 Z1299 18),(R u126 Z2375 126),Z3860⟩,⟨Z543,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),Z3956⟩,⟨(R u48 (R u16 Z797 16) 48),(R u98 Z1937 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4051⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3633,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1184,(R Z2196 u59 59),Z3735⟩,⟨Z353,(R u60 Z1401 60),Z2513,Z3902⟩,⟨(R Z617 u80 80),Z1791,(R u126 Z2794 126),Z3982⟩,⟨Z917,(R (R Z2009 u111 111) u119 119),Z3335,Z4079⟩⟩,⟨⟨(R Z191 u66 66),Z1217,Z2253,Z3789⟩,⟨(R u1 Z421 1),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3922⟩,⟨(R u77 Z664 77),(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128),Z4010⟩,⟨(R u82 Z997 82),Z2047,Z3495,Z4117⟩⟩,⟨⟨Z293,Z1247,(R u48 Z2331 48),Z3830⟩,⟨Z519,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R u60 Z2665 60),Z3942⟩,⟨(R (R Z750 u13 13) u31 31),Z1894,(R u126 Z2997 126),(R Z4034 u91 91)⟩,⟨Z1053,Z2091,Z3579,Z4148⟩⟩,⟨⟨Z331,(R u82 Z1316 82),(R u63 (R u48 Z2390 48) 63),Z3866⟩,⟨Z556,Z1754,Z2736,Z3962⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4057⟩,⟨(R u82 Z1114 82),(R u98 Z2151 98),Z3641,(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
