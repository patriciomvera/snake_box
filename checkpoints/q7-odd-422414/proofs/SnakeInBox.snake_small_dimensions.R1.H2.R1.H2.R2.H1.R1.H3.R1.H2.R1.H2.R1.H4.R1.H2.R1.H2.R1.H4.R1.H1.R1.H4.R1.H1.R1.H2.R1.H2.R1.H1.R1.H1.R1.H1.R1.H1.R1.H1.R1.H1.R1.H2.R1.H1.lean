import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1875998) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 132505178595529) (lf 136905641320629)) (node (node (lf 25840603766799) (lf 117660227125306) (lf 25840603766799) (lf 25840603766799)) (lf 8855301943827497320592) (lf 53332287348809) (lf 3522847)) (node (node (lf 1253401) (lf 15435874405) (lf 1253401) (lf 1253401)) (lf 94300641436780481642561560) (lf 12987084341976450662480) (lf 3342685)) (node (lf 106113677861009) (lf 1035945575462789254) (lf 15906726059) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 63228026183699) (lf 16712106216)) (node (node (lf 97316511015053) (lf 126456722931776) (lf 97316511015053) (lf 97316511015053)) (lf 102816485367955) (lf 136903761928345) (lf 3506479)) (node (node (lf 1269787) (lf 136355146301546) (lf 1269787) (lf 1269787)) (lf 102816283967642) (lf 1908965) (lf 3211625)) (node (lf 1417385) (lf 14564270217) (lf 16175177901) (lf 10200793112))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 1360112928808026126) (lf 6241820755) (lf 8657969217)) (node (node (lf 10134659219) (lf 1687648) (lf 10134659219) (lf 10134659219)) (lf 7852236853) (lf 120410684874907) (lf 3277117)) (node (lf 102814874558611) (lf 12953452704) (lf 15504007335) (lf 3457393)) (node (lf 88859811120682653817520134) (lf 1679437) (lf 62129722695729) (lf 131951596797976))) (node (node (node (lf 11476787339) (lf 105565330604086) (lf 11476787339) (lf 11476787339)) (lf 62126769446929) (lf 16443416725) (lf 3244303)) (node (node (lf 117108525703317) (lf 136353804124246) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558581) (lf 121510733389981) (lf 3342663)) (node (lf 121506572230797) (lf 1876181) (lf 136905372803241) (lf 3424633)) (node (lf 7046897705) (lf 15906480269) (lf 1666395641519816754) (lf 128653330300956)))) (node (node (node (node (lf 1204363) (lf 16241279006) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 132505178546321) (lf 16712114357)) (node (node (lf 9961448974183116652550) (lf 126456320278586) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 63225610018867) (lf 66526963769429) (lf 3260709)) (node (node (lf 88520954929301) (lf 16107044965) (lf 88520954929301) (lf 88520954929301)) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3473761)) (node (lf 319523) (lf 4899528713) (lf 15772246187) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 786467) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 133605092925651) (lf 16443613405)) (node (node (lf 7674566190327676371080) (lf 136352327729216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133602945163411) (lf 1794139) (lf 3309875)) (node (lf 50029859676187) (lf 33539064504349) (lf 57731273482311) (lf 3391851)) (node (lf 1876141) (lf 58829979607051) (lf 1974503) (lf 100065759117336))) (node (node (node (lf 900812294652502150) (lf 13825851438) (lf 900812294652502150) (lf 900812294652502150)) (lf 792729753094504590) (lf 7852466261) (lf 3195139)) (node (node (lf 10403111059) (lf 15705161834) (lf 10403111059) (lf 10403111059)) (lf 134152566751380) (lf 990912328639266970) (lf 3440961)) (node (lf 120409073885339) (lf 12953452704) (lf 66528037642343) (lf 3359091)) (node (lf 127005875314855) (lf 5167996941) (lf 13577380161132188991536) (lf 10469269532))) (node (node (node (lf 7453250302387237781643) (lf 119858981978166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849705) (lf 1540282755513507910) (lf 3522833)) (node (node (lf 100615582834835) (lf 126458467762266) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558553) (lf 995415378645057692) (lf 3342667)) (node (lf 990879889489084564) (lf 56630687883271) (lf 9150634525732254580904) (lf 3219847)) (node (lf 15637749927) (lf 14027448519) (lf 134706483585203) (lf 286750)))) (node (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 129205167022219) (lf 1728595) (lf 66528306077753)) (node (node (lf 113811198697607) (lf 136351925076026) (lf 113811198697607) (lf 113811198697607)) (lf 63225878470707) (lf 66526963769369) (lf 3211559)) (node (node (lf 119307280507017) (lf 16643981413) (lf 119307280507017) (lf 119307280507017)) (lf 1414163272302936090) (lf 1053968771944571042) (lf 3162467)) (node (lf 1368227) (lf 7047159881) (lf 62129722712109) (lf 119856431841296))) (node (node (node (lf 40133852274697) (lf 15704342563) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 133605092909203) (lf 1933532)) (node (node (lf 7674638256168252833928) (lf 786499) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8929043885775664726162) (lf 50033349713947) (lf 3506487)) (node (lf 32437673615379) (lf 11658617006051033448476) (lf 1612345848116068390) (lf 3178861)) (node (lf 30239724216359) (lf 129206509478091) (lf 1925327) (lf 13825671192))) (node (node (node (lf 2885804043) (lf 11677769774) (lf 2885804043) (lf 2885804043)) (lf 35737416622121) (lf 14832804051) (lf 3326211)) (node (node (lf 14161240211) (lf 119861129461846) (lf 14161240211) (lf 14161240211)) (lf 170428060852274) (lf 53332555817037) (lf 3178821)) (node (lf 981870491076804746) (lf 680003) (lf 66527500754985) (lf 3506547)) (node (lf 8486285992611741450374) (lf 6241755149) (lf 16175177937) (lf 105563585773596))) (node (node (node (lf 95118293049483) (lf 126456051843126) (lf 95118293049483) (lf 95118293049483)) (lf 132504104607917) (lf 119311441649815) (lf 3490073)) (node (node (lf 118209782161559) (lf 136354072559706) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 6376087639) (lf 3342675)) (node (lf 157232243359758) (lf 113812943986823) (lf 59930564976683) (lf 3408255)) (node (lf 1044931881915957384) (lf 1712209) (lf 133605831098546) (lf 12482723870)))) (node (node (node (node (lf 4764852231) (lf 12885426211) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 63227623530515) (lf 13872528070710125068344)) (node (node (lf 10035389090457605750796) (lf 119859653066816) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 92487031301390908245950482) (lf 136903762043081) (lf 3359023)) (node (node (lf 972865490711134356) (lf 133056342933606) (lf 972865490711134356) (lf 972865490711134356)) (lf 12550815914) (lf 860261) (lf 3408231)) (node (lf 368681) (lf 13490512009) (lf 16175177963) (lf 131951059927056))) (node (node (node (lf 110510650499207) (lf 16241279011) (lf 110510650499207) (lf 110510650499207)) (lf 25841409253391) (lf 1089990970819895442) (lf 8658034801)) (node (node (lf 3422773267) (lf 16241279043) (lf 3422773267) (lf 3422773267)) (lf 3557187605) (lf 12765570287405265141786) (lf 3391803)) (node (lf 50031738740763) (lf 11806492703664571351088) (lf 15638257863) (lf 3285391)) (node (lf 56628540203047) (lf 120410416439435) (lf 1695919) (lf 10201374744))) (node (node (node (lf 9597722763) (lf 131953073193006) (lf 9597722763) (lf 9597722763)) (lf 62125695688721) (lf 16443449557) (lf 3514795)) (node (node (lf 46732801187861) (lf 126458199326806) (lf 46732801187861) (lf 46732801187861)) (lf 12282380454) (lf 12839352759550854397980) (lf 3293509)) (node (lf 10478164980977407000588) (lf 1679561) (lf 136904835915977) (lf 3309941)) (node (lf 3825606697) (lf 14832771277) (lf 1085497268139327664) (lf 119857237147676))) (node (node (node (lf 918828892453707914) (lf 136351656640566) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030800529) (lf 118761685827734) (lf 3408159)) (node (node (lf 963853893275631750) (lf 15704342624) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524816023593) (lf 106390194929471084095537232) (lf 3211609)) (node (lf 1288081172555055118) (lf 118211393151111) (lf 1630362445917274154) (lf 3539327)) (node (lf 58827831877675) (lf 53331750363153) (lf 13724904574675183108148) (lf 14362001438))))) (node (node (node (node (node (lf 1138823) (lf 15435874334) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 114912858284177) (lf 16443662549)) (node (node (lf 25840603750411) (lf 119859250413626) (lf 25840603750411) (lf 25840603750411)) (lf 8855301943827497287824) (lf 66526963769431) (lf 3178789)) (node (node (lf 48932092846089) (lf 15436914790) (lf 48932092846089) (lf 48932092846089)) (lf 1531963) (lf 12987084341976316444752) (lf 3318163)) (node (lf 88521156264080) (lf 1646665) (lf 130307900334283) (lf 95667175669776))) (node (node (node (lf 10134610055) (lf 14362632278) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 102157552558725185994768402) (lf 16712106200)) (node (node (lf 114908697059469) (lf 128655746220096) (lf 114908697059469) (lf 114908697059469)) (lf 133603213615283) (lf 1117012018962530504) (lf 3522863)) (node (node (lf 17044376608787) (lf 133057014022256) (lf 17044376608787) (lf 17044376608787)) (lf 35738222026805) (lf 1941733) (lf 3309929)) (node (lf 1482921) (lf 8560262142083443769480) (lf 15906480301) (lf 10200834072))) (node (node (node (lf 110512261243017) (lf 102266258800686) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 7852433491) (lf 8657838145)) (node (node (lf 10403094675) (lf 1687653) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 120960977617098) (lf 3309885)) (node (lf 120407060603027) (lf 1581232) (lf 15503777959) (lf 3482023)) (node (lf 100617059377319) (lf 5436448843) (lf 62129722499121) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 106114751783085) (lf 1761367) (lf 3293455)) (node (node (lf 954848893111279762) (lf 14630518874) (lf 954848893111279762) (lf 954848893111279762)) (lf 31339772813337) (lf 14832853149) (lf 3162443)) (node (lf 121506572181645) (lf 125358554317000) (lf 132506789159081) (lf 3449251)) (node (lf 7046766601) (lf 8707854109071898132620) (lf 1666395641519685682) (lf 131951865233436)))) (node (node (node (node (lf 1335435) (lf 16643981342) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 1080978823360118928) (lf 9150688575524852891828)) (node (node (lf 113809185431691) (lf 128655343566906) (lf 113809185431691) (lf 113809185431691)) (lf 63225878454323) (lf 53332287332377) (lf 3309861)) (node (node (lf 84122774184073) (lf 16108003440) (lf 84122774184073) (lf 84122774184073)) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3490145)) (node (lf 352291) (lf 5973352521) (lf 1062978719843958954) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 1335392) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 133605361361107) (lf 16376496348)) (node (node (lf 7674638247921714299016) (lf 1687619) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213598867) (lf 51133398278219) (lf 3359031)) (node (lf 32437539397651) (lf 33539064438813) (lf 57731273482279) (lf 3441003)) (node (lf 1876149) (lf 12175256454401242972170) (lf 1974479) (lf 102264782405656))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 7852499029) (lf 3227907)) (node (node (lf 12013723795) (lf 16107815024) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 120410617757850) (lf 3506497)) (node (lf 120409073868947) (lf 12953452704) (lf 62129454243913) (lf 3391859)) (node (lf 100617059360903) (lf 6241787981) (lf 13577380161132188794928) (lf 95667980976156))) (node (node (node (lf 1155085) (lf 12214599734) (lf 1155085) (lf 1155085)) (lf 106114751783057) (lf 1540282755446358086) (lf 3490067)) (node (node (lf 118207768879251) (lf 128657491050586) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023607) (lf 6510338139) (lf 3211601)) (node (lf 990879889489084556) (lf 12027664485213765386246) (lf 1925227) (lf 3416479)) (node (lf 11879653513) (lf 13893198023) (lf 134156727894226) (lf 1335326)))) (node (node (node (node (lf 1006706695) (lf 12215148598) (lf 1006706695) (lf 1006706695)) (lf 8633913991695816810658) (lf 50033618231379) (lf 66527500640313)) (node (node (lf 783705509597364358) (lf 12885450816) (lf 783705509597364358) (lf 783705509597364358)) (lf 63225610002451) (lf 103972048106303450790821912) (lf 3309863)) (node (node (lf 119307817394325) (lf 16644874360) (lf 119307817394325) (lf 119307817394325)) (lf 1414162721943142426) (lf 1089997568963535010) (lf 3309923)) (node (lf 1400995) (lf 14027399367) (lf 62129722466349) (lf 9664462864))) (node (node (node (lf 9740205152083120300038) (lf 15704809578) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 26941189349415) (lf 133605361344659) (lf 16376496348)) (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 8929061900174174208146) (lf 12765570287955625001034) (lf 3522871)) (node (lf 50029859659795) (lf 11658630518499183001628) (lf 1612345298024710182) (lf 3244397)) (node (lf 56628003282983) (lf 113813212455051) (lf 1925295) (lf 117657945423896))) (node (node (node (lf 5033287691) (lf 15369355310) (lf 5033287691) (lf 5033287691)) (lf 62125695688745) (lf 16443416787) (lf 3350935)) (node (node (lf 14161436819) (lf 14362083414) (lf 14161436819) (lf 14161436819)) (lf 170428060852262) (lf 53332555816989) (lf 3195205)) (node (lf 981886983751221386) (lf 811075) (lf 108807456308923179341512744) (lf 3539315)) (node (lf 1384489) (lf 14832738507) (lf 16175177905) (lf 10469531676))) (node (node (node (lf 95118293082253) (lf 128655075131446) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 118211661586583) (lf 3244315)) (node (node (lf 118209782145171) (lf 827488) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542169) (lf 6376087583) (lf 3359063)) (node (lf 157236471259162) (lf 127008023060679) (lf 58830516477995) (lf 3441023)) (node (lf 1400875) (lf 62128917192781) (lf 2007157) (lf 12885426206)))) (node (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 63228026216531) (lf 13872528070709319761976)) (node (node (lf 10035389090457605750792) (lf 12885688384) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 92487031319405306755432466) (lf 119311441666201) (lf 3408175)) (node (node (lf 972861642219094152) (lf 136354877866086) (lf 972861642219094152) (lf 972861642219094152)) (lf 12550815898) (lf 893029) (lf 3424615)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 15906726093) (lf 133050571571216))) (node (node (node (lf 92919001325703) (lf 16241680498) (lf 92919001325703) (lf 92919001325703)) (lf 1360113478899417126) (lf 1089990970954113170) (lf 8658034785)) (node (node (lf 5570256915) (lf 16643981379) (lf 5570256915) (lf 5570256915)) (lf 7852171315) (lf 121510733439179) (lf 3473723)) (node (lf 50031738707987) (lf 1441222253865304120) (lf 15638257831) (lf 3375473)) (node (lf 56628003266567) (lf 129207314768011) (lf 1080992568866095278) (lf 15369175064))) (node (node (node (lf 10403029131) (lf 133052584837166) (lf 10403029131) (lf 10403029131)) (lf 62126769446957) (lf 14564368533) (lf 3547567)) (node (node (lf 10182981059645553156114) (lf 128657222615126) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12282380438) (lf 14832853205) (lf 3342661)) (node (lf 121506840682651) (lf 1745097) (lf 136904835915945) (lf 3342709)) (node (lf 3288670217) (lf 15906513101) (lf 1990771) (lf 10469769244))) (node (node (node (lf 1171471) (lf 105565599039546) (lf 1171471) (lf 1171471)) (lf 132504104607889) (lf 118211594469526) (lf 3440927)) (node (node (lf 963870386017198226) (lf 16107044960) (lf 963870386017198226) (lf 963870386017198226)) (lf 66524816023577) (lf 12986944728738600517712) (lf 3391835)) (node (lf 88521223381137) (lf 127008023044231) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 32438747488267) (lf 62128917192721) (lf 13724918087123332661300) (lf 14630469662))))) (node (node (node (node (node (lf 1204359) (lf 15704342558) (lf 1204359) (lf 1204359)) (lf 90068884532266470469812234) (lf 132505178595473) (lf 16443662517)) (node (node (lf 25840603750407) (lf 12483035194) (lf 25840603750407) (lf 25840603750407)) (lf 1466419) (lf 53332287348761) (lf 3195173)) (node (node (lf 1261056277933662228) (lf 15704342629) (lf 1261056277933662228) (lf 1261056277933662228)) (lf 33539064487979) (lf 1859683) (lf 3375457)) (node (lf 105563922071704) (lf 5436416071) (lf 130307900137643) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 14630469667) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 102158438020455122562727954) (lf 136905574121688)) (node (node (lf 114910844559503) (lf 131954281152576) (lf 114910844559503) (lf 114910844559503)) (lf 102816619585683) (lf 977398781112287384) (lf 3162419)) (node (node (lf 17044376608779) (lf 136355548954736) (lf 17044376608779) (lf 17044376608779)) (lf 35738222026797) (lf 2007269) (lf 3342697)) (node (lf 1876137) (lf 1663051) (lf 8855504637150434525356) (lf 10939990040))) (node (node (node (lf 900803498022609030) (lf 105564793733166) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879702695) (lf 5704933397) (lf 3162371)) (node (node (lf 12013707411) (lf 1876174) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 120960977617050) (lf 3350935)) (node (lf 102814874558603) (lf 1581216) (lf 1044962122311188646) (lf 3506545)) (node (lf 96218610196615) (lf 6241755211) (lf 62129454063665) (lf 136349643374616))) (node (node (node (lf 13624369291) (lf 13825916982) (lf 13624369291) (lf 13624369291)) (lf 106114751783081) (lf 48934106587207) (lf 3326223)) (node (node (lf 954862087250813074) (lf 14630559834) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524279136309) (lf 14832803997) (lf 3195211)) (node (lf 720662262378037388) (lf 1630279) (lf 136904835670185) (lf 3539321)) (node (lf 11879653543) (lf 114912858300615) (lf 1666395090623021106) (lf 133051376877596)))) (node (node (node (node (lf 1335443) (lf 11677319203) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 1080978823360086160) (lf 2039929)) (node (node (lf 113809185431687) (lf 131953878499386) (lf 113809185431687) (lf 113809185431687)) (lf 63225475784723) (lf 66526963769417) (lf 3326245)) (node (node (lf 119307280507029) (lf 16241279077) (lf 119307280507029) (lf 119307280507029)) (lf 1414163272303001642) (lf 106994141370980030466244642) (lf 3514795)) (node (lf 417827) (lf 7047094345) (lf 1941613) (lf 13825605648))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 133605361377491) (lf 1999084)) (node (node (lf 7674638256168252850316) (lf 14362001475) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6863008549520194945170) (lf 51133398278171) (lf 3424567)) (node (lf 32437539397643) (lf 35738221977629) (lf 1612345848116297798) (lf 3457387)) (node (lf 1026919682631073954) (lf 12175328511995280900106) (lf 1974447) (lf 105563317338136))) (node (node (node (lf 5033271307) (lf 119858445107246) (lf 5033271307) (lf 5033271307)) (lf 35737416622125) (lf 6241820693) (lf 3260675)) (node (node (lf 14161207443) (lf 16242032754) (lf 14161207443) (lf 14161207443)) (lf 31339772796967) (lf 1810525) (lf 3522881)) (node (lf 120409073868939) (lf 581699) (lf 62129454243881) (lf 3424627)) (node (lf 127005875364007) (lf 7315529805) (lf 13577380161131920359472) (lf 100066027552796))) (node (node (node (lf 86321394720907) (lf 12214640694) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607919) (lf 119311441748167) (lf 3178773)) (node (node (lf 100615582834823) (lf 131956025983066) (lf 100615582834823) (lf 100615582834823)) (lf 31339772715033) (lf 6510338135) (lf 3162451)) (node (lf 990878240020267148) (lf 12027736542807803314182) (lf 59930565173323) (lf 3359103)) (node (lf 15637815465) (lf 13893197967) (lf 134156727894194) (lf 11677319198)))) (node (node (node (node (lf 4764803079) (lf 12482723875) (lf 4764803079) (lf 4764803079)) (lf 8633859947400709554314) (lf 63227757764691) (lf 13872528070710125199448)) (node (node (lf 927837190347636870) (lf 13825998912) (lf 927837190347636870) (lf 927837190347636870)) (lf 63225878437907) (lf 136903762043093) (lf 3162411)) (node (node (lf 119307280490633) (lf 128658296356966) (lf 119307280490633) (lf 119307280490633)) (lf 102816351084699) (lf 1089999767986790562) (lf 3342691)) (node (lf 1466531) (lf 14564270279) (lf 13429720636300764741676) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 16107044899) (lf 84122371432583) (lf 84122371432583)) (lf 26941189349391) (lf 981902380739747986) (lf 1056863)) (node (node (lf 1812111379) (lf 15704342595) (lf 1812111379) (lf 1812111379)) (lf 3825639475) (lf 12765570287955625000986) (lf 3178809)) (node (lf 32437673615371) (lf 1581121) (lf 15638257891) (lf 3309933)) (node (lf 56628540153895) (lf 129207314784459) (lf 1892559) (lf 119856968712216))) (node (node (node (lf 2885902347) (lf 126455514972206) (lf 2885902347) (lf 2885902347)) (lf 35737416622097) (lf 14295916693) (lf 3449251)) (node (node (lf 46731190509587) (lf 14362124374) (lf 46731190509587) (lf 46731190509587)) (lf 170427993702438) (lf 53332555767837) (lf 3227973)) (node (lf 1286173) (lf 630857) (lf 108807751456828358694338600) (lf 3178869)) (node (lf 3288670247) (lf 15906480331) (lf 16175145137) (lf 13825703964))) (node (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 106114751733905) (lf 118761685926086) (lf 3391773)) (node (node (lf 118209782145159) (lf 1876064) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023605) (lf 6376054815) (lf 3424599)) (node (lf 1288081172555055118) (lf 118210990497927) (lf 1630362445917470794) (lf 3473791)) (node (lf 32438747504683) (lf 53331750395921) (lf 66528306159701) (lf 548894)))) (node (node (node (node (lf 10134560903) (lf 1687587) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 50033618214931) (lf 136905641238745)) (node (node (lf 10035389090457605734408) (lf 12885729344) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 102816619602099) (lf 136903762043033) (lf 3440943)) (node (node (lf 972865490711134344) (lf 131957099724906) (lf 972865490711134344) (lf 972865490711134344)) (lf 12550750362) (lf 958565) (lf 3457383)) (node (lf 1384611) (lf 15638077641) (lf 15906726061) (lf 136349106503696))) (node (node (node (lf 110511187370119) (lf 16643981347) (lf 110511187370119) (lf 110511187370119)) (lf 1360113478899417102) (lf 1744981) (lf 8658034753)) (node (node (lf 5570453523) (lf 14362984534) (lf 5570453523) (lf 5570453523)) (lf 4094107701) (lf 121510733439131) (lf 3506491)) (node (lf 50031738707979) (lf 1441222253865304112) (lf 128108608413863) (lf 3408241)) (node (lf 56628540137479) (lf 1053955576194228362) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 11476770955) (lf 136351119769646) (lf 11476770955) (lf 11476770955)) (lf 35737416572945) (lf 16443482325) (lf 3383707)) (node (node (lf 86321931657363) (lf 131955757547606) (lf 86321931657363) (lf 86321931657363)) (lf 12282282134) (lf 121510733455517) (lf 3162439)) (node (lf 86322065875085) (lf 1876169) (lf 128108608430249) (lf 3252619)) (node (lf 7046832169) (lf 15906611405) (lf 63228563054643) (lf 10469810204))) (node (node (node (lf 17043571204103) (lf 12482797626) (lf 17043571204103) (lf 17043571204103)) (lf 8855301943827497320616) (lf 1777753) (lf 3473695)) (node (node (lf 963870386017198214) (lf 16241279072) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524279021593) (lf 12987084341976450695256) (lf 3490139)) (node (lf 106113677893785) (lf 963883583378350214) (lf 15906726115) (lf 85771570872336)) (node (lf 58827831894059) (lf 12396716465226405969936) (lf 16712114419) (lf 786462))))) (node (node (node (node (node (lf 1335431) (lf 16107044894) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 132505178579089) (lf 16712114389)) (node (node (lf 9961376916589078724614) (lf 12483076154) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 32439284441139) (lf 66526426882073) (lf 3227941)) (node (node (lf 1261056277933662216) (lf 15705350250) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 33539064487963) (lf 63229100089443) (lf 3440993)) (node (lf 105563922071696) (lf 7047028807) (lf 15772442795) (lf 102264245534736))) (node (node (node (lf 13355835527) (lf 14631067738) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 120410953392339) (lf 16712007896)) (node (node (lf 6493974569610265067656) (lf 133053792796736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213631667) (lf 1117012018828214424) (lf 3277107)) (node (node (lf 32437673631771) (lf 136355683172466) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026781) (lf 1892455) (lf 3359083)) (node (lf 1482925) (lf 58829979623499) (lf 1974507) (lf 95667712540696))) (node (node (node (lf 900812294115631238) (lf 11677491246) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745452199) (lf 6241853525) (lf 3187075)) (node (node (lf 14161191059) (lf 15436726374) (lf 14161191059) (lf 14161191059)) (lf 16443154581) (lf 120960977551514) (lf 3375425)) (node (lf 120407060603019) (lf 12953452704) (lf 1908841) (lf 3539313)) (node (lf 100616656707719) (lf 7315497035) (lf 13577380161132188991568) (lf 10469228572))) (node (node (node (lf 13624500363) (lf 117659958689846) (lf 13624500363) (lf 13624500363)) (lf 97318524493969) (lf 1540282755513507922) (lf 3490065)) (node (node (lf 954862087519248530) (lf 15369715802) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737953558569) (lf 14832738461) (lf 3244363)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 8855486620552901755048) (lf 3187075)) (node (lf 11342766217) (lf 14027448523) (lf 134706483716275) (lf 136349911810076)))) (node (node (node (node (lf 89070240874630) (lf 11678277678) (lf 89070240874630) (lf 89070240874630)) (lf 129205167055019) (lf 1080978823225868432) (lf 66528306077785)) (node (node (lf 113811198697611) (lf 133053390143546) (lf 113811198697611) (lf 113811198697611)) (lf 32439284424723) (lf 53332287234073) (lf 3162407)) (node (node (lf 119307817394327) (lf 16242221170) (lf 119307817394327) (lf 119307817394327)) (lf 1414163272303001626) (lf 133606435250403) (lf 3539297)) (node (lf 811043) (lf 5436416009) (lf 62129722712141) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 120410953375891) (lf 1999068)) (node (node (lf 7674638256168252850312) (lf 14630469699) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8929061901273753084066) (lf 51133398212635) (lf 3473719)) (node (lf 50031738724379) (lf 35738221912093) (lf 1612345848116297766) (lf 3506539)) (node (lf 1368103) (lf 120410416455883) (lf 1925351) (lf 10201096216))) (node (node (node (lf 1812062219) (lf 11677728814) (lf 1812062219) (lf 1812062219)) (lf 62125695688749) (lf 14564368595) (lf 3293443)) (node (node (lf 12013756563) (lf 16644685944) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828646) (lf 53332555817045) (lf 3547567)) (node (lf 837755303000948874) (lf 614467) (lf 66527500755017) (lf 3473779)) (node (lf 127005875298439) (lf 7315628109) (lf 16175177961) (lf 102265050841116))) (node (node (node (lf 112709673787531) (lf 15369420854) (lf 112709673787531) (lf 112709673787531)) (lf 106114751766673) (lf 119311441748119) (lf 3424537)) (node (node (lf 118207768879239) (lf 133055537627226) (lf 118207768879239) (lf 118207768879239)) (lf 66524279136297) (lf 6510338079) (lf 3293523)) (node (lf 990879889489035404) (lf 118211393167559) (lf 59930565173291) (lf 3383707)) (node (lf 15637749897) (lf 936862535504150670) (lf 134156727763122) (lf 12214255646)))) (node (node (node (node (lf 2617368583) (lf 12483584058) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 63228026200147) (lf 13872528070710125199416)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 92484965266054652776169490) (lf 119311441764505) (lf 3244331)) (node (node (lf 720660063086346376) (lf 131956831289446) (lf 720660063086346376) (lf 720660063086346376)) (lf 102816283967642) (lf 827491) (lf 3359079)) (node (lf 1859747) (lf 15638012103) (lf 13429734148748914294828) (lf 128652524994576))) (node (node (node (lf 92918464454791) (lf 16107462768) (lf 92918464454791) (lf 92918464454791)) (lf 26941189316623) (lf 1089988771796639890) (lf 25636634718)) (node (node (lf 5570207763) (lf 16107044931) (lf 5570207763) (lf 5570207763)) (lf 4094074931) (lf 12765570287955624935450) (lf 3211577)) (node (lf 50029859659787) (lf 35738222010417) (lf 128108608643271) (lf 3342701)) (node (lf 30239724199943) (lf 129207314800843) (lf 1892527) (lf 10201333784))) (node (node (node (lf 5033385995) (lf 128654538260526) (lf 5033385995) (lf 5033385995)) (lf 62126769446959) (lf 14832836821) (lf 3482023)) (node (node (lf 46731190542357) (lf 15369683030) (lf 46731190542357) (lf 46731190542357)) (lf 100617327796375) (lf 53332555702301) (lf 3260741)) (node (lf 51131384569883) (lf 11953940565911115726914) (lf 108807751488355205353373736) (lf 3277173)) (node (lf 3825541159) (lf 13758980237) (lf 132507057660081) (lf 117658213859356))) (node (node (node (lf 918828891648401546) (lf 133053121708086) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607913) (lf 118761685926038) (lf 3359007)) (node (node (lf 819738705199775878) (lf 15435874400) (lf 819738705199775878) (lf 819738705199775878)) (lf 35737953443865) (lf 53332555800657) (lf 3490135)) (node (lf 157236471259150) (lf 127008023109831) (lf 1630362445917470762) (lf 3506559)) (node (lf 58827026571307) (lf 62128917192777) (lf 66528306159669) (lf 1687582)))) (node (node (node (node (lf 11208302727) (lf 1687715) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 63227757748243) (lf 136905574121688)) (node (node (lf 79724190736521) (lf 15369502784) (lf 79724190736521) (lf 79724190736521)) (lf 133602945179827) (lf 136903762026649) (lf 3457327)) (node (node (lf 972865490711117960) (lf 133056611369066) (lf 972865490711117960) (lf 972865490711117960)) (lf 102816283967642) (lf 1876195) (lf 3539303)) (node (lf 1417379) (lf 15638143177) (lf 16175177933) (lf 85772107743256))) (node (node (node (lf 92919001391241) (lf 16644333688) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899384334) (lf 5973385299) (lf 8657969249)) (node (node (lf 10109185075051814354963) (lf 14631419994) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 7852204085) (lf 121510733373595) (lf 3522875)) (node (lf 85232590957988797898440714) (lf 1441222253865271344) (lf 15504007367) (lf 3441009)) (node (lf 88859811084653856798556166) (lf 1053962173263995018) (lf 62129722695761) (lf 128653061865496))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (lf 62126769446953) (lf 14832803989) (lf 3211529)) (node (node (lf 99516339658901) (lf 133055269191766) (lf 99516339658901) (lf 99516339658901)) (lf 100617260679318) (lf 14832853197) (lf 3211591)) (node (lf 121506572230805) (lf 1745101) (lf 136905372803273) (lf 3375481)) (node (lf 3825541129) (lf 14832738445) (lf 1666395641519816786) (lf 126454307012636))) (node (node (node (lf 25839664226311) (lf 13825949754) (lf 25839664226311) (lf 25839664226311)) (lf 8855234388183685070992) (lf 53332287348821) (lf 3490079)) (node (node (lf 963870385950048390) (lf 16643981408) (lf 963870385950048390) (lf 963870385950048390)) (lf 94300641405253634983526424) (lf 12987084341976450695248) (lf 3244381)) (node (lf 106113677893777) (lf 1035941177416278150) (lf 15906726091) (lf 9663922192)) (node (lf 58827026554891) (lf 114912858316945) (lf 136905641320661) (lf 827422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213a494c42d08e9 0x1652495c79304b2 0x984422492d8a36 0x95c3c4492f84b2) (w 0x14b2497c92f0f06 0x14ba498c34d06a6 0xd8a499c189031e 0x20411e49358736)) (q (w 0x19de3b78676926f 0x23fa49cc7630d39 0x1ef249dc8f70a92 0x24fe2a4893d8922) (w 0x1f024a0c76f0d8d 0x250e49288fb0922 0x13ac4a2c13902e5 0x251e478880b1122))) (q (q (w 0x1b324a4c0c90635 0x252e19f86cd8cb6 0x24f648d893d11ed 0x19fc19f86590d95) (w 0x253e090831a929b 0x1b244a8c7630ec1 0x1d843b1873e92a7 0x255609c88848e7f)) (q (w 0xd8a4abc39b094d 0x1dbc34c49598936 0x256e3b187068d33 0x257e280895d8ec2) (w 0x18524b0c4ef0a01 0x4e444449638a92 0x19dc382496591d2 0x18da4b4c17712cf)))) (q (q (q (w 0x1d7a4b5c65d0eda 0x1d8430c496d8ede 0x1dbc3b647618caa 0x25c631b870512df) (w 0xfec3ca49738a02 0xfec3bf4975922e 0x1c0c3454977900e 0x25e61ab819b0db2)) (q (w 0x14cc4bdc6570e39 0x25be4b7875e92fb 0x26064b1897f8c6e 0x130a4b6c96d0d55) (w 0x10b42614983876e 0x261e3b7873a930b 0x100c1b149898eda 0x196c340498b87fe))) (q (q (w 0x263e3ae8732931b 0x26460cd85950d0e 0xd5c2ca898f0da9 0x199e38686668b2b) (w 0xc724c7c1b90475 0x1cea4c9c12103e6 0xa9c18c49958d32 0x266612b833e932f)) (q (w 0x266e47684d30fc5 0x1de24cec7770c6d 0x1a044cfc6370cb6 0x1a7c3a1867c8d03) (w 0x268e19387e29343 0x14cc4d2c1af05bd 0x26a61fd8500934f 0x5d24d5c0ef08f1))))) (q (q (q (q (w 0x13bc3fd49ad8272 0x13cc3fe49af89d6 0x8f24d7c9af11c6 0x1fb43f889b183fa) (w 0x184e30985cc9367 0x1c1439d833f0a02 0xaac00749b58d8e 0x1d9c35249b7832a)) (q (w 0xa660cd82990d06 0x11e2352c2eb059d 0x1c5a4dcc3930736 0x26840ba4717930e) (w 0x26ee114862c930f 0x17ba4dec49d0c4d 0x208c00749bf8bfa 0x270e386870a9383))) (q (q (w 0x195435649c58d96 0x27264b384fe938f 0x1ae24e5c6590d79 0x272c37e49cd8ed6) (w 0x209e413800e9397 0x3a40dc81b001d 0x205c00749cf9056 0xd5c32986da902f)) (q (w 0x1dcc31b49d18d1a 0x267e4cf86b28ee7 0x274e26f83af098d 0xcf24acc49712b1) (w 0x195c34f49c5938a 0x148c292862c93ab 0x22542dc884493af 0x27663b786aa908b)))) (q (q (q (w 0x1b1a4edc96d05a5 0x277616989d993b2 0x277e28b851b0ae9 0x19fc16986590d61) (w 0x148c292862a93c3 0x27963b186f493c7 0x27a623489e78cf6 0x19ea379c76f0de5)) (q (w 0x204c00749eb938e 0x27b63a187749027 0x8fc34fc6370d3e 0x1a8e32d86a293df) (w 0x225c43382eb11c1 0x27ce26f836293e3 0x19fa4fac6f30e09 0x127431149f78cb2))) (q (q (w 0x226c17588fe93f3 0x1da434249fb90d6 0x1a8235bc19b0d6e 0x196633f823f0cb2) (w 0x208e46b88230359 0x1a324fec6d106ad 0x131a329c19b0ca6 0x17f4311468d8772)) (q (w 0x13d427687fc93ff 0xd0c11283189403 0xc6c03183189407 0x8fc34c8704940b) (w 0x28262178476940f 0x282e0c8819505bd 0x1bea506c5fd0bd9 0x17f430f4a0f8ed6)))))) (q (q (q (q (q (w 0x1ff431d880a9423 0x18e431f88fe9427 0x226c31d88a8942b 0x190c31e88fe942f) (w 0x19640b84a17942e 0x196649c86ac82e3 0x130a49cc9e902ed 0x106c4744a198772)) (q (w 0x25043b64a1b9232 0x1f7a3b6c637067a 0x14c24a0c889064e 0x25340bb4a1d8a92) (w 0x287e38b85cc929b 0x244417fc6b705fd 0x203e407800e9443 0x39a505ca0b001d))) (q (q (w 0x117e061845f02be 0x1fe240fc81f001d 0x288e50088d309de 0x289647b84ef1005) (w 0x2024513c5071009 0x28ae28388f89453 0x28b651484ef11fa 0x23d2517c2c301cd)) (q (w 0x1faa518c80109de 0x238a415c82b09de 0x17aa519c7db0252 0x5da51ac51f0a4a) (w 0x74251bc23f1342 0x49c3ef41d18322 0x1dda51cc8891006 0x19fe33f87778e1a)))) (q (q (q (w 0x249251dc68102ed 0x285650a88fb0c76 0x188251ec29d0631 0xb6a51fc5210a4a) (w 0x1d02520c0e9054a 0x120c42e47418cae 0xd7c2074a439096 0x1dbc3934a4586b6)) (q (w 0x291e12a833e8e4f 0x1d324cac9950b91 0x5240c14a498ec6 0x1d263b787489497) (w 0x131426583d30779 0x29361bc802e8edf 0x293e43481b911d1 0x1912528c6590481))) (q (q (w 0x43418a538ece 0x7dc0ff8a558336 0x29662fa861894af 0x1d2a52dc4910c31) (w 0x1d243af474b8ed6 0x297e0fe824094bb 0x191632386450001 0x191e169896d0c35)) (q (w 0x1ae44b6c76b0d35 0xba417587c48d73 0x22440fe885c94c3 0x29960dc824094c7) (w 0x296a32dc65b0d7d 0x6e429946bf85e2 0x65c28f851294b7 0x299e19088848a27))))) (q (q (q (q (w 0x1732534c2eb067d 0x18d4535c3fb04b2 0x29be2a4861a94db 0x29c646084ef0fed) (w 0x18aa539c9af076e 0x17cc3174a758be6 0x1e8427787b694ef 0x29ee17587f294f3)) (q (w 0x29f643584ef0fdd 0x130c4f9c4db13e5 0x24ac4ca823c94ff 0x132a4cac635109e) (w 0x3a540c14b085e 0x1164305482b9056 0x27664ec82d09507 0x29d2542c2c50c5d))) (q (q (w 0x1fb2543c5df0b1a 0x29da544c84f09de 0x52c2624a8b899a 0x2a3e1b789f2951b) (w 0x13bc4024a918986 0x1d0c3964a9391f2 0x1d0e148830e8e5b 0x18b254ac76b0e51)) (q (w 0x10da54bc58d0be6 0x175c2d24a9988a6 0x2a76283857a9537 0x1caa54fc58d0c61) (w 0x177c2bd874d0ec6 0x2a8632d830c8e9b 0x1ca2551c74114d9 0x1ca62bd823d12da)))) (q (q (q (w 0x1bb24b6c45d0c61 0x1d9c37146ed8ece 0x2a96303862e8dc7 0x1e62553c24b0b95) (w 0x95c554c85904aa 0x24bc5544aab8462 0x29be31a8a6e9553 0x11e2556c2f11151)) (q (w 0x10b42654aaf86de 0x1c6e3b1871a9563 0x2ace014802d08f5 0x11dc55ac45706c5) (w 0xfba4dcc3d91372 0x11da55bc025005a 0x15bc2e44ab98192 0xd8a2b7c23b0a5e))) (q (q (w 0x218255dc4590742 0x11ea55ec2f105ba 0x196411d4abf86f2 0x2b0614282de8cb3) (w 0xa02561c45106c5 0xc82140c2830342 0x141c4514283850a 0x2a1c2ba4ac59142)) (q (w 0x1a7438e856e958f 0x197432a86570e76 0xb4c35586ad0d5e 0x6e431a82f10a92) (w 0x275411e456f84b2 0x195e06782da8cab 0x1b4232ec7a5001d 0x1aae1ab800114a6))))))) (q (q (q (q (q (q (w 0x1ab62db85b30a21 0x1b46143828f14a9 0x15240dc8a1f0a5d 0x67400747a58c6a) (w 0x287e28285ec833b 0x2122529c2a705bd 0x2aa42d5878d04aa 0x196632c82d49553)) (q (w 0xdf2288c51f0a21 0x271427e437d872a 0x1d163868744938b 0x26aa564c2a70635) (w 0x11742f549ab92b2 0x2b3621584c51597 0x2b3e23d839508ed 0x2b4642080810f09))) (q (q (w 0x2b4e1ec83df0155 0x2b560b9896709f9 0xf4c2624ad7899a 0x13d40b94ad98996) (w 0x2b7615385f095b7 0x186256fc76b0cf1 0x13f24b7c63712de 0x283c3b84ae192e2)) (q (w 0x130c03283bc95c7 0x27ac0bb4ae5898a 0x17a43054ae785a2 0xc2c2f24ae9858a) (w 0xe640244aeb8af6 0x5f41a24aed8042 0x1bee56f86fa95df 0x104e20e84130d55)))) (q (q (q (w 0x140220ec2c50631 0x49c0b94adf92ce 0x12444af861a95e3 0xa244bc495f8a92) (w 0x19fc0ba4af3882a 0x1b14374467f8c6e 0xeb600083ad0ca2 0x171a385c7450e15)) (q (w 0x27423a2c54b07ee 0xb424e8c19b0892 0x1a040b9499f933e 0x2bde4f582d095eb) (w 0x1bd637a895b09f9 0x256e23389e702ed 0x5ca57cc47d12e5 0x27a40b94adf95be))) (q (q (w 0x2bee0f281d093d3 0x1bda57ec07b1475 0x11a43bbc6370eee 0x2c06340894495ff) (w 0x18ba3b8c7710c6d 0x1b6c1ab4b03899a 0x18dc4f6871c8db7 0x1c7642c85490a5a)) (q (w 0x1de237bc70d0ded 0x18dc18989ed8cb6 0x1ace36786b2960b 0x11da583c2f1133d) (w 0x2aa584c4750056 0x9dc1a14037806e 0x2c241bf84749617 0x2c3e4b38174961b))))) (q (q (q (q (w 0xb6416d802903a1 0x2c4e09c8b049623 0x1d624c4c9890c6d 0xd5c2fc86d90e06) (w 0x2c5e2a4852c962b 0x1c1e38389e508cd 0x2c66300829f0bd9 0xd5a58dc4510c5d)) (q (w 0x114c58d46d58daa 0x2c7e2fe85ea963b 0xc4a590c5fd0c55 0x11f45704b238272) (w 0x159a593c4cd164b 0x17f43164b2983d2 0x1b6636c83569657 0x1652596c5b11091))) (q (q (w 0x3ac3d345958442 0x2cbe23e849108ee 0x1bf2598c49f0c45 0x53426546fd8e1a) (w 0x27b64f686369667 0x215259ac98110b1 0x2cd442a471d8e3a 0x27b64f6830e966b)) (q (w 0x13fa59bc4cd15c1 0x2cee2668b3992e2 0x2b8e31b8ae30969 0xcfa59ec37708e9) (w 0xa416c4b3f85d2 0x3145174b4185b6 0x14460cb8510945f 0x182a159c1950565)))) (q (q (q (w 0x65c28a460b8a4a 0xac60ca82b08a2b 0x852109c1930425 0x65415742158326) (w 0xab60ca82ac855f 0x159a2d2c5230b49 0x14842b445678a42 0x2aee2928aba8ad3)) (q (w 0x1ab2541c5251505 0x149457446ad832e 0x80e0c582028a4b 0x154a4b1c63912c5) (w 0x14742fc45538a32 0x258632189608bf3 0x8121d5c34f0755 0x14642aa42058316))) (q (q (w 0x155e28c85568aab 0xa6a2fdc51d0bf5 0x63414b429b831a 0x165e28d8596852f) (w 0x108a212c3510849 0x6240e0442386a2 0x6fe0c481be8383 0xdaa1b6c34d06d9)) (q (w 0x63c285436b869a 0x14260c785088a17 0x5da286c18f0a19 0x18ec35f4ae989de) (w 0x2a6e2918a9a8d7f 0x2aa24a2c4f31289 0x18fc4d44aa9866a 0xa660c682989353)))))) (q (q (q (q (q (w 0x2af2510c83d1441 0xd3c1d64abd85f6 0x295e0c58a56875b 0x104a4e2c6431389) (w 0x13bc56f441386a2 0x257e31d895e95bf 0x2bca4dac63d1369 0x193c0004af386a2)) (q (w 0x194632880008c9f 0x2324c6490001 0x1934000464b8c96 0x2fe33580be8003) (w 0x66a326c6830335 0x1a1c0cd466b8d0a 0x1a16344819a8d07 0xd5a0cdc68b0335))) (q (q (w 0x1b5c1ab46878da6 0x1a263bc863686af 0x19d231bc7750c6d 0x1d8c33746758ed6) (w 0x19c638686708cdf 0x19a205fc70d017d 0x1d9c38846698d9e 0x1b3e3b386dc8d17)) (q (w 0x1a52347c7670d1d 0x1da437246958ece 0x19263b486488da7 0x1a1a335c7690cd5) (w 0x1d7432546878ed2 0x1a0e3ae86828c97 0x236ac75d0da9 0x1ce434240018e72)))) (q (q (q (w 0xd5e39c83568d0b 0x1bba331c7030cc5 0x1c0c32746d78e06 0x1b6638186d88c9f) (w 0x1942332c6c50cc9 0x64400746518d8a 0x65e0cb800e8323 0x3a0c9c193001d)) (q (w 0x67c0074195832a 0x1b163f5800e833f 0x3a36ec82f001d 0x20dc00746e59076) (w 0x1c0e41f800e8ddf 0x3a386c833001d 0x1c0d6400f8f02 0x2e00581ac800f))) (q (q (w 0x142a006c00d0359 0xd4c28441ad86a6 0x142e1a9850c8a13 0x14220d6c5170359) (w 0x145c28545098a2e 0x143628f85148a17 0x149228ac51f0d59 0xf6c54d452588a6)) (q (w 0x1c4627a8afe8d5b 0x65239cc18d15e5 0xcea3aec00b000e 0x15444bc4763864e) (w 0x18c10a47678a9e 0x1dae06682da8ed3 0x1b1a3bac0d10635 0x193c354477992d6))))) (q (q (q (q (w 0x1e0635982d08d53 0x17c23f5c4511595 0x172a417c5ed08a6 0x33421a48338e82) (w 0x20ee0698434906f 0x20fe0d686510e29 0xcfa54dc1dd0ca5 0x254c30d4acb8ef2)) (q (w 0x19443784953867e 0x287e1428a1e95e7 0xb62049c05f0125 0x10442624aff83ca) (w 0x2d162338b438242 0x11ea5a3c68115b5 0x1de419d4b4986f6 0x2a9e2c68aa69697))) (q (q (w 0x1fb25a6c4530c5d 0x17cc2ef4b4f82e6 0x2d4e243895a96a3 0x2d5633587210aa5) (w 0x11dc58480c9101d 0x324032880e96af 0x11dc58484c3098a 0x1944370836c96b3)) (q (w 0x2d7609084c696b7 0x11da5afc12115b5 0x34c3b54b618822 0x2d8e142831a8ed7) (w 0x3925b2c24b068d 0x2d9e0b7816b0186 0x18c2013c02708f5 0x2dae2cf8b69899a)))) (q (q (q (w 0x18ba5b6c59f0c61 0x7842a94b6f8c06 0x139427383628aa7 0x1f2c5b9c63116e3) (w 0x1cda3e5c8530252 0x2b844274b758ca6 0x10e25bcc47d16ef 0x2dee23c8475019a)) (q (w 0x2df630d82bf0bf1 0x2dfe30184290bd5 0x25ba5becb7d0c29 0x9ec1a54b8194ee) (w 0x2e0e30285ec8697 0xbe40cd4b85853e 0x2e261ea83bc970f 0x154e30a85530c31))) (q (q (w 0x1bfe36a86ff09b1 0x17842ef80bd0845 0x2e362cc86309717 0x171c2e683cf0b29) (w 0xf142ba45958a92 0x10b45ac43c5879e 0x2e3e329872496b3 0x2bca5c8c37308e9)) (q (w 0x177c2f08b8b017a 0x14cc025860f037a 0xd9440788410a5a 0x11dc23a8b0901e2) (w 0x11f44068847165e 0x12443d384890906 0x2cbe517811a95e7 0x2e2e31785e90635)))))))) (q (q (q (q (q (q (q (w 0x18aa383c70709f9 0x52418d4b938b1a 0x2e5e19389c4972b 0x11e25ccc5e70c59) (w 0x27240b9437b86f6 0x2e6e14282d09393 0x2e7630282a30bd9 0xc725cfc0650641)) (q (w 0x2e8e1088ba1828a 0x2e9607780eb101d 0x2e9e26380d1086d 0x1dd25d4c5c10c2d) (w 0x8943b44bab81a6 0x82c18e4bad8636 0xef61de84c6975f 0x2b9421b800901a2))) (q (q (w 0x2ece15382d89763 0xd8a5dac6530eb5 0x80a5dbc4e109ba 0x18aa101c6830d2e) (w 0xe9456346978b3e 0x2b1e26284c70822 0x2ee624c849506c5 0xd8a1bdc0f506f5)) (q (w 0x24d25ddc4a1093e 0x130a5dec45707b2 0x16743184ba7974e 0x11e429e82dc977f) (w 0x131229ec0f10c4e 0x2a7c2e34bc18286 0x2f1630486209787 0x18c25e3c6090c5d)))) (q (q (q (w 0x33c1584bc98b36 0x144a5e5c319063a 0x29242ef45138b5e 0x151c2984bcd8ee6) (w 0x2f462ad8626979f 0x12d25e9c03f0239 0x16345b449cb9396 0x17c25eac57516d3)) (q (w 0x9cc2ec4bd78866 0x2f6e2c6862c97b3 0x2f761ee83d50985 0x2ee45ee84df1641) (w 0xf641b14bdf885a 0x2f8e2d0862c97c3 0x2c825f2c5990c59 0x10ac4f983630b3e))) (q (q (w 0x17ac41d85ec97cf 0x2fa61538b109077 0x1fb25f5c00301ed 0x7b42b34bed8272) (w 0x2fc61d78ba697df 0x2fce1b285070a59 0x189a5fac6070c45 0x2fe62968bf78a8e)) (q (w 0x141c5fa8b7b06ca 0x16c42da885710aa 0x12a442487730e36 0x114c1b14bfb90b6) (w 0x2fee5bc8bfa97fb 0x203e046808b101d 0x19142a383690a59 0x17942f980b90c3e))))) (q (q (q (q (w 0x17ea5ffc5070bbe 0x30062ef85e50576 0x21541d38bff13f9 0x15c2d885b510ae) (w 0x1c6c52484b3096a 0x1dcc240847f0dfa 0x211c4288ae1133a 0x216c20d8849101a)) (q (w 0x2ffe2ce862c874f 0x2de45fd83a71095 0x2a941b143a7909e 0x2fee1af8bf0954b) (w 0x2b82601c5b51091 0x1b7c2ef86870892 0x6c23a836b0822 0x2144296852f06ca))) (q (q (w 0x292438d884b108e 0x2a4423a4c058ee6 0x17cc1d285df0822 0x151c2df861f0aea) (w 0x21641f983f7180a 0x292454a84ff0b56 0x25ac3b987710e0a 0x212c2d888570a0e)) (q (w 0x216c426884910a6 0x1ec51d87ec9523 0x30161b2884907de 0xb6442081b50e71) (w 0x17cc2ef85e1050a 0x15d42c7859117b6 0xd9c0d78c05074a 0x21442a3852d0a5e)))) (q (q (q (w 0x1dcc524871b0a0e 0x189c42d8771152a 0x16c442b85ab10b2 0x1ce642488551522) (w 0x1c1439c83f109fd 0x213c1d38c0312d6 0x32c18d43a796f2 0x2a4638585ca8e73)) (q (w 0x2dea5bccbb7098d 0x18ca602c35b06de 0xf942614c078a4a 0x25764ae84fc9813) (w 0xd945bd8b1d08e9 0x216c42a85070e3a 0x212457085ab08fa 0xfcc343471d90ba))) (q (q (w 0x16ac1b588590dbe 0x14b4297801b09fe 0x2bcc20885df0c1e 0x12a4570848d0912) (w 0x212442388510e3a 0x1c6c4b587050a0e 0x217442a87731492 0x15da307c46310b6)) (q (w 0x66c2c885c90432 0x186c29786d903ae 0xfdc1f985f50bee 0x214442c8b350a92) (w 0x1cec283880d108e 0x1dcc38d896b0ebe 0x1c7642a8771152a 0x183c52184f90b56)))))) (q (q (q (q (q (w 0x21744b587051092 0x1b7a27cc85b10ae 0x300c27c460f8d0e 0xe9e1d3884f165a) (w 0x194a27cc35b09d1 0x14ba406c25b04be 0xd120dac551036a 0xf4c55a4af382fe)) (q (w 0x303606784c49817 0x303e21880f308ed 0x11f41d389ff10b9 0x6f40444c1196ee) (w 0x2104025853102ee 0x3c45d283650fda 0x2e2a5d2c47708ea 0x1fb442187cb07ba))) (q (q (w 0xfbc1b7836317da 0x12cc4078121074a 0x2e942088431096a 0xfcc3c186db0cca) (w 0x214c59c83f107f6 0x2dfc2a4884710a2 0x122442a8b2d0a22 0x1bf44fb8859091a)) (q (w 0x1e9c3b9871b133a 0x11f43068a430922 0x2d62332cc031092 0x1e0e4298929151e) (w 0x290c3c186651099 0x2ddc23e8c110c1a 0xe9e1d3884f1092 0x19961ac835f0945)))) (q (q (q (w 0xe9e42485ab074d 0x186a3c1c3d31585 0x1a9c14b47a792fe 0x1a9e14285e4852f) (w 0x2f023e5c6d90eb1 0x113c21c47ed8866 0x210e1ea8630901f 0x21345a784af17a9)) (q (w 0x27dc54a88570a0e 0x16d442a899d0ee2 0xe9c42d8849165a 0x214e2f985e2909b) (w 0x25fe4b5873b1785 0x2b0e1d28a9f0ae9 0x141c26684110986 0x2d3e3e58c00965b))) (q (q (w 0xfdc59685df0896 0x1d2c28083c50e3a 0x25ac3b88705152a 0x16ac42b88590a0e) (w 0x213c42388510b62 0x2154424884d074e 0x2d5a38ec85b1806 0xf6c1b14b2d9432)) (q (w 0x30042328bf896af 0x120c24086d90eb2 0x211c428884b1486 0x215442d850708fa) (w 0x104453b85de90a3 0xf145638851165a 0x1dcc54a874b0e36 0x16c442b85070ee2))))) (q (q (q (q (w 0x215438e847d088e 0x212442d884d1806 0x1c761d384cd109e 0x2172426c21b0ca5) (w 0x21462f985fd166a 0x133442c854912fd 0xe9c427885509ee 0xe9e58183a690ab)) (q (w 0x17f4428885510b9 0xd7c2d2471d8e3a 0x16ac38e83a690a3 0xcfa1d3c8490b6a) (w 0x1b1c280861b0b8a 0x1dcc4b589c312a2 0x1c2c2e645c5933a 0x18ba385c3fb1352))) (q (q (w 0x106c233471d8bfa 0x215e4db831a90ab 0x11d24adc41b12b5 0xb624bfc42d06de) (w 0x18243114a43850a 0x2cd622c8620965b 0x187a5acc6090c59 0x18c25bbc62b177a)) (q (w 0x196c1884b8b977a 0x18fc2d58858974b 0xe9e4278849074e 0x18b2427c0d3086d) (w 0x92c1a14859845a 0xfec54889a89783 0x2f0e4fd86169523 0x2f5601480cd0321)))) (q (q (q (w 0x8125f6c37908f1 0xc72102c64d0d2a 0xbec43c4695841a 0xbe415e819a97f3) (w 0x18c0c94c038446 0xa6605c82989823 0x304e09881350ca1 0x305612682510c99)) (q (w 0x305e09981370c9d 0xcea5cbc4d3172d 0x66a60cc32305e6 0x194a60dc24d04a2) (w 0x52418e4c1d85f2 0x116422785ea983f 0x308e22784349843 0x130a1d6c0530759))) (q (q (w 0x20da612c4c701a2 0xa8c18c4837889e 0x1f2e3e58b7c984f 0xd1a5bec2750691) (w 0xaac18d4c2984de 0x30b60a081689857 0x2bb2617c6431339 0x2bb605480ad03d6)) (q (w 0x254e12b854912a5 0x30c60b580c302dd 0x204a619c95112c5 0x2f5a61ac08d0116) (w 0xc6261bc813136e 0x13f261cc31d019e 0x13cc0ba4c3b8e0a 0x17c4154c3d8252))))))) (q (q (q (q (q (q (w 0x31062d58806987f 0x15d4395895114de 0x11f428386310b1a 0x29cc54984bf074a) (w 0x29e45dc880b05e2 0x26bc53883af12b2 0x310e2778a311446 0x17cc35f87810ec9)) (q (w 0x20242f885eb050a 0x29cc29385111886 0x2ee440582f10982 0x29c41d7895914f2) (w 0x13bc5188a23135e 0x310e2da88028f03 0x1e062778a710f02 0x11e2622cac114f9))) (q (q (w 0x28c451183791716 0x29d42ef4b8b94e2 0xf6c5c54a758ea6 0x29d433480989717) (w 0x1ae1fd83e300d6 0x311204cc2df14f9 0x1d2411f85e50372 0x19a63a3873b0d46)) (q (w 0x172c2c689f300d5 0x1dfc1fd82590cd2 0xfbc55b807b011a 0x28c431a83591716) (w 0x202420883790ffa 0x16e454485ab100e 0x2afc21685b1145a 0x16d45128a23135e)))) (q (q (q (w 0x19a4536406b94e2 0x1ec046877f04b2 0x255c2a483ef156e 0x1ac5dc89591016) (w 0x201c5128a89145a 0x16ac2da85b90b62 0xde423c87fd1462 0x10b440484270822)) (q (w 0x288c4d78a71157e 0x11ec4dc8c0880d7 0xd8c2138a7e8cd3 0x26e65188a23135e) (w 0x1e0441580f514f9 0x11d45de84c50192 0x19a44dc83b907ca 0xd8c21387fd14e2))) (q (q (w 0x100c4d78a231462 0x20aa1f2ca7107fe 0x8c1f746698192 0x29fa4dcc379157e) (w 0x132a53ac9af1462 0x11ec1f7808b0cd2 0x288c4dc8a7506de 0x19a61f289af14e2)) (q (w 0x1cac3178a4916a1 0x29d62c681fd0aee 0x12f40a683e30fe2 0x1bc4e98b8b8822) (w 0xd8c5448a93145a 0xfbc1b785b90b62 0x16d45128a310116 0x202421383e514e2))))) (q (q (q (q (w 0x288c4d78669085a 0xde404683ee9813 0x26bc2178668988b 0x302441546699446) (w 0x29c45118c450cd2 0x27cc262466987ca 0x311e2d58a709813 0x2a240dc89db14dd)) (q (w 0x29c42da85b9144a 0x311c40389db85e2 0x11d45dc880b08fa 0x29c433483af1446) (w 0x20aa537ca31135e 0x312651180f301ea 0x29e46248a6f14f9 0xee423a847b0936))) (q (q (w 0x29c41b789af0cd2 0x1d2c5634a6f9446 0x2ee44054c4b952a 0x31362a385490746) (w 0x2934627cc4914f9 0x313429781af0372 0x2a245168c4b0e32 0xe42da85b9144a)) (q (w 0x12ec4158809011a 0x29bc21784c1085a 0xf945118a3106de 0x29c44d783b9075e) (w 0x201c3348a731526 0x1e046274039988e 0xee4511847508f6 0x29f21f2ca71135e)))) (q (q (q (w 0x33c23b878105b6 0xf941bc882b0192 0x27cc21383e5898a 0x288c518803906c6) (w 0x19a41dc83af0ffa 0x14ba01cca71135e 0x1cae39586698e36 0x2ef41f789b90125)) (q (w 0x11d42dc84c30996 0x1e062c685768127 0x29c2537c5f30c49 0xb141584c4f8b62) (w 0xaec0f189d098a3 0x140c536858f0b22 0x15dc2ef85e50136 0x1d2c33389c30e76))) (q (q (w 0x1a6c3508699152a 0x1fd43f486351366 0x7f412c83fb0ffe 0xa5405f409b8fe2) (w 0x192c36a80d50256 0x1d343a883ab0dce 0x202c5bb85f30bbe 0x29b42e585490b1e)) (q (w 0x1ffc3fa87e90c6a 0x3560fe825907f6 0xaec0f1c6830dcd 0x6cc2c785910756) (w 0x15dc2bd85df0bca 0x1a8c39387490476 0x352393c7470e76 0x1fc1f78727073a)))))) (q (q (q (q (q (w 0x1fc40fe809b00f6 0xe0c12c87ff0fd2 0x26e5dc862680ff 0x3562a385491016) (w 0x1d240f982830bc9 0x354536873b0e4e 0x96440487ff0fd2 0x163439385ca81ab)) (q (w 0x1fc403f81fd0e4f 0x137c27187c701aa 0x18d426684bd13e6 0x10443ff87e90952) (w 0x9641fd842d1012 0x7f4393863080ff 0x1fc263814d0fe2 0x1fa425486350096))) (q (q (w 0x10b440484110ffe 0x14ba03fc25907f6 0x189c2a38a6d0e2e 0x29f40dc856f1016) (w 0x3bc07a846f14f2 0x2a2403f882b00d6 0x28c42d585b9100e 0xe43bf87fd14e2)) (q (w 0x10b4516842f1526 0x1ae6278a23135e 0x2e2c03fc3db0c61 0x202454984c700b6) (w 0x20ac627842d145a 0xd8c4f9842f06f2 0x109c538806b06de 0x1ae51889af1446)))) (q (q (q (w 0x1ac06ac5b91511 0x16e4538406b94e2 0x1c5e54f85ca8adf 0x310431a83fb04b2) (w 0x15bc5448c4b0e7a 0x28b403584c10976 0x29c4511842d1012 0x26bc01c877f0ffa)) (q (w 0x130a035cc4f1526 0x29c45118a1907ca 0xf9603589af0ffa 0x140c6268aa30e11) (w 0x11d423e8bbd0742 0x13344f984df06de 0x311c40383fb07ca 0x29c45118a310c6a))) (q (q (w 0xe43bf87fd135e 0x310c53880d500d6 0x2f5423c403994e2 0xfac53f406b88ea) (w 0x288c518847b06de 0x29e206aca71135e 0x25641f2c8ff13b6 0x11d453e847d1772)) (q (w 0x132c1dc83eb1892 0x26bc5118a3115b2 0x13bc53885ab11f6 0x20aa1f5c0d50072) (w 0xfbc4dc85038116 0x28c42388bbd0126 0x3540648a711446 0x24e1f589af097e))))) (q (q (q (q (w 0x28c40498a8f08e9 0x24e53889af1446 0x3bc23e8bb907c9 0x20ac1d78a7d1612) (w 0x24c50c84c31892 0x23ec06a83eb0192 0x29c45118a310b56 0x24e01c84ef135e)) (q (w 0x29dc4b18a5d0bbd 0x13bc47e841111fe 0x16c4516847d0072 0x288c4d78093085a) (w 0x35653885b5144a 0x192c06b828d017d 0x1b9c3ed86d50d06 0x7dc44283ab0292))) (q (q (w 0x15d42bb81fd03fe 0x20a447988b10952 0xe427788fd0822 0x2a4c2dc8a890242) (w 0x24c21685b1145a 0x16d45128a23135e 0x1d3c396875114e2 0x28942a6854b153e)) (q (w 0x29f205fca710b6a 0x14bc0d781b905ba 0x177c3a7897b017e 0x23f4208862f0be6) (w 0x28b42dc8a8908de 0x26bc049842d0b62 0x4453885b5144a 0x13bc5188bb90782)))) (q (q (q (w 0x35424e8a790072 0x6e404c40bf9446 0x2a242da8a25035e 0xd8a04cca710b72) (w 0x17c1f7839b00fe 0x29c451880bf1056 0x288c2368427085e 0x1fe4d780930982)) (q (w 0x131a05fc6a30479 0x29c206ac9af14e6 0xfb426340d78b6a 0xf9603f89af14e2) (w 0xbc2ba81af0e55 0x20ac1d0893b153e 0xebc1dc83631772 0x28b41f284c7074a))) (q (q (w 0x35454980d7144a 0x13bc5388a3100fe 0x109c216842f0072 0x288c237846d135e) (w 0x311c47d407f8126 0x1fe01c84ef00fe 0x1d2c2bb8a970bbd 0x7f411e869b152a)) (q (w 0x24c21688fd0822 0xe42778a23135e 0x1e9431388fe81ab 0x22140a68c4914fa) (w 0x1e4c495808101aa 0x26bc1f8839d0806 0x11e4544803909de 0x35e5118a7106de))))))))) (q (q (q (q (q (q (q (q (w 0xf961f78023187d 0x29c41b7847901ae 0x288c4d78093085e 0x29c423983e481af) (w 0x288c4d78093085e 0xf8c53a888487cb 0xde4415805b029a 0x10bc20883e508f2)) (q (w 0x35c1b18a8911fa 0x16c4549842d145a 0x16ac47d85b5144a 0x1fc53885b9098e) (w 0x26bc5118093084e 0xf9601c84ef1462 0x312453e81b902e1 0x20406a8885029a))) (q (q (w 0xffc23c87931256 0x35c1b183e507d2 0x2a245498121145a 0x16c426388fb144a) (w 0x28c42d585b50b72 0x10b401c84ef14e2 0x26bc5118093084e 0xf9c53840d580fe)) (q (w 0x312c38c40d781aa 0x2a2451681b90a5e 0x16d42dc8547144a 0x7453e80d70746) (w 0x20ac1b784791892 0xee42608a9306c6 0x1fc06a8a73075e 0x109c2178a711462)))) (q (q (q (w 0x26bc049842d11fa 0x1fe01c84ef1446 0x3560fe831d1109 0x13bc53885b91512) (w 0x24c03f84bd0072 0x187a06bc1f3135e 0x17cc2a3893b1772 0x1d2c38d85df0a5e)) (q (w 0x1ec532869b0d3a 0x274c4f9836f07de 0x10b447e84111462 0x13bc2d588fb097a) (w 0x16e454481b90072 0x12ec53885b5144a 0x288c4d7809300fe 0x16c447c417181ae))) (q (q (w 0xe42778a7102e2 0x151c04d893a82e3 0x26bc04984bd13a6 0x288c538807f1462) (w 0x26e01c84ef11f6 0x7cc0fe828514cd 0x1d2c12083e58bca 0x14bc38f87190d46)) (q (w 0x1fc25e88fd0822 0x13bc6278a2d1526 0x26bc049842d0072 0x22121f4ca251446) (w 0x22c190892b1362 0xa1404c8c4900c2 0x1c64351874b0bca 0x12f447e84110e3e))))) (q (q (q (q (w 0x313c5168a9300fe 0x288c4d78093085a 0x16ac47d807b144a 0x16e4544803909de) (w 0x7cc06a409994e2 0x24c6278a93097a 0xe4277807f135e 0x29c4046850281ab)) (q (w 0x288c4d78093085e 0x13406c815887d7 0x1a1c329867500ae 0xf1c2c8869b0756) (w 0x24ac4ca823d0e52 0x1b8436980d507d6 0x264296836b0dbe 0x26c1f481b30376))) (q (q (w 0x16e403d88fb1512 0xdbc3ed83ef0b56 0x28c44f984e30706 0x23cc45884a91402) (w 0x29f454984cd1052 0x13bc6278a2d02e2 0x16d4512842d0072 0x24c03f84bb14e2)) (q (w 0x8f2026ca23135e 0x177c3a986a301ae 0x173449d861f0be6 0xfc447e84110c6a) (w 0x23ec495839d177a 0x1e4c54480810802 0x16c45168a930806 0xd8c2da8a25085a)))) (q (q (q (w 0x109c03f804d07b2 0x13bc51889af0126 0x2665388a230072 0x1a8c3a483e50479) (w 0x28b404c87470e76 0x16d42d88a251526 0x1044544892b0102 0x23ec25e842d11fa)) (q (w 0xd8c20187930802 0x24c213807f07b2 0x13451889af1446 0x16e401c84ef14e2) (w 0xe54604403994e2 0xcfa026c47b08ee 0x32c0ca407f93ba 0x131c2288be08127))) (q (q (w 0xb1415640998996 0xdfa04dc5f10bd6 0x35623d8477072a 0x10b42f840d7885e) (w 0x17ac16285f081b3 0x86c52a4159885a 0x56415685f082e3 0xba403f43e5885a)) (q (w 0xfa60fe823a80ff 0x23e21f5c6b90621 0x113c23c43ed83fa 0x2212200c379157e) (w 0x138c3ed43ed87da 0x140e4e382d488db 0xb6a1b9c37306c5 0xb740e881a30566)))))) (q (q (q (q (q (w 0x18d64b188fe8adf 0x19d60dd81b314a9 0x18bc31683dd09d1 0xb540f982828d07) (w 0x28fc48942838476 0xd34307836a8d3b 0x1ae63a585e28c1f 0xb3a369c6a30475)) (q (w 0x95c59f46e18522 0xd4c28b8a548dcf 0x1c7e13883428e33 0x1a2393ca850565) (w 0x11da034c229045e 0x138c2634729894e 0x10dc22884c68e57 0x2a7c2bc473d9666))) (q (q (w 0x18b411685a48e93 0x6bc521474d8686 0x1a8c32d823b061a 0x1d4e22884368ea3) (w 0x30223d2c1b911ed 0x20ae1ad84db169a 0x23ba4cac1af1581 0x141c2f049af8a0e)) (q (w 0x26e62cd862c9367 0x26e41b1839f0c41 0x2caa4dccc210bfa 0x17f431189b90a46) (w 0x1fdc040878c9373 0x1e963d2886a93a3 0x21fc3fb81270fa9 0x201c09387e293b7)))) (q (q (q (w 0x49c3ed49dd911a 0x172412b88949403 0x289655086889447 0x243c00580070dc9) (w 0x9941318006945b 0x994131875c9463 0x2956400800a9487 0x1b1252ec801000d)) (q (w 0x10e252aca5d14aa 0x295252ec4bd08a2 0x182a52ac801001a 0x18c4532c62d08ba) (w 0x2c006881a94cf 0x1862536c89f000e 0x3442f7495d92ba 0x16745328bbe94e3))) (q (q (w 0x299622884348b3b 0x16924b6c96d0c15 0x18b410a83dd0b5a 0x14324ddc9bb0c5e) (w 0x232a539c5450b5e 0x14542f64a7587f6 0x1f9c248879e94f3 0x23c424887b494fb)) (q (w 0x257e1fd895e9513 0x2a3e44284d30f9d 0xb7a549c43101a9 0x10e43944a978396) (w 0xc72394c35906be 0x174c3164aa18412 0x2b06030831c9547 0x2cfe2d385a90a21))))) (q (q (q (q (w 0x21c237ac6f510a9 0x89418e4b4d8a0e 0x2e2e1ee85a496ef 0x2f56317862d041e) (w 0x18ba538ca711855 0x29925c5c62d1716 0x12445484c3f897a 0x11dc58480f69883)) (q (w 0x2f8622e8be0988f 0x1884311839f1651 0x102c1ac840c9893 0x103601c896a8817) (w 0x313619f8c4b8d8e 0x313e045808d0d89 0x95c629c5490b91 0x315e367864c98ab))) (q (q (w 0x2f863168be10c61 0x15a262cc065029d 0x2b822b4c5d90b52 0x317601c8c5b8c86) (w 0xd8a62fc5ab0fed 0x92c4a54c618812 0x31960a484c498c7 0x15da611cbb91845)) (q (w 0x189c4054c6783fa 0x159a634c47d0906 0x2b2a635c5ab0b6a 0x18da636c64305d2) (w 0x1eda4bec50712fa 0x23fa637c483090e 0x31be63787c5090a 0x31c646984910f65)))) (q (q (q (w 0xaca639c4910f41 0x31d616285e901a6 0x31be6378c7111c1 0x31c63d884851179) (w 0x2c3263bc2c505b1 0x14ba63cc475072e 0x1efa3a7c74f12f6 0x23f263dc8f9090a)) (q (w 0x64263ec7c3090a 0x98c1a14c7f8016 0xb6406582b29903 0x120c4544c8385ba) (w 0x321e07887f8990b 0x32261728287133d 0x18c402d83e100ed 0x189a645c16902de))) (q (q (w 0xc6a646c475072e 0x189c6374c8f8542 0x133438b4c9188fa 0x324e22c862e8e2f) (w 0x194264ac0df023d 0x325264bc6db0106 0x8b43564c999776 0x20de23788368d5b)) (q (w 0x2ca252ec0d114b9 0x6045be4b298a42 0x1d76006875c9937 0x215264ec4f508cd) (w 0x3d454b485589e2 0x26b627989ac952f 0x30ba64fc4f502ed 0x63c38c4c2f89de))))))) (q (q (q (q (q (q (w 0x16760d3859c8e33 0xcea62ac63918a9 0x12646464ca18c86 0x20ae1b0882a991b) (w 0x2602624ca3f1891 0x6ac64c49818c72 0x2d4e27a8b529933 0x256a548c63f1521)) (q (w 0x18fc511495b89e6 0x19d60c486749447 0x24e23b3c5190ecd 0x18ec620493989ea) (w 0x2d1e27a8b469883 0x3ee07d800501f9 0x301207ec63f0e89 0xaac53847458932))) (q (q (w 0x301626f8bc894e3 0x1b9a5cbc4eb172d 0x19044a946e78c82 0x165631c859492a7) (w 0x1692651c3270ed9 0x19840444ca58452 0x12fc1df40898c96 0x8c013466180ca)) (q (w 0x329e0e582dc804f 0x32a60018005029d 0x1312655c26b068d 0x88c4bc4cad899a) (w 0x32c6283852e995f 0x742659c9c309f9 0x11e265ac2b3000a 0x8c16e4cb786fe)))) (q (q (q (w 0x32ee2fe86209973 0x312265ec5fd1891 0x32fe16e81cd839a 0x104a660cb8f0aa9) (w 0x23c3624cc386ce 0x3436e40918122 0x9941318a310016 0x2c00687029463)) (q (w 0x234a662c913000e 0x23f4663c8e310aa 0x332e0ad81829993 0x28f43b4c7690635) (w 0x3c416d4ccd834e 0x321e64387a0999f 0x177a668c5a10c61 0x25b45f14cd38836))) (q (q (w 0x7945d9496d8b42 0x340cb4be997d2 0x65e28f80070016 0x64228fc29d0eb9) (w 0x335e0058cd5801a 0xd0a66cc6850d81 0x1940a84cdb84ca 0x185a66ecc39063a)) (q (w 0x10b42f54cdf8a92 0x338e2168b0899c3 0x49609281230ca1 0x2952672c149098d) (w 0xeec5994ce784ea 0xc5e14e831699d3 0x147a289c5130b15 0xb72675c26f04ea))))) (q (q (q (q (w 0xa416d4ced8056 0xb6a677c2a71766 0x33c601481c70a3e 0x15da679c80d0db5) (w 0x29743174cf597b6 0xe5455a4a5d8a4a 0x182a55ac47708f6 0x21465c58a6710a2)) (q (w 0x337267bcbdd0b49 0x115c3114cdd897e 0x9465c4cf98c0e 0xe741cd8626804b) (w 0x33ee1b883ee9973 0xc6218bc145062d 0x3c43d04cfd854a 0x34063a585e099ff))) (q (q (w 0x340e428822d14cd 0x132a682c2590efd 0x3cc16d4d07874a 0x32b62088cac9a13) (w 0xb6c16e81c90a3d 0x343614e88509a17 0xb72687c1e50685 0x121c3234d1181ea)) (q (w 0xa44168464785e2 0x16dc2c082149a27 0x19c5584d158452 0x3432e4d1780c6) (w 0x1eec00387bb0016 0x2c003870c9a33 0x30e268dc907001a 0x1c0c94d1d840e)))) (q (q (q (w 0x1c40f4d1f801a 0x2316462800d0016 0x348646381b910c9 0x26b4691c1270fb1) (w 0x18244624d2582ea 0x17542d586211a4f 0x1756585834304e2 0xe9a691c1391a45)) (q (w 0x34ae01c8d298b5a 0x21ca696c2911115 0x2ce2697c85f03fa 0x1c4e74d318c76) (w 0x1da699c00b001a 0x34d60b7816900b6 0x1f3a69bc63b12e5 0x23d46994d398252))) (q (q (w 0x3400386dc9a67 0x28b269dc9030016 0xe942bc4a2d801a 0x1b4c3444d3d8b1a) (w 0x21e40dc891a8da7 0x136216804c9a7f 0x35061cb839f1251 0xe4e1c9839b1251)) (q (w 0x32c0ca83b918f1 0x338c49485ef0a6e 0xd8c605845d0fd6 0x2b640268ab11a82) (w 0x5c229bc42d098a 0x5c611f823b00a2 0x287a6a1c92d0b91 0x185c352852f0be6)))))) (q (q (q (q (q (w 0x287e4a889c70e36 0xcf26a2c1f30475 0xafc0cd4d4784ae 0x64a15fc51d03ae) (w 0x26726a4c0eb01de 0x1bdc6644d4b8072 0x954040894c9a9b 0x1f5c271862e929b)) (q (w 0x24bc4524d4f91a2 0x7ac13e492f9556 0x2b2a555c0ad0152 0x8244cb4acb85d6) (w 0x354e15385ee9aa3 0x5d26aac0cb08ed 0x356609c8d578102 0x32826adc0810ff1))) (q (q (w 0x3b416e4ca185f6 0x320a6afc1cf1abb 0x5c0e04d618bb6 0x30720e0c23b047a) (w 0xcf44cc83250646 0xb943294c1d84ae 0x5044e04d6385de 0x359e03681649acb)) (q (w 0x35a6326868f0381 0x2b840e0844b12c5 0x193435184890d1e 0x307419286890db6) (w 0xbe417a833d03fa 0x27c419f41c19332 0x13fc0908b0e8d1f 0x35ae3968576983b)))) (q (q (q (w 0x1f5a6b6c1350c89 0x2e943444d6f824e 0x35c62778b4a974b 0x35ce2f8882f0869) (w 0x33ca300c6010c45 0x190c6514cf387e6 0x35d6183899e9947 0x1dc2221c4430bf5)) (q (w 0xc3c4e68d778072 0x35ee01c86889af3 0x3132625cc4b0675 0xa444f64d7d8496) (w 0x35fe2dc88bc93db 0xb4a6c0c63919bd 0xe1c2ab4d838372 0xb3a6c2c52f0a66))) (q (q (w 0x35b26c3c2ef0362 0x36263268d6d8262 0x7ec0db81b10da1 0x7f45124d8b83ea) (w 0x1a243598d82944b 0xe44f88d8d8c86 0x363e433889711a6 0x283446d82851449)) (q (w 0x14bc2828d919372 0x6e42fe86210a8e 0x364e43387730e36 0xb526cac5a711b9) (w 0x366646f8d978522 0x364e34486b31b26 0x6e446986430072 0x212c4408d8f10ce))))) (q (q (q (q (w 0x1fe26c7c8971afe 0x35c646986431ae2 0x35c2119c2330671 0x237219cc89713e2) (w 0x8ec12b8d9b8b52 0x143c46d81fd1b3b 0x236434486a31b22 0x367e2d788da9b23)) (q (w 0x35c41668da1944a 0x190c46c8d9110ce 0x35fc425803911a6 0x110c2f24d719102) (w 0x1d6c28484438bc2 0x1934329868b1b23 0x369617382e11b47 0x7d46d28233059d))) (q (q (w 0x1d2c36686b3061a 0x28943b88689139a 0x23546b888df0522 0x212c43388811042) (w 0x234c32180391afe 0x143c4dc42338c1a 0x363c11983389ae3 0xc146ce4233912e)) (q (w 0x95c4d843398d4a 0x15dc1e380530b2e 0x1b442d788db0af6 0x194c39b88ad060a) (w 0xc8c410832511aa 0x193434581ad133e 0x1acc19c81b70362 0x1dc43448a950d46)))) (q (q (q (w 0xc8c19286430bb6 0x23844f88d8d11b2 0xe446988970466 0x22044338d7f1096) (w 0x267a19cc8d51042 0xce446f8d8d8522 0x234c321803910ce 0xce64f888971102)) (q (w 0x95c5dd8c6d0f65 0x16642a388dd0c3e 0x20ec28285110a5e 0x1c7427284e709c6) (w 0xe446b85fd1656 0x36640dc852711a6 0x1a243b986b30e36 0x234c32180390372))) (q (q (w 0x1cba2ccc3270fae 0x11f446d8c671966 0x20ec30f85050a1e 0x13945b884e30ab2) (w 0x2cac38e858d099a 0x190c01c88d70bfa 0x3692287c8d911a6 0xc94167833707d2)) (q (w 0x138c54f43e98522 0x4f402b88d10af2 0x2ec4298d4e80af 0x2c1402b864f0276) (w 0x1d6c221850903fa 0x66c32686530d16 0x1acc1f481b70362 0x1a2454a874b0d46)))))))) (q (q (q (q (q (q (q (w 0x143c46f82910ee2 0x208446a88ad0b32 0xc9446986430072 0x183419387d70646) (w 0x220444b82330672 0x8ce6bf884b10ce 0xce63eb81270ff1 0x6e41f4cbc10475)) (q (w 0x14bc2a48d948a1f 0xb4c6b187150a16 0x235446d850f03ea 0xfa2285c1b91042) (w 0x6e416a450f83fa 0x1664148850a8b33 0x1a8c359871b0a1e 0x142e0dc86890ee6))) (q (q (w 0x1a24351850f1b3d 0x143e31d850b11b2 0x6b463385911b35 0x15c32786d10e26) (w 0x16bc18888db0672 0x2354456828f1b16 0x6dc46c85db1042 0x23642878da10362)) (q (w 0x1dc454a89cd0a16 0x17dc2f043398c76 0x143e389819b0a12 0x143c32781310ff1) (w 0x7ec0fa8d97036e 0x1d0c512830d1b0e 0x1acc19c88df0522 0x1dc434489cd0e96)))) (q (q (q (w 0x208446a88ad0a16 0x35fc42588671102 0x238431d82330072 0x6e46c941fb91a6) (w 0x175446e863f10ce 0x319c2c68b2a8673 0x1fac552450b8a0a 0x18ba389c35b06be)) (q (w 0x20ec65d855913e6 0x1aec396850b0e26 0x17f446b8285061a 0x22046b888db03fa) (w 0x1dc235dcd7f1096 0x1aec506850b152a 0x237431f8d7111b6 0x8cc19c88d90baa))) (q (q (w 0x35fc425803911a6 0x368235dc1fb1102 0x236435d88df0522 0xe443388810672) (w 0x237431f8d7f1096 0x234c11981fb0baa 0x214041864e83f7 0xfa618283e88673)) (q (w 0x1a8c35982d50372 0xe4470863b0d12 0x32ea35dc1b911a6 0x26e4282852f0a8e) (w 0x1fae06982ac8e5f 0x169450685eb034e 0x1c6c39785111373 0x23741ee863f0ee6))))) (q (q (q (q (w 0x17542fe8b2b0e3a 0x234c01c88810d76 0x6e429381fb0466 0x1aee6bf884b10ce) (w 0x1a24397c6b305a9 0xa44470863b1967 0x32ce31f8cb29a9f 0xa446a785d511ba)) (q (w 0x22040dc86bb11be 0xe46bf884b10ce 0xfa235dc23311a6 0x238431d86890d46) (w 0xe4469823303f6 0xb544408d7f1096 0x18ec34486b310ce 0xfa601c88d311c2))) (q (q (w 0x15e46338053107d 0x20fe10f82231362 0x165c4d885f31751 0x16341e380530c5a) (w 0x1cdc0d68c670af6 0x1b4432686530d16 0xb342d788db107e 0x22b4143828f060a)) (q (w 0x6dc46c882111aa 0x1f5a0d6c5db0362 0x1f5a02bc12d00ae 0xcca096c32b15de) (w 0x1914345c6c10256 0x1ecc096864d0d0a 0xb4441fc2f105ca 0x2c142d788db00ae)))) (q (q (q (w 0xcd441088d5115a 0x1acc3b88a9511b2 0x7f46cf4ba98d12 0x2a5446c81ad1752) (w 0x254434486a30ee2 0x6b60d881b70ee6 0x4bc09585f50845 0x142419985e10bca)) (q (w 0x1a1436b87150d82 0x1ecc096850f1ac6 0x15ac6ba8c8905e2 0x1d2c19a882111aa) (w 0x18ec1488b050ee2 0x4b63598d128257 0x15c41f863b1b19 0x22b4582812b11b6))) (q (q (w 0x2a5419a882111aa 0x237c148863b0ee2 0x8e40bc87f88257 0x6c40d6812b0612) (w 0x26744fb83e9036e 0x219c44088e10c76 0x234c01c8d7f1096 0x4ae35d81fb0466)) (q (w 0x35c4506850b11b5 0x219c142829111be 0xf7428589b8825f 0x17f4595871d11b6) (w 0x35fc42588811ae2 0x236409582330baa 0x1c546c841798d76 0x22b460987f8835b)))))) (q (q (q (q (q (w 0xe342aa43339042 0x87c11185cb0b92 0x1a14345871887d3 0x6b4221805707d2) (w 0xaf419987250eb6 0x208446a8b051aea 0x2374306833510ce 0x25ac39d874b0baa)) (q (w 0x23643b88a95025e 0x368c15e8d1280af 0x6c402b81fd03ea 0x5e446f8cb3036e) (w 0x2a543a586b3025e 0x208446a87710d12 0x7ec01c88671102 0x212c35d860d11b2))) (q (q (w 0x175446e863f1afe 0x15e46982330256 0x124a095c9a10479 0x3182097c6870df2) (w 0x7f41864179880e 0x9e41398822835b 0x7d628385e48363 0x27020fdc96b1369)) (q (w 0x17cc4c0423381d2 0x32ec1cf8bee8667 0xe7c5b8442393fe 0x124e4ff8cbb0e3a) (w 0x188a284cb3b0c61 0x2f143048567073e 0x69c3048b8a8a17 0x15563bc89988a1f)))) (q (q (q (w 0x185c30d84490bf1 0x1a2e6ad878e8bf3 0x22f235dcb750b2d 0xfdc0e046c1880a) (w 0x165a0e0c9b507e6 0x37c0b446d7878e 0x1c5612b876c8df3 0x25ac363875f0381)) (q (w 0xfba0e0c2570c86 0x1d6c221483f874a 0x19d432989b9852a 0x26c411d81d700a6) (w 0x1d2c4ea833f0af6 0x1dc431b86c7152a 0x22b446f850712d6 0x2cee0fe882111aa))) (q (q (w 0x1c4c38e84e31075 0xc8c3eb8b3b0bfa 0x14443b68325064e 0x95c30688d711b2) (w 0x1732389c8db11ba 0x15ea59dc5491312 0x2dd62838771152a 0x212a5d4c5b11179)) (q (w 0x16ac45e4bef9afe 0x704644c8dd18c3 0xb2c41088d5115a 0x2384469803900ae) (w 0x2ea446d8bef1102 0x194c3928d848383 0x220463087129967 0x31862da88bc8e27))))) (q (q (q (q (w 0x7046bf884b0e26 0x234c32180391752 0xce460d41c1912e 0x2ea61548bd68e27) (w 0x320a5ebc1c31905 0x15fc5d34d4f8c12 0xfac4d84d5b8c0e 0xd140e043eb83fa)) (q (w 0xa6e354829a9ac7 0x1402354c25514d1 0x8345d0496992d2 0x2e8624188ce94d3) (w 0x4fe3258673027d 0x192e0bb89a10481 0xc72339c64f1835 0xd4423549a18452))) (q (q (w 0x2e414d4d75869a 0x11f461d429b831a 0x361e1b283ee9877 0x976173825d067d) (w 0xcc257bcaf715b5 0xfc08d4cd999b2 0x3636170864c9b17 0x363e1b185650c4d)) (q (w 0x1df2429c8530c45 0x120c3ce4d918102 0x29d653a878c9b27 0x2b525bbcb770685) (w 0x120c4924ad58252 0x365627f84fd07f6 0x364a6ccc085182d 0xe7c2524d9b8102)))) (q (q (q (w 0x3676311862108ae 0x1ea26cfc07506c5 0x1eb25fcca6117f2 0x4fa556ca61155a) (w 0x11a405d804f0032 0x1bcc56d817708ce 0x4fe3878705131a 0x1bfa379c00b1a3d)) (q (w 0x15941b14d1f8882 0x2dc45b683629b43 0x27be0dc89ee9b4b 0x10fc1e18085192d) (w 0x12d425b8c3d0842 0x2b84507838b131a 0x134c3b88b390d12 0x9e43ae4c978252))) (q (q (w 0x20c464b4da784e6 0x247c3f08905116a 0x2b562698ad49b53 0x2bd437b84ad08cd) (w 0x36b64ce8dab95c2 0xc626d7c9f30e39 0x243c51647698ed2 0x19c2c28214945b)) (q (w 0x18c429289a10992 0x138c0a4862f0636 0x16145c444c9983e 0x64416c458580ce) (w 0x2e2657a86c49343 0x30e061846101cd 0x23b2073c461145d 0x1bfa6d8c7e30252))))))) (q (q (q (q (q (q (w 0x325c4914db391ca 0x201c47688351212 0x1b6a6dac7e3116e 0x194a6dbc4d709aa) (w 0x69c4b64db9865a 0x36ee0938af492db 0x2bd26dec6431181 0x276c33f4dbf93b6)) (q (w 0x19fe093867e9b83 0x18526e1c9db02e9 0x8f26e2c51d0a32 0x8d41884dc78612) (w 0x1af636586bd067a 0x2a26e4c1330d55 0x372e5dd83ff00ea 0x2ce450783c3096d))) (q (q (w 0x1f5a507c4d10ee2 0x235441088d1192e 0x2c426e6c8df115a 0x5146b24dcf8a3e) (w 0x3746039816a9acb 0x374e001800502a1 0x30b26eac51f0635 0xb143ae4c2d81ba)) (q (w 0x376609c885e9baf 0xb724d0c1951341 0x137c5b64ddb83ce 0x377e11a8ba49bbb) (w 0x28ea6ebcdd70c5d 0x36ac6174de18102 0x298c4904c2f8c86 0x336415b86a49b57)))) (q (q (q (w 0x37961608cd89bc7 0x2b2a34fc69f0481 0xb526f3c63d04ae 0x1b40544a5194a2) (w 0x1c5632087149bd3 0x37ae07680e90d89 0x233a6f6cbbd02cd 0x18c26f7c86505d6)) (q (w 0x343774df189c6 0x2b826f9c00b000e 0x8b40534df58906 0x4f609e864e9bef) (w 0xc626fcccb917c1 0x376c08e4b999732 0x4ee09d813c9bb7 0xc0209ecbf51b1d))) (q (q (w 0xa1416a46b78d6e 0x1ddc42a4d8f8632 0x37ee20a86aa8eef 0x21ec589c1fd1625) (w 0x189a6fec285054e 0x179c3104bcf979e 0x119c66184689bff 0x120c04280831987)) (q (w 0x2b82700c77313ca 0x38062418e0109a2 0x1f42591c1fd1645 0x8943794e0389a6) (w 0x27446e187f69c0b 0x1a244c6817d0302 0x6e46584dc3868a 0x382659187f69c0f))))) (q (q (q (q (w 0x2482705c1750fed 0x25ba706c91d0baa 0x35643cb4e0f8906 0x22426acc88b100a) (w 0x3846444888d19be 0x2e2a709c63b119d 0x26347054e15834e 0x34144034e0b8e1e)) (q (w 0x263411f81751a0b 0x7f448e4e178d46 0x2cbc6674e19911a 0x69c13f4b2f81e2) (w 0x6041a54e1b8346 0x38760c083448697 0x134c5478d250f8d 0x267459c89f7117e))) (q (q (w 0x349631f88ca951f 0x2a3a6b7cd6f1101 0x2a3e50a89d114ea 0x1c2a70fc3bb0339) (w 0x1dfc3fc880b0906 0xb72710cd05100e 0x35644754e239a1e 0x69c3028b8a9ab3)) (q (w 0xc6c50281509c4b 0x38a608782dc9c4f 0x38ae3da8b010f55 0x30be46e8c2f11d9) (w 0x36ca6d6c4851b59 0x1c4134db38882 0x1f9a716c00d0016 0x220a717c8f115aa)))) (q (q (q (w 0x38ac6d687d91b76 0xd0c13d81829c57 0x242c6f94e31868a 0x1ec424888ce9217) (w 0x38ce37983189be7 0x5fc6144e358eba 0x239e4738e2c9853 0x18c2716c4911121)) (q (w 0x37cc27e4e3782b6 0x38ee4c681769c73 0x38ce4eb851f1c65 0x1eaa71ec0810f0d) (w 0x276c56d4e2d9c5a 0x1e3c6ab87f89c7f 0x9d40bf83489aaf 0x390e34e875c9c83))) (q (q (w 0x1dcc57a89e51689 0x274453a8968968b 0x39163ae8a0c92d3 0x32ec4ff839f18d5) (w 0x30842b284a49c8f 0x1c72724ccbb13fe 0x36fa725c5fd1b3a 0x2d12726c96915e6)) (q (w 0x1214727cae1099a 0x49c6d984669ca3 0x23b44f283cb07ee 0x1dcc4b98883115e) (w 0x39446d68af515c2 0x22fa6d9c4850baa 0x60a729cdad1ca2 0xd0c137822d1be2)))))) (q (q (q (q (q (w 0x112c3e54e55868a 0x26041fb83cb12a2 0x34dc57087730a92 0x239447688e91caf) (w 0x16d472888f1115e 0x176c6d68e530b56 0x256a6d9cdb3090a 0x279c4a24e538102)) (q (w 0x21fc45f88cd10aa 0x279e6d984851ca2 0xf2c1fb8d1f08cd 0x2394476815513ca) (w 0x2b843b98973115e 0x39442d58dad1c56 0x279e242810113ce 0xa9c18d8121168d))) (q (q (w 0x347e6758b10968f 0x36ce4eb8e551b9d 0x2e341a2815b1c61 0xc6418d86f3199a) (w 0x275c2ea896d0a3e 0x38ae6d688be971b 0x18c428f85a31949 0x484266831d0636)) (q (w 0x38ac2d88af515c2 0x275c5a38e51171a 0x1214080823113ce 0x71c21980f89c57) (w 0x38c616c82db0be2 0x60c2718cf70c61 0xd0c5c5827518ea 0x213a67bc1a1068a)))) (q (q (q (w 0x138c632831b1056 0x4fc4d4482b8292 0x1e4441288af11da 0x60c0aa8dad1056) (w 0xd0c1a2827504ee 0x38ac4f38303168e 0x4fe0808463090a 0xb7423d802d01a9)) (q (w 0x5cc4b38e38909f 0x22be2618121099a 0x279e16c85410be1 0x24a25a3c5351bfd) (w 0x11ea29cc6270a72 0x15126ffc2dd0a86 0x14e430e82d708e2 0x10b44f38b4719c2))) (q (q (w 0x22be45784ca8a73 0x13fa5a3c9db02e5 0x130c09084cd1c16 0x30ec4944e0b8996) (w 0x32340b9837f0cee 0x130c4578121099a 0x3d40798e1f1562 0xdfe21685af109e)) (q (w 0x159a61dc17f1ac5 0x38ae31186210932 0x29f2728c26f0685 0x1e1a72cce2d15e2) (w 0x5cc04087910272 0xd7c2534e5b82ee 0xb74016856e9cbb 0xa746664e5f8ed6))))) (q (q (q (q (w 0x39866758342999b 0x398416c8a0318fd 0x28fc73082d898ff 0xdde1bb84789cc7) (w 0x2c4438f89d70eb9 0x2cfc5c285a90462 0x12f46e94e659616 0x1c66a4e6782b6)) (q (w 0x32c3934cd58016 0x8c45858b109cd3 0x742734c4cd1cd2 0x2a1415980051616) (w 0x133473482db05ba 0x399411885a915c2 0x2e365858b8c9cd3 0x4041188e651cd2))) (q (q (w 0x17542d58df29ccb 0x20da732c1011cca 0x392c16e85eb0a72 0x32ec4ff853b0a6a) (w 0x19404945398bfa 0x279c457c8af098a 0x1f524f3c0f5085a 0x279c725c8bf15aa)) (q (w 0x19dc38284fd099a 0x22f44b48af3168e 0x208a4f3c5390b6a 0xd643a64e699caa) (w 0x37fc5bf8c75094e 0x150c2a088bd08f2 0x14e44f382db05ba 0x22fa2a1c5b50b5e)))) (q (q (q (w 0x5cc3a6c87f0272 0x4fc080854293cf 0x22bc58845439cca 0x16ec1bf871d085a) (w 0x13f42668e4b01ea 0x2bcc5a386770e0a 0xdfe11888bd12d2 0x2e147348cf71c61)) (q (w 0x2c0446848af8a22 0x1d72718c881115e 0x36451a8e5519ee 0x2e2a67bc5b1085a) (w 0x1a0472d485990b2 0x27fc41b85ea9cd3 0x2b544744e6b8bfa 0x24c43e54e6d8fbe))) (q (q (w 0x26042a48dc50896 0x1d7c38d83f307ee 0x25ac3b989731336 0x2bcc7178e6d15c2) (w 0x38c467b8e6b1cd2 0xdfc2d88511170a 0x399409f81010bb6 0x1a044f3437f8a86)) (q (w 0x2ffc68788c48d03 0x16ec45e884f18ea 0x150c732813f0462 0xdfc16d829f05ba) (w 0x11ec1ca84a68f97 0x2dfc2fe839588ee 0x14444578ce1085a 0x236c58988d0915f)))))))))) (q (q (q (q (w 0x2ada589c5b11102 0x129c4ab8359077e 0x1ae001837900d6 0x1ac4abcd0f03a1) (w 0x22bc5898b7f197a 0xa143e585b10a22 0x40411882db05ba 0xdfc2a18e65027e)) (q (w 0xdfe2a487a680d7 0x4042da85391be5 0x11f44ff8df28a73 0xb646878b108a87) (w 0x19e44e68b23050a 0x248467b8a89128a 0x8c44ff8c6f1c5a 0x16c42888b8508fa))) (q (q (w 0x1ac24885390a86 0x353a035ce650202 0x14e631386230a76 0x150e2da8e651c99) (w 0x1f2e4b48af31c95 0x14e2457c8590685 0x16d40808df308fa 0x2aa29cc06b0a86)) (q (w 0x387c263805f00b6 0x2c440f381e50322 0x13341f8872705b2 0x19dc38284fd0a02) (w 0x25a43e58af3168e 0x16e11880f501e6 0x213c3b58b370e4d 0x8c42dd805b05b6)))) (w 0x5b917a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(18,12282093703),(19,118211594018951),(27,62870636635062723996123271),(28,95),(38,8966144560948835467414),(43,117660227911766),(45,181107823961274281293645314977988725815614168568815647),(52,8744666513181148037259),(53,40379215337589332105057176536431714329),(63,4722659247085215596569),(68,163421989087055435124835434502),(72,932341339932188702),(73,98416425255046),(76,8412701700842472407194),(77,8966135548799832473746),(95,1950085030084952078),(97,1103480875222524053),(106,8486470663288824971398),(107,69521315270132641979064454),(108,1094498968963571890),(115,134702188167317),(125,117659959230615),(126,13577312604388663763017),(146,123615100178952994481725446),(149,1292559484488859662),(150,1950121864529903671),(151,2434136767347830231678982132613144),(157,122407096840672632358789126),(158,1121521666038005929),(159,3914958178248356160407062704283673),(172,1094498968963571893),(184,3367548648892260790728930442054176270729756678),(188,1085492868750647441),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124806650757288),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(214,11585037196439035723823),(216,8892294512816187121750),(218,13208413748962376736809),(223,10847144907794660253702),(224,117660630597718),(230,9187577558970112794791),(232,1035923583082487942),(241,12212194965348715659298),(250,13651108587333000773682),(253,316949224232501754411340013616),(257,2150183021712667094620374800023562),(258,2150183023526277184971203076702218),(265,1053944579064430763),(266,1053937981860438154),(281,64684283546847403920375894),(302,11806492703664235683857),(320,1080969475564880016),(321,767614105156092543089926070310),(331,14757656497436332810258),(332,282280554095039643588122443803),(333,282270278373146871828672757766),(342,837769598330101906),(343,1089973376620331187),(344,1089971177462849682),(345,1089973376486105234),(351,14905496164052754554914),(383,2434136757675242939008448914014232),(395,6899906541816393212043),(409,9039449593801912074328),(412,122406174417886809864421391),(421,132504104411281),(427,14794739153262386675778),(437,1468220762355195910),(438,1468229558448218118),(441,8523422700980582056135),(443,1040450275608486038),(445,1040450275608289415),(446,977398780709625990),(447,38690090848697360352739384),(457,1094495120404390089),(458,9150553451042148909206),(467,11677712430),(469,1486237360156401674),(470,32039338462675541940101126),(478,70730278001249820706291850),(482,1630361895557636173),(498,73450582456316567458594962),(500,7464818089662154145019176805572648),(501,32340979549718945017839630),(502,1053944573828915243),(512,968391031765778567),(517,131955422773392),(518,3383424),(521,2028466291749516060052333485178886),(526,134702725243050),(529,1121529913986039985),(530,12470512453668838203410),(545,112443752355270242096021554),(559,121508115734677),(566,121510732496924),(585,136905506979997),(612,1117013116661907613),(636,995415378108162204),(641,231450889044006),(644,1062919887313944656),(645,1121528264047108264),(646,16242262243),(647,136905305702581),(648,15705358563),(649,1090000867967975594),(650,1859759),(655,8412557571359201657000),(658,136355885244595),(667,8966167083895043580058),(668,38385373343911958295701465946011197465),(670,9187518998982964994201),(681,7627077366491404415415201427030088),(682,4722875441308947120175),(683,13282196226605859799080),(691,1080992019110232232),(692,74962293209714411527602344),(695,599232499111764944048062873734),(706,130305953980587),(714,500915750973232424705161973518060919259202),(715,1639371844329504812),(716,1396172513025081391),(718,136355684114605),(722,1080994218401956012),(738,316949224232501754411876884536),(746,16712081601),(764,931043344366741608341088698420),(765,1675405039931916340),(768,136905506881717),(773,1117027414004367540),(775,30226318708690562383929350),(777,911162559004888571988586995760),(794,113648177151315388454928472),(795,28455207006),(802,14351864145614343323654),(803,38690090808156164995727385),(804,14499438098204019736582),(805,3468199578132176691214),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,1914056233065988110),(811,100615717044371),(812,2029367054480852729894),(813,3547451),(814,684627416971264024),(816,1053963822531436699),(817,3318031),(818,136354006221005),(819,3514641),(820,1896072624640639014),(821,14499591230488700059682),(823,3449113),(824,3514649),(825,16616688747293212372292601787174699014),(826,2089335797133173826439968242941962),(827,3383583),(831,4722789853672291672078),(832,8043708259923774914591),(833,134155050057884),(834,14794739135668052885538),(835,14499591248083033849922),(836,28992077918),(837,963849490866233359),(838,990912328437547147),(839,6490985156112635803111942389243952),(842,102816082509963),(843,134156593627341),(844,3383599),(846,1876088),(847,4722789847075960176654),(849,3547439),(850,11437526296992653131814),(851,1666430276136091730),(852,96718788480624496352813073),(853,2028448957264014187361744988487686),(854,130307833077937),(857,3547447),(859,2434136759790973803798492227059736),(860,1878064824006098994),(861,277331515718200797126260490274),(862,1059715361652860161445872222223),(863,13872496542762679066649),(864,1085485171967402070),(866,80273610948638),(870,3547457),(871,3187015),(872,16616688732438838669006218255830958086),(873,4722789847626051567654),(874,14647165200672710262850),(875,1639371844329496620),(876,14942313105852063088706),(877,15052993570294320398402),(878,1035908187906162790),(880,11437499272096421175334),(881,3187019),(882,1089951383434608754),(883,11806425149669825175577),(886,3187027),(887,1080944184179867760),(889,1026919682631098536),(890,316947410253463010211216949335),(891,3514711),(892,8117382631936224346265),(893,2842911),(894,3514715),(895,247616118703174372530829410332),(897,1116972981198831736),(899,38689205319407381657608274),(901,316946806048821131826755403793),(902,1053922586415644778),(904,576509136654090271),(905,16616688747293212372292601788047179791),(906,508958439301939247),(907,13577380161131182161968),(908,29922832695026112912244742),(909,3449191),(910,16712098012),(911,16174817453),(915,1089992068586430610),(916,614091407541384104182428123282),(917,120410080518298),(918,3481963),(919,238047958810662),(924,102814673199251),(926,599229175598864247485581377675),(927,3088753),(928,3481969),(929,11585073225236054728730),(930,9187568539678377894089),(932,1630424018568429610),(933,3416435),(934,981897980946931739),(935,1670892643272114214),(936,130872971751863002314694698),(937,1089992620221554834),(942,1026919683100868776),(944,15532735037343984713784),(945,11806492703664504242205),(947,2454431560583041301546289728946210),(948,1053945129088696492),(949,14161469587),(950,576512433712496688),(951,8634062630277010899082),(952,27918336094),(953,28186771550),(954,116011027546259),(955,4722884448509946953815),(956,21542994014),(960,1630433364417462314),(961,1026942225236975816),(978,1035927976296177703),(979,4722911475605470642232),(1013,950361788171845811),(1014,1094495670428213395),(1030,123616834470152191827386402),(1031,1089990971155439762),(1033,819735405792378934),(1035,837749804301860922),(1037,864771402066083904),(1039,113259496685702),(1041,963869287847886934),(1043,981864992377716826),(1045,1089991520709730461),(1047,133605831123122),(1049,15680308985535077679152),(1051,119861331779735),(1053,9003105606939157643476),(1055,936862535235256395),(1057,14765629643),(1058,12885426222),(1062,123616354679158742481960994),(1063,8486470663288825241750),(1064,9150675063626861543596),(1065,13651712129607257440306),(1066,1540294300586934359),(1067,1094477524124123270),(1068,134156526633137),(1111,134156526633153),(1122,113261778665640),(1139,981883686357368922),(1157,1080962878159519856),(1172,1094495120471548102),(1173,783705507583754289),(1174,1639370194860736556),(1175,8855301942176215605295),(1176,196819561537603),(1177,196819561537571),(1178,1026940026280878284),(1179,11142049619144025038865),(1180,396364600662286350),(1181,1117019159009239136),(1182,1117019161626460249),(1183,69518842983037269615321177),(1184,8486340029205837258813),(1185,1117024659184681049),(1186,157236270161951),(1187,10552654622728702066785),(1188,102816283811987),(1189,1950129011758137392),(1190,38689094508318756245331985),(1191,12550815771),(1192,3449209),(1193,36574175471422335386845231),(1194,837722313356206107),(1195,1035934028845604998),(1196,1026940026482163865),(1197,4243161012903637934094),(1198,316949224343182218854402818104),(1199,299615645461932319828600889361),(1200,12986944725439260139551),(1201,13872496542763753201752),(1202,8486484160886587252763),(1203,2892063),(1204,4868288379698638787930965489868831),(1205,27717009502),(1206,136355684163757),(1207,4722911482202540408888),(1208,23690477662),(1209,576514084926324816),(1210,8855473062466563088465),(1211,1080943081916342302),(1212,2028448957264014187371642338213922),(1213,3481959),(1214,38689869460746878073749542),(1215,8966104026902922125513),(1216,4464634545523806421080),(1217,1058466873409683663),(1218,1094495670428688586),(1219,1364642366220353550),(1220,24764219486),(1221,1026937277300465809),(1222,3547423),(1223,11142297321521979711530),(1224,269902968788123804504984715298),(1225,12549709851),(1226,100615380688935),(1227,133603213631658),(1228,11806492730053185962031),(1229,8855419025868775497821),(1230,28723642462),(1231,576512433108475954),(1232,100615112966278),(1233,8855139778499468304443),(1234,100617260548135),(1235,108205613165563492789141574),(1236,12987016787982040104977),(1237,8412683683694915035271),(1238,1288079525166702606),(1239,8929205975224974860378),(1240,11142315338119512449038),(1241,13651113095330943262770),(1242,1020099166546597750554042572848),(1243,1094477525801844870),(1244,1010270902122921203043815292947),(1245,134156123463818),(1246,136904768675993),(1247,136905506832562),(1248,963850593868234838),(1249,3514721),(1250,29319919527920163474604080),(1251,3449143),(1252,38689205319407381120278554),(1253,11621872155385632800794),(1254,3416379),(1255,80273610948704),(1256,113259361722383),(1257,120410416455834),(1258,3481903),(1259,229),(1260,176475374805042),(1261,113262181187611),(1262,1080966175620202523),(1263,199018786103370),(1264,157783677132838),(1265,1876188),(1266,3449175),(1267,10552519508142810972191),(1268,3468384250458057990170),(1269,2547999),(1270,38689869402176441069002778),(1271,38689426680315922522431502),(1272,9150548936445525671993),(1273,125359158419656),(1274,2892119),(1275,3514655),(1276,136905573982361),(1277,1116998272918749241),(1278,14315123807345938333762),(1279,16712098008),(1280,702614322387607579),(1281,106115422896301),(1282,12550815883),(1283,1589797059895279630),(1284,986407080079573139),(1285,824241204979908742),(1286,136905506963634),(1287,4722803383716654194714),(1288,136905507012824),(1289,16644055070),(1290,16644964481),(1291,16644571265),(1292,990912328639307915),(1293,8929260079443331440723),(1294,13208413754460270542886),(1295,69955552220664109067963232467118645286),(1296,614054529363309102598229131288),(1297,911186135677808726171221499951),(1298,38689574254271261716135983),(1299,1053905541636317214),(1300,1089999759597133854),(1301,1053905541636317280),(1302,1089970077414260850),(1303,116560246309013),(1304,69521647212432485109850214),(1305,981870487116439579),(1306,16309330130),(1307,3468204084480583131150),(1308,1035930179346415643),(1309,70375052664846),(1310,102816619602090),(1311,2040037),(1312,102816619372691),(1313,68915892971992665942253714),(1314,131955691233424),(1315,11806492703664302841873),(1316,3449203),(1317,8080516165936191045776),(1318,64987400504012844940984455),(1319,8486484158686758821927),(1320,2029367053930761338894),(1321,1094477526070509718),(1322,98967590600734),(1323,2170465435547780508135207559380998),(1324,113643749955256794804297784),(1325,13208332681418425950255),(1326,1117025762656280731),(1327,11142315338119445266446),(1328,1116976274834137143),(1329,9150422825756194070571),(1330,995415378779332754),(1331,136355684122804),(1332,102816082534539),(1333,111225898279992692725637137),(1334,864790096045736000),(1335,136904768684149),(1336,134156727574675),(1337,1089998668676251814),(1338,1080977169931051089),(1339,1802357),(1340,134156727500975),(1341,864757652734271518),(1342,9150287705671201398812),(1343,1026941125658230984),(1344,986406529451647123),(1345,1117027414004408500),(1346,14765433011),(1347,13651581469692323971154),(1348,9150566928848098377817),(1349,958557),(1350,990912328639144083),(1351,41210936187441392131947155600685383727),(1352,34156139337734042256015377),(1353,73450730012249808406995078),(1354,3416427),(1355,968374537145409671),(1356,1103514963975757970),(1357,123616539322239865447612450),(1358,13355960682153647882282),(1359,1802349),(1360,102815948292235),(1361,16376537265),(1362,1121521666306441416),(1363,13577871088677286715472),(1364,95667175825457),(1365,4868293345967603203088656224075916),(1366,1116998270905163831),(1367,972895730905194646),(1368,1094495120404332698),(1369,118211594215559),(1370,8412710711340798935190),(1371,936862535503896711),(1372,972895731106144403),(1373,134704738697353),(1374,7084297404314104045593),(1375,968389382498336903),(1376,102814673133707),(1377,1630424025011150946),(1378,8634112159971199967296),(1379,916185044975410292786373419106),(1380,133603213631642),(1381,4722911470105966075952),(1382,1094498968963555482),(1383,118211594494102),(1384,6715398548333900587023),(1385,8154384215269987958920),(1386,38689205319406831901335581),(1387,66797874337091978355007514),(1388,120410617782426),(1389,157236001497114),(1390,1094498968359362743),(1391,4722803380417380737050),(1392,576514084926357592),(1393,4722789871818260496410),(1394,8634067138824709456076),(1395,3468240117676453912590),(1396,157236672585742),(1397,7505387856700126030729720984199195),(1398,62871485144761566481203340),(1399,12953297049),(1400,1288081174434144285),(1401,12953297041),(1402,70375052664858),(1403,3209985700644520189978),(1404,977351494393905232),(1405,1035925232752582790),(1406,78623672090655),(1407,100617260769449),(1408,576512435457318943),(1409,1998941),(1410,4722789853673566847002),(1411,4722911470105294946329),(1412,118761685926023),(1413,16174817449),(1414,8486475169637500305608),(1415,1589822347588878350),(1416,1035928531555958952),(1418,289712427268365160154757873716),(1419,13208413754460270772294),(1420,1121529913046130869),(1421,16376307923),(1422,1745107),(1423,136905506963666),(1424,136905507045596),(1425,94904624852840169098043423),(1426,977351494393905244),(1427,995414823251222622),(1428,1080992019110232231),(1429,16712098028),(1430,16711876789),(1431,65289927314005407328051336),(1432,136905573965977),(1433,986403780672577675),(1434,136904768692437),(1435,995365892903387224),(1436,576514084926357584),(1437,38690090848697360352673840),(1438,1040450275608510671),(1439,1974499),(1440,12282380423),(1441,120960976576539),(1442,66499000329221324648669215),(1444,1040449725516660871),(1445,576512433712496696),(1446,8486321992267675230262),(1447,61479228978961233119319965065135325250),(1448,1666466560019808338),(1449,4464503924087350042638),(1450,2271889873848535090615370251567138),(1451,1067478470241165512),(1452,16712040629),(1453,252561531298705554139634548742),(1454,120960977551387),(1455,157240565358623),(1456,118761685434451),(1457,12550619187),(1458,12953321521),(1459,66498742309027761852973196),(1460,893021),(1461,16174915677),(1462,16175038669),(1463,16309256405),(1464,125359158263965),(1465,129757674537117),(1466,38689869460746878073782314),(1467,106115422855322),(1468,8412701696994047139994),(1469,8929206035155875692742),(1470,106114214789265),(1471,133605831139541),(1472,8117143919711268569144),(1473,133605830860978),(1474,133605830877365),(1475,1000292125438272184708288053282),(1476,5387070839947635965978),(1477,134156526633132),(1478,73148904286626137775653016),(1479,13318999609771288756258),(1480,1040450275608510665),(1481,16376365165),(1482,120409074057373),(1483,29319808829428677921341469),(1484,1094504467058352298),(1485,170436315250743),(1486,133605830910133),(1487,914333540640178315),(1488,1117005963795832919),(1489,129205166907531),(1490,4722789854223926640666),(1491,8929215044004330766538),(1492,1094498968963309715),(1493,14161502355),(1494,8633918497494803005611),(1495,129205167038618),(1496,599233709292125307270466224332),(1497,133603213631654),(1498,13761721467540317995042),(1499,1026942225773822109),(1500,1121521666105204940),(1501,1121521666105114777),(1502,125359158403281),(1503,15772385453),(1504,1581105),(1505,7626800087267668160892827654226016),(1506,16712007861),(1507,16711909557),(1508,15772385485),(1509,1089973926376145066),(1510,4722888963654916227154),(1511,13208990271837422796838),(1512,136904701575337),(1513,7969754636150751019153),(1514,9003092074696912765099),(1515,8929061901823508865193),(1516,8892393620597372199057),(1517,1998957),(1518,130306826453197),(1519,9187573048775831920855),(1520,129757674610888),(1521,16376537261),(1522,16376537323),(1523,75264598474123358187970760),(1524,8966153550553756868782),(1525,819738705199775883),(1526,972895730904776839),(1527,14362001454),(1528,73148129640483477639520461),(1529,13208765036330985783399),(1530,16711876821),(1531,16711876713),(1532,1116992773347090489),(1533,8929215044004330725581),(1534,1103507267192979656),(1536,112443752355270242096283730),(1537,1000292125770471208420668547106),(1538,15772377293),(1539,1117022464725639347),(1540,1026941125658214554),(1541,1026942225639629000),(1542,990912328639078547),(1543,1094493471136735379),(1544,94018647244934),(1545,123615100291544634567647238),(1546,117269494144196338226946082),(1547,122407096840658888262115334),(1548,11806492703664504217625),(1549,122105197422654854925770786),(1550,383800101383787292599848787982),(1551,120409073991837),(1552,133605831155925),(1553,75264044968212307621019794),(1554,120960977551507),(1555,133603213615274),(1556,106114483200145),(1557,133603213394067),(1558,8117409653533988561043),(1559,4868318111415193184503214920704031),(1560,990879889489027212),(1561,15532703509397612847192),(1562,7637771781922016583734),(1563,601707171482019217629267410998),(1564,12550750355),(1565,7896075760540889260118),(1566,1288079523287638030),(1567,995413179554291858),(1568,299615645646399760565159534609),(1569,13892370462),(1570,7933036814230610911367),(1571,7969961829223346929810),(1572,1121530463741853863),(1573,70373106745400),(1574,70373106712624),(1575,932325396946477086),(1576,1103514961828012178),(1577,111225898316026438285582384),(1578,111225640025577860217970735),(1579,12064621012759039246370),(1580,914332989407846546),(1581,436900847076180033),(1582,53332488683585),(1583,1974302),(1584,15503900758),(1585,1950155954020950072),(1586,990912328639144093),(1587,13355929156955920621615),(1588,1044888445837303838),(1589,128106997809320),(1590,3579091724402445123609),(1591,136353804386393),(1592,963883580156289113),(1593,684613670324084766),(1594,134704335896755),(1595,134702456807590),(1596,8597218685024632193230),(1597,1053925882802675799),(1598,1089954680358510679),(1599,4624867291011779399501277671071878),(1600,12953444525),(1601,1089973376687440038),(1602,9150449805020680085568),(1603,824241750708305944),(1604,14362214486),(1605,8117342099539577962640),(1606,136903627784393),(1607,102816485163155),(1608,127557711364185),(1609,14765727957),(1610,7969808679346547925128),(1611,174243681544441050604823563028229368569885),(1612,75263159357832243644145800),(1613,106114214731921),(1614,1540279456911474719),(1615,157236001497102),(1616,11806461196059701379097),(1617,3579091724402713559069),(1618,1080994218401956011),(1619,100617059221639),(1620,102265051635847),(1621,106114617442449),(1622,120406858768467),(1623,18112759891526742782501747786997104674),(1624,13208386729564038815782),(1625,487304290122605574901487157182466651111458),(1626,599232499111751435999570624679),(1627,69521204589668203077222534),(1628,16711819465),(1629,16712098024),(1630,1121529913986039975),(1631,9187577558970112794774),(1632,2434149150677748454006948261855266),(1633,465523393786763269408622208413704097185798),(1634,1116991675178483832),(1635,12618554848791562551384),(1636,12618662937388286476376),(1637,995384038738034832),(1638,1053945129424298158),(1639,118209782366361),(1640,16175038637),(1641,13651113095330339184727),(1642,1026919682631073959),(1643,8412526040113757872262),(1644,247606446115881701997610811420),(1645,12953444521),(1646,8154375214119725007003),(1647,113643749955257346237980728),(1648,1099011914909573335),(1649,1094495120471548039),(1650,990912328102273181),(1651,7121253957703136583710),(1652,1058466323049701515),(1653,68915893003520062491336849),(1654,109413689245831),(1655,133603213631623),(1656,8412557571358731853959),(1657,153824247165813226898073070772647151149090),(1658,1630437212708159530),(1660,16711917781),(1661,7674777890850203615367),(1662,102816619511955),(1663,968374535332282392),(1664,1878064824006230066),(1665,9150675063626861543601),(1666,1080943078694838302),(1667,120410617364555),(1668,118209782366355),(1669,8523422685585472848022),(1670,614091408353126401925044396204),(1671,12953395367),(1672,118209782268039),(1673,1396179110363332663),(1674,130307631440010),(1675,1094495120404078731),(1676,810742502202212376),(1677,1053941280395296874),(1678,102816082665619),(1679,4665518767835369033858697114484881),(1680,1035941176207073319),(1681,981870484633411611),(1682,131955220815969),(1683,1121531011215491240),(1684,16174006318),(1685,1974318),(1686,8633913959255793655859),(1687,8633913996085943459883),(1688,544988887534764112),(1689,98967590600800),(1690,66498447125093785481150608),(1691,544988887534731344),(1692,6862891406993494630427),(1693,1035926881885814886),(1694,1630433370859986986),(1695,9150620988537844391975),(1696,1094502817254269129),(1697,7464827993182210142120247191535660),(1698,1360181098931675174),(1699,11806492730053185994799),(1700,968367938397724810),(1701,3506304),(1702,15828396406213748457560),(1703,9187582063669453185190),(1704,1094477526070567051),(1705,1099011913835569335),(1706,972895731106341011),(1707,86446091957479562839187482),(1708,708172432675303137889026293807),(1709,616568195199862386931206414550),(1710,100616455266439),(1711,127005875183751),(1712,837770148085809267),(1713,117660227731542),(1714,7896048723000072126550),(1715,5903665253400882323595),(1716,411078048925814595148352666896638757109794),(1717,1914089222441812010),(1718,117570471193471488694116358),(1719,7896044218846057586715),(1720,136905507037415),(1721,8966135553199758000274),(1722,188022797295683),(1723,3408000),(1724,576493741612089370),(1725,3539072),(1726,97315369525304),(1727,14362730582),(1728,13872496542763753201720),(1729,1396172513092231215),(1730,891425031574052344718489354278),(1731,936862535503691847),(1732,16616688732437931716369072554770653190),(1733,7969754632302258978961),(1734,960671696029278924051612762146),(1735,1396218700231008294),(1736,5756032695184325312527),(1737,9150233632238566301712),(1738,7140022271285145518107249622048785),(1739,1396179110363324454),(1740,1002758937318736161087940681743),(1741,614061784394123961498654203919),(1742,1121530462466654360),(1743,8412670170694258139277),(1744,9187528012779088347305),(1745,503637843795665278203456558679590902759458),(1746,1085492868750573725),(1747,8892357563211104788625),(1748,40213893342616941440632325605832384543),(1749,9150639005139001606187),(1750,38689205319406831834226713),(1751,1121529913180643528),(1752,8855419025868774957083),(1753,569518613881184313600109772952),(1754,4908937401194774354797805257343023),(1755,123314123386407213708361757),(1756,1012665177679282903948303024157),(1757,576512433309605917),(1758,13825482817),(1759,7600896313669523849247),(1760,62266542601580739373031438),(1761,62266800991119506305433647),(1762,1693423836756484184),(1763,91276150149420264703877134),(1764,136128068440738034159215693611858126782470),(1765,41376846295523683989673003941455052936),(1766,40213568967672790863403695985217888287),(1767,69521647185412536411717800),(1768,8117346603139205382289),(1769,119857237680263),(1770,8412557571358731862170),(1771,1026941673333424296),(1772,6863008500583537827867),(1773,7969817691493806317718),(1774,16175030477),(1775,316941062027693322324131659791),(1776,576512432504299537),(1777,3456780219054504776136254621986471979243552796),(1778,289708194589033360018655952924),(1779,4464621024277013389359),(1780,62870046285209169762017416),(1781,824242854582894622),(1782,564566249851307184059699069068),(1783,1117005969499889721),(1784,15839486109),(1785,1117005967486885977),(1786,4722911471757179977815),(1787,71635238106271946609098888),(1788,136905037218001),(1789,156546505898354161178027518096747805097990),(1790,330786365831175203159243917802190783504415),(1791,1040449725516931222),(1792,1427412406487388542154540009262380277995659279),(1793,7084252339178893434944),(1794,1026919682966642856),(1795,108203104088588605979025455),(1796,94908277380241950417240111),(1797,4442367700283348453833171746291726),(1798,1053948423730757738),(1799,38690090862204860699959352),(1800,7626800101776549144912080545464376),(1801,136353267327073),(1802,134156526633141),(1803,1072128614883401853247521243150),(1804,8855491099955487432747),(1805,1080963428250927248),(1806,12953264273),(1808,41210936177519131327403561079628226590),(1809,106115154387094),(1810,133606770819253),(1811,981887535050621074),(1812,977381735594729625),(1813,9187577558973267239080),(1814,9150422813660022513722),(1815,5030577370715572562877469703208991),(1817,842273747713228968),(1818,1026923531458674856),(1819,129753177890971),(1820,871584748658466996424765325404),(1821,238050575900686),(1822,6862837345655286128655),(1823,10552465453950152925215),(1824,106114214764689),(1825,810746350761476216),(1826,75264598415575460902961320),(1827,136905506807976),(1828,9187573047675984355480),(1831,66193411427284663768113183),(1832,12953428113),(1833,34759975017706603029979153),(1834,120409476669592),(1835,21270102386405180730532719012604477506),(1836,5801383221124669970696993820581919),(1837,86446239720610825192726559),(1838,1117012018358452376),(1839,599232500034174211926862971030),(1840,8412584595156257628305),(1841,9187347846252058689681),(1842,596745436358434543421679329305),(1843,995411526931406983),(1844,65893320006381431368835103),(1845,1121529913046417559),(1846,4665493997849842414181625887391775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74458880050565 0x188c3048c8303d2 0x11f46f981e98c4e 0x4fc080823100b6) (w 0x16e29c806b1cca 0x1f5c0dd84d50c1d 0x16fc61d852f0a5a 0xfec1f98c670f1e)) (q (w 0x141c1fb8a950e36 0x1dc43b9897315c2 0x236446e888111b6 0xaca2a1c8d511be) (w 0x16fe5888e2b0c12 0x16fc0d18d0f1905 0x2afc4ab45bf81e6 0xb6c16e8c4918ea))) (q (q (w 0x8c42d885430b7e 0x131c1dc81908b7f 0x2bd4393812105b2 0x30323e5c0f501e6) (w 0x1f2c16d87270ed6 0x304c09287ce8e4f 0x24cc498844b0db6 0x37141fb85491302)) (q (w 0x214717899b1cda 0x39a457a8a3b15e6 0x1dcc38d896b0ebe 0x1f2e4b98ae10796) (w 0x150c57084cd0e4e 0x304a2a1c5bf0b62 0x1b6c57a8a3b010a 0x2a54633857b078e)))) (q (q (q (w 0x36ac49087710a0e 0x249c45d883d1222 0x7a42d88e2d127a 0x11f4245848f0922) (w 0x16c11881010a86 0x399409f806b0a72 0x345456b863080b7 0xa9c18d80630242)) (q (w 0x33bc0c9406b932e 0x16ec2c38add0ed6 0x265c153831b00c6 0x303c1bd87028a73) (w 0x2cac23e849118de 0x8c429c8d1500d6 0xa9c18d80630202 0x399c0c9406b932e))) (q (q (w 0x1dac1a3c631068e 0x85456e8229044a 0x1ac2d885b50a22 0xa9c4cb831b00c6) (w 0x1ae02d8e650462 0x3cc4b4827518fd 0x8c42d78ccd01ea 0x3954152843886f7)) (q (w 0xdec68582db1bfe 0xd0c42c8607117a 0xd0a1bdc5af13ae 0x33341bd85439a06) (w 0xc721bdc2310b5e 0x89411685bf9c6e 0x398c4abc51f0306 0x2f44313853b05b2))))) (q (q (q (q (w 0x150c4eb8343068a 0x16bc666837b08fa 0x9d468f437b8462 0x8c41a1896915af) (w 0x2eba4b4c37b13ae 0x147c0c18bbf02b6 0x189c0f68b1119d6 0x2c4e4eb8343068a)) (q (w 0xb6c16e81e50a3d 0x37ca5a3c9d70686 0x25a423e85bb1626 0x4fc080823106f6) (w 0xdee035805b1cca 0x1e3c14282751621 0x141c3a583fb0bc2 0x237446d877112e6))) (q (q (w 0x255a4b4c8df11b2 0xd0c4eb8b1118fe 0x275c5b84957868a 0xf5457e83ee975f) (w 0x2ebc31885a50d5a 0x60c313849908e2 0x255c0d0827503da 0x33342da80f501e6)) (q (w 0x255e1a183450b62 0x8b40c1874516e5 0xb6c5a38ceb1caa 0x21642f9896912ae) (w 0x16d44eb8343068a 0x16c466685430b62 0x37843c749578462 0x36cc588874519d6)))) (q (q (q (w 0xd0c31381ed0ace 0x11f411885b513ae 0x404732806b12ae 0x150c1bd805b027e) (w 0x1ac1bd85b1199a 0x16e1188e6500b6 0x1ae588829f14a9 0x4fe2da805b0fed)) (q (w 0x175414fc4230685 0x28a454f8c6686f7 0x1fdc2d88957900a 0x2b843b884cd152a) (w 0x200c1bd81e908fa 0x16c3f88231027e 0x25a62da87f686f7 0x8c438f8b0b00d5))) (q (q (w 0x1ffc3fa8e5680d7 0x1ac40385db0922 0xdec405813f1006 0x169c4ab406b80b6) (w 0x314a4abc8030fe2 0x1b640cd824f1726 0x17cc2fa85f705fa 0x15244c083f70f4e)) (q (w 0x13341e58957100e 0x1fa43fa8d3715c2 0x25ac39d84910ffe 0x1ac4048771152a) (w 0xdec405813f1006 0x324608406b80b6 0x33bc18d831905b6 0x8b467342fd854e)))))) (q (q (q (q (q (w 0xfec3188bc70efe 0xd0c5708973099a 0xdee17e8b8d100e 0x15243858ad70efd) (w 0x92c400837b1016 0xbf45c688070686 0x200c118810100d6 0x32321bdc05b027e)) (q (w 0x17cc5e68c6b0822 0x188c51485bb03da 0x1fe44058b130c4e 0xdec23e84850922) (w 0x20245c6813f1006 0x404118834305fa 0xd1a02dc06b00b6 0xc6c112822901a2))) (q (q (w 0xa9c6a8899715ba 0x20458789a880d7 0x222c3f08797024e 0xac238837c827f) (w 0xdee116827e868f 0x220a1becd6f1aad 0x5da4abc7cf0252 0x15245354a558102)) (q (w 0xb4069856e94d7 0x333c23c847705ba 0xde40e84afd81e2 0x2c4e01681d0961f) (w 0xb7421481e7165d 0x320a5b9c0f108ee 0x14f25ffcb11196a 0x16ac3d8453d893a)))) (q (q (q (w 0x1dec6f087a0981b 0x304602d8aef15e6 0x1e846088dbb0f3d 0x1ec261dc05b0f56) (w 0x38a41a44c7f8b62 0x108e4ff8423197a 0x127c24e8daf1075 0x17f421185590a6a)) (q (w 0x19fa211ccbb13fe 0x16ac44887e713a2 0x233a33fc5d50696 0x36ec3f3483b8b62) (w 0x1a7433f84231122 0x3702646cc3b1822 0x30441a585ab13a2 0x16d46df4cb59876))) (q (q (w 0x370c61d4cbd9822 0xd40e84ce78b62 0x6041a4811704ea 0x10a42168a2f151e) (w 0x3c466782dd109e 0x393c3e5484f8462 0x395a3e5c4830c1a 0x28e44ee81270fa6)) (q (w 0x7f470e813e8fa7 0x37143e98b051c32 0x323209fc96b0ebe 0x1f4e65e8cb50f96) (w 0x30443e98d6f15e9 0x2a3e12c870a8fa7 0xb745b98b0f08f1 0x176c09f4b0f81e2))))) (q (q (q (q (w 0x223472b8888827f 0x11f409f888710fa 0x1f4c6678285161e 0x8c465e8ce70b76) (w 0x32342ed8c3b1822 0x6046b1413f996a 0x2bc44a287d88fa7 0x32f467385ba8fb3)) (q (w 0x8c46088c3b0cfe 0x223c64b88828cff 0x2054443887d0f9e 0x1f3e4ce89f70fb2) (w 0x1f9c4e98bbb03d1 0x27dc57a8af10242 0x8c43e7869d133a 0x2eec4f98bf0991b))) (q (q (w 0x7a424f849d0942 0x19fc3e78c8d1122 0x4fc65e8c110d3a 0xdf233fc2311876) (w 0x2c9c393437d8fa6 0x16ec3e5837d15fa 0x304411887cf196a 0x339c4ce89f71876)) (q (w 0x4fe09f867f197a 0x2a721bec507158d 0x1a761d2867f83fa 0x25a2211c5d50845) (w 0x2c3c4274727827e 0x8c423e84830ff2 0x317c4038e571016 0x30442ed84231016)))) (q (q (q (w 0x1ffc3fa88011876 0x108e09f87271006 0x134c3fd8bf10fed 0x12745dd8ae1099a) (w 0x20040f4847d093e 0x127e09f8c5e83d3 0x7a439d8a6b1015 0x127c401880712d6)) (q (w 0x38743bf87270846 0x304461d813f0f8e 0x325c476413f8462 0x20d448489230fc6) (w 0x261c11e41e9916e 0x2e0c50186f28847 0x2ecc4cb8be90a82 0x127e1a189d7054e))) (q (q (w 0x9fc1bd82250b7d 0x60c1a1849f171a 0x16d43d8449f868a 0x2be4313454180b6) (w 0x1c9e4c48a6a8b7f 0x15043de85bf0f8a 0x7b413b87c107f6 0x16c118877b093e)) (q (w 0x307224fc13f0686 0x894318831d099a 0x9fc1bd8a7513a2 0xd0c11885a90b6a) (w 0x1c7c6e74541827e 0x48457a45bf93ae 0x16fc13f8225063a 0x4fc1a182310a82))))))) (q (q (q (q (q (q (w 0x19f4419899a8a83 0x29744e481751c16 0xc7453a89d10242 0x16342c0857f0b62) (w 0x43c3138a671a06 0xd141258b4705b2 0x7b40d081a315de 0x9dc24f81e51766)) (q (w 0x127e09f83430a82 0x9d468c8c7f1999 0xd1424f818104de 0x4fc02d82310686) (w 0x16a413b85be893f 0x127c4b445418686 0xfec1bd85088b7f 0x2d1a284c77f100e))) (q (q (w 0x1f2e1a28627021e 0x152471080f1168d 0x6840f687cb1016 0x201c2df88030a12) (w 0x1e8470e83430a82 0x8c402d813f093e 0x4fe1dc89a080b7 0x127e3e0848511b9)) (q (w 0x1e3a284cc7b11b5 0x19822a0c77b090a 0xb1c06145bf87a6 0x1986118892e8187) (w 0xafa290c5210a6d 0x51455042bf8312 0x1f3e4818a308a6f 0x25b23e9c4ef15e1)))) (q (q (q (w 0x32c4a448018baa 0x213e32089989067 0x29aa497c63918a5 0x146466049878c72) (w 0x13d627a89e89313 0x272235dc51b0d75 0x18fc38544ef89de 0x6660cc83e88e17)) (q (w 0x2b521f4c18d0da1 0x13b46ca46d189d6 0x1bd627586f489db 0x330a4ccccdd0639) (w 0x13ac64b44f189e2 0x1aa631e86a889d7 0x37f24e4c63d1595 0xd7c1de44f389e6))) (q (q (w 0xef63b7843708a2 0x3c3818c410ddd 0x134c3be49e98cba 0x15243854a318f22) (w 0x29ae2f98b8a8e17 0x131a565ce1b0685 0x89410a413f827e 0x33345858d3295ab)) (q (w 0x16ac4604af992da 0x2c3e2d888c095fb 0x221252aca550f25 0x2bd409081271592) (w 0x17742bd4b838fb6 0x2ece02d87fc971b 0x333418e8ca514cd 0x48444289d315f2))))) (q (q (q (q (w 0x1f6c56d81271992 0x1e4c0c0817f18de 0x1bdc51d80811182 0x8c4469899d13ee) (w 0x16c5878bb300b6 0x2c3e02d8b0e95f3 0x2043c9817f1705 0x16c57c8bb31476)) (q (w 0x130c1548c5895f3 0x29525c1c5f1098a 0x16c3fe899d13ee 0xd0c675831a94ab) (w 0x28fc0908127110a 0x5fc3fe8af50fb6 0x295602d8af914aa 0xd1257ccd751159))) (q (q (w 0x1cfc4b14a5594aa 0xa940ca473f925e 0x220424188849767 0x600082969103) (w 0x22344038af10fc5 0x14bc00d860e852f 0x7f43a84bf1962e 0x30462dc8a748ea3)) (q (w 0x1dea53eca7d0fb5 0x1b4a60ec49107f6 0x68c5eb4c3b8a56 0x3106093830e97af) (w 0x2d825c8cb9106c5 0x29541d34b6188fa 0x150e666854294ab 0x60c5d189e9139d)))) (q (q (q (w 0x2b5c5658a670b1a 0x2d1c07880f501e6 0x150c2ce89d70496 0x150e1a2834314aa) (w 0x1444035c06b0429 0x14e418d80630b62 0x14e62a182a7132e 0x25b471985a71999)) (q (w 0x18c03545439616 0xa9c4cb85110636 0x1ae29c85430b4e 0xd0c68182431479) (w 0xb6229cc06b0b66 0x14e41538997048e 0x2c12035c06b0b5a 0xa1432687fd1ada))) (q (q (w 0x24bc16c82bd0b22 0x6bc0d981bb0c2e 0x1d4436989510e82 0x7f434487730c6e) (w 0x22c441488f91276 0x23ec47b88ff11e6 0x2bfc5884247910a 0x21642f982468a73)) (q (w 0xe9c02d83430496 0x91e1d38b0f00d6 0x24ba2a1cc1112e5 0x31dc5c5459d97b6) (w 0x16e44624245848a 0x91612283428ea3 0x91c6408bd70ea2 0x120c699475180d6)))))) (q (q (q (q (q (w 0x1e724e7c823198a 0x1fda4f4c8ff1352 0x16cc3a84a3d9c7e 0x1c2c3bf4751848e) (w 0x23ea385c80b0ffa 0x295649288dd0906 0xd0c5c583330f9d 0x28f40bf89e91902)) (q (w 0xcce4ce89c313ee 0x238446c8e5711a5 0x176c19988ad11aa 0xa5a199c511170a) (w 0x267453a89f702fe 0xa5e19988fb12e6 0x273a199c8811121 0x2e1414b8c8119b6))) (q (q (w 0x1d442d985b90a22 0xa5e1a2824700d6 0x2fc23a8cc811a65 0x15244b185070bea) (w 0x320469d8a2d1a36 0x2b844b983cb07ee 0x1c6c4a88dc50ea2 0x16e446747cf8ee6)) (q (w 0x1f3c0d382449103 0x118c0358bd71102 0x1d9a122c297048e 0x9ac2a147cf8bee) (w 0x16cc12288fb0686 0x395c4634245848e 0x371466d87511156 0x176c3b9888112a2)))) (q (q (q (w 0x9142dc8511170a 0x2e0a2a1c2470b66 0x29d40bf899b085a 0x23ec5708973099a) (w 0x1ac12285b90a86 0x91c14b85b30a22 0x1d3c2f24245868a 0xb741428411035e)) (q (w 0x15240788ccf08ee 0x222444587ab0a0e 0x2bc43d04543911e 0x6bc50e474f94fa) (w 0x1d4623c82dd06ca 0xf1430749cf81e2 0x14bc60e801b1a62 0x1d3c283817f0a5a))) (q (q (w 0x273c3e187bf0f72 0x124423e84630a92 0x26744fb848d0912 0x1dcc38d8771152a) (w 0x32042928b8a8e9f 0x24f40788ccf08ee 0x11f424885430e9e 0x91c14b85b3048a)) (q (w 0x138c563454380d6 0x1f6c471874f8242 0x1ff4578894515ea 0x1dc44fb8a950e96) (w 0x23e447e8507133a 0x16cc2a1888511ee 0x14ca2a1c06b048e 0x10441b285e5132a))))) (q (q (q (q (w 0x2a224cac47708f2 0x251457a8e590e9e 0x1c6c405899501e2 0x1dcc4fb8a950e96) (w 0x23fc283899d0ee2 0x246c49389211122 0xa5c2d9806b0a86 0x1ae122847d048e)) (q (w 0x1dcc38d89cf1be5 0x16e446085b908fa 0x2dcc640875c8a87 0x240c49e817d199e) (w 0x150c467474f88fa 0x1ac5c2874f0b72 0x91c14b85b30a22 0x2e14491406b848a))) (q (q (w 0x6bc0e1897d1216 0x11e464082dd06ca 0x245c48e894301e2 0xd122a1c47d0a22) (w 0x16cc122854300d6 0x2bf4035c247052e 0x1ac2d683a700b6 0x16c2da88c080d7)) (q (w 0x1ac2db806b074e 0x9161528d0880d7 0xe52123c5071329 0xaa407985ef08b2) (w 0x282214bc431181e 0xbec4a9439581e6 0x2ac03681848a87 0x79c0e8474f815e)))) (q (q (q (w 0x265615382da83cf 0x282a4f4c3f11b0d 0x3c41234a2d81e2 0x1bd626986f4848f) (w 0x226439e83b91129 0x1bd644b88a70dea 0x28f60338b37098d 0x11cc4f9840307dd)) (q (w 0x22c1dc84cb098e 0x227c56bc895158f 0xfdc0428dc895ff 0x28ec57a85f509a2) (w 0x2c3e4c08ae11a6e 0x22744498aff1132 0x152454787891032 0x395c02587f3074e))) (q (q (w 0x226257fc89d1126 0x5140a687d10da2 0x206c07c8aff16e7 0x2bfe3f987ad0922) (w 0x228457f82a51291 0x79c045874e95ff 0x2af444a83f115f6 0x2a3c3c4837f1a6e)) (q (w 0x1eb424888a10a92 0x79e57f881b074e 0x1d3e3e884eb1131 0xc6a55ec145029a) (w 0x1fcc6d688990296 0x79c1528245112e 0x2cdc0b541e78f5a 0x2bee3e8817b00da)))))))) (q (q (q (q (q (q (q (w 0x206c5b98ac90dea 0x2bea37ac0f101d2 0x206444e889309d6 0x226451e831c95f7) (w 0x2a3c3c4881b15f6 0x290445388a10a92 0x2a3c3c486f5132a 0x22841d387f30a92)) (q (w 0x22744498abc947b 0x5043a74abd9032 0x28f455e881b0296 0x1e2437a8995114e) (w 0x206444e8893151e 0xe9c3f988a10a92 0xe9c39387888deb 0x1f440bd8d668e4f))) (q (q (w 0x226421c84eb08aa 0x2af440c889d1126 0x8246ea474f914e 0x5ec5974a3d863a) (w 0x109c51e803f17a6 0x229c55e87270e9e 0x3c423b881b132a 0x11f424188971482)) (q (w 0x227c1d387f30dea 0x79e03581e71142 0x254c54782fb0ef5 0xee446346f58a92) (w 0x200c17d894c8e4f 0x1bd637a87bd0f2a 0x1f0a3a7c67702ed 0x1ebc3d187b9161e)))) (q (q (q (w 0x2e4c62a494d8f6a 0x2b8439d85f3099a 0x155255ec96b1302 0xe9c55e87bd05f6) (w 0x13ac3e1455583ce 0x1ebc3d0879f0f6a 0x24623cfc7b90f46 0x200c3ef88e909d6)) (q (w 0x2bee41688b31202 0x141c1f9860f0a59 0x1efc4da871b010a 0x2e8c4b587731476) (w 0x1ee412b879f0f86 0x12442418ac90f42 0x1d3a307c48d0912 0x30743bd89b50102))) (q (q (w 0x183a3a7c49104ae 0x1d3c6f987bb158e 0x183e2488c6f0f42 0x53403189970f3d) (w 0x183e248860f028a 0x114418e8ca50c65 0x1ca43cf84391746 0xdbc4e983628c67)) (q (w 0x18cc2138df30e53 0x11e423b84910f76 0x1e7a319c47d18de 0x14943198145029a) (w 0x183c4ca847705b6 0x24f449f82450cba 0x155423e849118de 0x1fea2aac1e7074e))))) (q (q (q (q (w 0x183e40487f90eee 0xc6c10882091a19 0x18ce5648209863a 0xc82104c9950411) (w 0x24e07481930126 0x24c18d82a51415 0xc86152831a8127 0xc7418d82a50325)) (q (w 0x155431980928eef 0x265c57a860e8127 0x2af41d3460f81e2 0x183c4ca8afb127f) (w 0xe9c0a2814d00c6 0x24c090855503ce 0x4840748b888c1f 0x1b740a08afa81d3))) (q (q (w 0xe9c0748995127e 0x52c55e86dc81d3 0x79c049860f01d2 0x2cba049c555074e) (w 0x10e51e89f30086 0x3a66ed8d8b030d 0x1dda0f3c0f10465 0x2bd43fc42338c66)) (q (w 0x1fe2319c0f10c1f 0x74416e493f9b9a 0x11dc21c845501d2 0x5343198995127e) (w 0xe9c0358009028a 0x50449f46338242 0x265450582450296 0x120c119863303ce)))) (q (q (q (w 0x15541d3809308fa 0x2a542578a9c8127 0x1dc462d8af51246 0xc6c48e81f3054e) (w 0x1b443f18ba3063a 0x133462d423391da 0x8cc18e8067098e 0x1ac4528943100e)) (q (w 0x232a119c093122e 0x30bc39e85558772 0x3c452a8ac9100e 0x824004806b114a) (w 0x8263bb80930466 0x1b444a180f114a9 0x1f8c47681e9132a 0xe9c0a2814d100e))) (q (q (w 0x5044ca8db483d3 0x7a437780c90296 0x24e04983a70412 0x2b8444a84cd0d19) (w 0x395a104c89903d3 0x254c17d87b90f5e 0x18ce4a087148467 0x1e245808ad71131)) (q (w 0x1fcc2a48491151e 0x227c450887b0f5a 0x176c4a687a08d1b 0x8ce4a9823305f6) (w 0x22244018b0111d1 0x2a2458087a08da3 0x1b4411984911c5a 0x1eec56387b08467)))))) (q (q (q (q (q (w 0x1ee637a895305f6 0x1e843a78ac71be5 0x231a3a7c4910f76 0x1bd43dc8903158e) (w 0x3e434682330e9e 0x2404983a700d6 0x2c04104468d8096 0x826241887b0fe6)) (q (w 0x1bd62418abd0da1 0x131c20884cd0e0d 0x120c55e47078996 0x1bd438383b9118e) (w 0x3c40e084830412 0x24c1d3806b0d1a 0x1b46e88aaa8413 0x2c0444c468d82f6))) (q (q (w 0xe9a37ac87b0fe6 0x32ba119c04b0466 0x24cc17c82f50a36 0x213c62a83f31262) (w 0x1b1c39d89b50e36 0x95c4b587730e2a 0x2af4244848d0a92 0x231c045868c8e0f)) (q (w 0x34dc3ca84cd07e2 0x1a361d38de115c2 0x2aac0208b711ba1 0x22c0bd806d0152) (w 0x1d3e48183f112ea 0x95c5cb868d0fbd 0x1af41f5468d874e 0x12d44a089150dfa)))) (q (q (q (w 0x222427b874f0b62 0x7ee12b81fa87d7 0x10440fd83eb118d 0x11f424181c108ee) (w 0x200c47481390d1a 0x95c11987071112 0x8241d3806b0dea 0x1ca444a42338126)) (q (w 0x70423b8479084e 0x227c0f4847d0906 0x11e42168e5e87d7 0x11f424181c108ee) (w 0x2712346c3a7157a 0x1af626684e31282 0x1af437ac727098d 0x1ca4463472784ae))) (q (q (w 0x11dc3a7c479084e 0x1c9c23e84830382 0x8cc1f5868d1206 0x24c1d3806b0412) (w 0xedc33f88a28413 0x395c26684c7074a 0x1c1444e889309fa 0x8ce3b88a9512d6)) (q (w 0x1eb41f5c0f11411 0x11f424184910382 0x19fc11988948cff 0xe9c3f98b011132) (w 0x2284035881b10f6 0x8ce104809300d6 0x1ef233fc707074d 0x213c0b482fb02f6))))) (q (q (q (q (w 0x34dc363894112ea 0x1314063896b0e2a 0x702346c2570d7a 0x11f4241893d07d6) (w 0x1b7403586d10d1a 0x8cc10480930cfe 0x2fcc4514209874e 0xfc444a85b107de)) (q (w 0x22744498d371cae 0x8ce3b9871b0a92 0x13dc2e3856d0b29 0x12242a484b9096a) (w 0x10b42b743eb891a 0x104429683eb1132 0x3c423c847706ca 0x120c24881c10f5a))) (q (q (w 0x1bf438d823308fa 0x25ac4ce87730e76 0x22842a4889d1126 0x484032805f0012) (w 0x15b658087f28467 0x260c612869d1145 0x133444a856d1132 0x22744498ae11cae)) (q (w 0x15b63b88a9501a2 0x11f424184770381 0x324068856d0cff 0x21ec1d382331036) (w 0x2e1c42742339142 0xc8c26783f70db2 0x34dc50786c7064a 0x15b64b5871515c2)))) (q (q (q (w 0x22cc416812111d2 0x8cc38388891202 0x24c1d3806b0412 0x1a340a386328d1b) (w 0x24c10482330e0e 0x23a2346c3a700d6 0x149467083131396 0xb6c2b781fd050a)) (q (w 0x10442d88511122a 0x3c427b8477118e 0x120c49e81fb0382 0x1c1c444868d08fa) (w 0x8241198121074e 0x7ee004806b0126 0x2404459882d0ad9 0x13de1d387071112))) (q (q (w 0x13dc47481430c65 0x1b7406480d10cfe 0x82411981210e0e 0x7ec1d3806b0126) (w 0x3240f3865c8287 0x82623381c083f7 0x8ce4468b0111d9 0x5d41938ddf1945)) (q (w 0x131c27189dd0fc6 0x27dc40382330aaa 0x1ac45283a7133a 0x8ce0a18093111a) (w 0x13de0908af5100d 0x201a119c1430466 0x155644688ed1602 0x16c448e8e1916e9))))))) (q (q (q (q (q (q (w 0xe9421989231196 0x2b8426684c7098a 0x79c217867e8adb 0x15b4241894314aa) (w 0x13dc377806b0aaa 0x245c04983a70466 0x2c0443d40938286 0x7044e787ac8287)) (q (w 0x7a423e84830922 0x1dcc38d81431132 0x24ba0a1c8a10fe6 0x2034329876d0446) (w 0xbe417a844b0db6 0x24c4499837f1302 0x1dcc38d873b0a92 0x7a64b5875f1b8a))) (q (q (w 0x2b841f983f70da2 0x39643d042339a6e 0x251454444f781e2 0x155607887a11c5a) (w 0x15b650e81af05b9 0x155423c83650da2 0x11f424184910382 0x26744fb806b0466)) (q (w 0x1bd2119c7730e36 0xfcc1fb84cd03d2 0x2baa319cd3715c2 0x10b43df87c30a0e) (w 0x13141d283bb0822 0x38b42718af5098e 0x27dc07884f70f42 0x1dc43a58a95133a)))) (q (q (q (w 0x1dcc38d87510777 0x120c0e0849108fa 0x1d3c33f468d80d6 0x1a34481893d01e2) (w 0x18cc23e84830382 0x1a5403581430466 0x1c6c2b641438126 0xfdc0f442338ee6)) (q (w 0x7a669b8ae107e6 0x23aa2b6caf5190d 0xfac2d98a53135e 0x287458b81af0a2e) (w 0x11dc23c841106ca 0x120c248856d1afe 0x1c6c49881e908fa 0x26743b9873b0dfa))) (q (q (w 0x231a1f5c54912d6 0x21141f586338b72 0x484118806b029a 0x1a3657a87f287d7) (w 0x15b423c83650465 0x11f424184910382 0xfac346863303d2 0x50c090809300d6)) (q (w 0x8ce11888448287 0x19721f5c0f30ea1 0x12440e083eb145a 0x8cc0f4847d0906) (w 0x8ce31987730e36 0x50c049806b0eee 0x12440fd8a0a87d7 0x206c36e81e90906))))) (q (q (q (q (w 0x2b84701889883f7 0x183a0f4c1e90c67 0x11f4241865d88ee 0x37d446c41e983d2) (w 0x1a3459284768d1b 0x7a447487df09a6 0x324090814b0282 0x1ac0a181fb01a2)) (q (w 0x24c0a1823307d6 0x138c262414380d6 0x1e9c192876683d3 0x1b1c17d8ca11832) (w 0x10405441fb92d6 0xfae2dc88ca8467 0x2ed2049c1430126 0x141c2bb84430b22))) (q (q (w 0x7cc10889271242 0xc7415e8285054e 0x2a543a5884f0636 0x25ac3b887150d8e) (w 0x28f40e98911107a 0x249442e891b1226 0x27dc4a341438eee 0x233a34ec99d0d1b)) (q (w 0x1a7427184c70772 0x217412b8ca30fce 0x224403588a9124a 0x24c03588a90286) (w 0x15345318d428d3b 0x19d439a819b0476 0x26b450780830672 0x22ec41e880b0272)))) (q (q (q (w 0x25ac39d80b31222 0x1a24351899d13ee 0x224438a8323064a 0x1ac454885d04ae) (w 0x24846d58b748d7b 0xe9449388cf076e 0x23c42718c250fda 0x95c65187e70d7a)) (q (w 0x224403588a910ba 0x24940a1869d0e06 0x1ac04988a91236 0x1a762a68a208287) (w 0x50e04988810285 0x1f9a35ec3250ca5 0x2d8425a46f589c6 0x1c0e4ce86fd15c2))) (q (q (w 0x4840498af51015 0x32432b40938286 0x195e230816c8287 0x24a383c779148d) (w 0x113c65b472798be 0x182a39ac43906b6 0x16ac3ea46578cae 0x120c570874f89a6)) (q (w 0x2b2434a83a7127e 0x6340c785e48ea3 0x7cc2c685788ef3 0x5d418e8631095e) (w 0x215441c891f1c02 0x1dc454a86f713ee 0x13343b989511b8a 0x1ee64ce89c309fa)))))) (q (q (q (q (q (w 0x1bdc3dc88551231 0x7cc3c047b9933a 0x141c18e86310f03 0x1ee446c88df11b6) (w 0x26744e184fd099a 0x299a3dcc771152a 0x28f418e81a30f02 0x236c3ddc5070f03)) (q (w 0x120c46c88d711be 0xe9c3b88a950f72 0x2b23dccac914d2 0x169c3dc47ed82f6) (w 0x1d4639380930ea2 0x1ee604985ab117d 0x91c3f247518ea2 0x11f424881290f3e))) (q (q (w 0x29243a78ae115ea 0x1dcc57d8da90e36 0x24c2d38695074e 0x1e02123c7510e4e) (w 0x1dc454a850713c6 0x68c32b862e8e9f 0x1e5c32bca3d00da 0x1e6a3c0c4cd120e)) (q (w 0x1e523cfc90f0cae 0x1e7c3a789030cae 0x2b842668de10f02 0x275c3dd4657874e) (w 0x1e5c3f687be8e9f 0x299c2e885d30e9e 0xc6c02e8061053a 0x12443b88a95063a)))) (q (q (q (w 0x11440b645d19bc2 0x3c423b843908aa 0x1e6c3e1874f80da 0x1d3c3ca47818012) (w 0x37843c085d1127a 0xe9c32b847d0922 0x1d4439380090126 0x16b40494247848e)) (q (w 0x24c2d382470ba3 0x2682123c7b91592 0x106c0fa4657848a 0x91e123877683eb) (w 0x2284453897d1145 0x16ac42a88cc8e4f 0x1d4670089ac8e9f 0x120c4ce86f70e9d))) (q (q (w 0x24c123806b0382 0x1fd40fd87f08f03 0x22544f387b10fd2 0x3c42d5899d13ee) (w 0x7ee57084d1099e 0x24c03586d10ade 0x15542b7479f8012 0x27dc3c0879f0922)) (q (w 0x1e061238009133a 0x24a39ac73501a9 0x17443c047bb8b4e 0x63458288148f03) (w 0x9544d847ed8316 0xff44508889122a 0x1fb420983690032 0xe1425686870dd6))))) (q (q (q (q (w 0x70457c846908ce 0x1a2432d8e0887fb 0x20c43a888048827 0x16ac142887f0826) (w 0x27dc28880091ae6 0x26743b989511b8a 0x104e1d381c10906 0x104c256c5ab118d)) (q (w 0x2c1425787488827 0x104a257c4cd03fa 0x1494317441380d6 0x1bae16d80d50d0f) (w 0x133404981fb0b56 0x23220fdc06b15c2 0x91c0fd44af895e 0x1d262d5887e83f7))) (q (q (w 0x12bc38181390fed 0xb6c14287490b56 0x1e0420984910aaa 0x2a544ce89f70126) (w 0x12be12383a70ee2 0x104c25781fb0da1 0x16b412380930f02 0x3520fdc7bb0126)) (q (w 0x104e079876b0b56 0x267437b874f0381 0x12be03582470126 0x7ec25784131341) (w 0x397c33f44138126 0x12440e0855508f2 0x27dc209847d0906 0x91e123806b133a)))) (q (q (q (w 0x207c154876b0be1 0x91c04985110b56 0x7ee2e887bb03f6 0x7f42838a9f0aed) (w 0x2b844758a95099a 0x220c47485a70ee2 0x704694848311de 0x30ea123c09300d6)) (q (w 0x383c30a8c67066e 0x18bc31885f30b1a 0x2a544b5875f0906 0xa62209c1fd0ee2) (w 0xc4417a82f9049a 0x104c5a5876d144a 0x13342d388eb03fa 0x23943448ae10cb6))) (q (q (w 0x34a424185db1106 0x23a444c82cb0382 0x7ee0fd87b88533 0x12be03380090e79) (w 0xc722e8c6950eed 0x228a257c777095e 0x13345248a9506fa 0x2b843b987710b4e)) (q (w 0xc6a34ac8a1114e 0x19c18e46d1832a 0x131c5d586d10ea3 0x7ec57084cd098a) (w 0x1efc07880e88da3 0x28bc28f85e50a0e 0xc6c4b689d7050a 0x3a63b98a4908fa))))))))) (q (q (q (q (q (q (q (q (w 0x3a448180431279 0x104422884e3119a 0x11f403584cb098e 0x1d442d585a70922) (w 0x7ec36884af0cae 0xdf43df40438126 0x822074c7bd0f86 0x1dac2b7437d81e2)) (q (w 0x104417d80e906fa 0x2b8426684c51702 0x267437b81fb0d2a 0x1dc454a87731492) (w 0x1ac02180930b4e 0x3c41dd893c81d3 0x11f41ca89a10ade 0x19fc27184f686fb))) (q (q (w 0x120c0e08491098a 0x12441be81c08777 0x10c03580e90906 0x10e04985ad03f6) (w 0x10b44ce86f70411 0x1314208806b1592 0x131421681c10906 0x1ac0fd80431592)) (q (w 0x70421683ba81d3 0x267457089f70906 0x10c56480e9099a 0x702021c06b03f6) (w 0x120c248867f0aaa 0x1f9442a87d681d3 0x2bd43fd41fb89a6 0x2b844ce86f703f6)))) (q (q (q (w 0x15b42d5873483f7 0xbec0fd84630413 0x18cc57084cd1702 0x1ac4d08121028a) (w 0x10c0a180430126 0x484104860e83f7 0x124424180930086 0x34432e437d83f6)) (q (w 0x10c090837d0192 0x3260fd848308fa 0x3240a5814d1711 0x91a064c0430242) (w 0x1bdc04981c10e9e 0x7ee064806b133a 0x54c04985ad0f3d 0x7ec3dc80c90086))) (q (q (w 0x1244090820882a7 0x10c0a984830382 0x54e03580c90126 0x54a0fdcc630e1d) (w 0x2b920a9c0430286 0x119c36284111432 0x8264ce86f7168a 0x1b740fe84131749)) (q (w 0x91e38688171036 0x2b842668b6d0411 0x1ac0e081530126 0x16ac57242098192) (w 0x34457084cd16da 0x54c04980430412 0x225417d8b808413 0x1ac2b7837d8ada))))) (q (q (q (q (w 0x16b42d584630242 0x10c57084cd0286 0x82604982090192 0xe542d6856d0add) (w 0x11f424184910382 0x10c090806b0412 0x169c0a980c90126 0x18c4cb40c98126)) (q (w 0x2b7406889a102a7 0x82628880c90086 0x16f4123804b07f9 0x1a8c4f28121141e) (w 0x133c26689730d12 0x25446e2829915c2 0x70424183a70ee6 0x24c03585ad0286))) (q (q (w 0x50e10480c90086 0x13342d5837d0dd5 0x118c049812115c2 0xa660a1806b0086) (w 0x1334074868705b5 0x1a244c685550e06 0x10c09081430922 0xa64104806b0f72)) (q (w 0x10c0a689a081d3 0x1044233414381d2 0x133412380650986 0x4843b98ae113ca) (w 0x1ac02180e90906 0x1ac0a183a70382 0x33c06885f08287 0x29f465187ac8413)))) (q (q (q (w 0x92c57084911c5a 0x35041c985d901e2 0x137c4f98629156a 0x1940a384c3099a) (w 0x338456e8a35032a 0x1ac0a1842d01b2 0x144407482090126 0x24c2d680430192)) (q (w 0x107c6fd40438f76 0x3262d588ce80cb 0x132074c0430126 0x10e455f414381e6) (w 0x1cf2123c0050802 0x2e9a14cc009029a 0x35a1bec35f07aa 0x10bc54640d781e6))) (q (q (w 0xeee1dc829881e7 0x1bca1fec59112f1 0x8ac03c440184e2 0x12be05480af0827) (w 0x3921b9c3731251 0x2ab443044f7818e 0x155601c86808a3f 0x12d601c81390969)) (q (w 0x352a2b6c9450df6 0x6e434f460f9386 0x158431346338072 0x197651a8b908caf) (w 0x2b8225ac4b50fed 0xdd44d5467f8072 0x26c06585f086eb 0x2bc43fb468788ee)))))) (q (q (q (q (q (w 0x26744fb80390faa 0x27840b946958072 0x1a043fb469f8072 0x1a0601c8a170606) (w 0xba27cc35909f1 0x2dfc34146d1835e 0x27fc34046eb8a22 0x18fc32188a48d03)) (q (w 0x1cf670988c08e07 0x1a52375c5a90dd5 0x1bae3758695942a 0x17ac32ec65d0a21) (w 0x22fa3a7c35b06b2 0xe44ce86fd096a 0x13343a8c73d096b 0x148c5b8874f0822))) (q (q (w 0x3312291c6eb0c5a 0x1a1a375cd330c76 0x14fe23a8b0d0a7e 0x14fc3a7c4110ea1) (w 0x14fe27c8303099a 0x9c4208856d11cd 0x13341a18b0d1426 0x2c2c2d4806b0c0a)) (q (w 0xe429f86810a46 0x1a1a29fc69509f2 0x18e4403456d8cba 0x18ec47c465d9016) (w 0xc0c1d381fd1b56 0x285425a46958072 0x13343a7856c896b 0x14fc27386030606)))) (q (q (q (w 0x9c42ec45238a46 0x148c39e806a8a7f 0x231a291c0390d02 0x1c6c46788cb162e) (w 0xd9428280390ee6 0x285418184750d0e 0x15b629185af0b4e 0x169c2b684110969)) (q (w 0x285225ac523099a 0x12d4035856d8b4e 0x12d601c86810a46 0x25c401c8a151c71) (w 0x5fc6554523942a 0x12d64ff84b48d03 0x2292343cc5d1129 0x19fc460474f9346))) (q (q (w 0x1dae5fc833e8ea3 0x2c9a29fc5a10a7d 0x230425a873d0072 0x1dde01c84fc8ee3) (w 0x1dc42fe84570d05 0x1dc424c8baf096a 0x6e43c244b5896a 0x81c3ae47718f2a)) (q (w 0x355462347818546 0x1ee653488568f3f 0x1a1e4608df30d0d 0x1e0618e87810635) (w 0x1eee03680730429 0x26dc0a081930631 0x2a3dcca690f72 0x8340c9400b8a6e))))) (q (q (q (q (w 0x1fb61758a1e8a6f 0x217622884571619 0x21d2440c24b1a89 0x21fa473c9170372) (w 0xe43b94903896a 0x241e01c8af48ee7 0x22fc3ea87f70252 0x1b22498ca171227)) (q (w 0x2194690884f0fda 0x37bc46588c70a92 0x16a446546c9919e 0xe44678de70fdb) (w 0x219401c85b7074e 0x1acc6f1833a927b 0x1a24128824d0d8e 0x37bc69089c912d6))) (q (q (w 0xe4461881d119e 0x55425a85ad074e 0xe449e8931142e 0x21241ba87b8896b) (w 0x12d450b86c90d0e 0x275c5b884e7099a 0x219449e89311206 0x374c0c944b5912a)) (q (w 0x17a418c831b041a 0x290c1a146878862 0x1a1c2f882ab0d13 0x145442e8b9d0d06) (w 0x240c25a89d70b6e 0x148e01c85228d0f 0xd0c13b82711c69 0x275c28885bb173a)))) (q (q (q (w 0x16a450a89128d93 0x240c25a86870d92 0x15f45cc468789f2 0xe457145878b0e) (w 0x10c42f48e268d93 0x1f6c61e87fc8f73 0x27dc4e184fd11c6 0x9d44e8823d0d42)) (q (w 0x2c3423e83430496 0x7cc10586f30f72 0x1a0c1ee83d30b16 0x2dfc27c8a1509d2) (w 0x169c1d38587173a 0x133434385af0b66 0xe425a890313ae 0x1cf46f987508417))) (q (q (w 0x82c57784cd1182 0x9dc200420b896a 0x17f467c86828803 0x65c72244b58416) (w 0x12d44eb8492832f 0x54c564420b8416 0xa5c4ca80f51342 0x82c48182a7199e)) (q (w 0xa5e31d888482a7 0x354c4ff883705b5 0x54c48185fd054e 0xe44ae41538416) (w 0x5ce01c81728417 0x14020bbc03902ed 0xe40ba44b58072 0x13f601c89a882eb))))))) (q (q (q (q (q (q (w 0x12ca25bc039096d 0xe427f44b38072 0x13ee01c84fa89ff 0x11aa234c03908d1) (w 0xe4233446b8072 0x12e601c84b888cf 0x28ea280c0391369 0xe451b45878072)) (q (w 0x1d4601c8ae68d0f 0x2bc23dcc0391389 0xe44cf48378072 0x240e01c8b0690bb) (w 0x18da489c03912dd 0xe458246378072 0xe9e01c83a69263 0x25ca49ec0391521))) (q (q (w 0xe44be493f8072 0x257601c8bcc929b 0x31b24afc03912bd 0xe459c496b8072) (w 0x25c601c898092df 0x34da4b9c0391391 0xe4512497d8072 0x1db601c876c9303)) (q (w 0x1b4a4c1c03916e9 0xe458046d38072 0x265e01c89ee932b 0x2e924cec039141d) (w 0xe4651499f8072 0x26a601c8e3a9347 0x36b24d5c0391c2d 0xe46f349af8072)))) (q (q (q (w 0x1c5601c8714936b 0x395a4e2c03913d9 0xe46ac49c98072 0x108e01c84229397) (w 0xdfa02dc03900b5 0xe4325437f8072 0x1f6601c87d88c97 0x1e9a4e7c0391cb5)) (q (w 0xe46df47a78072 0x279e01c8af893c3 0x1c2a035c03900d5 0xe4021470b8072) (w 0x1c1e01c87068087 0x24a393c0390e4d 0xe42e240938072 0x27b601c8b3a8b8b))) (q (q (w 0x3a24f7c0391701 0xc5c00540398072 0x18fc2ea89228017 0xc5e0dc868681d3) (w 0x33b2504c6f708d1 0x17fc311402d805a 0x5cc4a28d389417 0x219c18b88d8941f)) (q (w 0x1b40b343178ff2 0x122c24786da942f 0x28762db83a69433 0x31dc3114a1f9a8e) (w 0x28961ed8be09443 0x28b605580730309 0x1cec27f83cf0b95 0x2fb21e7c3f30e0a))))) (q (q (q (q (w 0x157c5fe4a2f81ea 0x5d251ac6270c46 0x4ac0bb4a37824e 0x3e251dc0810257) (w 0x5ba523c0030012 0xd8c08783e107ba 0x1c1425a4a53894a 0x2ec3554a638cee)) (q (w 0x75c11d40bb8882 0x113405a86aa94fb 0x113651680ae816b 0x2622355c1fd1259) (w 0x29f46b4492d83c2 0xe5c59482dc9313 0x28b624e84790c4e 0x3840ae81790151))) (q (q (w 0x2a3e4c68d7a951b 0x392548c08b1bd1 0x5ac22d82c30226 0xc7418d805d02da) (w 0x24c2089c1450012 0x18fc4d74a9d83fa 0x24de12c8936953f 0x3a631d80e9124d)) (q (w 0xef2556c8551131 0x1dba55ec2a5062a 0x642563c14b019a 0xb7416d81cb054a) (w 0xfbc2d885be8323 0x39ac5ef89fe8b7f 0xa440938af69593 0x2b7620d84b895af)))) (q (q (q (w 0x12e2570c5071241 0x190444d44b98df6 0x1bee2d5870311f6 0x2252381c5b10a21) (w 0xa6237dc6fb1b7a 0xc4214cc21500ce 0x147a571c223043a 0x14d4288451f97f2)) (q (w 0x2b9e63c861e8a6b 0x84a578c4df0c61 0x2040ba42138532 0x2bd637d85868533) (w 0x1f663ec8a0f1105 0x195c5968be31189 0x2bde2d68848941f 0x29242f082851621))) (q (q (w 0x169c46485070ee6 0x17cc2fe88cd0b5a 0x16a432b88c7141e 0x1dca507c5ab0df6) (w 0x188a57cc5e11492 0xa442f08afb8be6 0x283c43287731492 0xc6257fc6fb0b56)) (q (w 0x14c3394b0183e6 0x15ec11d894d0032 0x21240f98d210c66 0xa4c14485ad1796) (w 0x230c2f986090bc2 0x2924463881d1156 0x27546bb8a950ee6 0x225443286fb0c6e)))))) (q (q (q (q (q (w 0x2bfc43f85a9141e 0x2bda339c5ab119a 0x187c2a3852f1a42 0x1dcc38d88c70ce6) (w 0x1bec2d585a9141e 0x231c4ff88cd0a0e 0x232230fc5a90b56 0x187e2d5861f0b4e)) (q (w 0x14b2339c7410c6d 0x37bc44a436786ce 0x31343a086129093 0x1bdc23546138c6e) (w 0x2bfe12b8c4c95ef 0x15ea35cc6b91aed 0x5ca0c7c18b031e 0x1bec3b64b058252))) (q (q (w 0x1fe43458174960f 0x2c3e1db84ca961b 0x2c964e08d65191d 0x45a593caef0381) (w 0x1a3a59bc03b01da 0x2bc03a824b1776 0xfc4266816f1916 0x11f44698adf0eee)) (q (w 0xec0d088d7023e 0x1c143638d650046 0x4843fc81730cee 0x2c9c57788970df6) (w 0x2364130892e8d1f 0x15942ae88dd11c2 0x16cc140455d8ac6 0x7c41d186ad0bae)))) (q (q (q (w 0x163444b878f0aba 0xfc42e588dc8abb 0x29c0548a8d0496 0xec46b858d0aba) (w 0x57457786fb1aca 0xac01180290c62 0x5cc33e87411aca 0x4340af81210ff2)) (q (w 0xf541f788bc8abb 0x15741b1863107b6 0x235c34780e102be 0x2c9c6b2802b0046) (w 0x158e37d8d4a8abb 0x22f22ebcb0d17dd 0x13f446e468f811a 0x235c5dd88d30b3e))) (q (q (w 0x27c430c46ad88fa 0x1e3c356c6ad11c2 0x19dc4a887050d1e 0x1fe403d81750cf6) (w 0x47423e86fb0242 0x57c318862f0be6 0x359401d855d022e 0x1ab2546cb2715de)) (q (w 0x11f437d87050ebe 0x1ab433b85d68d5b 0x18c408e81210f1e 0x45c0af862f0be6) (w 0x2bbc6b2803b0aba 0xe6c5ab45d7964e 0x18c454685d70152 0x474070815d02be))))) (q (q (q (q (w 0x235c01d855d022e 0x208a01dcb271aca 0x157606f815d1bee 0x8b42d189350161) (w 0x235c06f815d1046 0x23844f887608baf 0x294c0b984a10cf6 0x17cc22c85d7022e)) (q (w 0x11f437d812111ae 0x92c4f8894a8baf 0x1ddc0588bbb0e1e 0x13345de816109ce) (w 0xd446b85d70c5e 0x225c37d88d31aca 0x2c9c01d87f908fa 0x47c011855c8baf))) (q (q (w 0xd401d85d7023a 0x18c201dcb271aca 0xd408f815f82be 0x584318455d9aca) (w 0x8c56f83f10152 0x359401a81210ff2 0xec37d88d3164e 0x57c08b416188fa)) (q (w 0x359401a855d02c2 0xee577803b164e 0x28c6f6415f82f6 0x37407f811c8147) (w 0x5860bd803f023e 0x4722aec3a31b3d 0xfc0bd81610046 0x175e3dd831c82c3)))) (q (q (q (w 0x2c402c85ad0129 0x3840bc40598b56 0x235c02c817b0146 0x1a3c0af803f02f6) (w 0x27c42e2405982c2 0x235c03a8bbb11c2 0x2bbc44b86fb11a6 0x16446e816108fa)) (q (w 0x2c45de816a80b3 0xfc0bd88d700b2 0x59a02cc16102be 0x2a44266819d01ba) (w 0x26a438788bd0eee 0x1a3c02c80a1014a 0x5ec03d816108fa 0x2bbc37d803f11a6))) (q (q (w 0x236202cc7f902be 0x23844f889530b6a 0x2a445e80751776 0x5ec46b84b507e2) (w 0x225c37d803f11a6 0x99c425805915de 0x27c46e588bc812b 0x25438786cd109e)) (q (w 0x225c01f817b11ae 0x99c425805915de 0x213c31389f0812b 0x157405440a1912e) (w 0x1b2c4e184b507e2 0x37407f802b0142 0x25408f811d01c2 0x235c13381ed1096)))))))) (q (q (q (q (q (q (w 0x1bec01f88d302f6 0x28204ac05915de 0x1bec12b85cd0a8e 0x7140f840a1912e) (w 0x3741b1819d073a 0x2841d3811f01c2 0x1d0438786cd11ae 0x225c1f889610e12)) (q (w 0x3840b440a195de 0x2845de839b06c6 0x2bc053806d00ea 0x234c0bd88d7012a) (w 0x1643fc815f007e 0x6c436080ae812b 0x68c0bd809511ba 0x47a04ac059007e))) (q (q (w 0x25423e803f02f6 0x28e4c588bc8143 0x29605080e111ae 0x6741b1802b0745) (w 0x7b40368075023a 0x37405280af0152 0x25423e80a101c2 0xfc0bd88d700b2)) (q (w 0x37455089c0807f 0xec02b807302ca 0x7ec057405982f6 0x133423e8bbd0eee) (w 0x5940368b24812b 0x5ec01d882301be 0x16602c8057007e 0x2bbc44b89f10129)))) (q (q (q (w 0x3264470863b192a 0x5941ef80731046 0xfc46988d702d2 0x16401a817b0076) (w 0x1cc05180a88077 0xec07080df1046 0xd40bd803f11ae 0x1ce407f403b80b2)) (q (w 0xec02b80231aca 0x59404f8116807f 0xfe01f803b02f6 0x3743478ac11381) (w 0x15c01d815f007e 0xfe39686368077 0x367202ccc211415 0x1fa039c9ff1776))) (q (q (w 0x1acc141407f84ae 0x2eec4ff40958d46 0x95c31f8c4c813f 0x241c0918a568143) (w 0x23542d888db0da6 0xb840dc8257115a 0xec3eb80a105ce 0x6e444b807f0f66)) (q (w 0x214345863f10ce 0xee42587f9117a 0x237c2d885111419 0x271c16a82850526) (w 0x1fe09181730cf6 0x27dc11d899302e5 0x28635786b113aa 0xb541428b010da5))))) (q (q (q (q (w 0xce40cd824f0142 0xb8c17688e100fe 0x22b441088d505e2 0x1f5c45e81b90a4e) (w 0xd140c087b302fe 0xd0c440831c80ff 0xb4c09086af13aa 0x1a2c01d807f0d3e)) (q (w 0x6e402b863f0ff2 0xee469884b10ce 0x149c44b8257062d 0x2f0418b40579096) (w 0xec425852700ae 0xec63088d88077 0xd7c1ad8aa48077 0x34c158405789b6))) (q (q (w 0x2861fd84fe80ff 0xea051c64115fd 0x1c5c050403b9afe 0xb8c14d40a587f6) (w 0x2c62838442814f 0x1d5c5c582170d09 0x45e2f084430be6 0x2d520afc41d0c59)) (q (w 0xb346c2416183ba 0xee01d8c8882cb 0x18bc2f78a71187d 0x6c615186050636) (w 0x114425e80d10869 0x69c2d3876881a3 0x275431b41c58546 0x99e093890683f7)))) (q (q (q (w 0x1b6a141c3c30755 0x2152151c47f0902 0xb8e24284b513ea 0xbb619a8327160d) (w 0x27f218bca091a95 0x245a1efc3f507f2 0x51437743f58a0e 0x1bec48341418282)) (q (w 0x1a3e37d8d768abb 0x21ea01fc03f0af5 0x1fca356c89105d6 0x9f2360c6fb189a) (w 0x22320cec19f033a 0x25b20cfc8ed0272 0xa4449846cb8bb6 0x1c5e12b823a8e13))) (q (q (w 0x263411e81771a09 0x76c01947398d46 0x76e1cd840e8067 0x11a4235843f0849) (w 0x103e0fe86d28737 0x3632212c88f123e 0xfa4483885d1ada 0x1dba21fc3350df6)) (q (w 0x1d86004814b1756 0x1ece18e8ad50685 0x46a3ddc4e319c9 0x3b40f347d7807a) (w 0x2086040868683cf 0x1fca334c6690ee5 0x141c57c48238eda 0x201c31f87fc9097)))))) (q (q (q (q (q (w 0x2a40ad818490cf 0x8b4115831d0c62 0xa74730844d1c0a 0x274439c8d7a889b) (w 0x231c0fa88bc9103 0x235e45f88cd1192 0x1ecc1a28ceb1495 0x28ac47b47b38686)) (q (w 0x23dc4d787bc926b 0x252e474880311b2 0x25b609089070fed 0x169c2ea83bd0df6) (w 0x2bc2a049938b56 0x26641f3877715aa 0x20426284cb099a 0x241c2c389c30242))) (q (q (w 0x16ec02b84371a96 0x61437d8a3f0462 0x15fc31545419056 0x27c626284c71532) (w 0x10dc18e85890995 0x144a2c4c9f119f2 0x12fe6ce8629097e 0x12fc3188d5b0c5d)) (q (w 0x18c225fc589062a 0x15644f98aa506fa 0x45a2c4c50d0a8a 0x29241968c4d05ee) (w 0x28a43b9871504ae 0x200c40387f30f8e 0x1fa43ff88090f42 0x1ecc37d85890a82)))) (q (q (q (w 0x28fc4158993097e 0xa9415382850c1a 0x3d4076802505ae 0x2ecc118802b003a) (w 0x19fc6568466822f 0x213a2a0c77313ca 0x23ec2218715057a 0x16d42d5875b126a)) (q (w 0x1b1c46081251492 0x12fc20689070ee6 0x1bec44d882b0fb6 0x4415282850c1a) (w 0x3b43fe88291162 0x3d408b82a711fa 0x12fc3d945899766 0x162425fc2a5054e))) (q (q (w 0x3b4118811711ea 0x92208bcbb301ea 0x16cc52185b9157a 0x12fc14e82a5054e) (w 0x3b401282d7147e 0xef225fcbb301ea 0xa9415385b912da 0xe9c2d986fb01ea)) (q (w 0x45e5d98117097e 0x22643d682e3112d 0x151c2e68257114e 0x1bec25a8c91093e) (w 0xefc1e98842897f 0x16ac25f83f107de 0x292431b874111ae 0x1bec6a589c30ee6))))) (q (q (w 0x20c1f984f08b13 0x207463888bf117a 0x1fdc2c388cb1186 0x16242d385b1097e) (w 0x352c3a089e51386 0x1bec4a586370ee6 0xfc42268a74897f 0x1c00e80ed004a)) (q (w 0x22f2226ca3f053a 0x22fc46687b105c6 0x29cc2da855b089a 0x1bec00884bf0b52) (w 0x3d4015811701da 0xa9c16b8bb3004a 0x2e3850a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,68915671624569631903293579),(6,1026919682631073939),(7,657604719695413264),(18,12282093703),(19,118211594018951),(22,13356163207),(25,9740205157030922625030),(27,62870636635062723996123271),(28,9150620989088540393569),(29,14362787926),(31,576519582752784426),(33,74961887142613322904313953),(38,8966144560948835467414),(43,136904500273365),(44,136905506963669),(45,869295341987176495),(50,19109680895795185690677187267669344262),(52,8744666513181148037259),(53,136352395354240),(57,75264635376618704996057292),(63,1089987120515678387),(68,163421989087055435124835434502),(72,932341339932188702),(73,74962256289190918019350625),(74,130873119749151757940678694),(76,8412701700842472407194),(77,8966135548799832473746),(79,1121529913180520601),(80,12987084350772745043985),(81,62126769504303),(82,111234162488896656817651729),(83,18942837722587165978532398015749111814),(88,921139219294373828201833463858),(90,16617236399593237087901235419493253126),(93,16617236416925606785221221818539524102),(95,1950085030084952078),(97,134700644655253),(100,16644972664),(104,121510397894811),(106,8486470663288824971398),(107,69521315270132644193656966),(108,1094498968963571890),(115,134702188167317),(116,1089977221353717857),(121,990912328974688403),(125,117659959230615),(126,13577312604388663763017),(137,990911227583766667),(139,75263712787188698555015306),(146,123615100178952994481725446),(149,216198623455862798),(150,1950121864529903671),(151,2434136767347830231678982132613144),(157,122407096840672632358789126),(158,1121521666038005929),(159,66499000685054627908042886),(160,8855279414832968810608),(161,73450656243292862095245459),(169,1094496220117393614),(172,1094498968963571893),(175,129754922918058),(176,2271889873848535090615370587144226),(178,59822521210098784730594229708680224808),(184,3367548648892260790728930442054176270729756678),(185,19193389082),(186,157232243359758),(187,19193389070),(188,1085492868750647441),(199,199018785882147),(200,842273747377504394),(201,94018043199622),(202,98416089710726),(203,9187573048773214306472),(204,911232676960712175905661231149),(205,14905419600110310195234),(206,72542633523834856305410182),(207,8855419042361449373723),(214,11585037196439035723823),(216,133605025603765),(218,13208413748962376736809),(223,10847144907794660253702),(224,117660630597718),(226,1094507213153018030),(230,9187577558970112794791),(232,1035923583082487942),(237,1080983221607956624),(241,12212194965348715659298),(243,824242854582894678),(244,120410617389210),(250,111829881547431942942285874),(253,2482304),(257,2150183021712667094620374800023562),(258,2150183023526277184971203076702218),(260,133605830647955),(261,38690090862204860565749816),(265,73148646149317538956542123),(266,1053937981860438154),(281,62871558931738411075223692),(290,118210050842771),(291,8929206034605582499975),(302,11806492703664235683857),(307,70372703854621),(320,1080969475564880016),(321,1486237360491945994),(331,102263239417914),(332,1288055334031802385),(333,282270278373146871828672757766),(335,1121529913986040001),(337,123314123386405015691821122),(342,837769598330101906),(343,1089973376620331187),(344,1089971177462849682),(345,1089973376486105234),(351,1819518574713471015),(369,5050795416808385903130674136358959),(374,35738087718941),(382,16308986039),(383,2434136757675242939008448914014232),(395,70374650470470),(400,102816619380883),(409,1117010367815032890),(412,122406174417886809864421391),(419,119310837670039),(421,132504104411281),(427,14794739153262386675778),(435,13208337187768711700553),(437,1468220762355195910),(438,1468229558448218118),(441,601708682971479263127449272524),(442,8412683683695116361863),(443,1040450275608486038),(445,8855504605810728960144),(446,8929291605748087439565),(447,4722911480553876947000),(457,1094495120404390089),(458,986407080079843475),(461,103375628089504463476801554),(467,1425454),(469,1486237360156401674),(470,32039338462675541940101126),(477,8929210537655454359691),(478,599233709255209296722970951818),(482,1630361895557636173),(487,15200693639617891115056),(495,117269494288329120636485649),(498,73450582456316567458594962),(500,2028404386284037923462673126735878),(501,16107561072),(502,1053944573828915243),(506,8855473046524315656291),(510,153825742750172195953045889649568328777762),(512,8892357570357997478059),(517,131955422773392),(518,3383424),(519,4722848400468588486694),(521,918831641232777354),(526,134702725243050),(529,1771099123350428139534),(530,599233708037336827705537454118),(543,136123914217843328727649065152280493375494),(545,112443752355270242096021554),(559,121508115734677),(563,188022394642514),(564,188022394642502),(565,188022327492678),(566,121510732496924),(585,136905506979997),(591,8855401009271242760281),(598,16175120486),(599,515044717463179285298995609736),(601,1558296054712647754),(602,1585337444088873040),(603,1558296054712582170),(604,1292583126337929242),(612,1117013116661907613),(629,21269980657280401574366061467044929565),(630,871584749912737490003192111121),(631,4722803382616403992602),(633,40379195047750879291899890658758221855),(634,396364600662286362),(635,954879131560116373),(636,121510666248348),(637,1585320401323098192),(638,1585329197751664657),(639,1585337444088905808),(640,124523824041332732282282032),(641,231450889044006),(644,1053959970750283865),(645,1121528264047108264),(646,16242262243),(647,136905305702581),(648,15705358563),(649,1090000867967975594),(650,1859759),(655,1116998272919207993),(656,1094502817254269082),(657,9150666037730405523548),(658,136355885244595),(666,15705383139),(667,842269349062525062),(668,1035928531555983534),(670,1121523315238166681),(671,1085495067505336493),(672,8080367529002653122647),(673,36574175471422335386771481),(681,7627077366491404415415201427030088),(682,981897980947726367),(683,13282196226605859799080),(686,12885155866),(689,3506368),(691,1080992019110232232),(692,74962293209714411527602344),(694,16644923521),(695,599232499111764944048062873734),(706,130305953980587),(707,8590188558),(714,500915750973232424705161973518060919259202),(715,1639371844329504812),(716,1396172513025081391),(718,13577902583087346016304),(722,1080994218401956012),(735,8154397743114857177230),(738,38690090848694061415014456),(744,842273747377537158),(746,16712081601),(747,70729060313452031253815437),(764,931043344366741608341088698420),(765,1675405039931916340),(768,136905506881717),(773,1117027414004367540),(775,2891904),(777,38690090848689662831632432),(783,136905372664000),(793,4722830383870988599310),(794,113648177151315388454928472),(795,3473536),(802,14351864145614343323654),(803,38690090808156164995727385),(804,14499438098204019736582),(805,211692274780987406),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,1914056233065988110),(811,136905372663977),(812,2029367054480852729894),(813,3547451),(814,136355549028382),(816,1080969473349263407),(817,3318031),(818,136354006221005),(819,3514641),(820,576517933821083686),(821,14499591230488700059682),(823,3449113),(824,3514649),(825,3022976),(826,2089335797133173826439968242941962),(827,3383583),(831,70375254491224),(832,106114617417873),(833,134155050057884),(834,14794739135668052885538),(835,216198623187427342),(836,8412584591307698462866),(837,963849490866233359),(838,15828423427809633828961),(839,3408064),(842,9150638998538911440939),(843,134156593627341),(844,3383599),(846,41208502038291017242015732735114838040),(847,252231818252902426),(849,3547439),(850,11437526296992653131814),(851,1666430276136091730),(852,11806461178466844139537),(853,110016271317445334008168491),(854,9150449853946866901047),(857,3547447),(859,2434136759790973803798492227059736),(860,576524531696025650),(861,33853944681719847509622818),(862,1012665177679282912195445588002),(863,13872496542762679066649),(864,105556874756126),(866,80273610948638),(868,576511335945879578),(869,136355616497779),(870,3547457),(871,3187015),(872,7305586271207541497895),(873,576487143736950822),(874,14647165200672710262850),(875,1639371844329496620),(876,14942313105852063088706),(877,15052993570294320398402),(878,1035908187906162790),(880,11437499272096421175334),(881,3187019),(882,1089951383434608754),(883,11806425149669825175577),(885,1116991675178483841),(886,3187027),(887,1080944184179867760),(889,1026919682631098536),(890,1117014218320576540),(891,3514711),(892,8117382631936224346265),(893,1572993),(894,3514715),(895,247616118703174372530829410332),(897,15436898511),(899,576496490189807633),(900,4722884429266077171738),(901,74958713987363625830318110),(902,1053922586415644778),(904,576509136654090271),(905,16616688747293212372292601788047179791),(906,62126769537071),(907,11142342363015744405542),(908,29922832695026112912244742),(909,3449191),(910,16712098012),(911,16174817453),(915,599233709660938544266187636774),(916,68916852360328629752225946),(917,120410080518298),(918,3481963),(919,238047958810662),(922,599232500292500697545736077446),(924,15975961310911032279054),(926,16644685953),(927,36574286196933771584536624),(928,3481969),(929,11585073225236054728730),(930,9187568539678377894089),(932,16174759994),(933,3416435),(934,981897980946931739),(935,8855301932278463569979),(936,252231819058208782),(937,1089992620221554834),(942,1026919683100868776),(944,1053962723153895571),(945,11806492703664504242205),(947,2454431560583041301546289728946210),(948,1053945129088696492),(949,96723215973969597569703984),(950,70373106745392),(951,8634062630277010899082),(952,8486322008206566809616),(953,3440768),(954,116011027546259),(955,1585337444088905816),(956,203417369329699),(960,8966144543353965183130),(961,1026942225236975816),(975,7969961829223347151000),(978,1035927976296177703),(979,576527279736946744),(988,3579082729848245289008),(989,120410080764061),(997,75264192429558412059443353),(999,20106946762928426961919654196513439778),(1001,1288082823701585949),(1003,7969898747490334834823),(1004,1288149352678916127),(1013,950361788171845811),(1014,15503835248),(1024,133057081778349),(1030,123616834470152191827386402),(1031,1089990971155439762),(1033,819735405792378934),(1035,837749804301860922),(1037,864771402066083904),(1039,113259496685702),(1040,216198623187427345),(1041,864761501226237982),(1043,981864992377716826),(1045,1089991520709730461),(1047,133605831123122),(1049,12550594707),(1051,157234122448925),(1053,16644923512),(1055,936862535235256395),(1057,14765629643),(1058,12885426222),(1060,1117005970171936825),(1061,4722888963655520280626),(1062,123616354679158742481960994),(1063,1441214007528063023),(1064,9150675063626861543596),(1065,13651712129607257440306),(1066,1540294300586934359),(1067,1094477524124123270),(1068,134156526633137),(1070,70372502724658),(1075,16107184158),(1088,8855364976077250617386),(1111,134156526633153),(1122,113261778665640),(1131,916148777717380262761917431858),(1139,8855473083357954695207),(1153,576527276448301081),(1155,8590188570),(1157,1080962878159519856),(1161,576527280542253112),(1172,1094495120471548102),(1173,783705507583754289),(1174,297137347494716231541116469282),(1175,13577348635934797389872),(1176,576493191252230170),(1177,196819561537571),(1178,1053968764360220768),(1179,11142342353119804121105),(1180,396364600662286350),(1181,1117019159009239136),(1182,4169450602750334599185),(1183,70375254458448),(1184,8486340029205837258813),(1185,1117024659184681049),(1186,157236270161951),(1187,10552654622728702066785),(1188,102816283811987),(1190,4722884455657577693222),(1191,12550815771),(1192,3449209),(1193,36574175471422335386845231),(1194,837722313356206107),(1195,8043618171433854951451),(1196,1026940026482163865),(1197,4243161012903637934094),(1198,576524531696156754),(1199,36574175471427282584936465),(1200,12986944725439260139551),(1201,13872496542763753201752),(1202,8486484160886587252763),(1203,2892063),(1204,1892382),(1205,436884901674221593),(1207,70375254491216),(1208,544999334170386520),(1209,66524816007216),(1210,8855473062466563088465),(1211,1080943081916342302),(1212,2028448957264014187371642338213922),(1213,3481959),(1214,66526963761232),(1215,8966104026902922125513),(1216,4722848401019082522671),(1217,4722884455657577725994),(1218,1094495670428688586),(1219,111225640025575111036100625),(1220,411078048925822023393198867443441444667426),(1221,1026937277300465809),(1222,3547423),(1223,11142297321521979711530),(1224,269902968788123804504984715298),(1226,70374851567647),(1227,4722830383871055749134),(1228,995407130629849244),(1229,8855419025868775497821),(1230,576514084724908058),(1231,576493741612023834),(1232,100615112966278),(1233,436884901942657053),(1234,100617260548135),(1235,108205613165563492789141574),(1236,29058392078),(1237,130875075058983176161673230),(1238,1288079525166702606),(1239,4722803382067117940761),(1240,11142315338119512449038),(1241,13651113095330943262770),(1242,544997681681326127),(1243,1094477525801844870),(1244,1010270902122921203043815292947),(1245,134156123463818),(1246,136904768675993),(1247,136905506832562),(1248,963850593868234838),(1249,3514721),(1250,4722884429816101527578),(1251,3449143),(1252,2596448045215476163395107301294146),(1253,86446830160559465074343983),(1254,3416379),(1255,10552519497144875737119),(1256,113259361722383),(1257,120410416455834),(1258,3481903),(1259,229),(1260,176475374805042),(1261,113262181187611),(1262,1080966175620202523),(1263,199018786103370),(1264,927843788289736735),(1265,1876188),(1266,3449175),(1267,22952984643),(1268,932356183070220359),(1269,2547999),(1270,4722911480553876881456),(1271,990862294886580280),(1273,125359158419656),(1275,3514655),(1276,136905573982361),(1277,1116998272918749241),(1278,14315123807345938333762),(1279,16712098008),(1280,702614322387607579),(1281,106115422896301),(1282,12550815883),(1283,1589797059895279630),(1286,136905506963634),(1287,1121528812863488183),(1288,136905507012824),(1289,16644055070),(1290,16644964481),(1291,66496823744058005491163275),(1292,123314123386405014953541657),(1293,8929260079443331440723),(1294,1892398),(1295,11806956609064363630652),(1296,1121515066753458342),(1297,911186135677808726171221499951),(1298,125358352998600),(1299,1053905541636317214),(1300,1089999759597133854),(1302,75264487744112170787610774),(1303,972895730905047175),(1304,8043483056850581823504),(1305,981870487116439579),(1306,9187564041576375804108),(1307,1288061931101593614),(1308,1035930179346415643),(1309,216198623455862801),(1310,8412557571358463312011),(1311,2040037),(1312,102816619372691),(1313,68915892971992665942253714),(1314,131955691233424),(1315,117657945956491),(1316,3449203),(1317,8080516165936191045776),(1318,64987400504012844940984455),(1319,8486484158686758821927),(1320,2029367053930761338894),(1322,1117024663345430617),(1323,2170465435547780508135207559380998),(1324,113643749955256794804297784),(1325,13208332681418425950255),(1326,1117025762656280731),(1327,11142315338119445266446),(1328,1116976274834137143),(1329,1292603468309790800),(1330,995415378779332754),(1331,136355684122804),(1332,102816082534539),(1333,131957100216437),(1334,864790096045736000),(1335,136904768684149),(1337,1089998668676251814),(1338,1080977169931051089),(1339,1802357),(1340,134156727500975),(1341,864757652734271518),(1342,11142090152090762821673),(1343,1026941125658230984),(1344,986406529451647123),(1345,1117027414004408500),(1346,14765433011),(1347,13651581469692323971154),(1348,9150566928848098377817),(1349,958557),(1351,2351232),(1352,62871780292669494613074056),(1353,73450730012249808406995078),(1354,3416427),(1355,968374537145409671),(1356,1103514963975757970),(1357,123616539322239865447612450),(1358,4722848400468722704410),(1359,4169401059855831392281),(1361,16376537265),(1362,1121521666306441416),(1363,13577871088677286715472),(1364,95667175825457),(1365,4868293345967603203088656224075916),(1366,103371201222221288081907776),(1367,972895730905194646),(1368,1094495120404332698),(1369,118211594215559),(1370,8412710711340798935190),(1371,936862535503896711),(1372,972895731106144403),(1373,134704738697353),(1375,968389382498336903),(1376,102814673133707),(1377,1630424025011150946),(1378,8634112159971199967296),(1379,70730241049204429214081162),(1380,9187573048776301666455),(1381,1080970025589129360),(1382,1094498968963555482),(1383,118211594494102),(1384,6715398548333900587023),(1385,8154384215269987958920),(1386,1053939631262097546),(1387,34759827313132582266462237),(1388,120410617782426),(1389,157236001497114),(1390,12765664862997775466522),(1391,4722803380417380737050),(1392,9150638968851158327395),(1393,1414190210337841178),(1394,8634067138824709456076),(1395,75264635318065312367788238),(1396,157236672585742),(1397,7505387856700126030729720984199195),(1398,62871485144761566481203340),(1399,12953297049),(1400,15839486157),(1401,12953297041),(1402,12885155854),(1403,235851083300934),(1404,576524531696156722),(1405,16711876725),(1406,1974368),(1407,576522879072927791),(1409,1998941),(1410,157236269932573),(1412,118761685926023),(1413,16174817449),(1414,10552501459652729757722),(1415,1058466323049865370),(1416,1035928531555958952),(1417,1035937327380496551),(1418,289712427268365160154757873716),(1419,13208413754460270772294),(1420,1121529913046130869),(1421,16376307923),(1422,1745107),(1423,136905506963666),(1424,136905507045596),(1425,94904624852840169098043423),(1428,1080992019110232231),(1429,16712098028),(1430,16711876789),(1431,65289927314005407328051336),(1432,136905573965977),(1433,986403780672577675),(1434,136904768692437),(1435,6752269527285920596103),(1438,1040450275608510671),(1439,1974499),(1440,12282380423),(1441,120960976576539),(1443,869297544702034070),(1444,1040449725516660871),(1446,8486321992267675230262),(1447,61479228978961233119319965065135325250),(1448,1666466560019808338),(1449,4464503924087350042638),(1452,16712040629),(1453,252561531298705554139634548742),(1454,120960977551387),(1455,157240565358623),(1456,118207567044691),(1457,12550619187),(1458,12953321521),(1459,66498742309027761852973196),(1460,893021),(1461,16174915677),(1462,16175038669),(1463,16309256405),(1464,125359158263965),(1467,106115422855322),(1468,8412701696994047139994),(1469,8929206035155875692742),(1470,106114214789265),(1471,133605831139541),(1477,134156526633132),(1478,109412029908191688335450154),(1479,13318999609771288756258),(1482,120409074057373),(1485,170436315250743),(1486,133605830910133),(1487,914333540640178315),(1488,1117005963795832919),(1489,129205166907531),(1491,8929215044004330766538),(1492,1094498968963309715),(1493,14161502355),(1494,8633918497494803005611),(1495,14832697501),(1496,599233709292125307270466224332),(1497,842273747645841542),(1499,1026942225773822109),(1500,1121521666105204940),(1501,1121521666105114777),(1502,125359158403281),(1503,15772385453),(1505,7626800087267668160892827654226016),(1506,16712007861),(1507,16711909557),(1508,15772385485),(1509,1089973926376145066),(1511,13208990271837422796838),(1512,136904701575337),(1513,7969754636150751019153),(1514,9003092074696912765099),(1515,1089973376687399081),(1516,8892393620597372199057),(1518,130306826453197),(1519,9187573048775831920855),(1520,129757674610888),(1522,16376537323),(1523,75264598474123358187970760),(1524,8966153550553756868782),(1525,819738705199775883),(1530,16711876821),(1531,16711876713),(1533,8929215044004330725581),(1535,73148498426729119549341864),(1536,112443752355270242096283730),(1537,1000292125770471208420668547106),(1538,15772377293),(1539,1117022464725639347),(1540,1026941125658214554),(1541,1026942225639629000),(1542,16174481432),(1545,123615100291544634567647238),(1546,117269494144196338226946082),(1547,122407096840658888262115334),(1548,11806492703664504217625),(1549,122105197422654854925770786),(1551,120409073991837),(1552,133605831155925),(1553,75264044968212307621019794),(1554,120960977551507),(1555,133603213615274),(1556,106114483200145),(1557,133603213394067),(1558,8117409653533988561043),(1560,990879889489027212),(1561,15532703509397612847192),(1562,7637771781922016583734),(1563,601707171482019217629267410998),(1564,12550750355),(1568,11584825526706189361181),(1569,13892370462),(1570,7933036814230610911367),(1571,7969961829223346929810),(1572,1121530463741853863),(1573,70373106745400),(1574,70373106712624),(1575,932325396946477086),(1576,1103514961828012178),(1578,111225640025577860217970735),(1579,12064621012759039246370),(1583,1974302),(1586,990912328639144093),(1587,13355929156955920621615),(1588,1044888445837303838),(1589,128106997809320),(1591,136353804386393),(1593,684613670324084766),(1594,134704335896755),(1598,1089954680358510679),(1600,12953444525),(1601,1089973376687440038),(1602,9150449805020680085568),(1609,14765727957),(1613,106114214731921),(1614,1540279456911474719),(1615,157236001497102),(1616,11806461196059701379097),(1618,1080994218401956011),(1619,100617059221639),(1620,102265051635847),(1621,106114617442449),(1624,13208386729564038815782),(1625,487304290122605574901487157182466651111458),(1628,16711819465),(1629,16712098024),(1631,9187577558970112794774),(1635,12618554848791562551384),(1637,995384038738034832),(1639,118209782366361),(1640,16175038637),(1641,13651113095330339184727),(1642,1026919682631073959),(1643,8412526040113757872262),(1644,247606446115881701997610811420),(1645,12953444521),(1647,113643749955257346237980728),(1648,1099011914909573335),(1649,1094495120471548039),(1652,1058466323049701515),(1653,68915893003520062491336849),(1655,133603213631623),(1656,8412557571358731853959),(1657,153824247165813226898073070772647151149090),(1658,1630437212708159530),(1661,7674777890850203615367),(1662,102816619511955),(1663,968374535332282392),(1664,1878064824006230066),(1665,9150675063626861543601),(1666,1080943078694838302),(1667,120410617364555),(1671,12953395367),(1672,118209782268039),(1673,1396179110363332663),(1675,1094495120404078731),(1678,102816082665619),(1680,1035941176207073319),(1681,981870484633411611),(1682,131955220815969),(1683,1121531011215491240),(1685,1974318),(1686,8633913959255793655859),(1687,8633913996085943459883),(1689,98967590600800),(1690,66498447125093785481150608),(1694,1630433370859986986),(1695,9150620988537844391975),(1696,1094502817254269129),(1699,11806492730053185994799),(1700,968367938397724810),(1701,3506304),(1702,15828396406213748457560),(1703,9187582063669453185190),(1710,100616455266439),(1711,127005875183751),(1712,837770148085809267),(1717,1914089222441812010),(1718,117570471193471488694116358),(1720,136905507037415),(1723,3408000),(1724,576493741612089370),(1725,3539072),(1726,97315369525304),(1728,13872496542763753201720),(1729,1396172513092231215),(1732,16616688732437931716369072554770653190),(1735,1396218700231008294),(1736,5756032695184325312527),(1737,9150233632238566301712),(1739,1396179110363324454),(1740,1002758937318736161087940681743),(1741,614061784394123961498654203919),(1742,1121530462466654360),(1744,9187528012779088347305),(1745,503637843795665278203456558679590902759458),(1746,1085492868750573725),(1747,8892357563211104788625),(1749,9150639005139001606187),(1752,8855419025868774957083),(1755,123314123386407213708361757),(1756,1012665177679282903948303024157),(1762,1693423836756484184),(1763,91276150149420264703877134),(1768,8117346603139205382289),(1769,119857237680263),(1771,1026941673333424296),(1772,6863008500583537827867),(1774,16175030477),(1778,289708194589033360018655952924),(1781,824242854582894622),(1784,15839486109),(1785,1117005967486885977),(1788,136905037218001),(1794,1026919682966642856),(1795,108203104088588605979025455),(1798,1053948423730757738),(1800,7626800101776549144912080545464376),(1802,134156526633141),(1804,8855491099955487432747),(1805,1080963428250927248),(1806,12953264273),(1809,106115154387094),(1810,133606770819253),(1811,981887535050621074),(1818,1026923531458674856),(1822,6862837345655286128655),(1824,106114214764689),(1825,810746350761476216),(1827,136905506807976),(1828,9187573047675984355480),(1832,12953428113),(1833,34759975017706603029979153),(1838,1117012018358452376),(1845,1121529913046417559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17942d885b51269 0x106c3b98a491182 0xb8c47e88d311c6 0xa9c08b80f5050a) (w 0x235a171cbb30df6 0x16e42db87731492 0x1bec17183a70b66 0x45c5d980f5050a)) (q (w 0x1d2c42942e3854e 0x5dc4ad867908fa 0x238c3c9841b0102 0x11363fe88fd11a6) (w 0x237424f8e530f31 0x3a431f880711da 0xd0c675844d00b6 0x175408b8285074e))) (q (q (w 0x1a2407680f5054e 0xa745d982e3147e 0x89c10a4117854a 0x2ab444b42278156) (w 0x17542ae42e3914e 0x28fc0d08a3d0242 0x1e6c4258794889b 0x9e457a80810f2e)) (q (w 0x176213cc5d50df6 0x2aec022859f080e 0x1160f883a10222 0x1141348279074d) (w 0x158432b86210be6 0xa9c142844d0eba 0x45c00182d7053a 0x169c2d48c5f147e)))) (q (q (q (w 0x2ee45dd80f8808b 0x23bc4d988ea8223 0x1f944d987e083e3 0x23a2134c1f10252) (w 0x1d2c13487df0252 0x9a637d868f120e 0x7c62f1841b03e1 0x45c001814d0ba1)) (q (w 0x101e13487f684f3 0x92453488590be6 0xa9414286890b6e 0x83451f82d7053a) (w 0x1141538279022e 0x9e402f85d084f3 0x9e62d981170006 0xe9a226c4530871))) (q (q (w 0x2f442dd427984f2 0x44e2738112897f 0x51451e84bf0222 0x13c651f80031746) (w 0x29cc2dd82110a25 0xf4c1ee86830c3a 0x16ea108c35f09be 0x18c430e859b14e6)) (q (w 0x4441a382110c5e 0x12fc3ae42118006 0x8c451f829d0b46 0x101a1e9c04504f2) (w 0x8b42ac814d0686 0x32942d28363063a 0x181c2f9828507a6 0x13c410886270c46))))) (q (q (q (q (w 0x11451f82790462 0xa9c15282d7022e 0x166c6d0875c87a7 0x189c31883d3177e) (w 0x13c410886230c0e 0x28fc13c8231053a 0xa9416b8117008a 0x15743fb43d3854e)) (q (w 0x101c31f805a880f 0xc7409088cb1182 0x2202203c04504f2 0xd0c1b18ad30df6) (w 0x28f40f6856503de 0x101c0f98061062a 0x188c313860707a6 0xa9415384f10422))) (q (q (w 0x8c451f811705ae 0x188a030c04504f2 0x2302108c80f089a 0x1984411427994ea) (w 0xf4e03d808b0b0e 0x43c27c8c6b0c4d 0xdec0a681830c62 0x28fc51e8e050016)) (q (w 0x60a005c3450686 0x189c3e581110226 0xc00581a103da 0x33ac1a28343147e) (w 0xa7415286890686 0x28fc0308045022e 0xe5c2df8a3c8017 0x44e51f8cb90aca)))) (q (q (q (w 0x1dfa1cbc9070ff9 0x9a44e188070142 0x9a43fe86fb0ac6 0xd8c0f681ef15a6) (w 0x44c4f98c6b16e2 0x189c51f85b10b6a 0x133431186070be6 0x28a4680868e8227)) (q (w 0x9a20f7c8091006 0x174033816d098e 0x1bec4838121063a 0x53409f440783de) (w 0x394203413f8006 0x5ac02e831c897f 0x101c1348109028a 0x44c09f84bf03de))) (q (q (w 0xa1431185f30c0e 0x11400585b50b62 0x45c03082a7053a 0x11c41c0400b854a) (w 0x11451283ee808b 0x2c08883590766 0x18451f80030b6a 0x2b02005c2a5022e)) (q (w 0x2e08b800b00be 0x26b2022c63b0415 0x24ac410405d951e 0x1a5414b405f8f26) (w 0x175439e40619b56 0x45e1c6892c8227 0x70c1628c811c85 0x183416e82db197e)))))) (q (q (q (q (q (w 0x349c0e641ef80d6 0x736640806b0386 0x18841cf85b70acd 0x9945218a21058a) (w 0x1ac16c80cb147e 0x16e40f781cd0686 0x1f6c0938396839b 0x39040f7c7fd110a)) (q (w 0x24ac20788f88417 0x82c1d3888511f6 0x16c2d885b51622 0x82e16b81af074e) (w 0x23ec49586870ff9 0xd140bf81ee84d3 0x17f442c41ef80b6 0x386c64185b1052f))) (q (q (w 0x82c0f7806b0686 0x9bc72141ef874e 0xb74306834303ca 0x82e03581ef05b6) (w 0x82c16285b51891 0x1ac0f782db05ba 0x2040fd823e8417 0x1ff410587931256)) (q (w 0x7bc16e81af11f6 0x16c46083a700b6 0x38a0e6c1cd074e 0x2cb4164845b0182) (w 0x9bc66b40c18c12 0x604060834304ea 0xb6c0148af3068a 0x143a060ca3f05b2)))) (q (q (q (w 0x2cb41cf85670b5e 0x1d740e68a15178a 0x28540608e51147e 0x9d41a140c1839a) (w 0x1292060c0c101c7 0x16c42888ac900b2 0x43c1cf855b034a 0x32ec0f689ff0692)) (q (w 0x343c64188c100b3 0x68c0e6863f1c46 0xb7402c8c8283df 0x7bc4658d0f0346) (w 0x73202cc1cd142a 0xa7c5ff41ef942a 0x16e40fdc5b51596 0x7bc02c80c11196))) (q (q (w 0x16d47238bfe8417 0x3040fd88c0854b 0x82c31f81ef00b2 0x143c46240c1839a) (w 0x16cc2dc81cd9902 0x1660f780590182 0x44c02d40c18b56 0x1641d380c11182)) (q (w 0x73202cc0590b5a 0x230431f806b19b6 0x3061f585b30b72 0xa142f9893515f1) (w 0x2fa429c885911fa 0xd0c46085b50b62 0x3041d3805900b6 0x18c46fc85be80b7))))) (q (q (q (q (w 0x7441168b77004a 0xb745a381e51626 0x7362da85390016 0x1641a189d71182) (w 0x18fc0e688ca83df 0x16c50a834303de 0x16602c89d70182 0x16202dc00b05b9)) (q (w 0x16ac39e40c18baa 0x16602c80c100d6 0x2f2a035c5651621 0x120c4b140c1834e) (w 0x329406085a4839b 0x7ee0a5832083df 0x120c3bb420b8dca 0xb5e24184b48593))) (q (q (w 0x268202dc05b05b1 0x109c604413f827e 0x71c02d434986b6 0x103e12b8e18880f) (w 0x187a074c0e90df5 0x16b40e244718baa 0x44e08986fa838b 0x351a06bc00501ad)) (q (w 0x18fc05044bf8c82 0x13c61b080568143 0xdf2021c63b0085 0xd641ba437d87ba) (w 0xf3e31f83ce86eb 0xd22289c009158d 0x275c5f0434986c2 0x80e0c5820286c3)))) (q (q (q (w 0x1aa0b0c51902c1 0x18e44f6406b8ab2 0x15763208a1e8a73 0x19205dc3510175) (w 0x190c2e2406586a2 0x87610e86aa8acb 0xf4a2b3c63d13dd 0x1bec19e43d38df6)) (q (w 0xd1c313433d866a 0x7242da82dd0a8a 0x183402141c98ab6 0xd1e1ae83748087) (w 0x1c9a1aec63906fd 0x3c451643758df6 0x13ce37d84f286ff 0xd8a275c63b09d5))) (q (q (w 0x156c288458986e2 0x17162a486468ab7 0x29ec3f745d18372 0x13c00b829a8c3b) (w 0x2b6c16982d1065a 0x2634359833b193e 0x1464297461f8d9a 0x18e64eb8e348c53)) (q (w 0xe9a31ec1af00b5 0x31d462441c38386 0x23f449a86688c83 0x44451a464391ee) (w 0x7c450d41118012 0x11a0f8c6b90e96 0x11e08d81190302 0x1fda08cc2f11225))))))) (q (q (q (q (q (q (w 0x31d431746578e9a 0x10c415585f08cd3 0x1a1e15a829a8863 0x184a344c2d505a6) (w 0x24ec5e1469584c2 0x1aae50a88fb11fe 0x217a393c61d1015 0xbac49246ad8d5a)) (q (w 0x202a3a6c875114a 0xd0a3aec80319be 0x257a3d9c631154e 0x1e84403877f05e2) (w 0x1ff440187ef1016 0x201c130877e8f97 0x208e53181749043 0x1ec44678df30a85))) (q (q (w 0x582425c8c71196 0xbdc19f41618ece 0x1b6436d819b101a 0x1d4c265412f825e) (w 0x31bc2334753898e 0x70402c803a8ecf 0x15410c82028383 0x202a02ac30f061a)) (q (w 0x70210cc7a105f6 0xc3623e848319c6 0x2252406cd2312ad 0x267a429c7d5064e) (w 0xba444c488183fa 0x3764434492d8f6a 0xd6c305862e9277 0x24740fa89169297)))) (q (q (q (w 0x255e46e892311da 0xa024adc2570b95 0x1e82140c22b0152 0x19b24afc80b090e) (w 0xc406d836d0d9e 0x41408384450572 0x2d4c33d80bd0cde 0x41a018c48702ee)) (q (w 0xc433d80150cde 0xbc4243875102ee 0x36e0028a928063 0xae61e183cd0ae9) (w 0xdb60f081d70a5d 0xf0e214849708ed 0x2222222c4e516dd 0x21ca243c88b0a0e))) (q (q (w 0x16e44664497969a 0x114425e84e889cb 0x24fa336c62f0bd6 0x7f44c7466f8906) (w 0x2d61c780b48d9f 0x9a1c7c5b11129 0x321444d4027885a 0x1ce2fe80728ea3)) (q (w 0x189a4b6c97512dd 0x2bec4ae499388fa 0x264c2a3852d08ca 0x16d445088a30a0e) (w 0x16c431b897b114e 0x1d4423e80590df6 0x4842a0446580b2 0x225c3f98adb05c6))))) (q (q (q (q (w 0x1bec6a586f713ee 0x225c232889b00b2 0x16444d42e380b2 0x133438e88a888cb) (w 0x12d44b783bf061a 0x15e405585c307ae 0x2adc36983a50496 0x229404681af003e)) (q (w 0x21ec45181fd0b56 0x1cb42068705108a 0x1d4637d85b10c6e 0x18ac45485f30399) (w 0x35743d641cd9642 0x16437d8777090a 0x15e42c681cd099a 0x73602c88a3074a))) (q (q (w 0x4840938b790fa1 0xa142798a9d1132 0xfbc67d802b05be 0x228444f87f3039a) (w 0x7f42d588a50b6a 0x1c14422887b1146 0x18dc396840d0ebe 0x16437d82fd0b62)) (q (w 0x16417e808d0ea2 0x226427987f2839b 0xa1454e81210132 0x100c1f3898b105e) (w 0x21144518511039a 0x227c37d85b10b6a 0x119402c82fd10f6 0x16440d889705c6)))) (q (q (q (w 0xb7e33985cc839b 0x20402c8af50fe5 0x7341d387890fe6 0xeaa0e6c5b900b2) (w 0x146c1e3822303c6 0x262419787de83c7 0x78c2bb85170a0e 0x1b4c029818903ae)) (q (w 0x1cb46bd86a3047a 0x272171c2bd0c6e 0xa0c1d587950792 0x295c374836d03be) (w 0x179428e841f0ca2 0x7fc18c82850bc2 0xb8c0c581f30ae6 0x35dc3a5863712f6))) (q (q (w 0xd3c3b68c4d057a 0x7fe04089a883bf 0x77c171c8090f36 0x107c35341df9af6) (w 0xdb40f98a570632 0x18dc4bd85071306 0x200a1d5cd770e96 0xaf46bd83ab03fe)) (q (w 0x1fd21e4c76d189a 0x1e521e4c3c90532 0xb8c1e4878b0756 0x313415e8b0d1af6) (w 0x2c340ef89df0eda 0x1cb425481210292 0xeac17141df8c6e 0x1a2c28d83531312)))))) (q (q (q (q (q (w 0x8f42bc803f042e 0xaf418e81f3042a 0xe9c1658c4d0eda 0x1cb40c78d7b0d46) (w 0xe9402c86fb0c6e 0x1bec16581df0ea6 0x158c4fb86670022 0x7342dc83a70b6a)) (q (w 0x16e455482fd00b2 0x7fc40241df839a 0x1bec6bd81df0f2e 0x16c42dc83a700b2) (w 0x23ec52a897c83bf 0x18d447b43ab924a 0xf26206875f127e 0x31bc07680350235))) (q (q (w 0x116423083ab0792 0x16d41f8862f0be6 0x2a944c580590df6 0x100c20283ff13e6) (w 0x25bc26689e28793 0x16437d83c911ea 0x2b5411343c987e2 0x101655b82dc844f)) (q (w 0x101220fc2270639 0x12ba22cc3ef0056 0xb74076801d030a 0x46a279c00300b2) (w 0x18bc1b184611506 0x6144cc894b13c6 0x2c4411384af053a 0x13cc0e38029003e)))) (q (q (q (w 0x16d417e800300b2 0x2342dc8459075e 0x614250811a88c3 0x15c25780e706c6) (w 0x2c44014801f1892 0x1184203805b147e 0x16c417e80591056 0x16ac2dc83af0b6a)) (q (w 0x77c04683c908b2 0x235202bc003000a 0x145c472890d19a6 0x16e41d341df8a3a) (w 0x7c60f88d768793 0x17cc2108a5719e9 0xdb415e85e10bca 0x236c38387150a0e))) (q (q (w 0x1e3c46c88ad11a2 0xc00281cd0022 0x18dc396897b074e 0x35dc3a5895703be) (w 0x16d402c86fb0b72 0x1012210c2fd00ae 0x256c1f884590046 0x18b41ee858d077e)) (q (w 0xc02c86fb0c5e 0x16437d840d0e76 0x1fec0fa8804880b 0x17cc20244599006) (w 0x7341d3842103e2 0x1d2c4ab8003000a 0x16437d85b91aee 0xb8c17e80570b6a))))) (q (q (q (q (w 0x1bec2dc8d7b074e 0x2d020f8c2fd00b2 0x7c62d881f1050a 0xb8e3cc8081100d) (w 0x10166a5893f1a99 0x23da0f8c5ab03e1 0xb5e46c891b05ae 0x1dfc3bd89af0f25)) (q (w 0x1ff2210c78f0f22 0x238c47e88d31ca6 0x254c47d44f38f26 0x23fc3db82fb11fe) (w 0x87c22587ce8ae7 0x186449188b7106a 0x186c2a18ca1189a 0x1d7c6bd86cd05f6))) (q (q (w 0x24fc33f83cb081a 0x23c44d7880a8a87 0x140e6854311c2 0x15c02c86fb0006) (w 0xfdc36c8c028a87 0x133c38a8c550aca 0x1f143d187af0f82 0x19fc1e585430f6a)) (q (w 0x140e68573127e 0x77c206873b0006 0x16437d8d770e96 0x15920efcc6f00ae) (w 0x245c47b87bd05f6 0x73463781df1236 0xbf41d38003000a 0x116c2c441df8b56)))) (q (q (q (w 0x2cdc5e9802f0cca 0xa0413e81a503ca 0x23401a80ed015e 0x16c420f41a580b2) (w 0x374c04680350006 0x16ac02b81a502f6 0x1a720d2c1df03e2 0x213c29c82df057a)) (q (w 0xb5c1d582570e2a 0x1b342b189c30596 0x9f602c86fb1af6 0x9f438a822312b5) (w 0x1cec0d283f10756 0x77c08085ab081a 0x140e680590df6 0x16e42da83a70006))) (q (q (w 0xefc2df8842834b 0x181c4c583ef083e 0xc2d885ab1892 0x15c01681f1011a) (w 0x16d40d2805b003e 0x7c51f81a4803f 0x7fc6bd401f8b72 0x15e16282a4805b)) (q (w 0x71c2d582db1892 0x7c0768d5d039e 0x15c311408d8b72 0x16d42dc8b11003e) (w 0x12946358b34834b 0xe7c02b8620839b 0x7c58881a5039a 0x15e04685b50b72)))))))) (q (q (q (q (q (q (q (w 0x68c0e38e491905 0x16c42da851100ae 0x183a02bc08d003e 0x190416d408d8df6) (w 0x16d407a8abf05ba 0x2bc202bc0570b56 0x91c6788bb90b46 0x33bc02d8a2f01ea)) (q (w 0x15e51f8057003e 0xe8a0d2c3710945 0x2afa01ec371007a 0x18ec70641c781ea) (w 0x184c4be41cd8df6 0x1dd471341cf84ae 0x10b418e809a83bf 0x5cc03e8d6c83e3))) (q (q (w 0x30646c4407d82ee 0x9f60dc891883ff 0x23346bd85b5012a 0x21dc42d83430496) (w 0x3a447e428180b2 0x241a140c281054b 0xa0440480e90242 0xd94368428191fa)) (q (w 0x96450380a085af 0xe7e12c8a3a86e3 0x23321d5c94f120d 0x9f4212441f8b62) (w 0x96447e80e90b6a 0x248a074c05910ee 0x107c074827d8b56 0x3a6466828110b6)))) (q (q (q (w 0x241c0938af30fc9 0x3a43cd8809054a 0x216a074c281111e 0x229c17d86fb15fe) (w 0x3a4046428181d2 0x112c1c68160811b 0x244c3d382c1043e 0x12d41e58c4b189a)) (q (w 0x22e441c808d0eee 0x3a445382fb0df6 0x2363e182810922 0x1f9444783b90f75) (w 0xe5419783250dca 0x237c09788cd00ae 0x123c36383cf10ee 0xbcc23e848b18fa))) (q (q (w 0x1c5433f840d12d6 0x22e441c825715fe 0x1f0c37d885b121a 0x58649380e9114e) (w 0x248c140c5ab1199 0x5860468161054b 0x21dc0d78d4f0c5d 0x1bec453896b084a)) (q (w 0xe56181885b01d2 0x15c0f98cfd027d 0x16c0d788cd0da6 0x216c4538257099a) (w 0xe52251c0e90df6 0x21dc251888f083e 0xa04491825712d6 0x3a445387c310b6))))) (q (q (q (q (w 0x584266808d124e 0xba457f82a4811b 0x3a437d88a710b6 0x18f438b41618f86) (w 0xa06192821b111e 0xfdc49386db0ca6 0xbcc26784d113aa 0x18dc49f82f705f6)) (q (w 0x248c57f87150cfe 0x243445c88390b56 0x3a445386fb10b6 0xa0409742a591de) (w 0xbcc4ea86c7079e 0x2bfc38a8637081a 0x243445c883904ae 0x3a445386fb10b6))) (q (q (w 0x1244493848f0916 0x4bc5078922825f 0x11f463e8491124e 0x23407487c3054a) (w 0x3132046c16110ee 0x2332097c25105ee 0xf4404e408d811a 0x25bc49f81031432)) (q (w 0x23f204ecd4b0cce 0x175c0b5408d811a 0x47a081c17b0292 0x10423e80a902c6) (w 0x13745db867f1316 0x5ec2d88103099a 0x5cc09186448207 0x82a0b0c2e70c9a)))) (q (q (q (w 0x11f459783bb003e 0x27cc26d867f0082 0x23447e8103099a 0x58e074890f0df6) (w 0x7ec09f805708c1 0x13c4493413f8b62 0x4fc1f8898b039e 0xcbc0b0887702c6)) (q (w 0x23448781030fca 0xaf46a589f711fa 0x20c03d8aff0e2a 0x35ec4d488cd010a) (w 0x1bec48688391172 0x40e42d80e9114e 0x75c3268d6d120d 0x223c19285b1084a))) (q (q (w 0x2bfc38a82bd0206 0x35ec4d488cd010a 0x243441c82571172 0x216c07488a70df6) (w 0x1bec4ca888e8207 0x4cc483413f81d2 0x23bc07486fb02c3 0x17242b884b682c7)) (q (w 0x78426981290476 0x247c0cd833103ae 0x352c37e88fd0b62 0xaf431b89d50e82) (w 0x95c4668aff0e2a 0x229c37d890d1072 0xc0c361885b01d2 0x3740ce413f827e)))))) (q (q (q (q (q (w 0x11f408f80af007a 0x133c1b1867f0082 0x1b6c03a806d087a 0x5ec1fb85471556) (w 0x88c3f2895b0b92 0x243445c8217065e 0x1c542de808d121e 0x10341e786370e82)) (q (w 0x229c42d88fd04ae 0x23bc09f80e90df6 0xce404280830ca2 0x1ec466810302c6) (w 0x1bec45c8d7b1352 0x23641c885b01d2 0x24fc21e839113f9 0x2341f8898b05be))) (q (q (w 0x233408181630c8a 0xf3c4d48083010a 0x20e412b840d1af6 0x216c487890d1172) (w 0x3a445388fd0df6 0xb2046c8cd04fa 0x2343cd80e90df6 0x7841fe408d90b6)) (q (w 0x1d0416f895b0722 0x23440440e98c6e 0x13f422380e8811b 0x9541fd83cf0142) (w 0x3a620687050e0e 0x2642081c4910ac9 0x1614318413f879a 0x676266856682c7)))) (q (q (q (w 0x25e2046c4e50119 0x87c1c584890582 0x254419d87a70c2e 0x73e20686c70ee6) (w 0x241c625830710b9 0x312a105c3350df6 0x9f619a86fb0c22 0x2baa140c0591129)) (q (w 0x104426382a5874a 0x1792198c1e909c6 0x191436a828d0832 0x165c35d87310e66) (w 0x6411081dd0b82 0x904369838700a6 0x25ec6bd86a31962 0xf1c6bb874b0c6e))) (q (q (w 0x3002146c507007e 0xcdc2ce438b8eb2 0x36606c808c8723 0xa443848b430d71) (w 0x1cec38280a4872b 0x1c740688b1e814b 0x3442f4862e879b 0x309c3028bd487a3)) (q (w 0x9b413282630c72 0x16cc5c543fd8686 0x90c20e426d84da 0xd0c132863904da) (w 0x90c10380c08487 0x1ff2121c05907fa 0xe9c31f87a500be 0x21d44738a5080bf))))) (q (q (q (q (w 0x17e1d3805f05c6 0x99643a863f10d5 0xd0a136c97511ed 0x16406083fd844a) (w 0x23b41cf87908833 0xdec1a1439f8ff6 0x201a1bdc1a10c62 0x13b447f441d927a)) (q (w 0x2a3a20fca150f3a 0x25ba212cadb142a 0x285421287fd12ee 0x18c45958121099a) (w 0x1c7c112822d063a 0xec1a281810686 0x1eda112c41900b2 0x8b633f886b1206))) (q (q (w 0x8b6116867f11fd 0x1c7c1378ccb06f5 0xc741a282430686 0xa7a112c22507fa) (w 0x8942fe8b8b1ae2 0x17c33f429f8baa 0x16bc18d84f3050a 0x11f40c1815b09c6)) (q (w 0xe9c26685d50c4e 0x9d40f981ed0486 0xd1411286390686 0x182414f80591796) (w 0x85400482b080bf 0x18245e5805f0ed2 0xa7c112824300b2 0x18fc471405f9b3a)))) (q (q (q (w 0x28ec3fe437b91da 0x121449e43fd8f26 0x106651d87a1100e 0x1dec3cc8a9f0efd) (w 0x16341fe839f0832 0x2f1c5e581f30c62 0x292c2ea8059074e 0xd14121803b0636)) (q (w 0x9d4125829f00b2 0x17c5e386390686 0x5b40c1439f844a 0x31410a859b00ee) (w 0xe7c62883150012 0x2f2c1a2834304ea 0x18bc3188bc70c72 0x90c02c829f00be))) (q (q (w 0x1744401405f844a 0x1fbc403880b0cba 0x271c6c740778f42 0x5dc325867b03e6) (w 0x34842e240c58372 0x219446388cf0f62 0x1334116439f9196 0x28541d58285150a)) (q (w 0xec1d3805900ee 0x90c02f8c6f00b2 0x1dc50a858687fb 0xec02f8243074e) (w 0x16c41cf441980b2 0x17c50a8243074e 0x8b2212c0590076 0x9d401b422d80b2))))))) (q (q (q (q (q (q (w 0x2f741f784210702 0xd641ea83e107b6 0x8b426686310b4a 0xe7c2128b8b0a4a) (w 0x31bc20c807b0102 0x8941fe8639142a 0x17c12183a700ee 0xeac14280590076)) (q (w 0x90c1d38a1500ee 0xde02c803b00be 0x7cc32f8033131d 0x13c040831d0c92) (w 0x1ff434f80c50242 0x119c05b8389002a 0x1bdc082810708d2 0x1abc35889d50ce2))) (q (q (w 0x21ac3db82f105a6 0x1e9447b88291162 0x17c63783a711fe 0x5612180590076) (w 0x1dda019c5ab006d 0x1ac409289c31b6e 0x1f542a782d30d3e 0x5fc32382f1010a)) (q (w 0x22ac40e88c3018a 0x1e3439e88c7119e 0xe9c01987f71a42 0xec02f8c6f068a) (w 0x5600a824300b2 0x317a03bc0c518bd 0x24e203bc0770102 0x200c48d80810062)))) (q (q (q (w 0x25c0c1815500ee 0xd1401b83a7002a 0x16401d805f18de 0x5601b8c0d0486) (w 0x16400a803310c9 0x21441628b8a802b 0x18e40d885af0ed2 0x89402f801501c6)) (q (w 0x16c43fb40318486 0xc413d83428067 0x562d480148063 0x202c3fe897712f9) (w 0x5402f8c6f0062 0x28540168420806f 0x90c02f8015074e 0x60c2648031006e))) (q (q (w 0xd1402f82430062 0x18dc0ba8a12802b 0x8fc35089d513ee 0x9fc2ea85ab13a2) (w 0x92c1d381af03ca 0x8941a281810686 0xc609080150486 0xe8c23e88230839)) (q (w 0x17ac3c6860306c6 0x9e420589d11182 0xe9c2d8857d0b36 0x374c07f40378b1a) (w 0x39c3328bdd0236 0x275c01b8b8b0b4a 0x1c2a01bca150242 0x200c40387fd18d2))))) (q (q (q (q (w 0x21ac3d2850280bf 0xfc40b984ef0cf6 0x48407f80230b7e 0x1ddc3d24077899a) (w 0x19dc4ea8705047e 0x16fc03d81750cfa 0x1dc08d847d177a 0x15142c585bb00be)) (q (w 0x133422f89990bce 0xec01b86310c5a 0x92c1d38aef13ae 0x7ac0f680310242) (w 0xf441428c3904fe 0x2f2c14f8a150632 0xd0c1218e1b00b2 0x5411283450302))) (q (q (w 0x1e4c04082688063 0x364c27a40378f4a 0x2943b840778102 0x19dc4ea823f11ce) (w 0xdc03b81750cfa 0x92c1d3805900be 0x1e3202fca150686 0x19dc46088cb014a)) (q (w 0x16d44e887f702ea 0x2854018836500be 0xe9c01d8bcb053e 0x386c090824b00b2) (w 0xd140c0827f03da 0x89400a83430486 0x1c3c63484fa8063 0x230405f84cd0846)))) (q (q (q (w 0x16c4318827913a2 0x7cc0318ad50b02 0xec13f81ed0062 0x92c1218059074e) (w 0x8941a281810686 0x57a018c121002a 0x174c31c8769062a 0xd0c01882770b4e)) (q (w 0x1962018c243044a 0x4ac4e885b50ee2 0x17e02c8a3b0f0a 0x8f44c78c4313a1) (w 0x1ff431f80a50d32 0x17c3f7877f100e 0x7cc12583a700b2 0x17e18d8285063a))) (q (q (w 0x13e407f8457008d 0x2b54109800309d2 0xb0c3168be50b3e 0x375c0d882c50542) (w 0xc6c02f82770802 0xd140c08031063a 0x89400a8aef0686 0x5602c89d70486)) (q (w 0x241c2c381271c79 0xfb2018c5871b22 0x1842ea8e190c7e 0x18fc0e64047874e) (w 0x11c37d405f91f2 0x175437d40478462 0x1de1a286fa80c3 0x2ee433685351421)))))) (q (q (q (q (q (w 0x2cac38e83dd02b6 0x143c4eb8bcb0bfa 0x16450a8015063a 0x11c03b81f30df6) (w 0x1de2d58112808f 0xb145514047808e 0x9dc13885d50dd6 0x2456a40978df6)) (q (w 0x21642878bcb18a2 0x29614b86fb00b2 0xa5c052850f055d 0x8c437d8059142a) (w 0x16ac0a94097812e 0xd0c37d40a59252 0x23204bc097016f 0x20043b440bf8be2))) (q (q (w 0x38e2ed8a66818b 0xc6c71381df1571 0x24dc3cb40e7802a 0x2eb418c4113923a) (w 0x223431f8884824b 0x1f8c31f87da8257 0x2c8c093837b03d2 0x178c090841110ce)) (q (w 0x23409582910626 0x17c50a8265052e 0x1dc42c85f300b2 0x8f434d874b139a) (w 0x2dc09280470496 0x11e37d8231012e 0x104428285dd017d 0x25e03b8a1480bf)))) (q (q (q (w 0x23450685351975 0x242c31f8d32824b 0x1e4c31f82e28257 0x4aa0adc8670102) (w 0x2dc37d826f04ea 0x25c287804702b6 0xa2c187404780ee 0x26fc04640778652)) (q (w 0x28fc5dc813c816f 0x18469288c0827b 0x11c2b680470b62 0x336c287812a808f) (w 0x175402383a704c6 0x1bec1a186fb012e 0x25e5dc8b2c80c3 0x11c1d385b300c1))) (q (q (w 0x2b6c030ca8f008f 0x56e0238d7a8257 0x36c04641b18d66 0x1fcc41086c081b7) (w 0x1d3c3b641cd8e4e 0x77e023888d114a 0x22220f2c04705bd 0x152109c88d162e)) (q (w 0x1560ec829105c2 0x274413782750c71 0x166c04b422590fe 0x6ac2878b59002a) (w 0x5fc3fb89e1012f 0x6ae023827b068a 0x8c40d585d51c35 0x464545867e8357))))) (q (q (q (q (w 0x202a08cc0470922 0x10b4046422d98e6 0x90e2ed82b2847b 0x232131c5ed0119) (w 0x176c30542658bde 0x9be4db808c84d3 0xcfa13ac5db0a19 0x176c1584277808e)) (q (w 0x9fe2ed843884f7 0x1dda14bc0470969 0x17f4046429f808e 0xac60238618855f) (w 0x1852159c0470c35 0x11c30b42df808e 0xc4e214808c861f 0x10da194c42b0119))) (q (q (w 0x176c21d433f8bb6 0xe06219808c86f7 0x172a1c4c5e90119 0x11c2e3439f808e) (w 0xf4602385c88757 0x2321edc04709fd 0x17fc04642a7854e 0xaae155808c87db)) (q (w 0xcea154c2a90119 0x11c2e6433b808e 0x1006023858687fb 0x2a62205cab10119) (w 0x176c54144198bb6 0x10860238a58883b 0x232211c0470cfd 0x11c42e4425959a)))) (q (q (q (w 0x10ae0238ade8853 0x2dea216c0470e21 0x2dfc04644338bb6 0x1036023840c886f) (w 0x154a21cc0471225 0x11c3b9443b808e 0x115e0238d76888f 0x18da22fc0471a95)) (q (w 0x11c4984461808e 0x122e023890688d3 0x2ec2247c9290119 0x2f7c04644a38bb6) (w 0x12d62ed8ba6894b 0x23225bcbe70119 0x25fc04644c99842 0x13b62ed874489cb))) (q (q (w 0x15ba1f2c3e50119 0x56404644ef8bb6 0x13ce023893e82b3 0x253227acc370119) (w 0x30ac04644fb808e 0x140e023895c89ff 0x232282ca0d0119 0x338c046450d94f2)) (q (w 0x150e670808c8a6b 0x2322a7c04712dd 0x11c32345539656 0x15be2ed88508adb) (w 0x29722b8c5db1a05 0x32ec04645738bb6 0x26e04d808c8af3 0x35e22becd170119))))))))) (q (q (q (q (q (q (q (q (w 0x14840464587808e 0xe4e1c9808c8a43 0x232026c04d0119 0x35040464589973a) (w 0x165e02389808b17 0x2322cec0470ed9 0x27fc046459f8e3a 0x124e249808c8b7f)) (q (w 0x17e22e2cb190119 0x11c0cc45c7808e 0x172602389828333 0x26522e5c0470da5) (w 0x11c6e245cd808e 0x175e02389968ba3 0x267a2eec0471339 0x11c12e45e7808e))) (q (q (w 0x17a602389ae84bb 0x38422f5c5db1795 0x11c4e245ed808e 0x17c6712808c8bdf) (w 0x2ffa2fcc0471391 0x176c40045fd8bb6 0x180e735808c8bff 0x1e9a302ce490119)) (q (w 0x11c4f0460b808e 0x184e2ed8bd68c1f 0xdd230ac0470e0d 0x11c04943758bb6) (w 0x185e5d4808c8127 0x91a1bec5db06f9 0x176c39a42478bb6 0xe602380388c33)))) (q (q (q (w 0xeea0a1c1430119 0x82404643bb8bb6 0x54e0a9808c8413 0x1daa30dc0470c65) (w 0x2614046462b808e 0x18d63c0808c8c67 0x1b221b9c3730119 0x11c2aa4637808e)) (q (w 0x18ee42b808c8aab 0x31321dec5db0779 0x2c7c046463d808e 0x1906508808c8c7f) (w 0x3142300c6010119 0x11c3b146478bb6 0x27e04f808c8c97 0xfa32cc0470e11))) (q (q (w 0x714046403f808e 0x99e0238266838b 0xb2232ec5db17f5 0x11c2a042c9808e) (w 0x7be2ed81ee8a83 0xc5a1cbc047072d 0xbf40464317808e 0x187e023861e85fb)) (q (w 0x235a108c5db0421 0x176c407465f8bb6 0x11c2ed86428ccb 0x199e02386b88c87) (w 0x302226c5db0899 0x176c3a940c18bb6 0x65e0cb808c8cdb 0x1a52339c0471895))))) (q (q (q (q (w 0x11c54e467d808e 0x1a2e023875c8cff 0x23202ec04700b9 0x10c4046430d861a) (w 0x1a5602387b28863 0x23234cc0471af9 0x11c0974445888a 0xb6023802c825f)) (q (w 0x2202039c0730119 0x11c4b6469b808e 0xf0e1e1808c8d3b 0x7fa074c04701d1) (w 0x176c03f41ff808e 0x276023809c80ff 0x101602385db0809 0x2320f8c1f10119))) (q (q (w 0x11c0b04027804e 0x73e02381ce82c3 0xa32337c0470cdd 0x11c1ca428d808e) (w 0xf361e6808c872b 0x232018c0470061 0x176c0624047814a 0x2963a7888c811b)) (q (w 0x228a062c53b0c4d 0x22643f9887b1646 0x14f629e837e8a77 0xc722edc73f10e9) (w 0x1dba34fc4ff0a6e 0x141c6b546a1847a 0x231c46486af88c2 0x222c27d88888d63)))) (q (q (q (w 0x20145138c668d73 0xb0433346c39006 0x56c32d828b035a 0x1b262a48cb0835b) (w 0x45e1cf811707a1 0x217a285c1a30a15 0x1b4644588891c0e 0x133c369c3f719e5)) (q (w 0x1b9626684228dab 0x13cc21183230da9 0x218236ac63d0ce6 0x1d5c22146e99c0e) (w 0x228437488a28dd7 0x1bee148867e8dd3 0x133423e842310d5 0x1c2623e86e48e0f))) (q (q (w 0x1da2385c5b910c9 0x3cc13d86310b46 0x21bc5dc8c05178e 0x21a4269842281e7) (w 0x1c2c383847d01e6 0x108a388c7cd10d6 0x16d4432471d88fa 0x92c2d385da8e63)) (q (w 0x16340d383430ed2 0x18c42f9841d058a 0x176e43c847d0c5e 0x21bc4ac851f0acd) (w 0x159e430887908fa 0x1c5439d85f30721 0x21d44a9840d12e2 0x176c430856716da)))))) (q (q (q (q (q (w 0x1c4443c873110e2 0x11f4383870b074e 0x108c5b588748723 0x1f34193847d0e2a) (w 0xe441d3886b10be 0x176e6ee88748acf 0x134c26a88690da6 0x268c21184f305ea)) (q (w 0x204443688790ce6 0x217c193847d10c6 0x16b443a47118f9a 0x268c27982f30da6) (w 0x218c408886d0ce6 0x217c26a832708fa 0x1c4424e87a90f9a 0x21ac23e84230722))) (q (q (w 0x147c33945678ace 0xcd44378bb912b2 0xe4442f87cd064e 0xd6472e45678ace) (w 0x15d410082828e23 0x1cb443884970d5e 0x21b44fe86e308c2 0x1cc4100c56b10c6)) (q (w 0xa0e1c1847d09e6 0x21cc371c5b110c9 0x324c1b142838506 0x18c42c687110506) (w 0x133426984d709aa 0x217c23e886f0846 0x1f3443581010722 0x125c2088c008507)))) (q (q (q (w 0x1d5c2da84c3180a 0xfdc4328357075e 0x13542ea886910ea 0x13cc52484cd09a6) (w 0x218c43684470846 0x21ac2b3886108fa 0x2ee41e0860d0f9a 0x802141c86f0506)) (q (w 0x21cc279873107ee 0x21d4318858d0b36 0x134c26a88691bba 0x10343828707053e) (w 0xa0c3d489590782 0x21bc1c8885f10d6 0x1fba100c7cd08fa 0x5442f87cd04ce))) (q (q (w 0x16ac43242838402 0x2b0a1c8c87506af 0xd6c2da84b5092e 0x21cc32e886f154a) (w 0x167226bc4610e5a 0xbd43698653065e 0x135c43c856505f2 0xfdc4328db70b62)) (q (w 0xa5c14188610722 0x11f4431881110da 0x21a426a84cd0402 0x1c12100c7cd09a6) (w 0x21ac38e8201081a 0xa0e4f284468403 0xb0c18d432f90aa 0x5a406380e50587))))) (q (q (q (q (w 0x319422782010292 0x21ac23e86e50402 0x2de41eb816a818f 0x21bc4ac849b09c2) (w 0x135606382010292 0x31942278c2d067d 0x21ac23e8423099a 0x31e26a80c70402)) (q (w 0x21a423e832f0075 0x30d408a80a889ab 0x1e1403a8c3102de 0x2db443a84fd10ca) (w 0x25f421183f1099a 0x127443c845f1386 0x11f443784d512b2 0x2d9a08ac86b0402))) (q (q (w 0xd7c3888075178e 0x394163862e89af 0x804618816f08b6 0x5760ae82c282df) (w 0x5a4161c1210915 0x1074100816f02ba 0x2ee20aec4cd0c5e 0x21bc266815d09ae)) (q (w 0x1ea42f4803b0402 0x108c43580c710d2 0x2d9a0aec86b08fa 0x139c3188bc707c2) (w 0x34d20b7cbb9092a 0x18bc20e82c7034e 0x5740b787110e0e 0x17a401d820110de)))) (q (q (q (w 0x21ac06388690f52 0x31e3f780c7022a 0x21c208ac34510c1 0x11f443a89710e62) (w 0xcf20aec8790c22 0xfdc36986db0d7a 0xbd417c85f50722 0x204443682b305be)) (q (w 0x1b1c43c885f10c6 0x258421183cb0ebe 0x1fbc206870508fa 0x2a6c31e416f90d6) (w 0x9f430886db064a 0x125a13ec5f50bee 0x110429385030b4e 0x194c39086db0876))) (q (q (w 0x218c408886d0cd6 0x16f4206875f08fa 0xcf41268d2a858f 0xbe40ae82c7064a) (w 0xe3413e843905ea 0x258421183cb02de 0x10343638705022a 0x218c408886d10f2)) (q (w 0x217c3f7886b08fa 0x1ec20040c7818e 0xcf412e8db8822b 0x1f9c454879d0546) (w 0x120c45d8911107a 0x57620684230d8e 0x11820b7c4830845 0x5bc460425d92f6))))))) (q (q (q (q (q (q (w 0xb2c01d85ab0192 0x2764315416f899a 0x22540ca834714c2 0x92c702831d029a) (w 0x17642d582850136 0xe4c06c80cb0a7e 0x5bc11e8ab50b16 0x69c16589f3167e)) (q (w 0x137c2d081a90342 0x16842a985a10c62 0x226c17486988137 0x2eec14f85d90f6e) (w 0x137c238847d177a 0x168426689f30abe 0x17fc20687050352 0x10245ec416f8136))) (q (q (w 0x16840b78630858f 0xb1a04dc09b0d96 0x2dc4668416f8abe 0x5be2d081a902de) (w 0x111c21189e5198d 0x139c238847d1772 0x6a42a98cd1099a 0x1b2c163c09b0b42)) (q (w 0xe4e04085d685bf 0xec0a9836f008d 0x369421182c908fa 0x1c1422281a91136) (w 0xb7c31884cd081a 0x11e165809b0b42 0x17641f883db15f9 0xbac18786990a8e)))) (q (q (q (w 0x10344a88705008e 0x17cc31884cd088e 0xb1c06485a10c5a 0xd842b440478e3e) (w 0x16840d0863109f2 0x11c04d82710baa 0x18f40ae889a8353 0x1c940b2844284e3)) (q (w 0xb9c34286530eae 0x944659416585c2 0x6e431481b9058f 0x16f431e85ad074e) (w 0xb7e223871b042e 0xb7c0b282cd0c51 0x17cc2f0818d0512 0x168410b85bd0c5a))) (q (q (w 0x6362238a490e36 0x141c16fc5ab1191 0x6362d3860d031a 0x6a40c685ab1129) (w 0xd86339887a831b 0x16a4365818d0959 0x54c0ae803a831b 0xf0426682170b56)) (q (w 0x9cc16589fb0496 0x13a41ec85690352 0x13e40d0862d08ba 0x154c02386310136) (w 0xea0aec18d0b42 0x5742d5815304e2 0xf642b4824b04e6 0x117427c84e90782))))) (q (q (q (q (w 0x18c43168553099a 0x26c02381a9031a 0xb2c0d082170b42 0x26e2668694808f) (w 0x576230854f0e82 0x11d20c6c5b102a5 0x6a60548aed0742 0x36410480cb0099)) (q (w 0x15f456a420987ca 0x147c1a1831d1486 0x2ee443c886b008a 0x17cc0ac847d12b2) (w 0x82406c82ab0a86 0x133456c851110de 0x2192138c23d098a 0x2b641b1827109ca))) (q (q (w 0x21bc288823d084a 0x19ec619887484e3 0x15fc57281730b56 0x162c2a288710c62) (w 0x18fc43c8711094e 0x123c264847d0be6 0x1fbc09085430c66 0x53427a80ef0052)) (q (w 0x11ec4378209098a 0x26340b94029847a 0x11f4435829f0e1e 0x53427a87ef0a6a) (w 0x9ce266886f0412 0xac2a286e304e1 0x21bc02685211566 0x15f40f84271847a)))) (q (q (q (w 0x36415582711026 0x9ca0f8c86f0412 0x21920f8c1f10242 0xa40a684f506f2) (w 0x21bc10481f1098a 0x15f418e4029847a 0x21942da870283e3 0x17a43f740298052)) (q (w 0x1ea45dc803b10d6 0x140a138c86f1776 0xe2a139c4150896 0x9cc37f86d90836) (w 0x21b41fb86e3092e 0xf2c100815510c6 0x21ac23e84f30846 0xec30684471492))) (q (q (w 0xe2e398886f1772 0x9cc37f838d06cd 0x169c1388273892e 0x1cc4438838b10ea) (w 0x218c4368bb90076 0xf2c100815510de 0x21ac23e84f30846 0x21c2138c4470e36)) (q (w 0x554431886d04e6 0x13cc21183cb0402 0x111c38d886b08fa 0xd9e5b6887484e7) (w 0x5fc3c283fb0721 0x21ac2798201068a 0x9f46f2438b88fa 0x10e40ee821f071a)))))) (q (q (q (q (q (w 0x147c3158ca10c16 0xcbc01d89590f52 0x1b1c43c838b10c2 0x1034279827109a2) (w 0x21b423e88690846 0x55443788631022 0x1bfa13ec86b0402 0x147c210860b071a)) (q (w 0x8040aa886310da 0x13cc1e5844712a2 0x21e423e886b0846 0x112c22085028717) (w 0x1cc42d884970dfe 0x5fc3c283f910ca 0x21b44ac80c70716 0x8040aa886f10c6))) (q (q (w 0xf2c138827d0952 0x11f4435842309e6 0x1cc42d8827284e3 0x12a4138803b10ca) (w 0xdf426a427184fa 0x9c410084e70c62 0x3014398849684e7 0x1bfc22584410bbe)) (q (w 0xf040aa886310da 0x108c25482710402 0x111c524847d10d6 0x9f41fb85da84fb) (w 0x9c4435847d09e6 0x8040bd80c684fb 0xd9a063c2710e22 0x13cc063878507f6)))) (q (q (q (w 0x804273886b08fa 0x12ac5a7436784e2 0xfc1fc84cf1492 0x125c2798423088e) (w 0x1cc4439886310da 0x2f221c5c8411a5e 0x18341e0838b09ce 0x1cc424b803e8717)) (q (w 0xe941d888731a5e 0x1aba1d0c84104e2 0x16342cd88731a5e 0xe842da83e310e2) (w 0x1e1403a83f110ca 0x21a41b3847d0716 0x210410084e704fa 0x11f4279886b04e2))) (q (q (w 0x12ac2ba407590d6 0x108c22b8a950a06 0x16342f980f310d2 0x21942da849710e6) (w 0x9cc23e886b0c5e 0x139c03a86310b36 0x1e1203ac2710402 0x1d427983fb018e)) (q (w 0x21bc23e8da510ea 0xd7c1ac886b0402 0x111a03ac70b04e2 0xbac19d40c79492) (w 0xbac241856481e7 0x9c607a8ca68403 0x91a139c6d30a9d 0x13dc0b6424781ea))))) (q (q (q (q (w 0xcee12c839284fb 0x1dfc23082550ca9 0xd6603d8c4f0fe6 0xbcc04e884d0e71) (w 0x56c1e9812f12ee 0x1ffc03d85ab0c2a 0x1dfc12a87e90fea 0x1b1467f80590fe6)) (q (w 0x8c0668091074e 0x8fc0d982fe813b 0x167410d89d5057a 0xd6408084610c2a) (w 0x200c021809d01f2 0x1fa43ff82cb00f6 0x2441d382550046 0x1643f9877f019a))) (q (q (w 0x15c4af40918b6a 0xdea04ec6c51bd6 0x10d2097c2fd0776 0xee4311821107da) (w 0x262a17fc08b07de 0x11f41b282ff17ea 0x111c4f2846708d6 0xbfe4eb87f90822)) (q (w 0x275c1af81111489 0x44419f85be8223 0x8443014111819a 0xd9408883ef0772) (w 0x2794233846b08fa 0x2442d88511088e 0x1ff4021880b05fe 0x37ac07687f90822)))) (q (q (q (w 0xa0c2334091819a 0x244523809d0223 0x2463fc80cd0822 0x1fe440584830221) (w 0x2462da8090813b 0x188c40582190205 0x1ff467f87f3100e 0x11bc22980f100b2)) (q (w 0xf22081c5ab0122 0xa0e3f9880704ae 0x9fc2da85bf0125 0x40c2d587fd0772) (w 0x3342378a2f0d8a 0xbcc07442ff8122 0x1dfc2d888050d82 0x1fcc3f487f50ffe))) (q (q (w 0xa0c40387fd19fe 0x16e41d380590b56 0x262c1f740e98122 0xbfc07482838116) (w 0x28bc23986c50206 0x275c066809108de 0xfbc58e898a8123 0x242074c11513ae)) (q (w 0x16c63a4103822a 0x32e43138b2905b2 0x1dec17d879d0c46 0x24431e85b5005a) (w 0x16433080f108de 0xb64016878885b3 0x16ac1f785b9074e 0x24402c80e90206)))))))) (q (q (q (q (q (q (w 0x251409c84b881d3 0x2234051887a8207 0x10cc2268b1a85b3 0x1edc17d80a285e7) (w 0xe447f889b11f6 0xe24035403980b2 0xd8c01c86230c4e 0xe9c51782f30626)) (q (w 0x16e42da85ab13ae 0x11bc06683b30772 0x28bc4d080e901e2 0x1d9a01cc0cd08de) (w 0x7c0e0844713ca 0x2682035c0f900ae 0x104403580cd01da 0x273a035c039019a))) (q (q (w 0x3a62dc83a700c2 0x5ec03682c302cd 0x203424540f981d2 0x10d422a812f01f2) (w 0xe40358a4714ca 0xa0a07cc0cd0122 0xc41d3416793ae 0xa0e1dc81670b72)) (q (w 0xca414181470e55 0xe4066812f0122 0xa0e03580f90772 0x1144179cb5d0915) (w 0xee40488283067e 0xe4066806b01f2 0x1ae57b845e8073 0x7041b280918822)))) (q (q (q (w 0xe423980cd025e 0x4be0bd8a1681f3 0xd94208806b1381 0xe4239802b01f2) (w 0x381c3cb4039819a 0x9ea07cc7850f2a 0xc7418d8215034e 0x55e0ab86fe8507)) (q (w 0xbfe44d866f1151 0xd66241867d0f25 0x11fc1e781570b39 0x244447f841f04c2) (w 0x295417f83590f3a 0x270c245846713ce 0x117c20681cd0dee 0x11f408841578076))) (q (q (w 0x1c0f6803c8223 0x104c115836301be 0xfbc05480af075e 0xc22a810d1316) (w 0x275c011801d0056 0x1c088811e800f 0x7407d803b0822 0x1e01c80cd01fe)) (q (w 0x1f9a01ec3890c5d 0x2742418333106e 0x17cc29286ab0636 0x27dc206875f0c5e) (w 0x104422f86f708ce 0xe2409240df8076 0x12ec06f86230832 0x16ac2d883ef0982))))) (q (q (q (q (w 0x2741cb40df8b6a 0x264311812105e6 0x262c201845308a2 0x43c0bd80df07ce) (w 0x3ec20880070302 0x33407f80230056 0x32a2003c9d70072 0x73204cc187002a)) (q (w 0x2640be83cd05e6 0x1ff204cc51101a2 0x61c00a80310a9e 0x26426384cd09c6) (w 0xfc41f38a45067e 0x16d42dc83a70b56 0x1e5c19d89148063 0x27c04e409990e6))) (q (q (w 0x10443fe862f0832 0x167c3ce40df93ae 0x150420084830102 0x1002086c3a7006e) (w 0x106431185411b36 0xebc06f8037021a 0xc41f784c10976 0x16c407d803b021e)) (q (w 0x33407f80230056 0x16d42dc83a70b56 0x2c6a018c0070072 0x43206fc33f0832) (w 0x16e42da84c10976 0x19040ab40fb8b56 0xfbc1f881db073a 0x10441b1838301f6)))) (q (q (q (w 0xca42d5803b0952 0xf6417940fb93ae 0x37c07d83af07de 0x26604c891c81bf) (w 0x2fda06fc34501bd 0x27427981e508fa 0x1ff43bf83fb1a0a 0x1c01880df100e)) (q (w 0x10442dc85ab074e 0x33407f80230056 0x299431740078072 0x334003843508a6) (w 0x8c0bb86c4800f 0x3a015c0cd00f6 0x204c37786dd0676 0x13342a740318d8a))) (q (q (w 0x2761d3803705e6 0x201c6828bf703c9 0xc4077809d0f96 0x16e41f8898b074e) (w 0x117c4fb802b07de 0x11bc01c80cd0b6a 0x1c23984270b56 0x2fdc405402b93ae)) (q (w 0x3414401898703ca 0x1dfc3fe880712ee 0x140c537879c8063 0x3e428386c90a8e) (w 0x111c38d833b0f2e 0xb8c0bb409d8372 0x3e6016879481bf 0x3e404e8ad10801)))))) (q (q (q (q (w 0x27dc018809d81be 0x16d4206845f0e76 0xac0b385b9074e 0x11bc01c84110b56) (w 0x1c11e842708e6 0x2741d3402b8b62 0x117c4fb846f0822 0xaec05c80008063)) (q (w 0x140c2f28aeb009e 0x125c00884010916 0x2044431881310e6 0x115c54a84471492) (w 0x16d42dc8030813b 0x1c11e80390b62 0x2bac37d40318b56 0x1c3436e88170a0e))) (q (q (w 0x188c1788d3e81bf 0x178c0dc85f30f7a 0x1b441488d1305aa 0x7407783a30a8e) (w 0x16e414183a701be 0x1acc38d8a49152a 0x56c2238457013a 0x33420880311316)) (q (w 0x13041d2847308de 0x16d421383af06c6 0xe42d8802b0772 0xc64eb8007047a) (w 0xa440f9831d0fe1 0x292454a85e50af6 0x200c2238457144e 0x16d401887ef100a)))) (q (q (q (w 0x8f401583a50982 0x16c400380390822 0x202c10885be8057 0xe9c0dc82d305e2) (w 0x1b1407785b90f42 0x56c359846f019a 0xac01c87ef1006 0x34141fe4031800e)) (q (w 0x16e40b383f1074e 0x1f1a04ec80707de 0xe9425984d315de 0x1a2c30e8549013a) (w 0x1fec20885051016 0x10343af873b0a22 0x200c403845f0dfa 0xb540dc83c8813b))) (q (w 0x11cc04e80df850a 0x200c0ad86b30ffa 0x3dc2d8802b0fde 0x33401c80310006) (w 0x98a04ec0070626 0x2742f987ef01be 0x200c0ad86b30a22 0x4ec5b10072)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,117661905838231),(5,1121499123834839191),(6,1026919682631073939),(7,657604719695413264),(10,14362878139),(15,963884132261617799),(18,12282093703),(19,986406525491798130),(20,986406528108871734),(21,120410684907671),(22,3154370577),(24,8486452647237356961822),(25,1925150),(27,594280738807008921465844523039),(28,116012369764503),(29,14362787926),(30,120960440492146),(31,58830449360938),(33,1035928528602734689),(34,4464634536726975152184),(35,16174653495),(38,8412701704137785655410),(42,427413762655321143917864083924467887513646),(43,136903090692231),(44,1581239),(45,136901748514982),(46,50031738740750),(47,97863179329587),(48,287),(50,2332724718724998253256490438705158),(52,8744666513181148037259),(53,5839142982),(57,9187505490932795015282),(58,119309226369078),(59,11585073224685896048666),(62,117578587792402862385127441),(63,950359589014364275),(68,163421989087055435124835434502),(70,72846414577305448212709491),(72,14160683078),(73,9150666050926625734753),(74,130873119749151757940678694),(75,1121528261564129461),(76,594281949503751995968826236959),(77,1657430773328486480),(78,594280739877068700380079996958),(79,1121521665232281714),(80,1585329197751697425),(81,62126769504303),(82,8855301948774091194429),(83,18942837722587165978532398015749111814),(88,921139219294373828201833463858),(90,136128400686889749762659555718424179056646),(91,136903291977842),(93,2028471242300489109506482273075206),(95,124258908258418),(96,842273197487636595),(97,134700644655253),(98,136904701575335),(99,371),(100,16644972664),(104,121510397894811),(106,8486470663288824971398),(107,8486488680436113793171),(108,1017933926738837618),(109,8486470661086043594866),(113,136355281010803),(115,8043753299772299427996),(116,981898530703671327),(121,1441218405574606903),(124,1035907085977903135),(126,13577312604388663763017),(129,409872651033993247),(137,747788327911271366909235642399),(138,1171487),(139,61146921975065661993044060364001869858),(140,66526963490841),(149,5838725146),(150,1950121864529903671),(151,66496713050082214595928203),(157,122407096840672632358789126),(158,136903627735209),(159,269902968788146322503121567778),(160,8855279414832968810608),(161,68916852360312683276427378),(169,995415378846400626),(172,1017933926738862194),(173,432),(174,106110456176720),(175,129754922918058),(176,6107160595),(177,120960105144491),(178,33801217360022313011377338762068873468206637219874),(179,7822351843439678726283),(183,1121528809977520273),(184,3367548648892260790728930442054176270729756678),(185,19193389082),(186,157232243359758),(187,19193389070),(188,1085492868750647441),(198,1058467423098429554),(199,199018785882147),(200,842273747377504394),(201,94018043199622),(202,98416089710726),(203,9187505468389987778674),(204,111234457600773039487164461),(205,14905419600110310195234),(206,544986688108634168),(207,8855419042361449373723),(210,74961407666921881160179847),(212,4361238062473167932601977978077324),(213,9187406396345615261743),(214,4243233067197262110767),(216,311),(218,13208413748962376736809),(223,10847144907794660253702),(224,14362820694),(225,100616656707630),(226,132503701987442),(227,968389382498607239),(228,1121523315976364201),(231,1349336658593059352075972732727893606598508578),(232,1035923583082487942),(239,8855301948774091194416),(241,269898132162440588308129267722),(242,62129386946608),(243,824242854582894678),(244,120410617389210),(247,72544293987523164351414387),(248,8080642281019341365362),(250,111829881547431942942285874),(253,120409074098323),(255,3568255355679117545971117879083974054243409926),(256,4464621025927757307959),(257,262473513392659557448776220682),(258,2150183023526277184971203076702218),(260,68917110632761708053446770),(261,292766415130648607),(265,886437612163849164542370693178),(266,1053937981860438154),(268,1116976274834137118),(270,13429720619805338624043),(274,62266800964111097982738447),(275,579418808948415062281202778248),(278,1116976276981882910),(281,62871558931738411075223692),(286,120410953375858),(289,837768498751094899),(290,118210050842771),(291,8043748803868984664179),(302,359),(306,134154512908402),(307,3959676957),(308,1117027411990839411),(310,1080990364070625361),(311,842271545871089778),(312,118209782341767),(313,18777373921610477886373856949265899554),(314,15705333875),(315,175926222979120),(316,131955220938833),(317,819754100241612915),(318,544757698139343629662230347916),(319,981901281160478835),(320,13825925184),(326,156548001685547136136507382776407676731426),(331,193520556769360),(332,1288055334031802385),(333,282270278373146871828672757766),(335,193520556802136),(337,123314123386405015691821122),(338,7505387883296789250697935456788507),(339,102816619585650),(340,100617327632498),(341,102816350888050),(342,837769598330101906),(343,16712114290),(344,1693419988130136120),(345,1693419987324829752),(348,1630361895557537869),(351,1819518574713471015),(353,1269791),(355,32702437332454480851705718958408879864043574444066),(356,1585333595798208599),(363,5534662808035803062311),(364,8855301948767514066991),(367,16175153258),(374,35738087718941),(382,12550856818),(390,66195551420748845068066905),(391,1693419988130267192),(393,118211795902578),(395,5906292806),(400,102816619380883),(404,120410819158130),(407,63228026224727),(408,61484137579594074254026127533993844763),(409,1117010367815032890),(412,122406174417886809864421391),(413,4169428061659701960721),(414,175926223011888),(419,118210990121095),(420,120410953392282),(421,132504104411281),(427,16174727222),(430,544997684231733304),(432,864793387063525432),(437,1468220762355195910),(438,1612345298024603689),(440,34155733486820580630077454),(441,571997215002210520882378014834),(442,70730646814484068185931814),(443,1040450275608486038),(446,1067473522573025395),(447,9187559539076192723097),(448,120410684416114),(452,134704335839346),(455,15772155968),(456,12214730806),(458,66499000275189672045895722),(459,786458),(461,103375628089504463476801554),(463,1657386792527724592),(467,1425454),(469,1657386792527921232),(470,32039338462675541940101126),(477,8080637788417044865139),(478,579422134970316159343226077299),(481,968391028141899890),(482,1630361895557636173),(484,1695790),(487,1855545175393804336),(488,1657386792527921200),(495,117269494288329120636485649),(500,2028404386284037923462673126735878),(501,16107561072),(502,136905641074802),(506,8855473046524315656291),(510,1657386792259289136),(512,253966),(514,981902374229180496),(515,1121499123834757255),(517,986406529451376754),(518,413),(519,72544183090809514660061227),(529,6510313560),(532,3758546994),(533,436897547735523354),(534,48384350666783),(536,1017931725836279922),(537,8043753311868605218931),(539,124259244089458),(543,136123914217843328727649065152280493375494),(545,112443752355270242096021554),(546,14295474290),(547,420),(550,1103501769634365555),(555,416),(556,916146359718112981084990226462),(559,428),(560,424),(562,12281708608),(563,188022394642514),(564,32438948806682),(566,121510732496924),(568,16712081624),(579,8634112156672665083962),(581,253978),(583,986407080079966322),(585,136904499765362),(587,8634112154473641828406),(591,8855401009271242760281),(593,579422437386274564424498511987),(594,9187505489833484804210),(598,16175120486),(599,515044717463179285298995609736),(602,8117553798412569755763),(603,75264524628595319854661746),(604,1292583126337929242),(607,1441214007528095791),(612,124259378307186),(626,8080646800015688802418),(629,20106906160968600185575230289299628061),(630,9187460451637516640371),(631,569508639874179046496250413171),(632,16711901397),(633,6510280784),(637,517972787932479526),(639,102814673166450),(640,124523824041332732282282032),(641,63779392733266),(642,136904365719666),(644,1053959970750283865),(645,136905305669813),(646,134152365400178),(647,136905305702581),(648,15705358563),(649,8634062628076712550547),(650,1859759),(655,1116998272919207993),(657,9150666037730405523548),(658,136355885244595),(666,986407080079450226),(667,842269349062525062),(668,544997684231667760),(669,777497074875311477968066723887),(670,1121528263040491673),(672,986372987299758167),(673,1099002568590942322),(679,6510313552),(681,16712040562),(682,119860593377311),(683,13282196226605859799080),(685,1121524965713928361),(686,1441278881935401020),(689,3506368),(690,4464621025927824416824),(694,4464580488031405129753),(695,9150666053125447975027),(696,9150666053125448015987),(697,1117008718078369907),(700,16712007794),(702,986406527370879090),(706,130305953980587),(707,32989308665882),(708,124257364779122),(714,500915750973232424705161973518060919259202),(715,481918149437308975),(716,1396172513025081391),(718,4362567728),(719,16711909490),(722,1080994218401956012),(735,16711876722),(738,1121520564311597170),(739,113652751966364216383176756),(740,517972787932512298),(741,26391433527334),(742,6107389983),(744,206716307021912),(746,16712081601),(747,463901001410535438),(750,53332421484570),(755,32989308600346),(757,842273197957398643),(758,931005871798895159290219675704),(759,517946946456313882),(760,131957100290162),(764,299615948062349129859136684098),(765,1675405039931916340),(766,69520097640894297032425587),(767,132504104575091),(768,136903694655602),(770,9187496479882229252210),(775,113262181187615),(777,837770147750289523),(779,1017933924591100018),(780,569518312461471699435135221875),(781,463901001343385614),(782,864791192133902366),(783,71946777681974904421364665488796540957),(793,990912328974811250),(794,8412557566960416800882),(795,50583642456090),(796,102816418201768),(797,842257801975742578),(798,4362534960),(799,136904365981810),(800,136904768684146),(801,8634112117639264075814),(802,14351864145614343323654),(803,1103481976277581939),(804,14499438098204019736582),(805,1441187618846343197),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(811,119860593377307),(812,517946396431958042),(813,3547451),(815,916146359718113035518802288690),(817,3318031),(818,981904029939548275),(819,63779392602162),(820,120960440549555),(822,8080637785666051260531),(823,66526963753040),(824,3514649),(825,4362567736),(826,2089335797133173826439968242941962),(827,3383583),(831,481917599077490714),(832,106114617417873),(833,134155050057884),(834,14794739135668052885538),(835,282270278373169389826809610246),(836,6287829247410390991799128627953670),(838,15828423427809633828961),(839,3408064),(842,1657445622104334416),(843,134156593627341),(845,481918149437284378),(846,8855473062466563088476),(847,842269347921576050),(848,70730241089747271422132338),(849,3547439),(850,11437526296992653131814),(851,1666430276136091730),(852,11806461178466844139537),(853,931005871798895162593184219232),(854,9150449853955188408377),(855,517973337956999210),(856,8634112167667781435434),(857,3547447),(859,2434136759790973803798492227059736),(860,70730646787462470421659686),(861,33853944681719847509622818),(863,13872496542762679066649),(865,896339319089083022074815307806),(866,80273610948638),(868,108203325485551235583762470),(869,136355616497779),(870,3547457),(871,91277847448039477437923375),(872,7261682063565781206096727329161263),(873,18777373921608059924054163248659177506),(874,18777373921610175802492905882118455330),(875,1639371844329496620),(876,14942313105852063088706),(877,15052993570294320398402),(880,11437499272096421175334),(881,15772074038),(883,11806425149669825175577),(884,7261682063566002567025611843829807),(885,120906233092572646318964786),(886,3187027),(887,1080944184179867760),(889,1026919682631098536),(890,1117014218320576540),(891,3514711),(892,8117382631936224346265),(893,4243233054552609906714),(894,3514715),(895,247616118703174372530829410332),(900,14832836705),(901,12215246902),(902,1053922586415644778),(904,136354006147224),(905,16616688747293212372292601788047179791),(906,62126769537071),(907,11142342363015744405542),(908,29922832695026112912244742),(909,3449191),(915,1116998272918429726),(916,68916852360328629752225946),(917,120410080518298),(918,3481963),(919,238047958810662),(920,15503638582),(928,3481969),(929,11585073225236054728730),(932,16174759994),(933,3416435),(934,9150666030035837517881),(944,1053962723153895571),(948,1053945129088696492),(951,8634062630277010899082),(952,8486322008206566809616),(956,203417369329699),(961,1026942225236975816),(975,7969961829223347151000),(988,3579082729848245289008),(989,120410080764061),(1001,1288082823701585949),(1003,7969898747490334834823),(1004,1288149352678916127),(1013,950361788171845811),(1014,15503835248),(1030,981886983817388059),(1035,837749804301860922),(1037,864771402066083904),(1039,113259496685702),(1043,981864992377716826),(1049,12550594707),(1051,157234122448925),(1053,16644923512),(1055,936862535235256395),(1057,14765629643),(1058,12885426222),(1060,1117005970171936825),(1061,614090803521155593099473854511),(1063,1441214007528063023),(1065,927847086824071227),(1111,134156526633153),(1122,113261778665640),(1139,8855473083357954695207),(1173,783705507583754289),(1174,8043645190834743615543),(1175,13577348635934797389872),(1177,196819561537571),(1178,1053968764360220768),(1179,11142342353119804121105),(1181,8043618185727237677083),(1184,8486340029205837258813),(1185,1117024659184681049),(1186,157236270161951),(1187,10552654622728702066785),(1188,102816283811987),(1192,3449209),(1194,837722313356206107),(1196,1026940026482163865),(1201,13872496542763753201752),(1202,8486484160886587252763),(1203,2892063),(1204,1892382),(1205,436884901674221593),(1208,544999334170386520),(1209,66524816007216),(1210,8855473062466563088465),(1211,1080943081916342302),(1213,3481959),(1220,411078048925822023393198867443441444667426),(1221,1026937277300465809),(1222,3547423),(1223,11142297321521979711530),(1229,8855419025868775497821),(1232,100615112966278),(1233,436884901942657053),(1234,100617260548135),(1235,108205613165563492789141574),(1236,29058392078),(1237,130875075058983176161673230),(1240,11142315338119512449038),(1242,544997681681326127),(1244,1010270902122921203043815292947),(1245,134156123463818),(1246,136904768675993),(1249,3514721),(1251,3449143),(1253,86446830160559465074343983),(1254,3416379),(1255,10552519497144875737119),(1256,113259361722383),(1257,120410416455834),(1258,3481903),(1259,229),(1261,113262181187611),(1262,1080966175620202523),(1268,932356183070220359),(1269,2547999),(1273,125359158419656),(1275,3514655),(1276,136905573982361),(1277,1116998272918749241),(1278,14315123807345938333762),(1280,702614322387607579),(1281,106115422896301),(1282,12550815883),(1287,1121528812863488183),(1294,1892398),(1297,911186135677808726171221499951),(1299,1053905541636317214),(1303,972895730905047175),(1304,8043483056850581823504),(1305,981870487116439579),(1307,1288061931101593614),(1308,1035930179346415643),(1310,8412557571358463312011),(1312,102816619372691),(1313,68915892971992665942253714),(1316,3449203),(1318,64987400504012844940984455),(1319,8486484158686758821927),(1322,1117024663345430617),(1323,2170465435547780508135207559380998),(1325,13208332681418425950255),(1327,11142315338119445266446),(1330,995415378779332754),(1333,131957100216437),(1334,864790096045736000),(1339,1802357),(1342,11142090152090762821673),(1343,1026941125658230984),(1344,986406529451647123),(1346,14765433011),(1347,13651581469692323971154),(1348,9150566928848098377817),(1352,62871780292669494613074056),(1354,3416427),(1355,968374537145409671),(1361,16376537265),(1362,1121521666306441416),(1367,972895730905194646),(1373,134704738697353),(1375,968389382498336903),(1378,8634112159971199967296),(1383,118211594494102),(1384,6715398548333900587023),(1386,1053939631262097546),(1387,34759827313132582266462237),(1388,120410617782426),(1389,157236001497114),(1390,12765664862997775466522),(1392,9150638968851158327395),(1393,1414190210337841178),(1394,8634067138824709456076),(1395,75264635318065312367788238),(1396,157236672585742),(1399,12953297049),(1401,12953297041),(1406,1974368),(1409,1998941),(1410,157236269932573),(1412,118761685926023),(1413,16174817449),(1415,1058466323049865370),(1418,289712427268365160154757873716),(1419,13208413754460270772294),(1425,94904624852840169098043423),(1430,16711876789),(1432,136905573965977),(1433,986403780672577675),(1438,1040450275608510671),(1444,1040449725516660871),(1448,1666466560019808338),(1452,16712040629),(1453,252561531298705554139634548742),(1455,157240565358623),(1456,118207567044691),(1457,12550619187),(1458,12953321521),(1460,893021),(1470,106114214789265),(1477,134156526633132),(1478,109412029908191688335450154),(1479,13318999609771288756258),(1482,120409074057373),(1485,170436315250743),(1487,914333540640178315),(1488,1117005963795832919),(1493,14161502355),(1495,14832697501),(1497,842273747645841542),(1499,1026942225773822109),(1500,1121521666105204940),(1501,1121521666105114777),(1502,125359158403281),(1503,15772385453),(1507,16711909557),(1511,13208990271837422796838),(1512,136904701575337),(1525,819738705199775883),(1530,16711876821),(1536,112443752355270242096283730),(1538,15772377293),(1539,1117022464725639347),(1540,1026941125658214554),(1541,1026942225639629000),(1545,123615100291544634567647238),(1546,117269494144196338226946082),(1547,122407096840658888262115334),(1549,122105197422654854925770786),(1551,120409073991837),(1553,75264044968212307621019794),(1554,120960977551507),(1556,106114483200145),(1564,12550750355),(1568,11584825526706189361181),(1570,7933036814230610911367),(1571,7969961829223346929810),(1572,1121530463741853863),(1575,932325396946477086),(1578,111225640025577860217970735),(1579,12064621012759039246370),(1583,1974302),(1587,13355929156955920621615),(1594,134704335896755),(1600,12953444525),(1613,106114214731921),(1614,1540279456911474719),(1615,157236001497102),(1620,102265051635847),(1621,106114617442449),(1624,13208386729564038815782),(1639,118209782366361),(1640,16175038637),(1642,1026919682631073959),(1644,247606446115881701997610811420),(1645,12953444521),(1652,1058466323049701515),(1656,8412557571358731853959),(1666,1080943078694838302),(1667,120410617364555),(1672,118209782268039),(1673,1396179110363332663),(1678,102816082665619),(1680,1035941176207073319),(1685,1974318),(1686,8633913959255793655859),(1687,8633913996085943459883),(1694,1630433370859986986),(1695,9150620988537844391975),(1700,968367938397724810),(1711,127005875183751),(1712,837770148085809267),(1718,117570471193471488694116358),(1728,13872496542763753201720),(1729,1396172513092231215),(1739,1396179110363324454),(1740,1002758937318736161087940681743),(1745,503637843795665278203456558679590902759458),(1746,1085492868750573725),(1747,8892357563211104788625),(1749,9150639005139001606187),(1752,8855419025868774957083),(1763,91276150149420264703877134),(1768,8117346603139205382289),(1774,16175030477),(1784,15839486109),(1794,1026919682966642856),(1795,108203104088588605979025455),(1802,134156526633141),(1804,8855491099955487432747),(1806,12953264273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x313c1d38d050bad 0x202a06fc07b011e 0x381c36485470c4a 0x11342dc83a70372) (w 0x201c01880df013a 0x1c6c402846f019a 0xe43f78803088e 0x16ac2d880070056)) (q (w 0x40c42f40318b6a 0x4bc3ec409d90d2 0x113431740df939e 0x11cc2198451019a) (w 0x3ee003802b08de 0x2143c587710d11 0x16e41d38ad10102 0x1acc07fc3030096))) (q (q (w 0x4360ad848b0802 0x59c033803d173d 0x19e2da810c807b 0x3ec1898031007a) (w 0xf601c800708e6 0x1b40bd82330f05 0x275c4c5808b02ce 0x436189806700db)) (q (w 0x13a41d9816700cd 0xc4015803d021a 0x1c23980fb0626 0x33401c800301ee) (w 0x203403680e8807b 0x2a42033c3130916 0x37c4e781090216 0x48440685b9074e)))) (q (q (q (w 0x1b622f848b13ee 0x275c189898b01d1 0xac01e806700da 0x1c23980fb0062) (w 0x33401c800301ee 0xc401580e8807b 0x100404083c880cf 0x29c169400f801e)) (q (w 0x6e43c5877b05aa 0x1acc0278ad10102 0x3e40ad848b0802 0x4407785b9074e) (w 0x3340338303001e 0xf42da80310072 0x272007c00701f6 0x21f414d4067863a))) (q (q (w 0xb4c04a830b056a 0x19c0dc898f05aa 0x1a8c3598121009e 0x10440ad848b0802) (w 0x12e40b940678022 0x40c444831d0242 0x2ac125806711d2 0xe941df83a707ae)) (q (w 0x8c62285b9044e 0xac01c8411003a 0xf42da80310b62 0x3ec189800f1316) (w 0x205a003c9d7000e 0x122c2e681210c76 0xac0668007104e 0x1e07d803d0062))))) (q (q (q (q (w 0x201c3f987270145 0x1f3426980a0801f 0x21ac43a878510d2 0x8e12a82ec803b) (w 0x221447d82590d9d 0x21ac47c879311ee 0xae0ad854f0d46 0x3da018c06b13d2)) (q (w 0xf602c800315de 0x311a033c1b105a5 0xd8a036c9d71772 0x275c4ac409593ae) (w 0x29e4eb89f2813b 0x2ee2006c9d70019 0x275c55240df93ae 0x3de4eb84a481d3))) (q (q (w 0x12da07cc9d71779 0x275c5db40fb93ae 0x4264eb8bba8207 0x3022085c9d714fd) (w 0x275c521410d93ae 0x4464eb8c22821f 0x33c2092c9d71815 0x275c026412f93ae)) (q (w 0x55e4eb8492809b 0x28f20c3c9d70de5 0x275c0a141b193ae 0x7364eb87288287) (w 0x369a0edc9d70c69 0x275c1b9421193ae 0x5e64eb81788457 0x381204fc9d7013d)))) (q (q (q (w 0x275c4c5423393ae 0x98e4eb8cd484ab 0x36920cbc9d7032d 0x275c039428393ae) (w 0x8264eb820880e7 0x2302171cb630bc9 0x2d408342f38b72 0x1afa05ac3cb020a)) (q (w 0x4bc02d41058be6 0x7f401f412f834e 0x21f41a9834f074e 0x2cf4003837685ff) (w 0xd4c1a68a5a8627 0x81610d8204867f 0x22aa19fc25d067d 0xcfc45983598b6a))) (q (q (w 0xcfe45585b9108e 0x218a063c0c70bc9 0xbfa1b1c33f05fa 0x22ac2d888b50b72) (w 0x54c2cf42ff86c6 0xd441a980c686c7 0xc9c62040c785fe 0xa1438d89a685ff)) (q (w 0x21f21b3c0c7088e 0x224c2ce830700b6 0x1c6c29981af018e 0xcfc4318059088e) (w 0x31e459834d06a6 0x16cc0f9803f1169 0x92c11b88470492 0x6bc02188bb018e)))))) (q (q (q (q (q (w 0x1ec456853301ea 0x1004245806b0e36 0xd4c1a7834d088e 0xcfc43187f506a2) (w 0x22cc1b388b31162 0xcfc4318353069a 0x101c0c340c786b2 0x164432412f825e)) (q (w 0x15ac562803e867f 0x131c612814e869b 0xd3e178880a829f 0xd461578b030845) (w 0x1a1a1a9c0bb08cd 0x327c16a82d3009e 0x31c4c686b315b6 0x18142ad857886b3))) (q (q (w 0x239c169887486cf 0xdce22380a3138e 0x134c139c0c704e5 0xdde12d825f19b2) (w 0x31c26884cf1629 0x95c12886ba86f7 0x1d3433942218442 0xe0e20686c7097e)) (q (w 0xe2e46588490145 0x239c0334393866a 0xcd43a6806790ea 0x21411b8358873b) (w 0xd66200815b0c7a 0x31c0bb8d9902e5 0x4cc00c8b5a8743 0x122c0358481009e)))) (q (q (q (w 0x31c20d832f0802 0xe8e1e080948267 0x5ca1d8c485052d 0x232a1d9c2d113d6) (w 0x181c04a43bf8b6a 0x52c0a686ee879b 0xed61da810a87a7 0x179c4fb8235146d)) (q (w 0x2234403845f03be 0x201a052c0a50fc6 0xf5e09081df8916 0x249447d82f10089) (w 0xf66266847d0932 0x249447d89430089 0x1f0449282f1099a 0x32c13285f3016e))) (q (q (w 0xf5c262804d01d6 0x127c2a040458702 0x21d402288dd07ae 0x31c03e83de87b7) (w 0x5ec020811e80fb 0x40c06e807d0f32 0x122c4fb847f13ba 0x20d422f854f0846)) (q (w 0x42444684cd1212 0x7a44ee407d900e 0x23ec03e83da81bb 0xe041eb84c515b2) (w 0x1f643a804511ba 0x40e1c083d703d1 0x1f8c41b89670591 0x131426688fb0206))))) (q (q (q (q (w 0x2494446838107ae 0x1f402288dd100e 0x2954211404590ea 0x131426680b711f6) (w 0x11415483d70286 0x24002863b0702 0x6f4327404587ae 0x31c16882d5057e)) (q (w 0x7a44ee81de80fb 0x2de1eb832107ae 0x275452f87130b95 0x201c4d280c708c2) (w 0x20d40598059114a 0x386406980cd1212 0xe9c208891d035a 0x1145d585b9111a))) (q (q (w 0x16d41fa85e4819b 0x1d2c06688750522 0x2234208891d08ae 0x3362d880451756) (w 0x37437d40b7816e 0x1141d380b710ea 0xf5c0668b0f123a 0x245a05bc5b9111a)) (q (w 0xc740f985b50b92 0xe940228b0f123a 0xf5c06680b70996 0x141c48e40459196) (w 0x33601683a6816f 0xa7c15d838d06f5 0x254438282b10566 0x10ac1d9867b0cee)))) (q (q (q (w 0x31c52b40d382e6 0x40e063864e81bb 0x165208fc0c70ca1 0x31c37f4143818e) (w 0xac606386d883bf 0x1b6a15dc0c713f9 0x31c32242bf818e 0xdee06386488643)) (q (w 0x304a1c6c0c7182d 0x31c33a43b3818e 0x5c6063817087af 0xfa219cc0c70671) (w 0x31c6b643db818e 0xf8e06384ea87bf 0x4ea14dc0c70535 0x31c2fc413b818e))) (q (q (w 0xf9e063843e87cb 0x222151c0c70545 0x31c30f4089818e 0xfd606386d287d3) (w 0x20ffc0c703fd 0x31c0e74001818e 0xa36063828c839f 0x2d21fcc0c70da9)) (q (w 0x11f42df40b5818e 0x9bc4a440c786a2 0x36c424544038dde 0x101e2018009007a) (w 0x100c20383d303e1 0xf4c02641f1900e 0x36c44cd863687a7 0x2d84211440391da))))))) (q (q (q (q (q (q (w 0xb52203c99b0806 0x1a7c14283a711ce 0x56c35988750636 0x101c47d440980b2) (w 0x7c41e984090282 0x232a0a0c807077e 0x7c60a0823d157e 0x3dc31781051249)) (q (w 0x1c1447d829f099a 0x1f0433d867712a2 0x11f40f880ef02e6 0x16443a81510a6a) (w 0x4840a080050006 0x250c17880d2820b 0x21d448480c7124a 0x23ec57787c100b2))) (q (q (w 0x484082814911da 0x2bbc20140d3900e 0x201c4658abf0822 0x4160a080ef11f6) (w 0xc6c0a8c2850851 0x1f04063892505e2 0x34c47d805910ea 0x1acc5cd40c7820a)) (q (w 0xa7c2f9870f04ca 0x23ec49282f107b2 0x1334092806d0f82 0x131456c847d01de) (w 0x8f429a84cb009a 0x50400280d3018e 0xe72036c05910ea 0xbf42dc83a70b7e)))) (q (q (q (w 0x232c03688a50626 0x16d41ce83c8818f 0x232c17e88a501a7 0x23ec063847d06a2) (w 0x2401e406d80da 0x31e02c8a0e807b 0xe417e866905b5 0x18451b4105897a)) (q (w 0x1fcc43d87d100c3 0x506016877c824b 0x504030802d0f0d 0x1fc401187c680c3) (w 0xe9c09280610efe 0x1866e3833c8047 0x27dc36686a302ea 0x1caa092c56302b6))) (q (q (w 0x23c01141418772 0x8e17e805900f6 0x31d45c580690c59 0xe417e85b105b6) (w 0xe62d583b90996 0x50401c808b0045 0x23e433f88848047 0x2fc142863f0126)) (q (w 0x16d42dc8511074e 0x48400185b10b56 0x8e17e8023020a 0x1ff41cb8a011109) (w 0x132c00384ee8073 0x8c1dc80090006 0x1e4c06687fc80d3 0x59c23c80df0126))))) (q (q (q (q (w 0x7342da85b90b56 0x2ccc4e98349000e 0xee400183bb029a 0x16d403440238046) (w 0x95c4d140698046 0x5cc3f987f10f8e 0x117c05289f70072 0x1a409081470b56)) (q (w 0x16e40118059074e 0xfc40e683ee8047 0x11442dc83a70056 0x16d42d880090cda) (w 0x16ac26384cd0996 0x289a015c0230772 0x24d434e85070226 0xc740f982e3074e))) (q (q (w 0x111c3518a490056 0x16ac2d885b902b6 0x16d426384cd0822 0x1ff2015c3b90996) (w 0xc201bc3a7006e 0x25dc56d8c9f01fe 0x56c4fb86b30a9e 0x8f401d803708be)) (q (w 0x16c42dc83a70056 0x131c26684110b56 0xee426580230b6a 0xee405384c68057) (w 0x59c1b7866c8063 0xee4004803106b6 0x24401d40318056 0x59c20584cb06ca)))) (q (q (q (w 0xac01884cb0652 0xdc2015c0230772 0x201c3bf88030372 0x16d401b81150fde) (w 0x1ec2dc83a70b56 0x1334011802b0116 0xb0c015c3b9098e 0x1bb41b4839a8063)) (q (w 0x94c01d864d07b6 0xadc147821f0dee 0x1a6c22f85cb0412 0x7f40dc86fb08d2) (w 0x201440187f1100e 0x12a43f787ff0fd2 0x16c42d580310a22 0x16e41d380230096))) (q (q (w 0x16d4015814d0242 0xae11e84c48047 0x32c2018c4310411 0xf2c05d403784ba) (w 0x13c00c8039870a 0x2ba456d83b10846 0x119c4fb840d0e0a 0x292025c45f0dee)) (q (w 0x29240b2406993ba 0x18f4283832512f6 0x25cc2ce8461088e 0x22e41a8909123a) (w 0x17419280510405 0xb9c14885870cb2 0x4dc05a408f85c2 0x2ba414f82970026)))))) (q (q (q (q (q (w 0x27dc4e1810702e6 0xbc43d840138ce2 0xa343574091919e 0x2d625886a6814b) (w 0x21ea05dc0f10431 0x12205fc8990272 0x12605480ad03d6 0xe9a054cacf0129)) (q (w 0x75c35b40ad8492 0x3c60038474819b 0x36a07fc653057d 0x6a402440db81d6) (w 0x18402783d68093 0x1a8c20686c70b96 0x12742df410582b6 0x17ac0f68232820f))) (q (q (w 0x189c02c8b2d0686 0x1f82089c107093a 0x3ac41b870d007a 0x199c20884771612) (w 0x27dc089888b0522 0x27e42f9810708be 0x201402c8873093a 0x1f4c57787e0807b)) (q (w 0x56c4c688051116 0x11e4010811a81d7 0x26ec6a4870d0186 0xc6c07380630296) (w 0x2bbc07582850632 0x11dc20886668043 0x18c4dd8d490be6 0x11da031c3190636)))) (q (q (q (w 0x39e29286471066 0xf740f78aa30685 0x18c073862d0c5e 0xf4075802100b2) (w 0xf62da88c88043 0xfec031ce1d0f2d 0x39e16f891d09e6 0x272a010c02108fa)) (q (w 0xe9c02c82090696 0x18e2075c0210b5a 0x27dc07585891616 0x164439804708be) (w 0x18a010c5110042 0x201402c88730676 0x860108915123a 0xe9c031c5b91191))) (q (q (w 0x54010c03d0042 0xf42e6888a807b 0x248201ec8eb100a 0x236a075c4830b7e) (w 0x44e40280210256 0xf8413485d50b49 0x18c431780e1045e 0x5f437c816902d6)) (q (w 0x44c09081270fc2 0x332070c88b100a 0x1dc16a82c90656 0x27344e387050e86) (w 0x2b5c33c867b0cee 0x138c3f081270fa6 0x241441880e1099a 0x8446d8101066a))))) (q (q (q (q (w 0x222c148803d100a 0x8400a805910e6 0x1de0908540807b 0xf401080eb11b5) (w 0x10b2010c0e708fa 0xd945e7403d8096 0x1c32003c00708ea 0x11dc23c842f06f2)) (q (w 0x2bcc3f0404b8046 0x117c4fb8b050132 0xe9c2d5880500b2 0x12a04cc5b500c6) (w 0x1e23e8509000e 0xa1418d8d2d0411 0xf416a812111b6 0x241441888050916))) (q (q (w 0x23ac00385110f7e 0x1acc223871b0132 0x18c1d381b902b6 0x16d44398021122a) (w 0x2482003c8c900b2 0x16443980070232 0x13ea003c0210f7e 0x29f2010c0170032)) (q (w 0x81c1d3403d83b2 0x18e0a681b08097 0x167c3208559014d 0x17e142805e8133) (w 0x2622066c19d0845 0xf2c1a940e1864a 0x1bdc1c28019009e 0xc5c24584010846)))) (q (q (q (w 0x239420288e308be 0xe2073c32f104a 0x108c27988c3103a 0x122c200804f0032) (w 0x230422f86f708ce 0xe63fb8019862e 0x3ae0df81030d25 0x406148841b1105)) (q (w 0x5d2081c95511c5 0x27dc2ee8add075a 0x152089c45f0dfa 0x1bba02acd13066e) (w 0x8044654115808a 0x46e44a88cf10ca 0x202c3938565100d 0x4cc474412b8fe6))) (q (q (w 0x251a099c803105a 0x13ca09bc1c10906 0x624120414187ee 0x120c1f241478316) (w 0x5a6175820a82cf 0x21c443683e510f1 0x6765b4839e82d7 0x2642cf84df0211)) (q (w 0x6c616488ce8353 0x8fa0f5c47d0131 0x24420f6c241081e 0xbe431e41ef8ba2) (w 0x80e518879283e3 0x81e13083fb0a01 0x11f424183130381 0x1ab42b28884845f)))))))) (q (q (q (q (q (q (q (w 0x16d444a42339122 0x146428d83d08483 0x9760fe89888493 0x122a130c5b3074d) (w 0x214192864d07be 0x100438a82f505f2 0xa4417f42658146 0x9a644888790fce)) (q (w 0x230c40e82651195 0x16dc1d388cf10fe 0xa3e2da88950b52 0x4841d28b8d0cfd) (w 0x10440fe810d0216 0x1334090802a852f 0x122a15bc4230916 0x1c5c41a407780ee))) (q (q (w 0x11f415b42c98312 0x120c03b42e38626 0x51c1ef8c1485e3 0x1a6a030c17500c2) (w 0x9c4021414790a6 0x23244ed8146862f 0x169c43f8d2b028f 0x141c54386ae8653)) (q (w 0x292446488c703fa 0xe9c5728411088e 0x21fc19484e30b5a 0xca62aa8ddd0b4e) (w 0x131a195c5ab051e 0xcf609081270dea 0x1f6a152c4110549 0xcc609081270662)))) (q (q (q (w 0x17b424485f706ed 0x1ab4119897301e6 0x16c443f434b90be 0x704241801886a3) (w 0x20741324353862e 0xfd40a142659186 0xc8c244848d04e6 0x21244b980f30aca)) (q (w 0x152449988c310ca 0x9941d38353118e 0xcac41d856b1196 0x1c6c206873b0d8e) (w 0x16c41478351088e 0x39a139c5b11182 0x24c12381c1026e 0xa3c195845f13ee))) (q (q (w 0xd2c44140e78aaa 0x221c40a8891111a 0x4de206875f0d8e 0x21a21a5c68d08bd) (w 0x39c09b83538b9a 0xb421adc32b051e 0xd6c1b8c29105d6 0x271c07381370696)) (q (w 0x39e147832b088e 0x1644191829507ad 0x315438a8b230106 0x17436488c10792) (w 0x23cc47f88f711f6 0x39c47188f9110a 0x111c38d840d0e76 0xcac139815b0cb6))))) (q (q (q (q (w 0x17d40ef405d851e 0x231c0f7896302aa 0x120c65483cb07ee 0x7041de81b10cde) (w 0x232c13283a7062e 0xc002887f119e 0x10343af87050126 0x12a4195828f04e6)) (q (w 0xdc443240e780ba 0x271c073887f119e 0x78c01f40e7888e 0xbd417c80830472) (w 0x100462a86c90e2a 0x2234444848705b2 0x1cec40a88911116 0xa3c223871b081a))) (q (q (w 0xc8c1b681e2826f 0x28c01f85770106 0x36ac20085070e2a 0x20f448d8921124a) (w 0x5561d384470e36 0x2b8c11081f10d75 0x131c2088121035a 0x15dc1d283c70986)) (q (w 0x386428384e3007e 0x20d448b891d00d2 0x1a3c54a815b0cb6 0x2404416825c80d3) (w 0xa5423441ad922a 0x1cdc1ef8321043a 0x24cc28d86530c9a 0x20c0d6854918aa)))) (q (q (q (w 0xc9409283cf05f2 0x1c5412b80a30646 0xe9c09b815500d2 0xb2c04980110b72) (w 0x111c38d840d0e76 0x1a3c54a815b0d46 0xdaa034c4a9051e 0x96c160813798ae)) (q (w 0x8042f6848d0036 0x1b240da897301e6 0x217c35682330426 0x222c4468889090e) (w 0x1b1c44388151122 0x111c38d840d0ebe 0x55653b85e08037 0x9a4283829109c6))) (q (q (w 0x292448d892110f2 0x6c60ad865b088e 0x111c4e3837110e1 0xc8c04181e2836b) (w 0x31540efc1b3007e 0xe9c69783830802 0x21cc24b86c90b72 0x1524499840d0e76)) (q (w 0xa3c223871b036a 0x6c0d880d302d2 0xcac13980e700d2 0x6e02e84a9051e) (w 0x31540fe81df0e29 0x23041e4840d0e76 0x23ec19886c902ea 0x221441488ff11ee)))))) (q (q (q (q (q (w 0x12a400d893511f2 0x1c6c5248a9500ba 0x117c223868f13ee 0x6e147832b04e6) (w 0xc142bb86d7007d 0x194c39b875b0886 0x111c5248323064a 0x7740ea803680bb)) (q (w 0x141c339863d00ba 0x110c183848a80d3 0xc8c19286530eb6 0x4fa069c4471492) (w 0xcdc49783fd0446 0x39e2a482f505f2 0x4fe15c858f0755 0x6c609084c7017d))) (q (q (w 0x21120eac01b071d 0xa940d841df98ce 0x49c3e884e303d2 0x292443d8121017e) (w 0x2fe3478a95088e 0xa5414583d71089 0x22741a6846900a6 0x7f41e441b19142)) (q (w 0x77c2c888950362 0x14bc3478a9510f6 0x1c6c45088a50a92 0x228c05f8175088e) (w 0x75422f89f7158a 0xa3c00d88a90656 0x5d651780428037 0x3cc2f682c106ed)))) (q (q (q (w 0x5d442f86ad12e6 0x11f4199848910fe 0x221c3a4819f07ca 0x220c4448891102a) (w 0x6c206875f0d8e 0x195a0bac885051e 0xd1c1d141b18b56 0x7040f382bb0786)) (q (w 0x120c244848d1512 0xf7c0d888ed07ca 0x209402180030022 0x23a40b4893b11ca) (w 0x5d4081813911e2 0x21fa008c01b051e 0xccc2478349039a 0x224444383e508fa))) (q (q (w 0x22243a4888d110a 0x412081c01b051e 0x95c082c323064a 0x24441d38dab0e2a) (w 0x4c446783b70b72 0x246c19e80c9124a 0x104423381c08193 0xa7c26684c50056)) (q (w 0x1c140908043061a 0x5a622f86f7081a 0x5d610485a70a21 0x6c60e084830a81) (w 0x2bf4090816902ea 0x40c064801b051e 0x5a614780110242 0x108c23e84e50fa9))))) (q (q (q (q (w 0xac0f4810d099a 0x32409381b1047a 0x6c00881210206 0x7f408240c9851e) (w 0x16e41d3871504ae 0x23cc46083b711f2 0x131c09888fb11ee 0xa3c090812708da)) (q (w 0x4409081030192 0x3d4021401182d2 0x194c3ad85c68087 0x46008848a8193) (w 0x8f40e3819501b1 0x252081c6170046 0xe3a082c09d155e 0x173444c410d8022))) (q (q (w 0x8220b4c01110f6 0xbc40e041038206 0x5a445488950206 0x43414785110036) (w 0x46008889b0022 0x6e1aa83cb0285 0x40e2c783cb0755 0x436173825f04ed)) (q (w 0x23120a1c4990c4d 0x3a428786310b46 0x5a613a81c9014e 0x16bc0b485590285) (w 0x160c0e488c48287 0x18241be84a3177e 0x13c43178631096a 0x1b1c2ae885309c6)))) (q (q (q (w 0x16a44658143081a 0x50e43f85550022 0x1ee20b4c0f70131 0x167c26684e310a6) (w 0x16dc23e83a704ae 0x50c2d488cb0132 0x2662aa801110fe 0x1a5c283829716a1)) (q (w 0x126406f88c9014e 0xe9c43f84710b4e 0x111c52488c70b5a 0x138c038827c8287) (w 0x4844ed81e90692 0x90c667848b118a 0x207c00886130a16 0x122a038c0d704e2))) (q (q (w 0x21417b832503fe 0x100405187150f62 0x4403883a706fe 0x1b1c40e88c30aaa) (w 0xca4465887f081a 0x104423f8c0080e3 0xf7c0f480190eaa 0x207443f812113b6)) (q (w 0x122c00cc4471492 0x16cc46485070042 0x70420088c70c1a 0x442aa809900e2) (w 0x199c14a871881af 0x288c032854d0bbe 0x18bc2c685f301fa 0xc9442984e30c62))))))) (q (q (q (q (q (q (w 0x21404183cf0646 0xe9c20082570e2a 0x232c03881c101ae 0x111c39d8a490652) (w 0x230c43f881d081a 0x19604c8555118e 0x8f415780f715cd 0xd9a06bc01100e3)) (q (w 0x5bc07d81970942 0x14440a385c50c7e 0xe9c43f85a708e2 0xb43c680110b5a) (w 0x19406b85ad074e 0x167a04cc0990aaa 0xa1417f87d509c6 0x214a06bc2af0a1a))) (q (q (w 0x35c1d3871502ae 0x264465887f0022 0x1554032815b0cb6 0x11f401c40659182) (w 0x2a540a181c108e2 0x442aa85a90d1e 0x21419283e68133 0x1bec2008715026a)) (q (w 0x287420686c7021a 0x230c40e88cb1192 0x19443f88650b5e 0x4f446240d78132) (w 0x138c5df8c05178e 0x55207bc2670faa 0x138c07b88c90a0e 0x99c14888c70faa)))) (q (q (q (w 0x111c524886510fe 0x4406b80650aaa 0x1542c983d081ef 0x141c29587190546) (w 0x231c46188cb1a42 0x5c170811f0032 0x13c098818903ae 0x327c56d8d970416)) (q (w 0x70401c887f10ca 0x27dc4e3865b01ee 0x117c223815b0e76 0x4430680d7081a) (w 0x6604c80650aaa 0x4400c81690aa9 0x7040f5807680ab 0x4400c855500aa))) (q (q (w 0x75c0c480ea80ab 0x35e17983a68133 0x138c64d86f91189 0x1a4410b81bf13a2) (w 0xc841bd817d0c9a 0xbbc1728091002e 0x13c090813113b6 0x1004245842905aa)) (q (w 0x20741488447138e 0x149c46788c310fe 0x137411540918aaa 0xadc0158ad908fa) (w 0x276c17881c1047a 0x233c460848b0242 0xb52015c5550122 0xa4468981310132))))) (q (q (q (q (w 0x2df40d588c48123 0x2744614817f0682 0x13c4ed80170122 0xa44200848b05aa) (w 0x149c22389c710fe 0x30a446240998056 0x11f44e8860117a2 0x70403b84010c1e)) (q (w 0x16dc1d388c102d2 0x21942aa802b0132 0xfb4598402b80b2 0xae2da802a8133) (w 0xfba003c00711f1 0x1ec12a84af0732 0x28dc26d80a709be 0x1e146f887cd029e))) (q (q (w 0x15ec49b858d074a 0x21c424b88750d5e 0x1a8c22f89f703fa 0xac22b8a9502b6) (w 0x1692075c02300b2 0x138c6f887951ba2 0x6e44e987df126e 0xb54090812711ce)) (q (w 0x7f407582910df6 0x56c3518447138e 0x1f32075c0590056 0x1abc2c68df10fa6) (w 0x27dc0fe887110d6 0x1c02c802b08be 0x24dc0bf879481ef 0x49c47381b90fbe)))) (q (q (q (w 0x3dc14886fb05aa 0x271c00381fd01d6 0x1640ad86a3088e 0x348416a40eb8056) (w 0x3ac19f829101ef 0x1640158447138e 0x3f602c835281d7 0xa445918a4f05a9)) (q (w 0x271c32d80eb01fa 0xac02c844702b6 0xe0415640eb800e 0x59c43c863f0a0a) (w 0x21b443588750be2 0x16410481c110e2 0xac28883a701d6 0x4f62428300823f))) (q (q (w 0x138c6f88d3d098d 0x94c12783da8287 0x6e416a89dd028f 0x50c3ef87dd0d9e) (w 0x20dc0908135010a 0x7f408f8adb193e 0x3ac10481c1000e 0x271c22f89f7074e)) (q (w 0x2a540ad86a3088e 0xac02c851108ae 0x51a07ec0fd01d7 0x186c47282d5010a) (w 0x4d40cf86cf0372 0x271c0fe89650272 0x122c0ad86a3088e 0xe9c003802b01fa)))))) (q (q (q (q (q (w 0x16438580eb81d6 0x1a044ba869481fb 0x1cec48b8a3909c6 0x1f208fc02b081a) (w 0x1f241d2857b03f2 0x178420881e90996 0x271c14885070bca 0x115c54a84471492)) (q (w 0xf14294810280fb 0x1c04050839b09b2 0x1c141d980890de2 0x117c37b840d0e76) (w 0x4d40938457152a 0x1aa044c1390262 0xda416a853300be 0x111c38d89c7037a))) (q (q (w 0x62c0a187c880bf 0x17c23f808880d7 0x8240e08c9f0a82 0x117c4fb805900fa) (w 0x49c0358131026a 0x17e22b8a950242 0x131c1ea8c810b49 0x17c4ee84e31be2)) (q (w 0xac1188511023e 0x26c050405f8242 0x2034340879107f6 0x1c1409c805f033e) (w 0x3f4245840d0e76 0x17e07582f3000e 0x17a035c3a50b91 0x6c2a7407d8b66)))) (q (q (q (w 0x51c4c7401b87e6 0x231c46188cb0616 0x100404285b101ee 0x1a8c22389c7026a) (w 0x17c02c848b02b6 0x1f6015807d074e 0x1b8a044c48d0281 0x17e03e805f00b2)) (q (w 0x50c51c407d8b5a 0x4e416a8a4f0372 0x16437d82910242 0x2a5422389c703fa) (w 0x4f204dc02b08ae 0x70403b82f10d6a 0xa1c16983df03b2 0x348440e86cf0412))) (q (q (w 0xcd4463865701ee 0x1a8c22389c700b2 0x26c200808502b6 0x144424585ab0056) (w 0x1641ab83a70056 0x169c02f800700fa 0x2bf402f407780be 0x16e443f405f80ee)) (q (w 0xa2406e407780be 0x100416a80850526 0x29403ec447138e 0x1ae4075c54d0137) (w 0x222c40a88870da2 0x217c0dc84470e36 0x3de015888900b2 0x20c07ec2b50535))))) (q (q (q (q (w 0x100416a82d3010a 0xe9c0dc80f70916 0x271c42f888900ee 0x22340158059088e) (w 0xae02f874900be 0x21416a80fd05a5 0xd42027c04f0372 0x6a015c02b00be)) (q (w 0x41200dc40d0e76 0x2541b7809d01e2 0x5cc027817680bf 0xe9a027c98d0d66) (w 0x2d9436740779956 0xac3f885b51006 0x1dc003815b0d46 0x317c68240778b62))) (q (q (w 0xac3f888030d9e 0x56c35183c90b6a 0x1de03b85b1000e 0x201c682819d0a9d) (w 0x256206873b12ee 0x6e4078c28d14b5 0x1c6c40186c30a0e 0x1ffc22b8a95088e)) (q (w 0x25207bc1fd0fd2 0x2561e4802b0b56 0x1dc02c802b0fdd 0x3f601587f680ef) (w 0x3c4633407780ee 0x40e01587fc81e3 0x1c1e485b501ed 0x1e2d8802b0fe2)))) (q (q (q (w 0x200c2f98a270bc1 0x111c52483130c46 0x1e00380fc81ef 0x1fda082c5b101f9) (w 0xf941168181012a 0x201c3ff800700ee 0x1de01588031016 0x1dc04ac5b501f9)) (q (w 0x14143f5863e80ef 0x3f404a851081fb 0x1dc08280590be2 0xfa003c103000e) (w 0x29242f284111a0e 0x16ac0034077888e 0x56a003c02b0fee 0x15242b64095825a))) (q (q (w 0x41613583a68207 0xe9a08fc20f074d 0x8c410a412d8396 0x50610683a6827b) (w 0x24aa0a1c2310b75 0x8c40e841478462 0x5be28a83a6829f 0xe9a087c10f074d)) (q (w 0x336c1d34175952e 0x5fe68e83a682ef 0xe9a0c0c2310bf9 0x6441d3419783b6) (w 0x67611887688323 0x2b520d5c3eb074d 0x8c411341b18462 0x236118808c837b))))))))) (q (q (q (q (q (q (q (q (w 0x188a0dfc537074d 0x72e2ac81c1879a 0xac02c80070fdd 0x96c160819a800f) (w 0xc3c079801b0562 0x12242468277021a 0x10341ae86c70ebe 0x1c3f987ff0fd2)) (q (w 0xb2c39388070a92 0x443fe880b1006 0x6e2d3856b000e 0x97c12d83230191) (w 0x10344b986730ebe 0x2fd402f402b85d6 0x6444240c981be 0x1c40a940f38fe2))) (q (q (w 0x4cc47b41cd8b3e 0x13b406f81c08267 0x263c02882048383 0x14640a88890bae) (w 0xc942cc882d1b45 0x28c15e80510522 0x1b1c12b8715021a 0x56c35986a3081a)) (q (w 0x1a0a028c4471492 0x167a0e8c2af02ae 0x1c44a41d580e6 0x147428b85e083af) (w 0x1834461805083b3 0x154a028c8cb03ae 0x7340ea81d78b36 0x9842b585b100a2)))) (q (q (q (w 0x1cbc0ad401b8036 0x6e2d3801a80a3 0x202c3fe84830255 0x4ae09587fc83ab) (w 0x189a00dc5af0035 0xf420e5c1090396 0x40428141db84ae 0x4062238a490bc2)) (q (w 0x3ce00380f310f5 0x443f887270129 0x2c204ac2cb000e 0x4d404882e10eaa) (w 0x263456d82d107be 0x2924148815b0d66 0x2fc2454091888e 0x1c058c8a3158a))) (q (q (w 0x24d40aa40bf8036 0x2fc00c826708da 0x111c52480070fee 0xf2400d80f30522) (w 0x1eac174801281e7 0x221c40a847d093a 0x18f2009c00710f6 0xa2420b836106ee)) (q (w 0x13ec2f08503059a 0x10cc31183650be6 0x117c0e0835f0026 0x221c40a84471492) (w 0x6c44584871112 0x220c446800710f6 0xe343ac85fa8027 0xa2464e84490042))))) (q (q (q (q (w 0x106c0808c9f15b6 0xb2c009803b03ea 0x117c37b815b131a 0x205430684471492) (w 0x6c44584871112 0x25444287f11106 0x4e4047401381e6 0xa440ec820b11d6)) (q (w 0x24b2047c4471492 0x19cc3118139093a 0x178406985f30916 0xa440ec860d0a0e) (w 0x1b1c08684471492 0x25144744101881a 0x56c4c680070202 0x1962080c01b011e))) (q (q (w 0x1de40c788250962 0x292404781010316 0x6c22b8a95088e 0x1a419b85ee811f) (w 0x245c48e808b033e 0x76422b8a95106a 0x6c2238a490522 0x22e30680bf011e)) (q (w 0x5c0c4809111d5 0xec64f8d97128a 0x263416580bf0116 0x183400d815b0d66) (w 0xfe417487a0802f 0xec07b847d093a 0x201c3fd87e908b2 0x1c00b87fd0fe6)))) (q (q (q (w 0x76407980950596 0x111c52480130522 0x15543fb40138036 0x245a009c0f30026) (w 0xa4c3754017816e 0x84045c0dd0d0a 0xb840f687170436 0x6e42a4854d097e)) (q (w 0x222c43d888d05b2 0x221c44484870da2 0x1b1c1658007102a 0x1c6c0ad86a3081a) (w 0x4c00d84471492 0x1b3c2e08c66811f 0x22944518ac50dd2 0x142048c2cb1142))) (q (q (w 0xa4448a80518372 0x2de00d8013011e 0x6e436783370dc1 0x293a05fc2910b2e) (w 0x6dc2c6813b1be2 0x43438b81170336 0x6d44a082570146 0xc8c19280bf122e)) (q (w 0x7f437d85970592 0xa440ec8091016e 0x1b1c1658007011e 0x1acc351840d0e76) (w 0x111c524871b02b6 0x4c00d8457152a 0xe52047ca1d0027 0x1f44271862f0be6)))))) (q (q (q (q (q (w 0x7f437d81270a76 0x21ec45187f30522 0x23c0ad865b000e 0x16d4009408f8036) (w 0x1c00c88c08027 0x4e04780130fee 0x3a200cc18b0591 0x1fc2047c0a713a6)) (q (w 0x3f2048c0070022 0x6c16580b78a1e 0x2440b780bf8026 0x95c4b988908123) (w 0x1c43d888d0122 0x26426f868281bb 0x1eac0ab809f0b3e 0x1c43d825712d6))) (q (q (w 0x4c06e82af110a 0xaa048c091111a 0x202c3f487ff0a92 0x4c04887f31006) (w 0x201a009c0070022 0x4e00380130022 0xae00380110fe5 0x4ac405822f0fed)) (q (w 0x4c00380110ffa 0x1c02a40138596 0x144400385b5112a 0x230400980bf0036) (w 0x4c05f85110b6a 0x16d428840558036 0x1fdc00d8013017e 0x156695801380aa)))) (q (q (q (w 0x186c0bd807b015d 0x5e4401822d0082 0x11142d480cd0506 0x1dfc3e3824b012a) (w 0xac354864b0c7a 0x7f440582cb0e4e 0x201420686c70fe2 0x1c008801300aa)) (q (w 0x1c00887fd0036 0x2461448cd88057 0x24204acb8f0aad 0x18f4167821f04a2) (w 0x2460ad86b30ce6 0x2660fb824d131d 0x18f4048832d058d 0x16f424381650ce6))) (q (q (w 0x221c40a860d0026 0x111c524871b0372 0xac0ad86a30132 0x222c003887b1112) (w 0x1c2454240918036 0xabc28280fd0c46 0x6c16585110122 0x221402a85a90056)) (q (w 0x6e407840918026 0x228c4508ac503fa 0x115c54a871b1032 0x111c524829103b2) (w 0x8dc0308c5e813f 0x19cc31e81b70646 0x1a8c20686c70dc2 0x7640ad86b3131a))))) (q (q (q (q (w 0x27c2238a490522 0x6c048801300aa 0xa440284061800e 0x20b438c805c80a3) (w 0x4d416a8325036e 0x245433f85970262 0x56c359860d00a2 0xa440ec8457152a)) (q (w 0xb9c62f84471492 0x1c04f806105c2 0x4c04885bd0036 0x15e200dc0550056) (w 0x4c00d85530b9e 0x4e00985a90056 0x28c206873b01cd 0x1ffc3f988030e2a))) (q (q (w 0x44403880b0fd2 0x6e2b583c9000e 0x122402985c902d5 0x22410382bf010e) (w 0x26c42c7866310d6 0x1a8c0ed86530336 0x6cc19183250e76 0x10340ad85490376)) (q (w 0x21cc1c182570b96 0x21d4697887910e2 0x218442f881110da 0xf2400380110026) (w 0x10f40d2402b8036 0x5ec15f802f023a 0x22401a80ed149a 0x1ec3fe809312ee)))) (q (q (q (w 0x194c0d789b10b1e 0x1cec35181db0f8e 0xc9410c82f90b96 0x152429c82ed0646) (w 0x28c0fe840d02b6 0x1fcc40182570e2a 0x1fc43f487ff100a 0x1c00888071016)) (q (w 0x16ac015801b0792 0x1a8c19180e08023 0x95c0ad87150146 0x462da80108037) (w 0x28c06986a30079 0x204424b815b0e2a 0x183428880b710da 0x217c00388610022))) (q (q (w 0x4c1e48d2f10ea 0xac293801a8057 0x217c43085b11a5e 0x1c3f7886d1022) (w 0x16ac1e4801310ea 0x1c05887f28037 0x1d64221402b8b62 0x21404183390002)) (q (w 0x10043a582bd0003 0x205c059868f0e2a 0x1c40a848705b2 0xf242d8860d0026) (w 0x6c0088057022a 0xc142f0402f8046 0x74c2e585f30e32 0x60405981af1892))))))) (q (q (q (q (q (q (w 0x21404189a11ac2 0x4943a58323064a 0x95c003868f0e2a 0xf240118057022a) (w 0xbc008801b0a16 0x37c43e3402f8056 0x1fc436183270b1a 0x1a3c38a802f152a)) (q (w 0x4541e485b1000e 0x8c00d801100ae 0x584000402f8056 0x1c54200874b057a) (w 0x121c16c88830d1e 0x1c40a888d0fe2 0x16c4008860d0026 0xe141b540518792))) (q (q (w 0x14c40f288eb0226 0x15340fe83090c86 0x1c6c1eb819b0b96 0xce41bd86df088e) (w 0x1cec1248083010a 0x4c42454053881a 0xc9402981ac80ab 0x1c540518125057a)) (q (w 0xf24009800704ae 0xc42029c15b0d46 0x67c034803d01a6 0x245c70c891d002e) (w 0x6402a80531212 0x56c4e68a950d46 0x4430680070d1e 0xac02883c90b62)))) (q (q (q (w 0x26e41eb403d805e 0x6cc3a583a90ca6 0x1a3c01f82bd064a 0x7f431e859d0b96) (w 0x289c3fd880504ae 0x1fa43ff88071006 0x1c0158051007a 0xf242d880110c1a)) (q (w 0x13245fa402b805e 0x65401181d0805f 0xac282802f0552 0x4400d80570a22) (w 0x167a008c5b50b62 0x16ac008401b94ca 0x4400988648023 0x1c00888948027))) (q (q (w 0xac03287f68057 0x1e00880070026 0x1a008c01b0c7d 0x57446540138606) (w 0xd0c08283c904f2 0x191c5c5402b81ae 0x138c542856e805f 0x1da01ec007172a)) (q (w 0x231c003850716c6 0x352404e87d680a3 0x42c26684df0a46 0x16341d284110c62) (w 0x141c357803f0bbe 0x231c0f984471492 0x2e2c0c985f30186 0x7cc01e80510296))))) (q (q (q (q (w 0x29ac355403d800e 0x46c01d40518ebe 0x23242068051007a 0x7a42c28c06807b) (w 0x5243dd8b9509c6 0xf2401e4053800e 0x50402582610056 0x57c2f5403d800e)) (q (w 0x73a02ac0070b1a 0x24bc12f88c31092 0x24cc09f80550756 0x25ec206873b0a92) (w 0x231c28384610e5a 0x103402888cb119e 0x1c46488950182 0x984015803d0792))) (q (q (w 0x25c0bb86388057 0xac025803d800e 0x30401e4051800e 0xc74003403d800e) (w 0xac028803c80ab 0x245c035866c807b 0xa740034045808a 0x176150800680a3)) (q (w 0x1a030c11f000d 0x534003406584de 0x1ae0a5800680d3 0x1a043c315000d) (w 0xc640034091828a 0x27e18f8006812f 0x1a057c31b000d 0x12c00340b1854e)))) (q (q (q (w 0x2ce0a080068097 0x1a05bc2ab000d 0x281400340bf9482 0x33661c80068187) (w 0x1a069c4ff000d 0x33a400340d7983e 0x386419800681bb 0x3362074c17f000d)) (q (w 0x91400340f18026 0x3de0cb800681e7 0x1a07ec191000d 0x57c00341018a26) (w 0x44e0ce8006820b 0x1a08ac761000d 0xbf4003411b838a 0x47e5018006823b))) (q (q (w 0x1a092c01307d1 0x2c003405b80b6 0x49e0fd80068017 0x1a060c0c1000d) (w 0x7c003412b8862 0x5600a8006803f 0x892046c08d000d 0x6fc00341318026)) (q (w 0x4e65d98006826b 0x1a097c12f000d 0x1eec003413b9502 0x5060098358827f) (w 0x1a036c06d000d 0x4c027400780c6 0x60098000809f 0x4e1e482611191)))))) (q (q (q (q (q (w 0x18e09f84e302c5 0x4ec13d82c3015d 0xb8431e413b96b2 0x219440e85c30336) (w 0x11fc2a782b1112a 0x12d401c84cd0902 0x61c0e9813b0076 0x163c2c883a516b2)) (q (w 0x1abc01f858d0a36 0xf446381f30a0e 0xac27880130096 0xe61e487f70792) (w 0x4ec01d8b5f0089 0x1abc01f858d074a 0x263448b8807002e 0x230201ec1f302b6))) (q (q (w 0xac130803d0072 0x152009c0130792 0xf243fb802b8586 0x150c01d40138026) (w 0x1aac3ed85f3024a 0xe6435889b13f6 0xf606c80870d41 0x1d7c01c82f1119d)) (q (w 0xec206815b03aa 0xf402980150073 0x144400980b30792 0xabc5c5403d84c2) (w 0x4c130804b007a 0x21240878342807b 0x1d7c46388cf1b02 0x1c42f9840d008b)))) (q (q (q (w 0xc406c854302b2 0x152018c51100da 0xe431f859f01a2 0x9842888031002a) (w 0xf406b83c90026 0x29c421810a8027 0x167a018cacf0152 0x1ac0574039897a)) (q (w 0x231a01ec1350272 0x104414285e50a0e 0x2cc1de876f02ea 0x111c5248093000a) (w 0x29e24587f680e3 0x47446480710242 0x4c13083c91182 0x942b880ac80e3))) (q (q (w 0x24c096809700a2 0x1c41e4811d1182 0x16a012c2610026 0x4bc01e40718386) (w 0x4c012804b0166 0x3f2054c097007b 0x2c01e805500d2 0x34ac00980250152)) (q (w 0x96570891a8027 0x12c09a805d0add 0xba01ec261015e 0x2bc025803d000a) (w 0x11201ec05504c2 0x2bc0d189bb0be6 0x18405980d301ee 0xf2401e88cb081a))))) (q (q (q (q (w 0xbc04b403d80aa 0x29a017c0c1019a 0xf4022c1210792 0x2bc05a803e807b) (w 0x111c52488c90a0e 0x22fc02a88c703e6 0x56c4c6817304c2 0xd8c00d405d8792)) (q (w 0x174282863f016e 0x1fdc1e482610a22 0x114009803d0792 0x2ebc0b6403d9a56) (w 0x11e4332847a808b 0x2e8419740438086 0x2c5c1b28043117a 0x6ac230897b0a0e))) (q (q (w 0x233c4638093000a 0x4c69588c9117e 0x23041e48261007a 0x10e01e811d0792) (w 0x12e025812f0269 0x2c2458121013d 0x186400180fc8017 0x32001c04b0016)) (q (w 0xc3fb400b81d2 0xe038850b0016 0x292404b82850cbd 0x1c4005804b088e) (w 0x4c001850b04c2 0x34ac01e80430792 0x98428885048007 0xf402180030162)))) (q (q (q (w 0x2e01c863e8007 0xa006c1f300a9 0x4a42454003943a 0x16c40d883428027) (w 0x32c002800901aa 0x2bc00a827b00fe 0xcec3ce40058006 0x15201cc80b1236)) (q (w 0x16040714005800a 0x38c114856e807b 0x348438b403d807a 0x12e0b087188087) (w 0x15202ec3931129 0xa1404f403d807a 0x1c6002838e80c3 0x228c37480eb06e9))) (q (q (w 0x206444e81b900e2 0x143f988a110c2 0x1c6001846112f6 0x3400185b10085) (w 0x1fe038846113aa 0x23a42f085910095 0x151c4e985f303b6 0xaf44de80c913f2)) (q (w 0x20c04287150146 0x103439d815b1352 0x1040de404b8006 0x13c4011808f04aa) (w 0xb34025803b0266 0x10c48a87bd0f2a 0x28c0f9898f0e2e 0x56c4d4807b005a)))))))) (q (q (q (q (q (q (w 0x1b9c12b846113aa 0xc20686c7021a 0x1a3c3a5803d00aa 0x106038807f000a) (w 0x21a40f980b900ed 0x40b080550916 0x26a4020849710e6 0x1d2c0ad803d0c1a)) (q (w 0x275400c80050d1e 0x1c5405182bd08c2 0x6603f800300e2 0x200c3f7800d131d) (w 0x275403882570032 0x232a00cc00308c2 0x19a020c0190b62 0x27544bd809902ca))) (q (q (w 0x247434784610e96 0x245c4528041002e 0x6441a890910ea 0xf430680050006) (w 0xa2417082ce800b 0x169c004813c8033 0x15405785ff04f6 0xf62d380048013)) (q (w 0x6e42a8809b09f5 0x206444e88a30dd2 0x1fcc45088a910c2 0x1002020c46112f6) (w 0xc69f8973046e 0x1a9414983388087 0x20c449089051836 0x2942d5881c8097)))) (q (q (q (w 0x13ec01b80678a32 0x275430d898f0096 0x111c4e3801908c2 0x24440128164806f) (w 0x18f42ce89730436 0xdc0c58401046a 0x2924230897b0b7a 0xbac1694025888e)) (q (w 0x10c012891b006f 0x10e0018447138e 0x12e357858d01c5 0xd5a038c2391351) (w 0x7cc03040438086 0x18740dc804b059e 0x200c3f7880b100a 0x111c4e380410086))) (q (q (w 0xc0028009007a 0x2940e9807c807b 0x6e40238a5b14da 0x206444e88a3158a) (w 0x25ec3f988a110c2 0x19c27d404388c2 0x1860dc82df1c0e 0x381c04c851902c9)) (q (w 0x8d416f863d0a0e 0x16f4030818b0802 0x11844bd89d50c1a 0x18625684471492) (w 0x317c030807508e1 0x2401e85a70086 0x252002c0050006 0x175c30d81dd03ee))))) (q (q (q (q (w 0xb142c0862c8013 0xf60028055015e 0x10e00185b100b9 0x69c08982c51c29) (w 0xfc441f803e80bb 0x2c5c29c823906ca 0x1ec230897b0d92 0xc01e805c807f)) (q (w 0x6e42e54061800a 0x1d6256806080cf 0x1ac2006c00d00cd 0x10042c682350b56) (w 0x19e0018c5f16b2 0x19c020802518bd 0x6e4006824b0686 0xf4030800500ea))) (q (q (w 0x1603083570006 0x412006c0330586 0x21c13d83430ba6 0x13ea012c08d019e) (w 0xb2440c4033814a 0x784045403d8316 0x8411a89730c7a 0x111c38d8e071492)) (q (w 0x6e400c803303ee 0x22020c15b0d66 0x10411f8257006e 0x56c35986a30032) (w 0x111c38d8e07070e 0xba004c1b909f6 0x7cc00487f3004a 0x201451381b90066)))) (q (q (q (w 0xb0c40187e90ffe 0x260068003000a 0x484004848b0fdd 0x6640cd4005800a) (w 0x18c3ea40098e46 0xe8409188bf00aa 0x43417080090672 0x232c42789b50e2a)) (q (w 0x1cec36388c3112a 0x1a8c01e898d081a 0x22006c12102b6 0x16d40064009871a) (w 0xc00285270916 0xd0a006c0050b52 0x16a42da805d0262 0x10040028003001a))) (q (q (w 0x344b48004801b 0x661428112801b 0x16bc00687310009 0x14c06b4005800a) (w 0x231c07388ce801b 0x7cc01540258492 0x95c02d81af0b96 0xc02c88951196)) (q (w 0x95c012402b800a 0x103439d80a30e2a 0x2254351803d1196 0xc002805902b6) (w 0x1fdc01585af0ad6 0x108c5b48116804b 0x314131847d042e 0x1cec15e805b0a1e)))))) (q (q (w 0x230420680a30e2a 0x50c0e48527103a 0xa0412b82750c1a 0xae0018005004a) (w 0x1c07883e3117d 0x207446181a1042e 0x44c028856e800f 0x357c05f881f000e)) (w 0xbe417d82f50f62 0x230446780a30e2a 0xf 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,503637843795645456653947247261771200872463),(1,46),(2,1491059),(3,337599989572100341050927186135246782717983),(4,33615875857147258489749970348750086727150963220486),(5,1121520566727303282),(6,136354140373149),(7,9150666030035836985374),(8,9187496482084272357490),(9,6107160605),(10,1753281),(11,8855491124144945102947),(12,128654403592239),(13,9187460451088028811378),(14,106394327545127532753977398),(15,117661637206151),(16,517972787932028935),(17,14698537099),(18,131957167603827),(19,986406525491798130),(20,986406528108871734),(21,1121528262435954801),(22,3154370577),(24,986406530122924182),(25,284758551601791819545468780578),(28,74961886966965239848296495),(29,14362787926),(30,1360219041746509859),(31,34396228847257105201616038217898123279),(33,1117024664755372214),(34,900806247472857228),(35,16174653495),(36,4361238062471655263555288283840646),(37,9150395771721964380202),(38,986406526230118514),(39,15975393834818532139039),(40,12282405043),(42,1392794),(43,136903090692231),(44,1581239),(45,16711606438),(47,968390482010407065),(50,98415552807026),(52,14698111115),(53,14698111123),(54,131955824672880),(56,1950084480060678175),(57,1121517817613090930),(68,66528037576777),(71,1121516717631668378),(72,10537361547),(73,9150666050926625734753),(75,1458346),(78,119311441690777),(80,1585329197751697425),(81,62126769504303),(87,1458330),(91,12013690994),(93,74961333740300453238218782),(97,1458315),(99,136905372663991),(108,1017933926738837618),(109,8486470661086244921458),(110,129207314825355),(111,136903762043084),(112,1237139),(120,30225396227354094496661532),(121,14429905043),(124,14832836817),(125,9187564036628237844594),(127,247613398103517349159771635746),(128,1053962723153600659),(129,36574175471421784959795225),(131,136903627317362),(132,136903761952921),(134,1441214007528054825),(136,9187460452737296728210),(137,128654807236655),(138,128657558978707),(140,66526963490841),(141,16174719090),(142,1499250),(143,12953469101),(147,14698340499),(149,124259243548786),(155,2028453907815208552735172242718726),(156,100617327558790),(160,34457595885250522737139743),(161,1080992568866095151),(163,648580475191173167),(167,1035920284480225327),(168,12012945463),(169,995415378846400626),(173,432),(179,36574212409954727766007895),(180,1121523315506864242),(181,614087779435304772844225495094),(184,411077715827796721407849408258558233034758),(188,132505379938449),(198,1058467423098429554),(201,94018043199622),(212,1121523315506356338),(224,9187460451637516664947),(227,968389382498607239),(229,136904701477017),(230,1121522765482541170),(232,136903829127282),(235,136904969920626),(237,13577312604388730609711),(257,981870490338172944),(264,1085466478256726161),(286,120410953375858),(288,15503720512),(291,8043748803868984664179),(298,116562259992721),(310,1080990364070625361),(316,131955220938833),(319,981901281160478835),(320,13825925184),(332,1288055334031802385),(343,16712114290),(345,1693419987324829752),(363,5534662808035803062311),(369,69823546725036846612226079),(376,986354845357891615),(423,1116924047360507929),(438,1612345298024603689),(441,8855473083354800652335),(449,74962256118053577792389167),(452,134704335839346),(453,74962256181109477985493039),(456,12214730806),(457,9150666037732418527279),(463,1657386792527724592),(474,1058466323049849032),(512,253966),(518,413),(529,6510313560),(539,124259244089458),(547,420),(556,916146359718112981084990226462),(560,424),(562,12281708608),(581,253978),(630,9187460451637516640371),(641,63779392733266),(642,136904365719666),(647,136905305702581),(648,15705358563),(655,1116998272919207993),(666,986407080079450226),(670,1121528263040491673),(673,1099002568590942322),(679,6510313552),(681,16712040562),(697,1117008718078369907),(702,986406527370879090),(718,4362567728),(719,16711909490),(735,16711876722),(746,16712081601),(793,990912328974811250),(798,4362534960),(799,136904365981810),(848,70730241089747271422132338),(849,3547439),(857,3547447),(863,13872496542762679066649),(866,80273610948638),(868,108203325485551235583762470),(869,136355616497779),(904,136354006147224),(906,62126769537071),(907,11142342363015744405542),(909,3449191),(915,1116998272918429726),(920,15503638582),(928,3481969),(934,9150666030035837517881),(975,7969961829223347151000),(1014,15503835248),(1037,864771402066083904),(1039,113259496685702),(1061,614090803521155593099473854511),(1111,134156526633153),(1122,113261778665640),(1175,13577348635934797389872),(1178,1053968764360220768),(1201,13872496542763753201752),(1208,544999334170386520),(1222,3547423),(1232,100615112966278),(1237,130875075058983176161673230),(1242,544997681681326127),(1251,3449143),(1256,113259361722383),(1257,120410416455834),(1258,3481903),(1299,1053905541636317214),(1303,972895730905047175),(1305,981870487116439579),(1316,3449203),(1373,134704738697353),(1378,8634112159971199967296),(1444,1040449725516660871),(1507,16711909557),(1525,819738705199775883),(1570,7933036814230610911367),(1571,7969961829223346929810),(1572,1121530463741853863),(1578,111225640025577860217970735),(1624,13208386729564038815782),(1640,16175038637),(1672,118209782268039),(1680,1035941176207073319),(1729,1396172513092231215),(1806,12953264273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568379 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3b401a82d70a59 0x274428386c90a92 0x231c467884b00f6 0x230438d80930802) (w 0xac00388c9088e 0x9400180050502 0x16a4003c7f71196 0x17cc00c85e0804b)) (q (w 0x2f1c46285610c42 0x292421184cd19a2 0x2324223847d0a0e 0x169c06388c71182) (w 0x940018007000a 0xae14080048033 0xca017c5a7000d 0x32c2019c235046e))) (q (q (w 0x1784025861100e2 0x1b2c089828500a2 0x141c20080330c7a 0x230c40e88cf1192) (w 0x111c38d8a49118e 0x1c002802f02b6 0xac00c80250006 0x662d880078fee)) (q (w 0x16401181271035 0x6140488044804b 0x39413f806f0092 0x13b41af83ff1036) (w 0x16429e81c101e6 0x1c00285ab00ae 0x17cc624805a8057 0xac44b841b0bbe)))) (q (q (q (w 0x16ac28784471492 0x1e2403d85b5158a 0x9444c84010102 0xc00380570032) (w 0x122a012c00500b2 0x86c0b880f10246 0x6bc0a7871703a6 0x1c5412b82bd00b6)) (q (w 0x56c351803d0146 0x76c484402b80b2 0x140a017c5190a36 0x17cc00085e1017a) (w 0x18f402d8c49057a 0x247400b80330b3a 0x214017802b122e 0x16d401e80250802))) (q (q (w 0x16416580030b56 0x1a8c00c80570c1a 0x2924206873b02b6 0x60028007088e) (w 0x960118139015d 0x1192015c5b5000d 0x95c01f40338126 0x23e447f89350802)) (q (w 0xca01ac8f711f6 0xce00280010056 0x4e44d080e105b5 0x24c01a8032806f) (w 0x401585b10006 0x3442019c005000e 0x228445286c9035e 0xd602c88a91146))))) (q (q (q (q (w 0x8ec0f9857300a9 0x95c68882db035e 0x71c07a815b0d46 0x1304057403f803e) (w 0x9542f28c45050a 0xb401f8799002e 0x91c208844f006a 0xcc00f81c7145e)) (q (w 0x111c38d8a490b62 0x1400380030056 0x600385ab0002 0x8c012806b0d89) (w 0x7dc0108136802f 0x14cc38b823f0a96 0xb72010c2570a5e 0x840d7805b0176))) (q (q (w 0x1fcc3ff87e908c6 0xda010c36d00b2 0x5c22c82850186 0xaf401087f9003e) (w 0x1fcc40380a30e2a 0x56c3518a2700b2 0x200c2238a490e36 0x400c88050056)) (q (w 0x16ac00280070006 0x1608e8001800e 0x1e3d882e910c9 0xc00380a30fd9) (w 0x40b44007912a 0x1a840808bea802f 0x13c0ad4019809a 0xc0008865118e)))) (q (q (q (w 0x1e00287f7000e 0xc02381510225 0x860518874803f 0x40a012c5b1000d) (w 0x229445088a90372 0x147c1b987ad10c2 0xb62da80068057 0x10dc157854303a1)) (q (w 0x4012802d0a22 0x12443b282b28067 0x2284454804f0a92 0x1fcc3d688611136) (w 0x408e851f0006 0x47428f80030146 0x1b401680330002 0xce00385ab0002))) (q (q (w 0x2c4e980730c5d 0x141431f80b70036 0xb40128511055e 0xac0198001000e) (w 0xcc01d8003005a 0x1c2d58001023a 0xfbc07c8632800f 0x37c1bc8027075e)) (q (w 0x4ac06c8c4700ca 0x8c000811d047a 0xb4c1a787a08037 0xa446381b9009e) (w 0x7340ad86b30006 0x402c85af002a 0x258c4674023800e 0xe243cf847d118e)))))) (q (q (q (q (q (w 0x18bc2c085f3012e 0x1d7c01181530c62 0x16bc03681cd081a 0x400a80590b4e) (w 0x5c0a94023800e 0x230200bc0010b3e 0x1d7c46787b10d7e 0x22bc2f98865081a)) (q (w 0x5402c85a9002e 0x2aa00bc023000e 0x1c4455d8079004e 0x11c108806502f2) (w 0x3640348183188e 0x3411e80290a86 0x10dc09580590032 0x46c2ea8345002a))) (q (q (w 0xd0a006c001000e 0x660a986310ba6 0x5c0a18511001a 0x1c00080150006) (w 0x5e2da800d8046 0x18fc1ee81110b7d 0x4ac2cf85530036 0x1c00a85b10a22)) (q (w 0x46447b401b8002 0xa011c7bd1236 0x8c012c15b009e 0x400b800d0036) (w 0x202c08c87fc8047 0x5c00d80230f42 0x47c0894023801a 0x21e2013c0070006)))) (q (q (q (w 0x11f4011887112e2 0x17cc0138389188e 0x1444095801b115e 0x542d885ab00da) (w 0x3400380590002 0xe243114007802e 0x5e0008024801b 0x207a00dc0010b7d)) (q (w 0x411e80dd0a6a 0x27424d83b48047 0x411e80db0046 0x75c0844023800e) (w 0x10c00380010036 0x960a0803a8037 0x169c000811d0035 0x1c00081a88037))) (q (q (w 0x16fc25080fa804f 0xa600080070c7e 0x32015c1430005 0x4003808f0942) (w 0x141431f800b0056 0xa401385110002 0x2e00d80270a22 0x167c2a983dd0395)) (q (w 0x42006c001000e 0x428280b7020e 0x342888011800e 0x2252005c01b0016) (w 0xea006c00105c6 0x226c454800d05e2 0xc2da838a801b 0x24245400d801a))))) (q (q (q (q (w 0x43447882e1010a 0x149c4da80a30802 0x1cec01786c70706 0x11844ea803d081a) (w 0x1d3403680248013 0x90400080030012 0x16a4398800b001a 0x3600b891a8013)) (q (w 0x2282012c2eb1235 0x7a00bc009002e 0xc1c988cf05d6 0x1b44da800c803f) (w 0xc000801f0b56 0x5040278024801b 0x5c0ad800d0076 0x2400d80030002))) (q (q (w 0x164407f400d8016 0x2240b58c550912 0x1b41e082f905ea 0x21942d5805f0042) (w 0x14440038001086e 0x21e4439886d1022 0xc206873b10e2 0xec0b38390802f)) (q (w 0x21ac43c8871002e 0x4006886d10c2 0x2600580090036 0x271c2d48d831005) (w 0x1fbc393800f088e 0x14001800b0012 0x64c0328096800b 0x15f402a40098002)))) (q (q (q (w 0x1400a800100d2 0x240778b488017 0x1c08a823d0016 0x1400a80010b5e) (w 0x361a280048013 0x51c12c82030a9d 0x3e2308741073e 0x18c42c6800d02fa)) (q (w 0x9e4036800902a6 0x1c70e80030b52 0x2600280150002 0xe7c3a38d211355) (w 0x1541a181210496 0x634318858d0b02 0x169c13c806d0046 0x274400a800100b2))) (q (q (w 0x1c0028e1d0006 0x3bc03240178012 0x8f400580d90062 0x540008437000e) (w 0x50c00c800b800a 0xc00480170a22 0x260028001002a 0xd0c125892f04d9)) (q (w 0x11843a0858d001e 0x340be801d0072 0x1b402c840d0e0a 0x2c2d58011002a) (w 0x242d885b50a22 0x1c0028e1d0002 0x4c3be400f8006 0xa62008c77f0f22))))))) (q (w 0x4405087fd1466 0x5f40078631099a 0x1c70e8003001a 0x56c4c6801500da) (w 0x2c2d5840d0e0a 0x242d885b50a22 0x50002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h11 h16 h31 h39 h55 h59 h61 h79 h92 h94 h95 h97 h112 h119 h123 h125 h126 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3974 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,Z2043,Z2995⟩,⟨⟨Z308,Z4054,Z308,Z308⟩,Z1232,Z2228,Z3467⟩,⟨⟨Z565,Z4141,Z565,Z565⟩,Z1420,(R Z2460 u16 16),Z3749⟩,⟨Z820,(R Z1796 u97 97),(R u119 Z2730 119),Z3899⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),Z2083,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z382,Z4073,Z382,Z382⟩,Z1267,Z2269,Z3542⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3794⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R u126 Z2794 126),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2122 34),(R u63 Z3273 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z4105 u39 39) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1306 18),Z2320,Z3602⟩,⟨Z650,(R (R (R Z1653 u92 92) u94 94) u95 95),(R u119 Z2633 119),Z3829⟩,⟨Z941,Z1905,Z2872,Z3936⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4035,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1202,(R u98 Z2163 98),Z3385⟩,⟨⟨Z498,Z4122,Z498,Z498⟩,Z1395,Z2364,Z3651⟩,⟨Z706,(R u98 Z1742 98),Z2691,Z3860⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3978 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,Z2056,(R u126 Z3004 126)⟩,⟨⟨(R Z323 u39 39),Z4059,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1239,Z2235,Z3493⟩,⟨⟨Z592,Z4145,Z592,Z592⟩,Z1455,Z2511,Z3761⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1803 34),(R u119 Z2742 119),Z3903⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3999 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z2093,(R u126 Z3220 126)⟩,⟨⟨Z401,Z4077,Z401,Z401⟩,Z1277,Z2276,Z3560⟩,⟨Z622,Z1506,Z2597,Z3803⟩,⟨(R u82 Z912 82),Z1872,(R u127 (R u119 Z2837 119) 127),Z3923⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4022 u39 39),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1176 u95 95),(R u34 Z2131 34),Z3319⟩,⟨⟨(R u65 Z443 65),(R Z4109 u39 39),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1337 u92 92) u94 94),(R Z2327 u125 125),Z3616⟩,⟨Z654,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2652,Z3833⟩,⟨Z952,(R u34 Z1912 34),(R Z2881 u55 55),Z3941⟩⟩,⟨⟨⟨Z244,Z4040,Z244,Z244⟩,Z1215,(R (R Z2195 u11 11) u59 59),Z3399⟩,⟨⟨Z541,Z4127,Z541,Z541⟩,Z1400,(R Z2377 u112 112),Z3670⟩,⟨(R Z720 u94 94),Z1766,Z2697,Z3868⟩,⟨(R u82 Z1000 82),(R u119 Z1990 119),Z2948,(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3983,Z88,Z88⟩,Z1069,Z2064,Z3086⟩,⟨⟨Z345,Z4063,Z345,Z345⟩,Z1248,Z2242,Z3500⟩,⟨⟨Z600,Z4149,Z600,Z600⟩,(R (R Z1471 u31 31) u61 61),(R Z2537 u97 97),Z3765⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1813 34),Z2757,Z3908⟩⟩,⟨⟨⟨Z159,Z4007,Z159,Z159⟩,Z1129,Z2106,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z405,(R Z4085 u112 112),Z405,Z405⟩,Z1285,Z2294,Z3578⟩,⟨Z630,(R Z1525 u62 62),(R (R Z2619 u55 55) u59 59),Z3810⟩,⟨Z922,Z1881,(R u127 (R u119 Z2846 119) 127),(R Z3928 u39 39)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4026,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1187,(R u98 Z2148 98),Z3327⟩,⟨⟨(R u65 Z450 65),Z4114,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2331,Z3632⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1668 1) 34),Z2656,Z3840⟩,⟨Z966,(R u34 Z1923 34),(R u119 Z2888 119),Z3946⟩⟩,⟨⟨⟨Z281,Z4044,Z281,Z281⟩,Z1223,Z2205,Z3437⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,Z1404,(R u63 Z2394 63),Z3706⟩,⟨(R (R (R Z745 u11 11) u16 16) u31 31),Z1779,Z2710,Z3882⟩,⟨(R Z1021 u92 92),Z2011,(R (R Z2964 u123 123) u125 125),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3987,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),Z2074,(R Z3094 u59 59)⟩,⟨⟨(R Z377 u16 16),Z4069,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1259,Z2257,Z3536⟩,⟨⟨(R Z614 u92 92),Z4155,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨(R u18 Z890 18),(R u98 Z1829 98),(R u126 Z2781 126),Z3914⟩⟩,⟨⟨⟨Z174,Z4011,Z174,Z174⟩,Z1141,(R Z2115 u97 97),(R u63 Z3269 63)⟩,⟨⟨(R u1 Z423 1),Z4097,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1296 18),(R Z2302 u61 61),Z3591⟩,⟨Z634,(R Z1628 u31 31),(R u119 Z2626 119),Z3823⟩,⟨Z935,Z1893,(R u127 (R u119 Z2852 119) 127),Z3932⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4030,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1192,(R u98 Z2157 98),Z3337⟩,⟨⟨Z478,Z4118,Z478,Z478⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2354 u62 62),Z3639⟩,⟨(R Z693 u16 16),(R u98 Z1735 98),Z2681,Z3848⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),(R Z2911 u128 128),Z3951⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4048,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1227,(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨⟨(R Z560 u79 79),(R Z4136 u112 112),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1412,Z2456,Z3726⟩,⟨(R (R Z750 u11 11) u31 31),Z1790,(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨Z1032,Z2029,(R Z2990 u62 62),(R Z3970 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3975 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,Z2044,(R u126 Z2997 126)⟩,⟨⟨Z314,Z4055,Z314,Z314⟩,Z1233,Z2229,Z3488⟩,⟨⟨Z585,Z4142,Z585,Z585⟩,Z1447,(R Z2461 u16 16),Z3756⟩,⟨(R (R Z825 u79 79) u112 112),Z1799,Z2732,Z3900⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3996,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z2086,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z383,Z4074,Z383,Z383⟩,Z1268,(R Z2270 u112 112),Z3543⟩,⟨⟨Z619,Z4162,Z619,Z619⟩,Z1501,(R u98 (R u82 Z2586 82) 98),Z3799⟩,⟨(R u82 Z907 82),Z1850,(R u126 Z2799 126),Z3920⟩⟩,⟨⟨⟨Z187,Z4018,Z187,Z187⟩,(R u119 Z1159 119),(R u34 Z2125 34),(R u63 Z3274 63)⟩,⟨⟨(R u65 Z437 65),(R Z4106 u39 39),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3603⟩,⟨Z651,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u119 Z2639 119),Z3830⟩,⟨Z948,(R u34 Z1906 34),Z2875,Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1210,Z2170,Z3388⟩,⟨⟨(R Z507 u66 66),(R Z4124 u112 112),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1397,(R u126 Z2365 126),Z3661⟩,⟨Z715,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2692,Z3861⟩,⟨(R u18 Z986 18),Z1955,(R (R Z2935 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3979 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,(R Z2061 u112 112),Z3015⟩,⟨⟨Z330,Z4060,Z330,Z330⟩,Z1242,Z2236,Z3495⟩,⟨⟨Z593,Z4146,Z593,Z593⟩,Z1464,Z2512,Z3762⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R Z2751 u125 125),Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4000 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1114 82),Z2096,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z402,(R Z4079 u39 39),Z402,Z402⟩,Z1280,Z2281,Z3572⟩,⟨Z624,Z1508,Z2598,Z3805⟩,⟨(R u82 Z914 82),(R Z1874 u39 39),(R u127 (R u119 Z2840 119) 127),Z3924⟩⟩,⟨⟨⟨Z194,Z4023,Z194,Z194⟩,Z1182,(R u34 Z2134 34),Z3321⟩,⟨⟨(R u65 Z446 65),(R Z4110 u39 39),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨Z663,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2653,Z3835⟩,⟨Z960,(R u34 Z1916 34),(R Z2883 u55 55),Z3943⟩⟩,⟨⟨⟨Z247,(R Z4041 u112 112),Z247,Z247⟩,Z1216,(R (R Z2196 u11 11) u59 59),Z3408⟩,⟨⟨Z542,Z4128,Z542,Z542⟩,Z1401,(R u63 Z2385 63),Z3690⟩,⟨(R Z721 u94 94),(R Z1768 u39 39),Z2700,Z3875⟩,⟨(R u82 Z1008 82),(R u119 Z1996 119),(R (R Z2959 u123 123) u125 125),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3984,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1071,Z2065,Z3091⟩,⟨⟨(R Z347 u79 79),Z4065,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1251,Z2247,Z3505⟩,⟨⟨Z604,Z4150,Z604,Z604⟩,(R (R Z1473 u31 31) u61 61),(R Z2538 u97 97),Z3773⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),Z2769,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4008,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1130,Z2109,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨Z406,Z4091,Z406,Z406⟩,Z1286,(R Z2297 u61 61),Z3579⟩,⟨Z631,(R Z1526 u62 62),(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨Z924,Z1882,(R u127 (R u119 Z2847 119) 127),Z3929⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4027,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1189,(R u98 Z2151 98),Z3328⟩,⟨⟨(R u65 Z452 65),(R Z4115 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2333,Z3633⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1669 1) 34),Z2670,Z3841⟩,⟨Z970,(R u98 Z1936 98),(R u119 Z2889 119),Z3947⟩⟩,⟨⟨⟨Z287,Z4045,Z287,Z287⟩,Z1224,Z2211,Z3445⟩,⟨⟨Z554,(R Z4133 u112 112),Z554,Z554⟩,Z1406,(R u63 Z2398 63),Z3716⟩,⟨(R (R (R Z747 u11 11) u16 16) u31 31),Z1780,Z2719,Z3883⟩,⟨Z1023,Z2025,Z2965,(R Z3966 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),Z2076,(R Z3096 u59 59)⟩,⟨⟨(R Z378 u16 16),(R Z4070 u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1260,Z2258,Z3538⟩,⟨⟨(R Z615 u92 92),Z4156,(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R u126 Z2787 126),Z3915⟩⟩,⟨⟨⟨Z175,Z4012,Z175,Z175⟩,(R (R Z1151 u31 31) u55 55),(R Z2116 u97 97),(R u63 Z3270 63)⟩,⟨⟨(R u1 Z424 1),Z4099,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1297 18),Z2307,Z3594⟩,⟨Z637,(R (R Z1629 u16 16) u31 31),(R u119 Z2627 119),Z3826⟩,⟨Z936,Z1898,(R u119 Z2855 119),Z3933⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4031,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1197,(R u98 Z2158 98),Z3339⟩,⟨⟨(R Z484 u2 2),Z4119,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u126 Z2361 126),Z3641⟩,⟨Z701,(R u98 Z1736 98),Z2682,Z3849⟩,⟨(R u18 Z982 18),(R u98 Z1943 98),Z2912,(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z300,Z4050,Z300,Z300⟩,Z1228,(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨⟨(R Z561 u79 79),(R Z4137 u112 112),(R Z561 u79 79),(R Z561 u79 79)⟩,Z1413,(R Z2457 u16 16),Z3735⟩,⟨Z814,Z1792,(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨Z1037,Z2031,(R Z2991 u62 62),(R Z3971 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3976 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,Z2047,(R u126 Z2998 126)⟩,⟨⟨Z317,(R Z4056 u112 112),Z317,Z317⟩,Z1235,Z2230,Z3489⟩,⟨⟨(R (R Z588 u11 11) u16 16),Z4143,(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,Z1452,Z2488,Z3758⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1800 34),Z2736,Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z2089,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨Z389,Z4075,Z389,Z389⟩,Z1273,(R Z2271 u112 112),Z3553⟩,⟨⟨Z620,Z4163,Z620,Z620⟩,Z1502,(R u98 (R u82 Z2587 82) 98),Z3800⟩,⟨(R u82 Z909 82),Z1852,Z2802,Z3921⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4019,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u119 Z1162 119),(R u34 Z2126 34),Z3317⟩,⟨⟨(R u65 Z440 65),(R Z4107 u39 39),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨Z652,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z2644 u123 123),Z3831⟩,⟨Z949,(R u34 Z1910 34),Z2878,Z3938⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4038 u39 39),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1213,Z2172,Z3390⟩,⟨⟨(R Z509 u66 66),Z4125,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1398,(R u126 Z2374 126),Z3663⟩,⟨(R Z718 u94 94),Z1746,Z2693,Z3864⟩,⟨(R u82 Z997 82),Z1985,(R (R Z2938 u59 59) u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,(R Z2062 u112 112),Z3071⟩,⟨⟨Z333,Z4061,Z333,Z333⟩,Z1245,Z2240,Z3496⟩,⟨⟨Z595,Z4147,Z595,Z595⟩,(R (R Z1469 u31 31) u61 61),Z2513,Z3763⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),Z2753,(R Z3906 u39 39)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),Z2102,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z403,Z4081,Z403,Z403⟩,Z1282,Z2283,Z3575⟩,⟨Z626,Z1512,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1875 u39 39),(R u127 (R u119 Z2841 119) 127),Z3925⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4024,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1184,(R u34 Z2135 34),Z3323⟩,⟨⟨(R u65 Z447 65),(R Z4111 u39 39),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1343,Z2329,Z3619⟩,⟨Z664,(R u34 (R u1 Z1663 1) 34),Z2654,Z3837⟩,⟨Z961,(R u34 Z1917 34),(R Z2884 u55 55),Z3944⟩⟩,⟨⟨⟨Z275,Z4042,Z275,Z275⟩,Z1217,Z2198,Z3412⟩,⟨⟨Z546,Z4129,Z546,Z546⟩,Z1402,(R u63 Z2388 63),Z3697⟩,⟨(R Z722 u94 94),(R Z1769 u39 39),Z2706,Z3880⟩,⟨(R u82 Z1009 82),(R u119 Z2000 119),(R (R Z2960 u123 123) u125 125),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3985,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1072,Z2067,(R Z3092 u59 59)⟩,⟨⟨(R Z352 u79 79),(R Z4067 u39 39),(R Z352 u79 79),(R Z352 u79 79)⟩,Z1254,Z2252,Z3517⟩,⟨⟨Z606,Z4153,Z606,Z606⟩,Z1490,(R Z2539 u97 97),Z3774⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),(R Z2778 u62 62),Z3912⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,Z1132,(R Z2112 u97 97),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z411 1),Z4093,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1290 18),(R Z2299 u61 61),Z3581⟩,⟨Z632,Z1606,(R u119 Z2621 119),Z3816⟩,⟨Z926,Z1886,(R u127 (R u119 Z2849 119) 127),Z3930⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4028,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1190,(R u98 Z2152 98),Z3333⟩,⟨⟨Z466,Z4116,Z466,Z466⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2342,Z3635⟩,⟨Z671,(R u34 Z1719 34),Z2671,Z3842⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),(R u119 Z2892 119),(R Z3949 u39 39)⟩⟩,⟨⟨⟨Z288,Z4046,Z288,Z288⟩,Z1225,(R (R Z2217 u111 111) u123 123),Z3452⟩,⟨⟨Z558,(R Z4134 u112 112),Z558,Z558⟩,Z1407,(R u63 Z2401 63),Z3719⟩,⟨(R (R Z748 u16 16) u31 31),Z1781,(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨Z1025,Z2026,Z2968,(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z3993 u39 39),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),Z2077,Z3111⟩,⟨⟨(R Z379 u16 16),Z4071,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1262,Z2259,Z3539⟩,⟨⟨(R Z616 u92 92),Z4158,(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨(R u82 Z901 82),(R u98 Z1837 98),(R u126 Z2788 126),Z3916⟩⟩,⟨⟨⟨Z176,Z4013,Z176,Z176⟩,(R (R Z1153 u31 31) u55 55),Z2117,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z426 1),(R Z4103 u39 39),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1299 18),Z2309,Z3595⟩,⟨Z638,(R (R Z1630 u16 16) u31 31),Z2630,Z3827⟩,⟨Z937,(R Z1901 u97 97),Z2859,Z3934⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1199,(R u98 Z2160 98),Z3341⟩,⟨⟨Z486,Z4120,Z486,Z486⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2362,Z3642⟩,⟨Z702,(R u98 Z1737 98),Z2683,Z3854⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z2932,Z3953⟩⟩,⟨⟨⟨Z305,Z4051,Z305,Z305⟩,Z1230,Z2223,Z3464⟩,⟨⟨(R Z563 u79 79),(R Z4138 u112 112),(R Z563 u79 79),(R Z563 u79 79)⟩,Z1414,(R Z2458 u16 16),Z3739⟩,⟨Z815,(R Z1794 u97 97),(R u119 Z2727 119),Z3896⟩,⟨Z1038,(R Z2034 u39 39),(R u126 Z2992 126),(R (R Z3972 u79 79) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3977 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,Z2053,(R u126 Z3003 126)⟩,⟨⟨(R Z322 u39 39),Z4057,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1236,Z2233,Z3491⟩,⟨⟨(R (R Z590 u11 11) u16 16),Z4144,(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,Z1453,Z2499,Z3760⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1802 34),(R u119 Z2739 119),Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),Z2091,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z400,Z4076,Z400,Z400⟩,Z1274,(R Z2275 u112 112),Z3559⟩,⟨⟨Z621,Z4165,Z621,Z621⟩,Z1503,Z2594,Z3801⟩,⟨(R u82 Z910 82),Z1860,(R u127 (R u119 Z2834 119) 127),Z3922⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4020,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u119 Z1168 119),(R u34 Z2128 34),Z3318⟩,⟨⟨(R u65 Z441 65),(R Z4108 u39 39),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨Z653,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2647,Z3832⟩,⟨Z951,(R u34 Z1911 34),(R Z2880 u55 55),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4039,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1214,(R (R Z2193 u11 11) u59 59),Z3397⟩,⟨⟨(R Z510 u66 66),Z4126,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1399,(R u126 Z2375 126),Z3665⟩,⟨Z719,Z1754,Z2696,Z3866⟩,⟨(R u82 Z999 82),(R u119 Z1987 119),Z2947,Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3982,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1064,(R Z2063 u112 112),Z3085⟩,⟨⟨Z342,Z4062,Z342,Z342⟩,Z1247,Z2241,Z3498⟩,⟨⟨Z598,Z4148,Z598,Z598⟩,(R (R Z1470 u31 31) u61 61),Z2525,Z3764⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1812 34),Z2756,Z3907⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,(R u82 Z1121 82),Z2103,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z404,Z4083,Z404,Z404⟩,Z1283,Z2285,Z3577⟩,⟨Z628,Z1514,(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨Z917,Z1880,(R u127 (R u119 Z2843 119) 127),Z3926⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4025 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1186,(R u98 Z2145 98),Z3325⟩,⟨⟨(R u65 Z449 65),(R Z4112 u39 39),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1363 u31 31) u59 59),Z2330,Z3620⟩,⟨(R Z665 u79 79),(R u34 (R u1 Z1666 1) 34),Z2655,Z3839⟩,⟨Z963,(R u34 Z1922 34),(R u119 Z2886 119),Z3945⟩⟩,⟨⟨⟨Z277,Z4043,Z277,Z277⟩,Z1222,Z2200,Z3434⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,Z1403,(R u63 Z2392 63),Z3704⟩,⟨(R Z723 u94 94),Z1777,Z2707,Z3881⟩,⟨(R u82 Z1012 82),(R Z2006 u111 111),(R (R Z2961 u123 123) u125 125),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3986,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,Z2070,(R Z3093 u59 59)⟩,⟨⟨Z353,Z4068,Z353,Z353⟩,Z1256,Z2253,Z3521⟩,⟨⟨(R Z612 u92 92),Z4154,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1494 u94 94) u95 95),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),(R Z2779 u62 62),Z3913⟩⟩,⟨⟨⟨Z173,Z4010,Z173,Z173⟩,Z1135,(R Z2114 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z415 1),Z4095,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1293 18),(R Z2300 u61 61),Z3582⟩,⟨Z633,Z1617,Z2623,Z3817⟩,⟨Z934,Z1892,(R u127 (R u119 Z2850 119) 127),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4029,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1191,(R u98 Z2154 98),Z3335⟩,⟨⟨Z472,Z4117,Z472,Z472⟩,Z1381,Z2344,Z3637⟩,⟨Z681,(R u34 (R Z1729 u2 2) 34),Z2673,Z3847⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),Z2901,Z3950⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4047,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1226,(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨⟨(R Z559 u79 79),(R Z4135 u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1411,Z2446,Z3722⟩,⟨(R (R (R Z749 u11 11) u16 16) u31 31),Z1789,(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨Z1027,Z2028,Z2969,(R (R Z3969 u39 39) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z3994 u39 39),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1087 18),Z2080,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z380,Z4072,Z380,Z380⟩,Z1265,Z2265,Z3540⟩,⟨⟨(R Z617 u92 92),Z4159,(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R Z1498 u94 94) u125 125),(R u98 (R u82 Z2577 82) 98),Z3792⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),(R u126 Z2793 126),Z3918⟩⟩,⟨⟨⟨Z184,Z4014,Z184,Z184⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2119 34),(R u63 Z3272 63)⟩,⟨⟨(R Z429 u11 11),(R Z4104 u39 39),(R Z429 u11 11),(R Z429 u11 11)⟩,(R u18 Z1303 18),Z2311,Z3596⟩,⟨Z643,(R (R Z1631 u16 16) u31 31),(R u119 Z2632 119),Z3828⟩,⟨Z940,(R Z1903 u97 97),Z2871,Z3935⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4034,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1200,(R u98 Z2161 98),Z3352⟩,⟨⟨Z497,Z4121,Z497,Z497⟩,(R (R Z1393 u95 95) u123 123),(R u126 Z2363 126),Z3644⟩,⟨Z704,(R u98 Z1739 98),Z2690,Z3858⟩,⟨(R u18 Z984 18),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨Z306,(R Z4053 u39 39),Z306,Z306⟩,Z1231,Z2224,Z3465⟩,⟨⟨(R Z564 u79 79),(R Z4139 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1418,(R Z2459 u16 16),Z3745⟩,⟨Z817,(R Z1795 u97 97),(R u119 Z2729 119),(R Z3897 u79 79)⟩,⟨Z1039,Z2041,Z2994,(R Z3973 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
