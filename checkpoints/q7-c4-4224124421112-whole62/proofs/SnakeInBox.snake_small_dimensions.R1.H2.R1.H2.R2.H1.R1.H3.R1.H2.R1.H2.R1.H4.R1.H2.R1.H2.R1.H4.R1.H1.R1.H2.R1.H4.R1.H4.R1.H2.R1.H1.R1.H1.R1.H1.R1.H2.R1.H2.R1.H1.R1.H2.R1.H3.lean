import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2577436 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119858981978166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524526737) (lf 663625) (lf 139104664395965)) (node (node (lf 10403111059) (lf 128657222615126) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 12765570287955624935450) (lf 3506497)) (node (lf 14832345243) (lf 103916399599773) (lf 1612345848116068390) (lf 3424627)) (node (lf 15637815465) (lf 7047028807) (lf 202317388120144) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 126456320278586) (lf 4764917767) (lf 4764917767)) (lf 63225878437907) (lf 120410953392339) (lf 3350935)) (node (node (lf 47832446984199) (lf 16242221170) (lf 47832446984199) (lf 47832446984199)) (lf 136902151184565) (lf 68725718605853) (lf 3457359)) (node (lf 417827) (lf 175926222979120) (lf 136904835915977) (lf 3391869)) (node (lf 96218878664843) (lf 99739700883462732043010058) (lf 134156727894194) (lf 138548935098396))) (node (node (node (lf 614411) (lf 138551351017536) (lf 614411) (lf 614411)) (lf 7852204085) (lf 16443416787) (lf 3260709)) (node (lf 14563877015) (lf 1414163272303001626) (lf 778327) (lf 3473761)) (node (lf 1026919682631073954) (lf 11953940565911115726914) (lf 15906726059) (lf 100065222246416)) (node (lf 7315365933) (lf 7315497035) (lf 136905641320629) (lf 1876003))) (node (node (node (lf 5301985297) (lf 16644595832) (lf 5301985297) (lf 5301985297)) (lf 101717107957927) (lf 118761685926038) (lf 3424567)) (node (lf 102814874558603) (lf 35738222026781) (lf 8634112179769926238370) (lf 3441003)) (node (lf 127005875364007) (lf 98530627489893313900199942) (lf 139104127639757) (lf 10939990040)) (node (lf 11879702695) (lf 5436465227) (lf 136905641107641) (lf 113261375242286)))) (node (node (node (node (lf 1597575) (lf 128655075131446) (lf 1597575) (lf 1597575)) (lf 106114751733905) (lf 114912858284177) (lf 139104597278908)) (node (node (lf 14161240211) (lf 14630559834) (lf 14161240211) (lf 14161240211)) (lf 66524816023593) (lf 121510733373595) (lf 3195205)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 15638257863) (lf 3277173)) (node (lf 8560118009301034123400) (lf 15638012103) (lf 1990771) (lf 105563585773596))) (node (node (node (lf 11208417415) (lf 138550948364346) (lf 11208417415) (lf 11208417415)) (lf 133603213615283) (lf 120410953375891) (lf 3514795)) (node (node (lf 14429659287) (lf 16913309820) (lf 14429659287) (lf 14429659287)) (lf 136902151184537) (lf 8389369885) (lf 3359063)) (node (lf 1466531) (lf 106115490054320) (lf 1117020816129425608) (lf 3359103)) (node (lf 129205167055019) (lf 129207314784459) (lf 2007157) (lf 12215148598))) (node (node (node (lf 11476770955) (lf 14362894422) (lf 11476770955) (lf 11476770955)) (lf 16443154611) (lf 16443482325) (lf 3162411)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 6376054863) (lf 3162467)) (node (lf 56628540153895) (lf 1679561) (lf 15772442795) (lf 13087408144)) (node (lf 15906218155) (lf 7315628109) (lf 139104933028021) (lf 15704342563))) (node (node (node (lf 1187857) (lf 119860592590926) (lf 1187857) (lf 1187857)) (lf 828762948696850582) (lf 136903762043081) (lf 3277113)) (node (lf 14698111123) (lf 33539064438813) (lf 827491) (lf 3244397)) (node (lf 8486285992611741450374) (lf 127008023060679) (lf 1135037413527748780) (lf 105563317338136)) (node (lf 35737416622125) (lf 13893198023) (lf 136905573990584) (lf 15369355310)))) (node (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (lf 864788446912512144) (lf 63227757764691) (lf 3129438)) (node (node (lf 954862087250813074) (lf 133055537627226) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107974297) (lf 120960977617050) (lf 3162439)) (node (lf 1286289) (lf 9298023808194401632412) (lf 15503777959) (lf 3375481)) (node (lf 58827831877675) (lf 15638143177) (lf 1666395641519816786) (lf 117658213859356))) (node (node (node (lf 84122371432583) (lf 117660629778496) (lf 84122371432583) (lf 84122371432583)) (lf 133603213598867) (lf 8043744303020015894674) (lf 3211535)) (node (node (lf 14429642899) (lf 138553901154406) (lf 14429642899) (lf 14429642899)) (lf 9150418326558640242840) (lf 139103053766861) (lf 3539287)) (node (lf 1417379) (lf 680003) (lf 59930565173291) (lf 3473791)) (node (lf 8633859947400709554314) (lf 129206509461643) (lf 68727329415221) (lf 12886237248))) (node (node (node (lf 13624500363) (lf 1876163) (lf 13624500363) (lf 13624500363)) (lf 16443220149) (lf 1540282755446358038) (lf 3408175)) (node (lf 50031738707987) (lf 103366643826858) (lf 23623090256) (lf 3408231)) (node (lf 56628540137479) (lf 1876173) (lf 1941613) (lf 9664503824)) (node (lf 15906349229) (lf 14832771277) (lf 9298276040562678857908) (lf 16644333688))) (node (node (node (lf 3422740499) (lf 128656685744206) (lf 3422740499) (lf 3422740499)) (lf 101167352037526) (lf 977398781112287384) (lf 3473723)) (node (lf 120409073868947) (lf 68723839311917) (lf 1876195) (lf 3408241)) (node (lf 3825541159) (lf 127007486173319) (lf 1892559) (lf 117657945423896)) (node (lf 35737416622097) (lf 5436465229) (lf 2072701) (lf 136351119769646)))) (node (node (node (node (lf 188423) (lf 117660227125306) (lf 188423) (lf 188423)) (lf 63225878454323) (lf 63227757748243) (lf 3227907)) (node (node (lf 30238247673875) (lf 15436914790) (lf 30238247673875) (lf 30238247673875)) (lf 101717107875993) (lf 6241869909) (lf 3293515)) (node (lf 1581201) (lf 35738222010417) (lf 7047274569) (lf 3473785)) (node (lf 58827831861259) (lf 1663051) (lf 134706483716275) (lf 126454307012636))) (node (node (node (lf 900812294652559497) (lf 126456722931776) (lf 900812294652559497) (lf 900812294652559497)) (lf 8929061901273685835922) (lf 7852433491) (lf 3277083)) (node (node (lf 14429905047) (lf 136355683172466) (lf 14429905047) (lf 14429905047)) (lf 33539064487979) (lf 139103053652125) (lf 3318163)) (node (lf 1876137) (lf 1728707) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 3288703019) (lf 8634058123378647646346) (lf 112434676543674628493180980) (lf 13825761358))) (node (node (node (lf 918828891648401546) (lf 15705071722) (lf 918828891648401546) (lf 918828891648401546)) (lf 1396146674501828646) (lf 119311441748119) (lf 3522863)) (node (lf 10537361547) (lf 102816283967642) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 96218610196615) (lf 56630687899719) (lf 68726792478765) (lf 136349106503696)) (node (lf 3288719399) (lf 14832738445) (lf 1693419988130267192) (lf 102266258800686))) (node (node (node (lf 5570453523) (lf 119861129461846) (lf 5570453523) (lf 5570453523)) (lf 31339772813337) (lf 51133398212635) (lf 3375425)) (node (lf 10478164998020038606868) (lf 106115557187741) (lf 1892455) (lf 3506545)) (node (lf 12416524455) (lf 8486430125394151096454) (lf 7315726417) (lf 128653061865496)) (node (lf 3288702993) (lf 5436465169) (lf 1711436585663037532) (lf 12214362166))))) (node (node (node (node (node (lf 1138823) (lf 12214640694) (lf 1138823) (lf 1138823)) (lf 106114751783081) (lf 5436416017) (lf 139104127525053)) (node (node (lf 12013723795) (lf 133055269191766) (lf 12013723795) (lf 12013723795)) (lf 66524279136281) (lf 12765570287405265141786) (lf 3522881)) (node (lf 12684861589) (lf 139100906021037) (lf 1612345298024710182) (lf 3473779)) (node (lf 12416524425) (lf 7047094345) (lf 202317388120112) (lf 95667980976156))) (node (node (node (lf 4765048839) (lf 128655343566906) (lf 4765048839) (lf 4765048839)) (lf 92487031301390908245950482) (lf 133605092925651) (lf 3416479)) (node (node (lf 10268893331) (lf 16643981413) (lf 10268893331) (lf 10268893331)) (lf 136901614280857) (lf 8389369941) (lf 3490127)) (node (lf 811043) (lf 12953559225) (lf 136904835915945) (lf 3416479)) (node (lf 102815948431499) (lf 99740291233316286277107722) (lf 134156727763122) (lf 11677319203))) (node (node (node (lf 2885902347) (lf 13825065027) (lf 2885902347) (lf 2885902347)) (lf 7852236853) (lf 14832836821) (lf 3309861)) (node (lf 14563877013) (lf 1414163272302936090) (lf 778319) (lf 3490145)) (node (lf 1368103) (lf 1646787) (lf 130307900334251) (lf 102264245534736)) (node (lf 11879686315) (lf 6241787981) (lf 139104664576213) (lf 1876131))) (node (node (node (lf 5301985291) (lf 16912449603) (lf 5301985291) (lf 5301985291)) (lf 101717107957911) (lf 118761685827734) (lf 3473719)) (node (lf 120407060603019) (lf 68723839311931) (lf 8929260084949279064226) (lf 3457387)) (node (lf 127005875298439) (lf 98531217785703672605851654) (lf 139104127639725) (lf 95667712540696)) (node (lf 11745452199) (lf 5302214727) (lf 136904835801273) (lf 117659421818926)))) (node (node (node (node (lf 1204363) (lf 133053121708086) (lf 1204363) (lf 1204363)) (lf 864788446912544936) (lf 114912656949392) (lf 139104060407996)) (node (node (lf 14161436819) (lf 15369715802) (lf 14161436819) (lf 14161436819)) (lf 66524816023577) (lf 120410684874907) (lf 3260741)) (node (lf 1269911) (lf 139101174472861) (lf 15638257831) (lf 3309941)) (node (lf 1400875) (lf 14564335817) (lf 64329148555315) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 12885450816) (lf 13355901063) (lf 13355901063)) (lf 102816619585683) (lf 133605092909203) (lf 3547567)) (node (node (lf 100615582834823) (lf 128658296356966) (lf 100615582834823) (lf 100615582834823)) (lf 136901614182553) (lf 68725718556701) (lf 3424599)) (node (lf 1859747) (lf 1597507) (lf 1049465172316979368) (lf 3383707)) (node (lf 129205167022219) (lf 120410282221707) (lf 68727597867123) (lf 12482723875))) (node (node (node (lf 13624254603) (lf 14630469699) (lf 13624254603) (lf 13624254603)) (lf 12685090997) (lf 14832803989) (lf 3244331)) (node (lf 1269787) (lf 103916399583387) (lf 193520355475536) (lf 3309923)) (node (lf 30239724199943) (lf 1745097) (lf 15772246187) (lf 113259361976336)) (node (lf 12685025453) (lf 14832738507) (lf 9298276040563618513076) (lf 15704809578))) (node (node (node (lf 14026940553) (lf 13825253454) (lf 14026940553) (lf 14026940553)) (lf 101167352135846) (lf 136903762043033) (lf 3359035)) (node (lf 12550627467) (lf 68723570860077) (lf 860261) (lf 3342701)) (node (lf 8486322021408760414342) (lf 118210990497927) (lf 1925351) (lf 10201096216)) (node (lf 3288719405) (lf 114363102478534) (lf 1121530463204868280) (lf 126455514972206)))) (node (node (node (node (lf 1597587) (lf 12482797626) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 47834460741651) (lf 3162371)) (node (node (lf 954862087519248530) (lf 136354072559706) (lf 954862087519248530) (lf 954862087519248530)) (lf 136901614297269) (lf 120960977551514) (lf 3211591)) (node (lf 1581213) (lf 9298010295745849426076) (lf 1044962122311188646) (lf 3408249)) (node (lf 32438747488267) (lf 14564270217) (lf 1666395641519816754) (lf 119857237147676))) (node (node (node (lf 92918464454791) (lf 119859653066816) (lf 92918464454791) (lf 92918464454791)) (lf 6863008549520194945170) (lf 8929188018558074372242) (lf 3244303)) (node (node (lf 118209782145171) (lf 133056611369066) (lf 118209782145171) (lf 118209782145171)) (lf 9150449853405433495704) (lf 121510733389981) (lf 3359067)) (node (lf 1482915) (lf 811075) (lf 58830516477995) (lf 3506559)) (node (lf 8633913990596238000266) (lf 129207314768011) (lf 68727597867093) (lf 1335363))) (node (node (node (lf 909820593553113227) (lf 15435874371) (lf 909820593553113227) (lf 909820593553113227)) (lf 9002857885867424759956) (lf 1540282755446259734) (lf 3440943)) (node (lf 50031738707979) (lf 103366643826842) (lf 23623073872) (lf 3424615)) (node (lf 88859811084653856798556166) (lf 1876181) (lf 8389501035) (lf 126453501706256)) (node (lf 15906218125) (lf 15906513101) (lf 2039929) (lf 16912449571))) (node (node (node (lf 5570224147) (lf 133054732320846) (lf 5570224147) (lf 5570224147)) (lf 100617260679318) (lf 1117012018828214424) (lf 3506491)) (node (lf 120409073868939) (lf 68723839311901) (lf 1908965) (lf 3441009)) (node (lf 3825606697) (lf 127008023044231) (lf 1892527) (lf 119856968712216)) (node (lf 4362477615) (lf 5436465225) (lf 68727329366109) (lf 138550143057966)))) (node (node (node (node (lf 319495) (lf 119859250413626) (lf 319495) (lf 319495)) (lf 32439284424723) (lf 63228026183699) (lf 3260675)) (node (node (lf 30238247673863) (lf 15704342629) (lf 30238247673863) (lf 30238247673863)) (lf 136901614297257) (lf 6241869901) (lf 3342667)) (node (lf 105563586494608) (lf 1441187618913452080) (lf 7047274537) (lf 3187075)) (node (lf 90068884478223274941366282) (lf 58829979623499) (lf 134706483585203) (lf 128653330300956))) (node (node (node (lf 1138699) (lf 128655746220096) (lf 1138699) (lf 1138699)) (lf 3825639475) (lf 7852499029) (lf 3522845)) (node (node (lf 118209782145159) (lf 138554706460786) (lf 118209782145159) (lf 118209782145159)) (lf 33539064422427) (lf 995415378645057692) (lf 3375457)) (node (lf 1482925) (lf 1859779) (lf 1630361895557480490) (lf 9663963152)) (node (lf 4094009387) (lf 1679437) (lf 112434676557187076642734132) (lf 14362001443))) (node (node (node (lf 918828892453732493) (lf 16241279043) (lf 918828892453732493) (lf 918828892453732493)) (lf 1396146674501828630) (lf 119311441649815) (lf 3162419)) (node (lf 12550643867) (lf 1548349) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 100616656707719) (lf 56629748359175) (lf 8389501005) (lf 138548129792016)) (node (lf 3154468903) (lf 15906480269) (lf 206716307144760) (lf 105564793733166))) (node (node (node (lf 10403094675) (lf 14362124374) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 50033349713947) (lf 3408193)) (node (lf 10478164998020038606860) (lf 139101174472891) (lf 57731273482279) (lf 3539313)) (node (lf 15637749927) (lf 8486466154191170060422) (lf 7315726385) (lf 133051108442136)) (node (lf 4362477609) (lf 5436465169) (lf 1711436585663037500) (lf 13087719478))))) (node (node (node (node (node (lf 1204359) (lf 15369420854) (lf 1204359) (lf 1204359)) (lf 97318524493969) (lf 663569) (lf 139104597410012)) (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (lf 35737953542169) (lf 121510733439179) (lf 3547567)) (node (lf 14832345237) (lf 139100906021021) (lf 15638257891) (lf 3506547)) (node (lf 15637881001) (lf 14027399367) (lf 202317387923504) (lf 100066027552796))) (node (node (node (lf 11208302727) (lf 133053390143546) (lf 11208302727) (lf 11208302727)) (lf 102816619602099) (lf 133605361361107) (lf 3449251)) (node (node (lf 10268893319) (lf 16644874360) (lf 10268893319) (lf 10268893319)) (lf 106115288604825) (lf 6241820701) (lf 3162451)) (node (lf 1368227) (lf 12953559217) (lf 128108608430249) (lf 3506557)) (node (lf 129205167038635) (lf 120410416455883) (lf 1099011914909499570) (lf 11678277678))) (node (node (node (lf 5033385995) (lf 13826023502) (lf 5033385995) (lf 5033385995)) (lf 12416622771) (lf 16443449557) (lf 3326245)) (node (lf 14563877001) (lf 1414162721943142426) (lf 6376087639) (lf 3514795)) (node (lf 30239724216359) (lf 1679555) (lf 130307900137643) (lf 105562780467216)) (node (lf 12684992683) (lf 7315529805) (lf 139104664576181) (lf 15435874339))) (node (node (node (lf 1216014781417340934) (lf 16913031292) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 101717107859607) (lf 118211594469526) (lf 3506487)) (node (lf 120409073885339) (lf 33539064504349) (lf 8929278099347788546210) (lf 3506539)) (node (lf 6715398561535624495238) (lf 118211393167559) (lf 139104127393965) (lf 100065759117336)) (node (lf 96768768688294) (lf 12322848423588720623686) (lf 136905574121688) (lf 119858445107246)))) (node (node (node (node (lf 1335435) (lf 136351656640566) (lf 1335435) (lf 1335435)) (lf 797232803100295312) (lf 1728595) (lf 1139544861982818492)) (node (node (lf 7748434236364146507923) (lf 126458467762266) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 94298575369917379513745432) (lf 120960977617098) (lf 3293509)) (node (lf 1261718) (lf 139100905906333) (lf 15504007367) (lf 3342709)) (node (lf 32438747504683) (lf 15638077641) (lf 64329148424243) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 13356032135) (lf 13356032135)) (lf 133603213631667) (lf 133605361344659) (lf 3383707)) (node (node (lf 118209782161559) (lf 133056342933606) (lf 118209782161559) (lf 118209782161559)) (lf 7084382990303170461848) (lf 139103053766869) (lf 3473751)) (node (lf 10773348927599370633250) (lf 581699) (lf 1117020815994978472) (lf 3408255)) (node (lf 6862972516324592599178) (lf 129207314800843) (lf 66528306159701) (lf 12483584058))) (node (node (node (lf 11476885643) (lf 14631329882) (lf 11476885643) (lf 11476885643)) (lf 16443187381) (lf 1761367) (lf 3309867)) (node (lf 32437539397651) (lf 102816351084699) (lf 23623090268) (lf 3342691)) (node (lf 56628540203047) (lf 1876169) (lf 129207851638955) (lf 117657408552976)) (node (lf 11879686285) (lf 15906480331) (lf 9150688575524852891828) (lf 16241680498))) (node (node (node (lf 936845489248239752) (lf 15369617486) (lf 936845489248239752) (lf 936845489248239752)) (lf 101167352135830) (lf 136903762026649) (lf 3391803)) (node (lf 14698111115) (lf 68723570860061) (lf 893029) (lf 3285391)) (node (lf 8486322024707295297670) (lf 127008023109831) (lf 1925327) (lf 13087473688)) (node (lf 35737416622121) (lf 1712209) (lf 136904768684216) (lf 128654538260526)))) (node (node (node (node (lf 873787397950750854) (lf 13087752250) (lf 873787397950750854) (lf 873787397950750854)) (lf 32439284441139) (lf 63228026216531) (lf 3187075)) (node (node (lf 954862087519273109) (lf 138553095848026) (lf 954862087519273109) (lf 954862087519273109)) (lf 106115288719529) (lf 120410617757850) (lf 3162443)) (node (lf 1253521) (lf 9298023808193998979228) (lf 1908841) (lf 3424633)) (node (lf 58827831894059) (lf 15638012041) (lf 1666395641519685682) (lf 10469810204))) (node (node (node (lf 110511187370119) (lf 12885729344) (lf 110511187370119) (lf 110511187370119)) (lf 8929043885775664726162) (lf 8929206032956583854226) (lf 3293455)) (node (node (lf 12282159239) (lf 136355146301546) (lf 12282159239) (lf 12282159239)) (lf 9150449853405299277976) (lf 139103053766813) (lf 3391835)) (node (lf 1417385) (lf 1630403) (lf 1630362445917470794) (lf 3539327)) (node (lf 8633913991695749628042) (lf 8043708269824413548682) (lf 68727597867061) (lf 1597603))) (node (node (node (lf 9887797121270329483274) (lf 15436636262) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1499191) (lf 12617996332616565440534) (lf 3457327)) (node (lf 10404368996933625331722) (lf 103366643761306) (lf 1859683) (lf 3457383)) (node (lf 88859811120682653817520134) (lf 1026937276964864194) (lf 7315742797) (lf 128652524994576)) (node (lf 8707709976289488486540) (lf 14027432077) (lf 66528306077753) (lf 16912769148))) (node (node (node (lf 3422773267) (lf 136353267253326) (lf 3422773267) (lf 3422773267)) (lf 1515577) (lf 1794139) (lf 3522875)) (node (lf 8043618171440365453450) (lf 106115557187765) (lf 1941733) (lf 3457393)) (node (lf 7046897705) (lf 8486466157489772093634) (lf 1695919) (lf 15369175064)) (node (lf 3288719377) (lf 5436465225) (lf 68727329366077) (lf 102266795671606)))) (node (node (node (node (lf 581639) (lf 12483076154) (lf 581639) (lf 581639)) (lf 63225878470707) (lf 102157552558725185994768402) (lf 3293443)) (node (node (lf 47832447000599) (lf 15705350250) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297241) (lf 8389369947) (lf 3359055)) (node (lf 319523) (lf 175926223011896) (lf 8121032745) (lf 3219847)) (node (lf 90068884532266470469812234) (lf 58829979639883) (lf 133605898215603) (lf 133051376877596))) (node (node (node (lf 221195) (lf 133053792796736) (lf 221195) (lf 221195)) (lf 7852171315) (lf 14564368595) (lf 3178789)) (node (node (lf 7896026202252887867526) (lf 138555109113976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 32439015923739) (lf 1135028616360984732) (lf 3408225)) (node (lf 1876141) (lf 630857) (lf 15906726115) (lf 10939924496)) (node (lf 7315234859) (lf 5436448843) (lf 139104933028083) (lf 14362632278))) (node (node (node (lf 3154255883) (lf 16241942642) (lf 3154255883) (lf 3154255883)) (lf 1396146674501730326) (lf 118211661586583) (lf 3359031)) (node (lf 14698127515) (lf 35738222026805) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 127005875314855) (lf 56630687948871) (lf 8389500973) (lf 85772107743256)) (node (lf 1360113478899417126) (lf 8707854109071898132620) (lf 206716307046456) (lf 11677491246))) (node (node (node (lf 12013707411) (lf 15369683030) (lf 12013707411) (lf 12013707411)) (lf 35737953558553) (lf 12765570287955625001034) (lf 3440961)) (node (lf 10537361557) (lf 103916399665309) (lf 1612345848116297798) (lf 3359091)) (node (lf 12416589993) (lf 1646665) (lf 7315529777) (lf 136349643374616)) (node (lf 4362477585) (lf 663629) (lf 1711436585662906428) (lf 113261912113206))))) (node (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (lf 106114751766673) (lf 114912858316945) (lf 139104597409980)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 66524816023605) (lf 121510733439131) (lf 3178821)) (node (lf 14832607389) (lf 139101174472885) (lf 128108608643271) (lf 3539315)) (node (lf 15637749897) (lf 14564270279) (lf 202317119488048) (lf 102265050841116))) (node (node (node (lf 13355786375) (lf 136351925076026) (lf 13355786375) (lf 13355786375)) (lf 133602945179827) (lf 133605361377491) (lf 3482023)) (node (node (lf 12282175639) (lf 16912449637) (lf 12282175639) (lf 12282175639)) (lf 136902151184553) (lf 8389369933) (lf 3342675)) (node (lf 1400995) (lf 12953526449) (lf 136904835670185) (lf 3539325)) (node (lf 102816082649227) (lf 113813212455051) (lf 133605831098546) (lf 12214255651))) (node (node (node (lf 5033517067) (lf 14362001475) (lf 5033517067) (lf 5033517067)) (lf 12685058227) (lf 14564368533) (lf 3162407)) (node (lf 14564139161) (lf 103916399648939) (lf 6376087631) (lf 3539297)) (node (lf 56628003282983) (lf 1745091) (lf 15772442827) (lf 9664225296)) (node (lf 11611234445) (lf 5436448781) (lf 139104933028053) (lf 15436374118))) (node (node (node (lf 9961593105863934033926) (lf 117661569302606) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 100617327796375) (lf 136903762043093) (lf 3522871)) (node (lf 12550627475) (lf 68723570860085) (lf 1876069) (lf 3539307)) (node (lf 8486322024707362447522) (lf 113812943986823) (lf 1067481769849749676) (lf 102264782405656)) (node (lf 1450033) (lf 14027448523) (lf 136905574121656) (lf 11677769774)))) (node (node (node (node (lf 1597579) (lf 138550679928886) (lf 1597579) (lf 1597579)) (lf 864788446912544912) (lf 50033618231379) (lf 1139544861982818492)) (node (node (lf 954848893111279762) (lf 128657491050586) (lf 954848893111279762) (lf 954848893111279762)) (lf 106115288719541) (lf 990912328639266970) (lf 3342661)) (node (lf 1286297) (lf 9298023808194401697948) (lf 15504007335) (lf 3252619)) (node (lf 58827026571307) (lf 14027399305) (lf 63228563054643) (lf 113260167282716))) (node (node (node (lf 891803995751907463) (lf 113262583201856) (lf 891803995751907463) (lf 891803995751907463)) (lf 133602945163411) (lf 8929206034056162730178) (lf 3244301)) (node (node (lf 12282159251) (lf 136354877866086) (lf 12282159251) (lf 12282159251)) (lf 9150449853405433594008) (lf 121510733455517) (lf 3490135)) (node (lf 1384611) (lf 614467) (lf 1925227) (lf 3441023)) (node (lf 8633913991695816810658) (lf 120410416439435) (lf 66528306159669) (lf 12885426211))) (node (node (node (lf 13624369291) (lf 1876035) (lf 13624369291) (lf 13624369291)) (lf 12685058197) (lf 1540282755446358086) (lf 3359023)) (node (lf 50031738724379) (lf 846779546229620890) (lf 193520355475536) (lf 3359079)) (node (lf 56628003266567) (lf 1745101) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 15906250925) (lf 13758980237) (lf 9298262528114529304756) (lf 16643981347))) (node (node (node (lf 3422724115) (lf 126457662455886) (lf 3422724115) (lf 3422724115)) (lf 828762948696850582) (lf 136903761928345) (lf 3440955)) (node (lf 14698373275) (lf 68723839311925) (lf 958565) (lf 3375473)) (node (lf 1384489) (lf 118211393151111) (lf 1925295) (lf 113259898847256)) (node (lf 3288719401) (lf 5436465229) (lf 1121530463204868280) (lf 133052584837166)))) (node (node (node (node (lf 1105927) (lf 113262180548666) (lf 1105927) (lf 1105927)) (lf 63225610018867) (lf 50033618214931) (lf 3195139)) (node (node (lf 1237015) (lf 15435874405) (lf 1237015) (lf 1237015)) (lf 136902151184567) (lf 1810525) (lf 3244363)) (node (lf 1581209) (lf 1581121) (lf 8121032807) (lf 3449251)) (node (lf 58827026554891) (lf 8560262142083443769480) (lf 1666395090623021106) (lf 15369207836))) (node (node (node (lf 900812294652502150) (lf 15369502784) (lf 900812294652502150) (lf 900812294652502150)) (lf 8929061900174174208146) (lf 6241820755) (lf 3326223)) (node (node (lf 14429642887) (lf 138554169589866) (lf 14429642887) (lf 14429642887)) (lf 1531963) (lf 139103053717661) (lf 3490139)) (node (lf 1482921) (lf 1663171) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 1417261) (lf 8634004080183119200394) (lf 112434528969722038816768052) (lf 13825064995))) (node (node (node (lf 86321394720907) (lf 15704342595) (lf 86321394720907) (lf 86321394720907)) (lf 31339772796967) (lf 119311441748167) (lf 3506479)) (node (lf 10537361555) (lf 846779546229620890) (lf 63229100089443) (lf 3506535)) (node (lf 100617059377319) (lf 1630279) (lf 7315742765) (lf 133050571571216)) (node (lf 1433647) (lf 15906611405) (lf 206716307144808) (lf 100067235512366))) (node (node (node (lf 5570256915) (lf 138552290541646) (lf 5570256915) (lf 5570256915)) (lf 35737953558581) (lf 51133398278219) (lf 3350935)) (node (lf 1286173) (lf 106115557187757) (lf 2007269) (lf 3482023)) (node (lf 11879653543) (lf 7896134315035445444742) (lf 128658297176238) (lf 126454038577176)) (node (lf 4362477613) (lf 663631) (lf 68726792364093) (lf 105565330604086)))) (node (node (node (node (lf 2617434119) (lf 15369453626) (lf 2617434119) (lf 2617434119)) (lf 63225610002451) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 47832446984211) (lf 16241279077) (lf 47832446984211) (lf 47832446984211)) (lf 106115288703129) (lf 6241869853) (lf 3440975)) (node (lf 352291) (lf 175926223011888) (lf 108807751456828358694338600) (lf 3375485)) (node (lf 102816082665643) (lf 58829979607051) (lf 134156727894226) (lf 136349911810076))) (node (node (node (lf 352267) (lf 136352327729216) (lf 352267) (lf 352267)) (lf 4094107701) (lf 14832804051) (lf 3227941)) (node (lf 1253401) (lf 1414163272303001642) (lf 778331) (lf 3440993)) (node (lf 1876149) (lf 696397) (lf 15906726091) (lf 95667175669776)) (node (lf 4094042157) (lf 6241755211) (lf 136905641320661) (lf 14631067738))) (node (node (node (lf 3154255879) (lf 16643981379) (lf 3154255879) (lf 3154255879)) (lf 1396146124410372118) (lf 118761685926086) (lf 3408183)) (node (lf 120407060603027) (lf 35738222026797) (lf 133606435250403) (lf 3391851)) (node (lf 100617059360903) (lf 56630687883271) (lf 110016824868412175078228012) (lf 10200834072)) (node (lf 11879702699) (lf 1695823) (lf 136905641238745) (lf 13087653934))) (node (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 66524816023607) (lf 12765570287955625000986) (lf 3473729)) (node (lf 12684861595) (lf 139100906021045) (lf 1612345848116297766) (lf 3391859)) (node (lf 11879653513) (lf 5436416071) (lf 7047094321) (lf 138548666662936)) (node (lf 106114751783085) (lf 5436448785) (lf 1711436585126035516) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157a45fc42708bd 0x7f43ed48c189da 0x7cc3a248c383ea 0xf92462c8c30e7e) (w 0x23261fb88c78986 0x232e196833309f9 0x233608e812309fd 0x161a467c38b06a9)) (q (w 0x1cac36748d1918a 0x235638b865291a7 0x1a0a46bc72b0cf1 0x1c5c38a46838c56) (w 0x1bca46dc67d11b3 0x161c46ec7150e2e 0x23860fe832091bf 0x193a471c38b08e5))) (q (q (w 0x1c5c35f48e58e56 0x134438ac71511cf 0x175a475c5db11d3 0x1ca430848ed8a2e) (w 0x1cac38848ef8c5a 0x23ce395872891e3 0x134447ac6110d76 0x23e6469871091ef)) (q (w 0x1d4a47dc72b0cd5 0x1ae432148fd880a 0x23fe1a0812d0d1a 0x140c480c6270da9) (w 0x23ce47987109207 0x241e47689058c22 0x1972327c8d70c9d 0xeb424648f191e2)))) (q (q (q (w 0x242e13a826c9213 0x1ca4486c72b0ddd 0x24463088587121f 0x244e203840906a9) (w 0x157c31f870f0dd1 0x5340ee455f825a 0x101446f88ec922b 0xc8246fc51703fa)) (q (w 0x1ccc308491783e6 0x184431587349233 0x247620284d09237 0x247e25f84c110f1) (w 0x1342468c51711a1 0x8c400a49218d76 0x1c6c32d49238252 0x88e09682230c7a))) (q (q (w 0xc6a32dc0b90219 0x9342e8492585c6 0x16d417385fa924f 0x7bc28e85829253) (w 0xe141c584628a3b 0x1b3e48686ce9257 0x145c2ee88dd0b05 0x144423148dd8aa6)) (q (w 0x24b61228232921b 0x24be0e281c90c0d 0x17b2498c8fb0cf1 0x16f42d1493388d6) (w 0x24de14f8140926b 0x24e639087230d79 0x24ee42487bd0029 0x1a0449ec6c50d85))))) (q (q (q (q (w 0x1a824a0c4cf127f 0x1b1435146a18dee 0x250e31286608d47 0xc7c39087230cf5) (w 0x1ace39586b2928b 0x1c8c33649478d76 0x21343df80149293 0x252e359871e8f7f)) (q (w 0x25363ea88650029 0x253e41687b10029 0x1eb640a87ad0029 0x199a397c72f0c21) (w 0xa9449b491b9236 0x25461d7882e926f 0x254e25883a50925 0x20c24aac6270ca9))) (q (q (w 0x13043f149578982 0x20bc2ba87da92b3 0x1f0e3e1801492b7 0x257607480ed0029) (w 0x257e19b83390919 0x22524b0c4bf1115 0x1cac32e4963897e 0x9744b3c67912cb)) (q (w 0x18a6314866492d3 0x25ae27a84f70c09 0x1aa24b6c7170d55 0x18ac37d46a98e56) (w 0x1fec3d4801492df 0x195437b87308f53 0x18ac32c46558c22 0x1a7e4b6869e92e3)))) (q (q (q (w 0x20c43ff827f1109 0x25d60b0827292e7 0x1aea4bbc4b106a9 0x1c8c39049798d52) (w 0x25f614e826c92f7 0xbec45487d5126d 0x1ef40a0497f85ee 0x1a1c1a047bd90fa)) (q (w 0x49c09482d09303 0x13d427b86069307 0x24de4c18937130b 0x1f5645487d50281) (w 0xa7e14f82a5126e 0xa9609686210c89 0x17a2310c3af0925 0x70c16846458b7a))) (q (q (w 0x168249bc2f70652 0x261e278898389ee 0x1efa4c4c2fb05a5 0x24fc18f498b897e) (w 0x263e077810c931b 0x9ca4c8c4c11031 0x1efa4c9c1250252 0x265607780eb01ce)) (q (w 0x11924cbc0eb0219 0x134a4ccc3350672 0x16f42d049399272 0x1a76395869c9337) (w 0x1c8c35a499d8d76 0x267e2de85e48d6b 0x17a246ac8d50cc1 0xcd41bd49a184ea)))))) (q (q (q (q (q (w 0x268e1d7848c86f7 0x269645684151119 0x269e17182e10f41 0x184418f88d70e51) (w 0x1e6246bc2f30e53 0x20f24d4c82105c2 0x1fca4d5c833082a 0x22da4d6c78305e6)) (q (w 0x161a4d7c79b05e6 0x1f7c00a49b18d9e 0x264c00a49b38f4a 0x1ee400a49939332) (w 0x13dc2cf47b9908a 0x4940b449b589e2 0x1cce362873282d3 0x26de17a822505a1))) (q (q (w 0x26e627984f70bcd 0x102a4ddc6270de9 0x176a4dec34b069e 0x1cac36e49bf8b56) (w 0xbb40ca82c28dbb 0xacc09b82ae9383 0x4d409d82b0855f 0x270e0f883208567)) (q (w 0x19bc380c7170e01 0x1bf639586fc938b 0x59a395c62b0e0d 0xdbc01749c782f2) (w 0x20040a6888c9393 0x1bfc391865e9397 0x273e1e884bc939b 0x524e8c71509a5)))) (q (q (q (w 0xb4a4e9c0b70162 0x1c4a4eac2450496 0x24c4160471392f6 0x1c6c30949d7863a) (w 0x4b4000863d13b3 0x63e0c7819713b7 0x9624eec7230dfd 0x273412d48f191e2)) (q (w 0x273412f49df8b26 0x45c3b749e18b26 0x9fc41d49e3905e 0x184c00049e5916a) (w 0x252436846138c2a 0x279e4bd86f08c2b 0x16ac2ca49e98bfe 0x27b64aa81dc93d7))) (q (q (w 0x1c8c32849ef8ce2 0x27ce21f84bc93e3 0x27d613e827f0ef9 0xc74498c9310585) (w 0x4940b349f785c6 0x27241c7803882cf 0x6543f8438f82ce 0x130c43949f9904e)) (q (w 0x27f626187fc93f7 0x21da4ffc4c310e9 0x3bc2484a018986 0x12fc26188689407) (w 0x281e0a6825c940b 0x19d2504c21d0589 0x16ac2fe462b8c56 0x12a417685fc8ceb))))) (q (q (q (q (w 0x283614185da9417 0x2832507c0b10219 0x25c08649d193a2 0x284e057810c9423) (w 0x138a50ac14d0a05 0x1c7a271c12b09e2 0x189c3314a1791f6 0x286e26088669433)) (q (w 0x177250ec27f0641 0x161a38ac4d30e2a 0x177250fc40503ea 0x189c33f4a218a2e) (w 0x28962d486049447 0x27224ebc2e113ad 0x1bd2513c17702fe 0xb6c3044a239446))) (q (q (w 0x8744eb4a298b52 0x28b6042810c9457 0x21124bbc4ad12ed 0x130c50d4a2f8986) (w 0x28c622285cc9437 0x28ce18e896704b5 0x1bfa51ac2490c11 0x154451246ff93e2)) (q (w 0x121c16a49f18b22 0x125c2d48608944b 0x28e637b86e2946f 0x96450cca190da9) (w 0x9442e64a3b8a06 0x282251ec60b0c0a 0x65451fc5030c2a 0xb02520c4d7029a)))) (q (q (q (w 0x65429c4a43843a 0x1b7e39186de948b 0x1dc2523c4c30f71 0x9544b98283022e) (w 0x292e22084329493 0xb0a526c4d70a75 0x293e31182db0cda 0xafa528c5510c15)) (q (w 0x130c40b4a538c56 0x295e0a6825894ab 0x3a407384bf1035 0x296e25f888c94b3) (w 0x125252ec4490c15 0x21ba52fc3370672 0x130c4f14a618986 0x278e4ff827f0506))) (q (q (w 0x1c52352c71b0d49 0x1a5238ac4050a2e 0xe8434386958e36 0xbec3044a638682) (w 0x299e2a985fe94cb 0x124c04480ed129d 0x84c1364a69891a 0x29b6141883e94d7)) (q (w 0x5b62ba857102d9 0x1192537c0290219 0x13c00a808907d2 0x2e43d8882d021a) (w 0x25740864a7192ae 0x131c41980b914e7 0x255c3d8882d105e 0x29de043810c94eb))))))) (q (q (q (q (q (q (w 0x432538ca7114e9 0x29ba53ac8330916 0x119425f88330916 0x255c5388029005a) (w 0x19644b788d094e3 0x65423581dd107e 0x3bc06e88110236 0x231425f88330926)) (q (w 0x20ec1aa83d1080e 0xfac2b683ed1256 0x29c40a18837105a 0x57c3ed81631072) (w 0xb42318465087a 0x20ba32cc02912ae 0x196632c88d18986 0x16124b7c4270929))) (q (q (w 0x1c5c3694a718aa6 0x1ec44168a728da7 0x19664ab80b90cb2 0x196438bc4bf1065) (w 0x29e617687888cb3 0x29ee014802d08c9 0x125253ec44306a9 0x12fc4198a7b12ba)) (q (w 0x29fe4ab87b1105a 0x165a540c02d07d5 0x97c26b86670e56 0x2a0e22c810c8e57) (w 0x6540ee86ff0b2d 0x20ec20388c509ae 0x15b44ad83551072 0x2a0449585750ae2)))) (q (q (q (w 0x50c41b882d0052 0x130c210882f081a 0x20f432c87f7043a 0x29fc25f8833084e) (w 0x3bc53746ff92ae 0x12fc41986ff1022 0x1ec4261882f02da 0x179441f46ff8cb2)) (q (w 0x234253fc5a90b56 0x3a408648d187d2 0x131c0b6882e950b 0x255c4e98a851066) (w 0x20b43d880150cb2 0x130c4a8883282db 0x1bfc0b68659897e 0x1bfc25f8a7482db))) (q (q (w 0x255c0b68a7b0052 0x13fc298858282db 0x18441746ff83ba 0x29d6232895692a3) (w 0x131404484651061 0x29d2543c83301ea 0x23440278a870916 0x29d61b7846491a3)) (q (w 0x1c5a543c0dd0e2d 0x43454388d101de 0x235646a81dc91a3 0x4d415a4a8784ba) (w 0x2a2e0ca88109513 0x272420380c50235 0x124c534835501ba 0x108441783eb1256))))) (q (q (q (q (w 0x255c23284630986 0x23440b68837105a 0x288447c84fe818b 0x316062871682db) (w 0x1194495843f06a9 0x31441b882d07a2 0x130c468882f07d6 0x9342e740c592ae)) (q (w 0x432468c5e50bda 0x13ec29b48f9890e 0x1944371858303ba 0x18b431186270dde) (w 0xb0c335866d0ce2 0x188e0ca82ed0aa6 0x83e1088135041d 0x20cc417836f14e5))) (q (q (w 0x3144ab84bf0986 0x29a2062c7b1105a 0x274441f4211816e 0x12d442088d114fe) (w 0xd541c684090236 0x10fc1f583ed07a2 0x1fdc41b845d08b2 0x20f405487690172)) (q (w 0x84424b80ed12de 0x1ec441689d30cb2 0x125406284c3105e 0x20b44e9865901da) (w 0xb62062c0c50f62 0x135c41d42118426 0x20b44e946599072 0x27c429a466b8f62)))) (q (q (q (w 0x1b8e28a85ec8cdb 0x1bbc32986d50dfd 0x198c31686250c4e 0x145c12e865d0cc2) (w 0x1c5a312c14d0506 0x61429540c5818a 0x1402313c5e50bd2 0x1892316c5870d9e)) (q (w 0x3144ab465383ea 0x197651c8538818b 0x1986136817902d1 0x1d8400a46cf84e6) (w 0x276434346d58eda 0x1382343c3410002 0x276a37fc5730ade 0x13fa38bc2150436))) (q (q (w 0x1d8628b814d1362 0x1ec630082510ba1 0x2342097c12f0029 0x9ca4abc5e509ee) (w 0x8b416c49b1845a 0x274e17b82d493a3 0x18124ecc2730ffd 0x189444949f1888a)) (q (w 0x1f943b9888d111e 0x53446a825e94d3 0x29ce0a6877691ab 0x29fe30082510629) (w 0x21c2270c4f109c1 0x130c3f04a8d8986 0xdde1c38376951f 0x18124c6c98d0999)))))) (q (q (q (q (q (w 0x1b1437c4a918b36 0x12c41d484928df3 0x2a56224859e9527 0x17a254bc4250922) (w 0xc8254cc5e5030a 0x1fca4b3c25b12ce 0xf640364a9b8c12 0xf2c2484a9d87a2)) (q (w 0x8b42d34a9f892a 0x184447985da9543 0x1332551c5ab11e7 0x1ad43964aa591ea) (w 0x1274553c61108fa 0x13c1db4aa9897e 0xc72555c491091a 0x166c2e64aad85e6))) (q (q (w 0x3bc1694aaf8492 0x14ec15e85969563 0x12542a682d8857b 0x154c29a454d81de) (w 0x114c4bc84d09567 0x105c2078686956b 0x92412882d0881f 0x145c47485dc882f)) (q (w 0x23a61b684648d0f 0x2ade23f89470999 0x168237cc6f90d85 0x10042c04ab9845a) (w 0x246c12d4abb8a32 0x13444ce83e4957b 0x18a631486ae933b 0xb6c16a4abf84b6)))) (q (q (q (w 0x1aac47384cc9583 0x239e0d589d08d57 0x1aba561c4971549 0x1842399c6110e66) (w 0x12a4552472d8e5a 0x1fcc1828782958b 0x2a6c563c49d093e 0x1c8c3964a9b893a)) (q (w 0x2a92390c5f90e42 0x125c54d4723893a 0x1a3e34783409537 0x248a357c6c50d5d) (w 0x18ac39a4ac98356 0x2b3630882c51597 0xbb41608a170bfd 0x1e943ef895c959f))) (q (q (w 0x199e34286668f4b 0x257622f802b08c1 0x1b0c36287250bfd 0x25741bc845e8d87) (w 0x2b4e1fb84ce95a3 0x2b56016802b04e1 0x161256bc29b0bd9 0x23d42654ad987ee)) (q (w 0x9b4014816895b7 0xfdc56d4add84d6 0x1bdc36084d095bf 0x1f8237ac5810dea) (w 0x243c30846f78ada 0x2b8628b84fc921f 0x9c2571c25105a5 0x127456d4ae5852e))))) (q (q (q (q (w 0x16f43024ae7897e 0x2bae0bd852a95d3 0x25e42654aed8bda 0x1a341a0497988a6) (w 0x169c12485d08d1b 0x1cc43084aef8b3e 0x2bc623685e88e63 0x123235bc6c50d6d)) (q (w 0x3cc24a46c58886 0x2b2e565861095e7 0x43257ac9070fd5 0x2b2c1604af78196) (w 0x2be61ae83e49597 0xc8257dc35d1191 0xa41354afd84fa 0xcec2714aff84da))) (q (q (w 0x138609584e089c7 0x59211bc129046d 0xce42184165824a 0x173627b85cc8863) (w 0x13922e7c4f70b9d 0xcd41ba44e58256 0x8d6094823486eb 0x6b221ac3390869)) (q (w 0x49c0d741ad824e 0x6ce09381b2835f 0xed20d8c1270361 0xce421743b5866e) (w 0x10ce19c8432885f 0x8e20b5c12502d5 0xcd41bc42398252 0x172e27b85ca86f3)))) (q (q (q (w 0x249a119c1290465 0x13dc2e8492789ee 0x6d609381b48ba3 0x159a1dcc3370771) (w 0xcdc1db456789ea 0x14a62798528876f 0x14b2295c4f30a55 0x13d42b4452d89e6)) (q (w 0x24b6094892c8ad3 0x271a580c3171189 0xce452549c7824a 0x28c627b8a309497) (w 0xdda37fc12b0dfd 0x13dc5574377866a 0x1ec622487b0955f 0x16e20cdc11f0335))) (q (q (w 0xcbc1d145b989de 0xe8619783a08747 0x147a0cec11f0339 0x13bc2dd451f89d6) (w 0x16de27785b68b77 0x107220fc331083d 0x4740aa441d8662 0x54e08e815282ab)) (q (w 0xd821b1c32d06c5 0x48c26d4361865a 0x136609184d889b7 0xa7a26ec12309b9) (w 0x2924442429f92fe 0x88e090822292ff 0x2ad20c7c11f031d 0x130c4ce4a498982)))))))) (q (q (q (q (q (q (q (w 0x1c8e25f8722933b 0x25e2207c331081d 0x12fc55b49798982 0x187630e8000956b) (w 0x230fc61f0001 0x186400046178c2e 0x630d80008c33 0x4b230dc63d0259)) (q (w 0x1904096463d8c7e 0x4b6321812c8c7f 0xd02320c6890681 0x1cd430843418d16) (w 0x18ee342863a8c23 0x1a42321c71b0d91 0x1c6c32346858e36 0x192638d86488c8f))) (q (q (w 0x190230bc71d0c2d 0x1c3c30c46418e3a 0x18f6387863c8c33 0x18fa000c6ed0001) (w 0x1bb41a0463f8dda 0x18d635c86348683 0x1872344c6b90d31 0x1ae4346461d8d72)) (q (w 0x18de33b86368d17 0x5230fc6770c3d 0x4cc00a4125824a 0x4ae09580148267) (w 0x52093c1270029 0x4c400a41298252 0x19de3d980148263 0x52346c7c70029)))) (q (q (q (w 0x1e0400a46918f9a 0x1ae63e880148d33 0x52364c7cb0029 0x1c0a040158e7a) (w 0x360068140800f 0x502008c0110281 0xccc26d41418f6a 0x136619984d889b7)) (q (w 0x136a26ec33309b9 0x13a426c44db89d2 0x137627484dc89b3 0x1382376c8510f85) (w 0x13c4272470f8676 0x1bfe27886fe89cb 0x1ec238dc441155d 0xcec095471d89ee))) (q (q (w 0xcae19586768257 0x1a320a0c8510281 0x2174348467790aa 0x1a463c686988d1b) (w 0x1b2234cc8610d71 0x1d2400a46b990b2 0x1b264c888f6802b 0x27a239ac39d15f1)) (q (w 0x1c094473d8aa6 0xb8418e4781801a 0x1ec635a872c8f1b 0x16823d9c39d154d) (w 0x6c23dac4310116 0x21436747c3809a 0x7140d847c7800a 0x1f3616c87cb85a6))))) (q (q (q (q (w 0x19e23e8c00b0112 0x243c2c2485191de 0x243e511858490b3 0x96a553c3ab0925) (w 0x10fc54a4aaf8cce 0x168422085a6952b 0x2be62b887e0956f 0x1fb45598a390e61)) (q (w 0x18240e885669607 0x2c1e06d82d2960b 0x4aa584c2f10549 0x10c2585c0b5015e) (w 0x243c18f4b0d810a 0x279e4f385fa921f 0xc7a587c8510641 0x236c2ee4b118cf2))) (q (q (w 0x10342d148db8642 0x2c5600280f49627 0xb0a58bc19111fd 0x9b258cc5ff142e) (w 0x242a58dc22f015e 0xbec305490b8426 0x21662a98858963b 0x1f2e11687cb13a1)) (q (w 0x1b5a58fc37308c9 0x11043044b218d6e 0x2c9604e84509647 0x124a593c5710fd5) (w 0x744ed4b2981de 0x15742ad88fe9657 0x2cbe2a98580965b 0x171c582cb050c09)))) (q (q (q (w 0x2cce2e386049663 0x2cd613a85a90bd1 0x17b259bc2e30e51 0x22c3e34b39852e) (w 0x2cee12885cc8f8f 0x2cf6065821305a5 0x2cee3028b3b0c15 0x182a59fc93d09a1)) (q (w 0x1182563c497158e 0x12e41aa4b418152 0x110c4f844b7896e 0xaf615e848293e3) (w 0x23da5a1c5530bf1 0x21421a4b4587ee 0x16e25a3c46308be 0x167a2dcc5dd0482))) (q (q (w 0x175a5a4c5c30846 0x2b423145b98b72 0x2d362e285a09697 0xf9402080190c3d) (w 0x2d46144812c969f 0x113c2298073083d 0x107c5a786a696a7 0x1ce227845300e6)) (q (w 0x2cea20fc3cd076d 0x12425a7c6050882 0x1e420e4b5581ba 0xe8a5abc5930b22) (w 0x2d525acc3e50082 0x12a43c18497084e 0x2d6e1fb84d096ab 0x14d258fc0bb163d)))))) (q (q (q (q (q (w 0x1b6a1dfc3c9077e 0x24fc26643c9854a 0x2d7e0e281ac96bb 0x124a5b0c5ab1685) (w 0xc0c0d84b638766 0xbec16a4b6585b2 0x2da61b9846296cf 0xb545b5c2470469)) (q (w 0xb525b7c2d916db 0xc825b8c1ab01c2 0x2242194b738cf2 0x21c1364b758926) (w 0x2de61ae844e96ef 0xb523e8c08b0fa1 0x16025bdc2f7034a 0xedc249455b8ab6))) (q (q (w 0x2dfe116826a96fb 0x28a64798a290639 0xd525c0c2a50e19 0x66a257c4b3095e) (w 0x26020cdc63d0c96 0xca2259cb590d2a 0x1b0c267464b852e 0x1e0a34ac4a905da)) (q (w 0xe6433646c38222 0x19b62488493081a 0x9cc1388245046d 0x2e0e05a816316b3) (w 0x2e16234846706a9 0x132a5c3c0bb16d1 0x11b41aa4b898946 0x9242f34b8b88de)))) (q (q (q (w 0x2e3e22488d0971b 0x233e22183d1119d 0xc725bacb750919 0xb8c18f4b9185c6) (w 0x5e413281649727 0x99623185130052 0x2e562e482930bcd 0xda4132c2650bd9)) (q (w 0x158c181860a972f 0x172417f86089733 0xb5404382349737 0x15ac2714b9d85a2) (w 0xd2c1c688d0973f 0x1a6e30f869a9743 0x2e8e39787010b21 0x9ca5d2c03700d9))) (q (q (w 0x2ea60598ba78456 0x2b5a5d5c2510b9d 0x4dc2e74ad78a46 0x106c30f4bad8a56) (w 0x1a3c3ec82bd0332 0x1f9c24d8499158e 0x154429d87a30fba 0x10545bc42bd8a6a)) (q (w 0x25dc57447338e66 0x2de60e88608958f 0x2ebe1eb83cd0919 0x2e125d8c4b115d1) (w 0xd525d9c427175e 0x8b41694bb587a2 0x2ee61fb8b2e976f 0x2eee2e082290b45))))) (q (q (q (q (w 0x2ec65c28bb31761 0xe8a5d9c2ef0639 0x6419f84130d36 0x2324039844f0082) (w 0x25e435d869d0d52 0x12ea039c3f70996 0x16f45748607060a 0xe8e3da859e867f)) (q (w 0x1b0a209c2f70651 0x604295469b819e 0x11e0238a628d87 0x13f23dac3a516e9) (w 0x189a464c35709ae 0x16ea4bcc34b0b8e 0x8f62c88597047a 0x2be2531c5630c0d))) (q (q (w 0x11044844af9968a 0x2cc41aa4b758892 0x1ed61a787b49663 0x2cce4bb8b3306a9) (w 0x17ba5dec2750bd5 0x1be42c24bbf8b52 0x12be25784929783 0x1144227802106c5)) (q (w 0xd2c1b28b468043 0x1bde5a286f686c7 0x155c2c181b90a6d 0x13fc3458171025a) (w 0xff42d685af0bba 0x1f9c57a85170802 0x1bbc26b87a30fba 0x1cbc36988ef0e22)))) (q (q (q (w 0x16be3f5872d0dbe 0x12ea320c6410d25 0x7ec15246938696 0x8ec1114bc383ee) (w 0x1a2c38585b68447 0x2f1e1e58a7c978b 0x167a5e4cb810b6d 0x1c2a5e5c4230b7e)) (q (w 0x2aec0234bcd8d16 0x2c0c36f89bb0a6e 0x1f9c26b872d0e62 0x1fb42a98b450fba) (w 0x2d143f086f7164e 0x2a9424e84a70946 0x2d54023c7f30fde 0x2a943f9849d0fca))) (q (q (w 0x14e401f80669607 0xd5c1af83eb0732 0x260431b86a516a6 0x154c48e84010d1e) (w 0x129c25187dd0fce 0x1abc5a287e10b12 0xfb439686df1232 0x1fb447786bb09a2)) (q (w 0x2a9424e80470dee 0x1f8c57c87eb0fe6 0x10f421a40479606 0x22404088e880cf) (w 0x13fc01184fc8c6f 0x11dc29a82bd0af2 0x17c426b85af047a 0x1b7c48c86b70fd6))))))) (q (q (q (q (q (q (w 0x1cbc369872d13ba 0x1f9c200868b0e16 0x2a9424d84990fba 0xaf437b87ec857b) (w 0x11c47786bb09a2 0xaf63f287ef15f2 0xc7c241869b1189 0x23bc48c86790d6e)) (q (w 0x1abc382469b8fb6 0x187c0cc87d88e17 0x2d5c3ed841905f6 0xb6c2d48023063e) (w 0x182c30284fd09fe 0x14d42a8857d0af2 0x26041cc86a50a76 0x103421b848d0d1e))) (q (q (w 0x125c3d187dd0fce 0x8e26b83bf08ea 0x164421d8bcd0479 0xefc2d784010046) (w 0x1b7c4ee86d309a2 0x1cb439786790d76 0x15b43f684d711de 0x17c455287dd0fce)) (q (w 0x2d143f082bd008e 0x8e3f78af90fd6 0x16a42de8af50fe1 0x252423c82c0847b) (w 0x1034109872d0d36 0x168416d830b0fb2 0x125c3048a9b0b3e 0x127c3c180470046)))) (q (q (q (w 0xaf63ef84e1154a 0xc2e011823d008d 0xaf220cc34f0acd 0x1f842b685710616) (w 0xc8215ec7e5168a 0x19e426885dd0afe 0x1cbc477893d11b2 0x1be42c3430b9232)) (q (w 0x11e6202891d086f 0x32c1648acb0fb1 0x744109856712a6 0x181430485a105b6) (w 0x138411e8b450fc2 0x8c15e8af90dee 0x2a9424b87df008e 0x11e20a84508047))) (q (q (w 0x177211ec415089d 0x11142f342bd920a 0x1a6e2e286088b5f 0x2aba352c2a70bd9) (w 0x16443ec8707043a 0x42c206823505a6 0x24ac22f80970162 0xe163eb87ef070a)) (q (w 0x173a37bc1cf0c0d 0x2f0448e47db888a 0x9442f347df880a 0x9c4057823691d3) (w 0x33c23f490584d6 0xa404281249537 0x2bd605b810c955f 0x67257cc36f08c5))))) (q (q (q (q (w 0x169a581c61b0c92 0x4443a0454d8a9a 0x2d4e0d382d4964f 0x4b25aac28b1019) (w 0x2d5e0e08289047e 0x250624e89411725 0xb625e0c2ed0bfd 0x288c5384bcf8356)) (q (w 0x2ece1438bb297a3 0x24c617189311725 0xa1616e82850639 0x7a60f481ed0259) (w 0xb620f6c0ef0929 0x2c425e9c2d5048e 0xa92588c8ef05c2 0x10f42cf4bd58512))) (q (q (w 0x7c44a04bd7888a 0x2f6621e84309283 0x12325edc2470c11 0x2c325eec4930112) (w 0x8a41684b0d887a 0x3ac07387a897bf 0x16e65e685b897c3 0x236a5e6c23105a5)) (q (w 0x182a46dc1f30a2e 0x5ec0b54be3839e 0x8a42e085a097cb 0xb4407581b097cf) (w 0xb5404382d097d3 0x2fb61b783ea97d7 0xbb44e08a1714cd 0x2fbe4bb8490942f)))) (q (q (q (w 0x19b636f89dd0cd9 0x24e6202893914cd 0x189a5c7cb8f0bc9 0x14da468c8d1175a) (w 0x12a449c4bad8aa2 0x92411a4bf185da 0x1a5e31e869697e7 0x9d42c889cd04b9)) (q (w 0x27362f285ed0b52 0x2abe22f8aaf08c5 0x182a50cca190a05 0x110c2484a4f949e) (w 0x2c45424bf586aa 0x28ce13e8a32950b 0x72c5fbc2470629 0x2fee1708a3297f3))) (q (q (w 0x259a5fec26705b1 0x25a4190496784fa 0x3006033846297ff 0x4a2601c36f14ea) (w 0x10fc5da4c058106 0x8ca5dac4950926 0x301e2d3859f0492 0xc72604c5590bf5)) (q (w 0x25a6170827d12d2 0x1194230838706f1 0x303621385a69817 0x109c2cf82490b4d) (w 0x26ec5388a00981f 0x164c23987030b92 0x23a608c5a9088a 0xdac6088253088e)))))) (q (q (q (q (q (w 0x286c05b846508c2 0x304e0dd89da9823 0x1194304836b12ed 0x165c2c9840d0b52) (w 0x8cc2d34c1589ae 0x11ca60bc427181e 0x11142f0836b018e 0x109c2cf846508c2)) (q (w 0x2dc1398271046e 0x30542a98a009833 0x19bc51c87010a6e 0x135c10e8a090ce2) (w 0x2a340d989fb038a 0x15cc2b78c1714c2 0x954517886d0dfe 0x205c06580050006))) (q (q (w 0x219c05b810d01de 0x62c2618a050982 0xb8419480c49837 0x964160827505b6) (w 0x165c38386670c56 0x50c0f08a7b081a 0x121c52841e1843a 0x101460889bb0b0a)) (q (w 0x30543a580070e06 0x46419381ff0406 0xbb40628877022e 0x28bc43682db05c2) (w 0x1e3c0778817000a 0x219c05b810d01ba 0x135c2618a050982 0x10146084c1583ce)))) (q (q (q (w 0x7fc101874b000e 0x45c08c8325064e 0x165c18f840d018a 0x19bc47d87010cf2) (w 0x7940f38c150582 0x8e426b821d03c2 0x305c5308a8d13f6 0x1bfc2b9856f1836)) (q (w 0x3bc06e88170f1e 0x1405b810d0196 0x1304261886710da 0x78612a8a2f140a) (w 0x16a454f8b850bd1 0x164c13a89e3081a 0x250c380825b0b2e 0x3211cca2f140a))) (q (q (w 0x278c0ff82030b92 0x16a45fd89df018a 0x154425a86070f1e 0xe64559853510ee) (w 0x2a43b784950922 0x43404b82390dc2 0x78454287b901da 0x15bc54684d7140a)) (q (w 0x1304433857314c2 0x1d2a193c4c310da 0x145408c8587080a 0x278c13e85ed018a) (w 0x1c1c333825b04ea 0xc9c20684590b2e 0x62c16d81e503ce 0x2a43b782c50582))))) (q (q (q (q (w 0x25c11c866f0de6 0x2a143dc80ed021a 0x2a3426b8a0503c2 0x219c2b98a610ade) (w 0x277e261886d0982 0x18742c381f90259 0x1e3c3a580cd080a 0x31428a81130232)) (q (w 0x9e413e81510bda 0x97c13a89e30502 0x165c383866704b6 0x210c435840d08b2) (w 0x2a43b780970f6e 0x33626184c110ce 0xc9c51983250189 0x14429d81e50576))) (q (q (w 0x277c06684950732 0x1b84054876f0076 0x43404b82390de6 0x78454287b901da) (w 0x15bc54684d7140a 0x1304433857314c2 0x2dba066c4c310da 0x87406641f9834e)) (q (w 0x1ee407681f9102e 0x13042618867150a 0x27ec0f08255140a 0x8e61c38bf4819b) (w 0x2a7c491854d076d 0x29fc2cf42bb81de 0x1bfc0e58325020e 0xaec0d381e505aa)))) (q (q (q (w 0x109c077896f0922 0x2c37f8c168577 0x119411c8460864b 0x2a7c1928a470162) (w 0xaec213825510da 0x281451781e1019a 0x33626084c310ce 0x281407680e9148d)) (q (w 0x7f45e88b928473 0x44c5f8878e8577 0x130c20282bb018a 0x219c5428124864b) (w 0x28bc50284c10986 0xc9e0f08239019a 0x15364ff89e3137d 0x130c40b83250e95))) (q (q (w 0x25a43c74325951a 0x1bce08c8111105e 0x27fc4f184970e29 0x16a432f85e70cda) (w 0x5e410e89e104be 0x2f940b589fb09ae 0x1bfc2b98c1714c2 0x2814546832510ee)) (q (w 0x1d2c0058255145e 0x2a43b788170de6 0x43404b84c110ce 0x8e40668143064e) (w 0x3362b784c303c2 0xbec25e86ff152d 0x2a7c5198107018a 0x109c10982db0922))))))))) (q (q (q (q (q (q (q (q (w 0x69c0fc82d905aa 0x25c054876f019a 0x8e4193800b021a 0x130c433825503c2) (w 0x3365178a050982 0x9cc13882451831 0x434077823902be 0x28bc50286ff150a)) (q (w 0x219c06689fd0172 0x3362ba84c10986 0x97a0f0c27d17fd 0x1efa192c4d71432) (w 0x118a193c0b70162 0x19b61b78a75087a 0xb0c0f481930c39 0x854341862b0636))) (q (q (w 0x140c51d86d90436 0xbd411a41e9829a 0x15a2383c2d505b2 0x2c436a456987ae) (w 0x7a453049698ee2 0x119426a835706e6 0x28ac4fd8427182e 0x7a617089fd002e)) (q (w 0x28fa4dfc36906a9 0x15b435c819509ae 0x10342cb49df829a 0xd5c33784650e02) (w 0x65426b89df1412 0x15b42b886b90cee 0x1a344c987a9043a 0x4ac3d68993182e)))) (q (q (q (w 0x3bc07680e90f4a 0x12a456747a58196 0x286611b826c93bf 0x2d640b4813702f2) (w 0xd5c60084649457 0x296c51588011482 0x16242b68571111e 0x12fc40d87e50196)) (q (w 0x42c3d2898b01d6 0x293c4b14a3b819a 0x7d40ee86230ca2 0xd541e984070e9e) (w 0xfac21188cf1256 0x2664065846508c6 0x1f940ca89610216 0x7d43164a3f819a))) (q (q (w 0x224c3a78517080a 0x168406285bd0232 0x270410982e112c6 0x1f940ca82c50586) (w 0x312527c0cd097e 0x7cc3a78a978232 0x25540ee8acf83ea 0x28fc1ab8a4f0ce2)) (q (w 0x138452d8195029a 0x32c2b68571111e 0x12fc3f2810b1332 0x3643c9804f019a) (w 0x42c3d284bf1036 0x1d3a5e8c0eb019a 0x2f964dd8119143e 0xb144eb8671018a))))) (q (q (q (q (w 0x9cc138821304ea 0x2fc625f810b0196 0x50c52786150a01 0x1f940ca80cb17e2) (w 0x189a30ac0cd097e 0x224c2de859f08ae 0xd5c1b286150a2e 0x2b3c311896312c2)) (q (w 0x12fc3f28a5b0196 0xf4c5484365819a 0x24ac0a1835504e6 0x118c1f58a3f119e) (w 0x258c1b28b4908ca 0x138452d8acf0c46 0x20042b68571111e 0x206c51d889117a2))) (q (q (w 0x32c25f87e50f26 0x13c06c89611332 0x42c3d2898b01d6 0x51c4ed4365819a) (w 0x15b44474615829e 0x224251dc4bf13b7 0x14bc52084e10b4e 0x12fc3f288011476)) (q (w 0x296c367846506ae 0x18dc52c80870112 0x32c06687a506ca 0x134a1b2c10b1332) (w 0x299a31bca710df2 0x46406282f3128a 0x12a431b84050e9e 0x65449847a5897e)))) (q (q (q (w 0x36c089881b018a 0x2b3c06587a50f26 0x237c44947a5897e 0x1d3c30485a90b7a) (w 0x44407f8101018a 0x200207fc4bf0226 0x16a413f85a1045a 0x11ac44988df11b6)) (q (w 0x12fc3f280690236 0x12ea46fc0c5019a 0x24c6304860707ae 0x236a4a2c5a10592) (w 0x4543b98a3f8516 0x1f9406288df0e9e 0x1c6246fc0cd097e 0x145c47688df17ca))) (q (q (w 0x25142d485bd1126 0x1e944b180ff01ea 0x15c444784e114b6 0x33421a87e50ada) (w 0x19b400280031332 0xd941b7846314ea 0x209207fc4bf0216 0x13860ca85310b22)) (q (w 0x202c16189c50b21 0x7740a684fb0fea 0xd8425286408e33 0x53449e850309a6) (w 0x204c3fa87870e0a 0x1c640ca853109c2 0xd8627589551202 0x14c641284d70b21)))))) (q (q (q (q (q (w 0x19c438184e10586 0x287c2c2851906c2 0x5343fa436183ea 0x18ac4b882c303ba) (w 0x13840ca853089c3 0xd8437d86ef0dfa 0x27142ca436183ea 0x208c459821d0582)) (q (w 0x271416044e19012 0x14c626b821d0b22 0x1bf63eb87ef0fb2 0x1d5c3a185310e81) (w 0x9b427086fd06c2 0x9442d485e1046e 0x182c3028a3d05b6 0xd541dd840707a6))) (q (q (w 0xfb42b683df12d6 0x45c08c803886c3 0x4ec0b383111392 0x4d41c743bb826e) (w 0xc3c18981170232 0x27043cb43138776 0xd5447d889d1152 0x269c18e84070cf2)) (q (w 0x11cc14b80c50236 0x26641368275018e 0x87445943bb9256 0xb0c16081951012) (w 0x7cc18f867911f6 0x12a450b44e1934e 0x1d5439c875b0a63 0x22a431187968dfb)))) (q (q (q (w 0x3141aa81f3113a 0xb02311c119080e 0xeec33c821311f6 0x13864d384e1063e) (w 0xa5c5758b8d046d 0x45c2398b590776 0xa9c19443bb9256 0xeec189838f144e)) (q (w 0x1384062811708e6 0x102c37e835103ea 0xd842b8856d0c46 0x121c24583eb1256) (w 0x3fc07780dd084e 0xdbc2318a75081a 0xd9400280170cda 0x1134065810b1332))) (q (q (w 0x7d43a14313819a 0xd5425484070c6e 0x207c3c388291046 0xd841f6856d0626) (w 0x121c24583eb1256 0x3fc07780dd084e 0xdbc2318a75081a 0xd9400280170cda)) (q (w 0x1134065810b1332 0x101c39f4313819a 0xbb425483551272 0x1fcc3f487d90fda) (w 0x3341b083130f06 0x144cc80cb089a 0x118c206866d002e 0x121c21380dd01de))))) (q (q (q (q (w 0x122c1f5892b0ada 0xd941b78a7501fe 0x8742ca43138216 0x19bc1368701100e) (w 0x9442f082c3046e 0x181451e82db0b52 0xf4c29888b10c16 0x22ac3cc8355032a)) (q (w 0x1fac44c88ad1042 0x266406580cd0626 0x1034231866d000a 0x121c21380dd01de) (w 0xfac49585710ada 0xdbc53a80ff0916 0x84207fc10b06ca 0x8460ee825f0316))) (q (q (w 0xc4e0ee805f031d 0x14542d489e70b05 0x276a1b0c5ed0bd2 0x1d3c25484050c6e) (w 0x12fc08981190f26 0x2a43b981e1018a 0xd9625f8097159e 0xd921c7c2830e29)) (q (w 0x3343f28895029a 0xd9607f810d097e 0x19941ddc93d09a5 0x534202825d080f) (w 0x16a4505819c89c3 0x157430d85e70c92 0x47c02e84eb0a2a 0x25ec0ee8a1f0b0a)))) (q (q (q (w 0x1b0435e89711376 0x9e426986370d8e 0x53427082750502 0x1c1c3ec4279880a) (w 0x14dc2ff818b05da 0x1bbc37886dd12f6 0x154c26b8a7109c3 0xebc4b787ef0fda)) (q (w 0x15b420282791366 0x14c6176893884f3 0x2bcc2498459171d 0x160428a85310fb2) (w 0x25bc3f784d709c2 0x26cc3f683af0aa6 0x15b413c81f50fd2 0x25c06680f70236))) (q (q (w 0x1a405b80a90162 0x15742c24279880a 0x19fc30e89bb025a 0x85c10f81510292) (w 0x9f40f088e10fde 0x314461896f12ce 0x26cc089803b075e 0x1f9c3ee87830f46)) (q (w 0x15b431b879a89c3 0x7d40f080c50226 0x101413c84e1029a 0x2dc0588097019a) (w 0x654383874284f3 0x87c59544e18316 0x140c0f581ef0476 0x1b440ee825f04ba))))))) (q (q (q (q (q (q (w 0x14dc36f86510cbe 0x154c3ab84d709c2 0xec1d7875512de 0x1d4439d80150ada) (w 0x8ee0a681190e8e 0x314270c1f303c1 0x1fb2298c14d0476 0x25ec53382d90356)) (q (w 0x84c10e867b0fb2 0x9f451987ef155a 0x3143c189ad12de 0x26cc08c8111075e) (w 0x33413c85310e7e 0x9e605b80b1012e 0x62c3bc85510a9d 0x25ec0ee8a670bfe))) (q (q (w 0xc7c33c867b11ca 0x84c46a462383e6 0x1d9c16a82d30316 0x7cc31182db05c6) (w 0x18dc3bc4623829a 0x8ec2b6840503ea 0x25bc2718623018a 0x9e44b48763075e)) (q (w 0x25c27c844d019a 0x8ee05b80a90162 0x53429881f503c1 0x1a4408980c51366) (w 0x12a424983af0daa 0x196c066823b092e 0x2dc05480b1012e 0x8ee1b280ff021a)))) (q (q (q (w 0x117421089cf07d5 0x3140898279892a 0xebc0a6849309c2 0x25343f9877f0a63) (w 0x2a40588097019a 0xd9407f810d016e 0x1df429887f08c6f 0x2c404b80cd0d32)) (q (w 0x3fc08680b70152 0x14c631b823b06ca 0x5213cc2790925 0x26cc36a86b90ca6) (w 0x46413c83ad075e 0x2c404b80cd0226 0x3fc08680b70152 0x26ca324c53106ca))) (q (q (w 0x1384311465391b6 0x1c4c5104623829a 0x188c3f787ed16c2 0xebc4b78493092e) (w 0x27d42b6870f0ca6 0x8ec2988649018a 0x2a405b83650c6e 0x33408680970162)) (q (w 0x237211dc4f901fe 0x2e8446843658516 0x116422e842107d6 0x7cc1b2880d092a) (w 0xebc4b7880509f2 0xd9640784bf1002 0xd94062811304f1 0x1d942b683af1012))))) (q (q (q (q (w 0x2c405480b70f52 0x3343eb84bf1002 0x43407f865b0476 0xeec382423b81fe) (w 0x202c2f285a90b22 0x10dc2694365892e 0x7d41b2880d0a2e 0xfb41c684090e82)) (q (w 0x116422e84d707d6 0x202c24b8977081a 0x20244b78493092a 0x2dc3d4856d075e) (w 0x12fc400810d0162 0x3343fd88050fae 0xd9611d80ff0cb6 0x10de0c5870713f1))) (q (q (w 0x84c10e8989104d 0x189445c843711aa 0xa0c26b816c886f 0x7d43ac87570a2e) (w 0x27320b6c14d086e 0x7d4543443789ae 0x10dc4128757032a 0x180413a823505a6)) (q (w 0x5b42f285ed0b92 0x27742ca416d829a 0x208c32f821d086f 0x9d411a82d304ba) (w 0x17b42d485c90c02 0x22cc1c788b50bca 0x102c1c6816d0eaa 0x33427080c50232)))) (q (q (q (w 0x1d820b6c14d092e 0x273439b877d03ea 0x25dc26b838d0812 0x5b43ba87790ef6) (w 0x5b61f68953029a 0x172430082750709 0x1fc42f285ed0b52 0xe34204873f071e)) (q (w 0x1fbc3f6897709ae 0x3340b687e90ec6 0x125c05480b1012e 0x116422e83eb0ada) (w 0x25bc2498495081a 0x8ec07f865b075e 0x29a20b6c00f06ca 0x13e406684bf159e))) (q (q (w 0x25e421a43858a5e 0x25c4189438f88b2 0x146c36c8217043e 0x16a4316850313c2) (w 0xd8c22f862706ae 0xc4e26b814d09f2 0x14c17d8309035d 0x233c1e983d50c16)) (q (w 0x116c5c283a707d6 0xe3c1894531801e 0x222404b84f91122 0x12ec30443139096) (w 0x189c2f483490646 0x25844bc81130b7a 0x2c425f8312871f 0x25c40ee431392c2)))))) (q (q (q (q (q (w 0xd9420283128c47 0x12fc3a743138476 0x14c41c783128c5b 0x3fc066852f070a) (w 0x8ec4b080a909f2 0x31408c862d03ea 0xd9404b814d09c2 0x8ee0b68a3b02da)) (q (w 0x1f92189c4bf0ee5 0x5b4189823b097e 0x23520b6c0a9019a 0x1ae4346821d032a) (w 0x15b460b87ad03ea 0x301408c82d9002a 0x138452f80c5024e 0x4ac4c586d5029a))) (q (q (w 0x2a405b816d1366 0x196c06680970162 0x9620b6c36501fe 0x5b4086423b843a) (w 0x15c444c416d81fe 0x874203825a8627 0xa0c2f688ae86cb 0xd94456438584ea)) (q (w 0xb4c109896686cb 0xe3e0898107018a 0x159c11a82490c0d 0x1c1c17d81a305a6) (w 0x20841c782790236 0x1d4c0fa838506ca 0xf445da838d0812 0x116422e83eb07da)))) (q (q (q (w 0x124c24b856d092a 0x1fac3bb83af12de 0x15c433b8855100e 0x2a1404b80a9016e) (w 0x3fc32d80cd021a 0x2bf207fc16d0626 0x15c452d427983e6 0x77207fc16d01fe)) (q (w 0x130c436416d8c9e 0xe441c4846286cb 0x1dbc087878e870b 0x7cc13c831f05c2) (w 0x101e0c38038871f 0x534017837314c1 0x33407f8a8f0286 0x18b62a386c48a63))) (q (q (w 0x1c3c062829708e6 0x30644eb836b018e 0x9d42328461163e 0x9c421382270426) (w 0x27fa31bcb5904e6 0xa3c14980c511b6 0x192613a80cd151e 0x27fa327c0cd0aed)) (q (w 0x31446c82971442 0x9d416189f70cde 0x8dc500826d05da 0x15040e2813b0c16) (w 0x2c62329c0cd035a 0x2f6a362c4a905da 0x2e14324826d0e36 0x19262b18561000e))))) (q (q (q (q (w 0x153c2a886c510ee 0x29840ad83650ca6 0x193c517802d155e 0x58c53d842709c6) (w 0x281426188170c6e 0xd9451786488ca7 0x186431780548c93 0x134c1e3806f080a)) (q (w 0x24f407d80f90582 0x1c9c392863b0c56 0x280425482ed0bfe 0x64c2a785510c92) (w 0x193c329818b031a 0x210c00b80cd151e 0x2abc530815b0f6e 0x109c2718a2f005a))) (q (q (w 0x205c31b816314f6 0x122c2438a050986 0x8e4065863714f6 0x1e3c077881701da) (w 0x281408680dd0986 0x23c4510405581fe 0x27b2037c9ff13c6 0x28243a5867103ea)) (q (w 0x62c0d681c3153a 0x2ebc1d4854f091a 0x138c10e806f170a 0x2a3c5178a0513f6) (w 0x298440b8365019a 0x2ba443b40f981fe 0x154424b84a913fe 0x10142c284d30ec2)))) (q (q (q (w 0x31408c874b03ea 0x1a0c49e86ef071e 0x140c36c86d711a6 0x14c407c8c1709aa) (w 0xdcc0138a610c9e 0x2a3c232846106ae 0x27f43c780ed019a 0x3bc06e8055102e)) (q (w 0x4340658239140a 0x153a07cc0ff0986 0x179c0d685cf0ac2 0x59c5758137026a) (w 0x280207dc4e3138e 0x59e2a8856113be 0x4d41ee806b0071 0x59c2a781ad038e))) (q (q (w 0x11ac23480fb005e 0x28bc0668457170a 0x121c24580ed06ca 0x193c4fd821d0842) (w 0x1e3c11c805513fa 0x3bc261881701ba 0x109c271810d0196 0x1ae07f8a0501f2)) (q (w 0x59c3058b5f0a9d 0x118c1b5835511a2 0x121c1b28a2f00d6 0x138c4fd821d0842) (w 0x1e3c11c864f084e 0x3e424580cb01ba 0x130c40b805513fa 0x281408680ef01da)))))))) (q (q (q (q (q (q (q (w 0x53403780cd01fe 0x8740668a8f09f2 0x205c07c842713f6 0x281408680ef0986) (w 0x1ae07f805513fa 0x7740ca856b1519 0x14c412c866312aa 0x11cc3a5839303ea)) (q (w 0x7a406281170232 0x21ac0668a8f13c6 0x3743c787b71086 0x27ec10e84210196) (w 0x130c40b80f9084e 0x1544fe8a0501de 0x8e40358a6116d2 0x2822037c0ff021a))) (q (q (w 0x7d4546819513de 0x2a3c08c874b0ad6 0x9f40f440fb819a 0x27f40668a8f140a) (w 0x1394203851282cf 0x3ec2b581430a62 0x1dbc0b380c50232 0x2da4037846b08d2)) (q (w 0x27ec0358a6106e6 0x1544fe80f9084e 0x210c3db88170f1e 0x3bc06e84c310d6) (w 0x281408680cb0472 0x281454280ff145e 0x16a42ed405581fe 0x278c12d82130b46)))) (q (q (q (w 0x2e44fe809713fe 0x17aa035c05501fe 0xd5422485a3125a 0x2e1445f850706d2) (w 0x1b8433388d900d6 0x1354387853b0dce 0x2e41b28a2f182e 0xadc1cc8a9f0922)) (q (w 0x2a340668a8f032a 0x291c08584950766 0x281402a80b1016e 0x130c3b7406b81fe) (w 0x28e42a9853880df 0x11244d0825b0cc6 0xda45f783551402 0x6540858097140a))) (q (q (w 0x27ec10e80cd151e 0x117c02a80b913fa 0x3fc5178365170a 0x29840a6832481f3) (w 0x2e1422f835701f2 0xd940668a8f145e 0x27f44fd821d012e 0x3e607f80550172)) (q (w 0x15342d486071401 0xafc2a882db0bb6 0x28e44a487110a72 0x96c331865f12ca) (w 0x87407c89ff13c6 0x2a3c0ca806b13f6 0x2e44fe8097019a 0x2a341cc8a9f0922))))) (q (q (q (q (w 0x291c08584950766 0x281402a80b1016e 0x1434387406b81fe 0x12f42218a95117e) (w 0x8d451980c505f6 0x84c12382db020e 0x1ac52a82d905aa 0x124454f83b300a2)) (q (w 0x42c04b8a05092a 0x2dc52380b913fa 0x154054806f0162 0x16ac21b406b81fe) (w 0x181c12d8a010cbe 0x14842b389ff13c6 0x2e44fe80970a26 0x27ec02a845d081a))) (q (q (w 0xd941aa842709ca 0x28bc502806b0842 0x53439540f981fe 0xd242f4852c81f7) (w 0x3ec530851301f2 0xb540d58a8d09ca 0x91c122824902ca 0x84c11a81370276)) (q (w 0x25c0668a8f145e 0x291c05c89fd0216 0x116420680b1016e 0x109c4fd805508ba) (w 0x3e607f8a0500d6 0x31417d86751401 0x25944bd8679063a 0x320b3c2db0cbe)))) (q (q (q (w 0x6364bb82ff0a4a 0x16ac33a87130bb1 0x144c28a818d1402 0x278c0b3825d0286) (w 0xd945178a0513fe 0xab20c6c49705b6 0x17a454c824b0646 0x7a63008baa8327)) (q (w 0x6340b38a0714c1 0x33454789ff13c6 0x124c0f48193092e 0x6ac02881a309ca) (w 0x28bc07c82d905a6 0x27f408580a9012e 0x2c405b8a470172 0x108402a845d08b2))) (q (q (w 0x2814035842713f6 0xc2402d40f981fe 0x62c50080530962 0x25244bd82bf0cea) (w 0x27fc4f1825b0cbe 0x125c24281e90326 0x31408c8113140a 0x27ec10e82db1466)) (q (w 0x64a0b3c06f13fa 0x96c2ca89e30b52 0xafc33789430e02 0x124c1d98a8d032a) (w 0x2a3c50282db02ce 0x27ec10e840d019a 0x1484132416793fa 0x17d459d8a00831b)))))) (q (q (q (q (q (w 0x14e415f85950aa2 0x197c51c894913ba 0x6344f1825b0cc6 0x13940ca80fb14c2) (w 0xeac1d98355151a 0x2a3c51784930732 0x42c04b8365019a 0x103405880b7148e)) (q (w 0x874210845d08b2 0x109c4fd80f914aa 0x2e44fe8a0500d6 0x14a07dc0ff00aa) (w 0x159a0c6c1c903a6 0x16542d58a010962 0x278c12d865f13ba 0x295410e840d012e))) (q (q (w 0x27fc05c89fd01f2 0x12140c6842713f6 0x291c502806b01f6 0x42c05880ff016e) (w 0x130c379419380aa 0x2984029814d00b6 0x6340c9856b0a82 0x1bc0668a8f0c0e)) (q (w 0x291c22c842102ce 0x2a408580b1016e 0x12d425885a9090a 0x27742ca85ab1402) (w 0x25c4f1825b0cbe 0x3e452a821d081a 0x27fc02a80b913fa 0x2814035842713f6)))) (q (q (q (w 0x28ca0c9c0fb01fe 0x2cd42ca41e985c6 0x8e64a1870104b6 0xafc17684c30f1d) (w 0x12f41ec80530316 0x28040f480c50226 0x17b42908a6083d3 0x96c12f8275029a)) (q (w 0x312132c0cd151e 0x63400682a104f2 0x16a42f48a990c0e 0x99432f89dd0b2a) (w 0x19f433781e912ee 0x3ec24281930472 0x3e452a821d02ce 0x1164213842113f6))) (q (q (w 0x28bc502806b081a 0x25c1b280cd151e 0x291c05c89fd0216 0x2a403780b1016e) (w 0x153a02ac0ff00aa 0x1ae1d4849307ae 0x2562037c3850a51 0x125207cc055019a)) (q (w 0x182c22485bd0866 0x24bc00580ed075e 0x3ee0d781b5038a 0x167a07fc0e91459) (w 0x12d424941678b7a 0x2bc49d419381ba 0x62c02941e9816a 0x9965b282d28473))))) (q (q (q (q (w 0xc9602a856d1435 0x16841b2c5710e1d 0x8b4169810714fe 0x68c249843f0866) (w 0x2bc0f483af15e6 0x21fa1b4c0ef021a 0x7740a6838f8ae2 0xb6c18f867911ca)) (q (w 0xf1e46a838e8753 0x1ffc1d482d30426 0x3bc086809706d2 0x25c1e34369862e) (w 0x124a1d4c0ef021a 0xf1e5798433087e 0x1ffc0f4822d075e 0x84c04183a907bb))) (q (q (w 0x3bc086836905b2 0x221c39e8a7086d3 0x8b416982db05f6 0x124c24b843f0866) (w 0x2bc0f483af15e6 0x2c05e43a981de 0x15c450d44078006 0x24dc0d844e380aa)) (q (w 0x2a1c109827505b2 0x101c1c7814d11aa 0x1d3420283a90ffe 0xda406281170232) (w 0x220407c8a1b019a 0x43404b84c1064a 0xda602a891f01de 0x221c1c7c40514e1)))) (q (q (q (w 0x31408c8b670e9a 0x25944dd8679063e 0xb5416d84c10cc6 0xea412f83dc8753) (w 0x76c16c82130106 0x3e450d83690316 0x25c26083251102 0x15448f80ef021a)) (q (w 0x7cc54b874c83b7 0x1c54442436983ea 0xca443f8275052e 0x16c18481cd0ae2) (w 0x44c50d83d9097a 0x15426081190e9a 0x1c5443f405b892e 0x3ec2b88275110a))) (q (q (w 0x6bc0e181c50652 0x29c417689e881f7 0x63407d88870aa6 0x10fc02d8053035e) (w 0xebc24a8493092e 0x247c50d80cd03d2 0x3e41b481db1322 0x1d3420281130f22)) (q (w 0x43402a84c10232 0x9d4322405b8a5e 0x5343128a87110a 0x102c1c5887f097a) (w 0xac1f5857107a2 0x3fc21f80bd0866 0x247c50d84950926 0x45c3b881190226))))))) (q (q (q (q (w 0x26440ca810d012e 0x1ffc07c836903b6 0x33602a84c100b6 0x1b7c09685570a71) (w 0x85432882810c3a 0x23540ee8a870436 0xe64271887f029a 0x65402d87ff019a)) (q (w 0x264443d88470f76 0x45c3b8836903b6 0x4643a6805d00be 0x25c07c80550982) (w 0x15b4440405b821a 0x130450d805b00bb 0x5344ec405b80aa 0x1294269405f8286))) (q (q (w 0x14642aa82a50d1e 0x1bbc50f85850a36 0x77432b88e5127a 0x84c17282e900be) (w 0x211c3dd82c50586 0x65420284c110f6 0x221457287fe80bf 0x77428b8143029a)) (q (w 0x19c44dd8955143e 0x6542b8887f00be 0x32c085805d0982 0x4643c8874d00b6) (w 0x76c4c88a1b0226 0x15407c84c106d2 0xb0c0ca805c80b7 0xb8418f867911f6)))) (q (q (q (w 0x286c06580dd0f22 0xda40ed8991123e 0x31402a80f90982 0x144c43f405d80b6) (w 0x50c26a84fb0a2a 0x26ec0ee853b0b0e 0x19e433f88e50dba 0x3360f4810c80bf)) (q (w 0x35403480f70235 0x29c318863900ca 0x1d43ff86170002 0xafc00d814d007a) (w 0x239447d81dd0586 0x11d4261831f0cf2 0x211c3dd80f9123e 0x1ffa000c0c500aa))) (q (q (w 0x1014066805f04f2 0x1d341cc83af07d2 0x43c08881930ee2 0xb841718791110e) (w 0x15c4086887f0002 0x1741928881032a 0x76c4c8805b018a 0x247c50d84c106d2)) (w 0xc0f900aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,846849518089057877544720253000),(17,11677712430),(35,12618090912057635037206),(51,1089990971155439762),(53,8670987648569556943002),(55,1117020816129319062),(57,18943649108113574266252607040392806434),(102,963870935907123286),(146,873790146729820294),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,873793445264703622),(153,873797843311214726),(160,107214464712872),(169,10847144907794660253702),(170,10847144912192706764806),(178,819750800968704134),(179,1139547611231699154),(180,1035923583082487942),(181,1035927981128999046),(182,1445681871819456550),(199,2170465435547780508135207559380998),(201,139102919409821),(205,2150183021712667094620374800023562),(206,10994736881380184383498),(214,837765199746654346),(215,1053944579064430763),(216,1053937981860438154),(217,1053944578930204810),(218,1053944579064422538),(240,2398324453952576495638),(244,963870935705796694),(246,120410617757883),(252,73146911988719982226849931),(263,105564995960976),(264,6288294749438710112992674367979542),(273,282280554205729115229634494482),(281,837769598330101906),(282,1089971177462849682),(283,1089973376486105234),(284,909811796520558635),(285,11437499272096421175334),(286,12618090912057635037254),(306,76473192009122789901680778),(316,1441187618577834009),(322,1441187618846318617),(335,7121285487298574753916),(338,15089887040847405711394),(343,1116998273120780440),(345,1116994424628682904),(349,4612167947572344217617),(350,66527433572408),(389,66526762246200),(393,15369625702),(403,981902926401323098),(405,80273610948675),(415,626472924476854018960980017339),(416,14794739153262386675778),(432,75263602093181566812913712),(433,8929206035155875651785),(434,15705333967),(442,1035945575865450695),(443,977398780709625990),(444,1035941177416278150),(445,1035945575462789254),(450,128107534688406),(455,1657393389530120209),(464,12175256455500821782538),(465,9003105606939157643476),(474,981897982156300426),(475,1053955576194228362),(476,1053962173263995018),(477,28790456400),(479,1630361895557636173),(483,599229175598864247485581377675),(484,13318999609771288756258),(515,963870386017198219),(519,2028466291749516060052333485178886),(521,869297544769175725),(523,134702725243050),(524,130307833110700),(526,12470404365078758055954),(527,1067481768373346442),(535,1089990970954121427),(536,981902380739747986),(537,1089988771796639890),(538,1089990970819895442),(539,1878064824006098994),(572,57180913270801),(599,68916852301775236653883546),(601,3724368744495445259213762556098501381221564482),(603,9335079443521531822237),(620,194620672491619),(621,194621209362531),(622,194621209395299),(624,2398324453402820681750),(626,133056612294850),(654,1657391190573965353),(655,13282196222757367775272),(660,136355080093896),(661,128108541313192),(662,136355079848104),(685,1657393389329055821),(687,2515288693821595256373964144181282),(691,130307833036972),(692,138554371711148),(727,1121523865128444088),(731,13724918087124272185396),(732,62476231120297846563905718228315865154),(733,13724936103172250435636),(741,1135043461982863540),(742,1117027414004367540),(743,1135041812513849524),(744,1135043461982617780),(776,3539038),(777,14351864145614343323654),(778,17115838850114959986196219847254360074),(779,14499438098204019736582),(780,14647012050793696149510),(781,14315123789751604543522),(782,14942159955973048975366),(783,15089733908562725388294),(784,990912328437547147),(785,1950085030084952102),(787,9187577553475574890696),(788,2810167),(789,3547451),(790,8670992152169989972178),(794,3318031),(798,14647165183078376472610),(799,14794739135668052885538),(800,12064621030353373036610),(801,3187043),(802,1139547611231617208),(803,3186983),(805,1121502422705299632),(810,2482270),(812,8634112159971199967296),(813,14429905050),(814,1914089222441615402),(816,69519986937908557633470598),(819,3547447),(821,968379483135492160),(822,968391031765778567),(827,1035908187906162790),(833,3547457),(834,3187015),(835,544992186069549112),(836,3318091),(837,14942313105852063088706),(838,1089951383434608754),(839,15052993570294320398402),(840,702641815480746012),(841,995415378108162204),(842,4612172458869559615517),(843,12212194965348715659298),(844,1116972981198831736),(845,1139544311153000629),(846,3383631),(847,2810191),(848,3481935),(849,3514703),(850,1121523865061171369),(852,3383639),(853,23019110492),(855,3514711),(857,3383643),(858,3416411),(859,3514715),(860,1053922586415644778),(865,128108541313201),(868,117660227076154),(871,8486326530506415587462),(873,3449191),(874,684627416971264024),(878,3383659),(879,3416427),(881,136903694680169),(886,125903880405126),(890,59380607991888),(891,1139544858761240749),(892,3023201),(895,15235301551),(896,3449203),(899,73147133372170714242826386),(901,3039575),(903,15705358563),(907,16616688732438838669006218255830958086),(909,136355885244595),(910,136355885326525),(912,563013732344250460),(913,1024091),(916,51681409073200),(918,3407966),(919,3440734),(920,3473502),(921,4243215059397970157647),(922,826976288808761382545797021775),(960,68915929865480813025755282),(966,1441187618846343197),(980,819735405792378934),(982,837749804301860922),(984,2842718),(985,3948026620722459328591),(986,8929215044004330725581),(988,927821796849270862),(990,963869287847886934),(991,981864992377716826),(993,1053937981860438171),(995,1035943925054292115),(997,73450877460088965743984778),(998,8633918497494601515146),(1000,1053958323832209555),(1002,1135006073687965820),(1005,1135041812513890484),(1007,59379936526353),(1064,2629726),(1068,563008783602286640),(1119,1094495120471548102),(1120,13429788191944845393964),(1122,105564794388529),(1123,1504246261309063238),(1124,13208765036330985783399),(1125,196819561537603),(1126,196819561537571),(1131,563001634830286877),(1132,3449209),(1133,544992184123195439),(1137,1117012018828288152),(1138,3383599),(1139,8966176068551893532811),(1140,1121523863249158325),(1141,544999332895129656),(1142,206716307144807),(1143,3383390),(1145,66528238878776),(1146,2891870),(1147,770128),(1148,121510733439126),(1150,126453501706321),(1151,2028448957264014187371642338213922),(1152,3481959),(1153,1914086473058533414),(1154,8929061902373466046630),(1155,66528238952542),(1156,1058466873409683663),(1157,100615380738099),(1158,1040450275608158358),(1159,486432744583692336),(1160,57180913532976),(1161,8412670175645416308881),(1162,11142297321521979711530),(1163,175926222979119),(1164,3506270),(1165,2547806),(1166,23623090193),(1168,27649622096),(1169,8965991420966902775942),(1170,11806479192865622130736),(1171,1135043461982617785),(1172,14020088512500382261301),(1174,837771247731761298),(1175,139104596893867),(1176,9335151499467107565724),(1177,1121523864993988761),(1178,1139547611231568050),(1179,869297544769192109),(1181,963850593868234838),(1182,3514721),(1183,2892097),(1184,309513422935773757633802395665),(1185,3449143),(1186,5132053817913626334644123978662043),(1187,2892123),(1188,3416379),(1189,3121499),(1190,1134987379708313724),(1191,864771402066083904),(1192,927847080649941009),(1193,1139531116141191322),(1194,3481903),(1195,9298280542513307254996),(1197,105558351282222),(1198,118761685926023),(1199,14765744323),(1204,5608490317826732245016),(1205,16980418780),(1206,3449175),(1207,1094495120404332698),(1208,3547439),(1209,9150548936445525671993),(1210,1040432131183337622),(1211,9335079443522806939842),(1212,9335174024063388156117),(1213,3416445),(1214,1121496924475826326),(1215,1117010361103884343),(1216,14315123807345938333762),(1217,133606032556210),(1218,16980418748),(1219,16309330098),(1220,1139516821147631770),(1222,423388946870272048),(1223,14698373270),(1225,7932924192900087103622),(1226,102814740168794),(1227,12550586507),(1228,14430003350),(1229,1139547611231699122),(1230,43985767317574),(1231,1139547611231748312),(1233,990912328639307915),(1234,8929260079443331440723),(1235,1134992872366907451),(1236,8486340029205837258813),(1237,8929206021953145167936),(1239,9298212941231439749181),(1240,1094477526070509718),(1242,16309330130),(1243,869297544702107818),(1244,16711983288),(1245,3481969),(1246,14295900304),(1247,69823878766432928203858114),(1249,1441187618644942865),(1251,1035929631336022183),(1253,8486484158686758821927),(1256,1094477526070542490),(1257,869297544030929050),(1258,102816753819802),(1262,3416435),(1266,9150639008432972570679),(1269,13651153631026661179442),(1272,139104060383445),(1273,1135028616293875868),(1274,1116976274834137143),(1281,120960977617083),(1286,1693419988129865753),(1287,14429667475),(1288,1261591),(1289,12282183827),(1290,13208332681418425950255),(1292,73146875104243433853862034),(1294,1441218405574565936),(1295,202317119217681),(1297,3023169),(1298,8154447284909110681770),(1300,96723400612530075793367096),(1301,599232499111764944048062873734),(1304,1117027414004408500),(1306,1139531664621740211),(1307,139100838338653),(1308,3481963),(1311,544992184123121689),(1313,11585073225236054728730),(1314,13355929156954310008879),(1316,47834125090838),(1317,1103514963975757970),(1318,13355960682153647882282),(1320,139102986403949),(1321,1950091627960090666),(1323,11437445227251558137903),(1326,1139545411738575036),(1327,14698438810),(1329,1139544861915447469),(1330,1139544860908855483),(1331,1711436585058926652),(1333,101167351906355),(1334,9150449786876590481433),(1335,11208441991),(1336,1657393389530382384),(1337,8486186851289478258712),(1338,968389382498336903),(1339,12013715603),(1340,7084252354570109820987),(1341,118211594215559),(1342,8412710712439907877058),(1343,9039899997201130422428),(1344,936862535503896711),(1345,119311441748122),(1346,14698602643),(1348,9150449853405299318936),(1349,7084387452663326171179),(1353,1139539913039519898),(1354,133605831188693),(1356,136905573990569),(1357,104575551798932480008347677),(1359,120410617782426),(1360,1094498968359362743),(1361,563016481593081912),(1362,770140),(1363,990912328303329419),(1364,68725584314442),(1365,70730278001252019864174786),(1366,1441220604597829661),(1367,7969961822627082592394),(1368,120409141239986),(1369,1630371791766306890),(1370,50583642456090),(1371,133605831123122),(1372,1099011914909311159),(1373,202317388111945),(1374,423369154989801494),(1375,1544765462205054998),(1376,102815746965565),(1377,1810526),(1378,8389378077),(1379,626472924476854024459007885506),(1380,73450914385104509913620614),(1381,423371354281492506),(1382,423370803921633306),(1384,69521204589670402503540930),(1385,193520355475535),(1386,109413756493959),(1387,1121523315305275561),(1388,202317387915312),(1389,6308986960),(1390,8486331036855090659496),(1391,6308986959),(1392,1612355193965133894),(1393,1103484725191131290),(1395,8389353552),(1396,1139547611231781084),(1397,1049465172316979367),(1398,75264118800224048238756007),(1399,76171477315282266889027794),(1400,1121530461929537689),(1401,986403780672577675),(1402,14429667463),(1403,1228827),(1404,972895730904776839),(1405,1504258906229694538),(1407,101167352135815),(1408,95667175825457),(1409,2150183023526277184971203076702218),(1410,1139544861848600780),(1411,103366643826845),(1412,1012672734756945604285477224482),(1413,124806851911818),(1414,981904030141407383),(1415,51681409040432),(1416,423374103060545565),(1417,134156727500883),(1418,8043618171440365387911),(1419,145657470096019569166547312004427082432546),(1421,133603012305043),(1422,1139540462862344379),(1424,2941275),(1425,1139531666299707580),(1426,12617996332616565317657),(1427,100066094661648),(1428,120960977551547),(1430,2535571101611267883558907536539682),(1431,1657393389530579024),(1432,626472924144776597936163848386),(1433,626472924218563573681246240962),(1435,563001634830377008),(1436,1121523865061171383),(1438,103366642786331),(1439,28790472784),(1440,118761685926041),(1441,1711436585663029340),(1442,770127),(1443,8929206035155875692742),(1444,1139544311555875029),(1445,972895730301067417),(1446,1139544311555596466),(1447,9335169527061367455955),(1448,1000292125438272184708288053282),(1449,846779546028163211),(1450,9150404751430072582169),(1451,1000292125770471208420668547106),(1452,8929061901822569136274),(1453,23623090255),(1454,21542715484),(1457,1058466873409224843),(1459,1139516821147566234),(1461,1089975025887764626),(1462,73146911988722182323912850),(1463,8929066404872709161106),(1464,1058449279075721355),(1465,226503757856816),(1466,1103511116020621519),(1467,828762947153215635),(1468,1139544862049927341),(1469,1058452027854921882),(1470,70730278001249820706291850),(1471,1094477526137757862),(1472,13761721467540317995042),(1473,8929264565456209068167),(1474,9187505488733838868674),(1475,1040450275608289415),(1476,1585335794620080208),(1477,9187505488733100589209),(1480,1441220604597854264),(1481,1441220604597854256),(1482,1139547610493149365),(1483,616564265785070719723181252782),(1484,1139539913106481325),(1485,1139547609687875765),(1486,8929070911221921120426),(1487,16242270435),(1489,522480785271013458),(1490,515043509127709528072547041414),(1491,842273746773524627),(1492,968376736504135827),(1494,1630433364417462314),(1495,130306826453197),(1496,626472924476817990714052501698),(1497,1441220608355999797),(1498,68916852333301533960061082),(1499,1094478076094898330),(1500,1657393389530579023),(1501,1121529911972421813),(1502,1121530463204868153),(1503,1121523865061097589),(1504,14020088505352482938909),(1505,15089887047994768236578),(1506,2434178864865468816033824912195636),(1507,8412710712439840768194),(1508,2434178864865468816020628893401122),(1509,1121529913046393045),(1510,1094478076094660755),(1511,1058448728715903115),(1513,102816485294234),(1514,1012671525831125987457279295522),(1515,133605831155925),(1516,981904030141407378),(1518,120960977551507),(1519,1094478076094881962),(1520,842273196279382070),(1521,1139531664621707437),(1523,1121529913046163637),(1524,70729097265498520043225243),(1525,103366643761299),(1526,968388282987135111),(1527,76472970792326687394119834),(1529,1103514961828012178),(1531,9298023808193931870364),(1532,9298023808193931911324),(1534,6899906535768877908119),(1536,73148055835491134084399250),(1537,73148055835488931839885447),(1538,873796744135131270),(1539,8966135548799832473746),(1540,14020088509751536091181),(1541,8486470663288824971398),(1542,1094498968963571890),(1543,1094498968963571893),(1545,16616688737389691836617105506075492358),(1547,73450582456316567458594962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577436,get4 s2577436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c413580b51809 0x16e21f843280ab 0xd2c2568b2317dd 0x50c0ee405d94be) (w 0x316053810c80bf 0x35610a82e7057d 0x3de0578a7704d9 0xdea07cc38906f5)) (q (w 0x135c2c940fb870e 0x6362de8ab881ff 0x91c2a782c70465 0x158430286070796) (w 0x1214163854e839b 0x28920edc6050c0e 0xb2424942158c06 0x14fc2a082150c12))) (q (q (w 0xe8c2f3892d03b6 0xce41aa8b850722 0x16842cf808b039a 0xcfa10acbd70b7a) (w 0x4fc27a823303b6 0x22c0e68bd7042a 0x7362de85a10b3e 0x1e042b183030c0d)) (q (w 0x1794496824509e6 0x22c0e685e91532 0x16f42d0859f0672 0x76e1ba802e839b) (w 0xe4405b80a508e1 0xb345648bd7021a 0x14ac09b82330672 0x16842cf808b0722)))) (q (q (q (w 0x1ac54183a2842b 0xce45eb839106aa 0x4ba035c4f30b3e 0x116422b802f01d6) (w 0x8cc5eb83390746 0x16842cf808b026e 0x22c09b823301de 0x61c57585a10b3e)) (q (w 0xe4410a852b00d6 0x31c238406b89e6 0xc540308b26842b 0xab409a802304b6) (w 0x199c01780970646 0x9d41ae844f0d62 0x96459f86648503 0x1ffc3f1814d07ee))) (q (q (w 0x2c92140c2750502 0x1ddc172c09d157e 0x2c92173c87f100e 0x1dbc0a682590c52) (w 0xa043f087fd10ce 0x152c4e382d505ce 0xecc1d681290ade 0x103419c82130916)) (q (w 0x914045892d04ea 0x15b4172876e8503 0x8a172c7fd10ce 0x129c25942e994ae) (w 0x203c1fb80731712 0xba43d387f91006 0x1aa433386a10d76 0xd7422786b10d5a))))) (q (q (q (q (w 0x132c24b8b2880e7 0xba41fb8665127a 0xb9c17280730ffe 0xe4c140856f0ada) (w 0x8541be838708de 0x16242978475084e 0x2f5c2068213039a 0x179c496800104ea)) (q (w 0x16842cf808b00d6 0x85648d82e880e7 0x9145bd82a70f01 0xa0448b87f68503) (w 0x1a0c359847f0196 0x12745ad86c70d76 0x1ff440087d7101e 0xb964968275100a))) (q (q (w 0xa04173c2791071 0x1a0c359847f0196 0x12745ad86c70d76 0x1fac44c88b10eee) (w 0xb9410a886f111a 0xe8c235856d0ade 0x9d4496800100e6 0x84c0e6806b0bce)) (q (w 0x167c045840d0672 0x1332035cbd70b42 0x15ac03540738952 0x85602783b480d7) (w 0xb5407580b70251 0xab2172c92d03a2 0xb940ea82f70152 0x6942b58627070a)))) (q (q (q (w 0x17a41228781125a 0x167c19c808b1532 0x1ac2f284f30b42 0x153c10a82d485cb) (w 0x8560d281cf0396 0x74c2a7804b0769 0x15b4213821505ca 0x6942b586270692)) (q (w 0x17a41228781125a 0x167c19c808b1532 0x1ac2f284f30b42 0xab4052802e8097) (w 0x122c1d982810252 0x24b419c84f3048a 0x20ba0e9c9c70116 0x16042c183f703e6))) (q (q (w 0xa0607782d4842b 0xe8c0e9854f03a2 0xd2c1c483950096 0x6942b7856b0c4e) (w 0x24b412284f30f02 0x1ac2f48a990bca 0x16842cf808b0672 0x1ae52986108097)) (q (w 0x7fc3c041d385c6 0x1c3d642e58406 0xb62174c81f001a 0x15cc0b542ed81de) (w 0x105455a416b83ca 0xba600882e8864b 0x10d219fc0eb05a9 0x17321b4c487087e)))))) (q (q (q (q (q (w 0x253a1bdc6070892 0x20dc003800d0022 0x57c05582728727 0x168455b89268753) (w 0x28c073810c87b3 0xfa60638b4087bb 0x102e07380eb129d 0x11d641c835d1061)) (q (w 0x2e62242c24b05a1 0xdee181856306f6 0x2e72252c2cd0219 0x10fc21844b38606) (w 0x134e52e85cc8997 0x181c271c3d70acd 0x14c649785258c12 0x182c29fc1c90acd))) (q (q (w 0x14c6298834f0892 0x12122a6cb790c09 0x5e40f24485848a 0x134c2e5462582fa) (w 0x127424f87a089a7 0xb40638aae8b97 0x39c166812704e6 0x18a60538999009a)) (q (w 0x43c1f4842701e9 0xa4400283a9046e 0xea637f85a081eb 0x1a1a1f4c5751815) (w 0x18440b462f880a 0xfa62b983e88c6f 0x18e615286cd09b5 0x302a31dc39d07c9)))) (q (q (q (w 0xb460046498856 0x2a7c1db464f94f6 0x2a1409343b7892a 0x69c0778a5f15ea) (w 0x194e05c89928ca3 0xb4a32bc15f04e5 0x3014086465f846a 0x1996075865a8cc7)) (q (w 0x225232fc9d50cbd 0x172e2e587930952 0x19be3a7806110d1 0x1d5a338c0ef15e9) (w 0x181a33ac75b0b56 0x1aac023467d8b7a 0x1ab626b88068d57 0x138a362c1df0909))) (q (q (w 0x138e30486070352 0x2c4a368c2ff05a1 0x5640f246d78b52 0xe4457546d9840a) (w 0x2bb2370c5e70bd2 0x1b842e784450696 0x1bc628b85828dcf 0x1a7c1f246f383e6)) (q (w 0xbec19443e5889e 0x172417f86068d3f 0x1c0e38085968dfb 0x1a7a382c0011549) (w 0xe742404713854e 0x2d1c00283788e2b 0x154c37a4719886a 0x1c965c28bd88deb))))) (q (q (q (q (w 0x178c0c283910a59 0x178e0ca8536830b 0xc42393c4970c15 0x183a187c30f0276) (w 0x9aa188c4b7061a 0x15c4295472b852e 0x1cf613e8b0e8e77 0x1cfe26b89030e61)) (q (w 0x8da3a3c12500a9 0x1d46124859b0116 0x1d8607480ed0249 0x16023b1c9931275) (w 0xe2456845818dde 0x1c3c2d3477588be 0x11c38585968f07 0x39c3b1470b882a))) (q (q (w 0x1d8e05c865b01d6 0xd4c27984710bc9 0x16123d1c34d09ee 0x1e96377849714a2) (w 0x11c23ebc3f70ff9 0x13923ecc349069e 0xcec37f44e58676 0x1f8622c8b0c8dff)) (q (w 0x2baa1b4c08906d1 0x2e40f447e789e6 0x1fa619b8bc683d3 0x11a3c0c0110f01) (w 0x2ec32b4047898a 0x1cd626387348caf 0x3323f9c0010045 0xce439240cd8cb6)))) (q (q (q (w 0xdee09d837a8e4b 0x2bba402c95f1555 0xd4c4bc48a9936a 0x233e0028b829187) (w 0x1cca468c4ef1789 0x297c5da4733898e 0x1761a9805c91a7 0xc42370c9b90dc1)) (q (w 0x12fc4a04311827a 0x23762768b2c91ab 0xf9230ac11d0c29 0x5043c043e58992) (w 0x237e2608b248f03 0xd8a11ec4c50479 0x130c569436388d2 0x7e600581f891c3))) (q (q (w 0x1eca261c4c315bd 0xc07a47b3898e 0x132626488ee81eb 0xee2478c2b30825) (w 0xba2244c04f0912 0x17442d042e9903e 0x57c5ac48fb956e 0x246e24b84909207)) (q (w 0x13fa47fc1c111fd 0xc58a491f89ae 0xca2496c10d1257 0x10143a049398566) (w 0xfe43ad49418232 0xfe43c7495990ee 0xa3c19449618e72 0x3c009894e92c7))))))) (q (q (q (q (q (q (w 0x259e1ae850092cb 0x1a563c88695110d 0x5a24bcc087046d 0x118a4c5c237000a) (w 0x584370437986f2 0x264606b810c82c3 0x4c24d0c0890b4d 0x89c11783930342)) (q (w 0x9244bc413192ca 0x9c20d0c10d04da 0x145c45e416182c2 0x127c3a749659162) (w 0xf261e4851e92f3 0x24124d6c50f0b41 0xd6420749b382ee 0x1405a8a1886b3))) (q (q (w 0x57c092440f82d2 0x92413649c180aa 0x145c45c49c58bce 0x145c45a49c7915a) (w 0x4434c49c99156 0x27364528007001a 0x21d24e7c0af16ed 0x7a44cc49d78aea)) (q (w 0x120a4ecc0091276 0xe7429d49db873a 0x2786220846093bf 0xb4a01bc395006d) (w 0x1f0c16943958102 0x1f0e17a813b136e 0x16421ecc22d07b1 0x98416849b7882a)))) (q (q (q (w 0x44095426183ca 0x13c62788007001a 0x4924f1c2250f01 0x11042e749e78022) (w 0xa9c101832893d3 0x176628b85d893db 0x25724f7c4270b3d 0x56c13449f7884e)) (q (w 0x27e61d98af284d3 0xb6416a830113c5 0x153e5cf854e93f7 0x9b24fec22d05a1) (w 0x27fe1168b7f0052 0xa40ad89e304d9 0x28165e1868e9403 0x29f2503c4d30c0d))) (q (q (w 0x11842328999070e 0x6944fe837a9413 0x121c218437b85ee 0x281c20c85cc9417) (w 0x285e12684198a4a 0x286e2e384430bd1 0xe2e1c6838b0bd9 0x173a1b3c36707d5)) (q (w 0x9b22e7c22d044a 0x288611582cf0102 0x289620c81cf140d 0xca248dc40d1235) (w 0x1b5c2fe4a27858e 0x1f6c2f645fd88fe 0xa6c27846d78bce 0xbfc16947db8526))))) (q (q (q (q (w 0x28be5718ab8945b 0x25a622680b712d1 0x1ae2519c7d10b45 0x2274008800d000e) (w 0x28f60cf8bea9477 0x29060088007024d 0x4400680070f71 0x5343fe4a4790da)) (q (w 0x1843dc4a4f90de 0x29562de85e694a7 0xb4231bc6370e85 0xbec3034a5785f6) (w 0x1d5c030887294b3 0x1fd40ca880894b7 0x1a4424f87be94bb 0x44003867694c3))) (q (q (w 0x184244cc899001a 0x282424846238c46 0x22fa534c427153e 0x1dd253bc3890722) (w 0x141c0418129075e 0x2a544fb88bf0b46 0x29dc1aa87e90892 0x2a7c52f8a6912de)) (q (w 0x304a3bac4270922 0x118253bc1dd007e 0x8a45a64a7d980a 0x2a160d289fc9507) (w 0x432543c1f3063d 0x86c12f4a8d814a 0x1a9629186a48437 0x2a3e27b84f30bc9)))) (q (q (q (w 0x2c3a548c5530bc5 0xd1c4544a9784fe 0x6c254ec33b0672 0x2a22555c6ff0a92) (w 0xfec42c4a898276 0x2ad6251868a87f7 0x2c2255fc28b0639 0xff42ad4ac985de)) (q (w 0x2b3e5e1870c8ab7 0x2b4e25384a30d1d 0x2b3e1208acf0b6d 0x9c2253c4a71569) (w 0x16244824ab58156 0x77400d815495bf 0x7e00f815282ab 0x245c16f82dd17a9))) (q (q (w 0x5520a9c1f3063e 0x23b2571c61b0c8e 0x191c55281550876 0x1844347861b12e2) (w 0xc7c0ca815305be 0x54e48b8289050e 0x133a0aaca390a6d 0x4643a64ae5893a)) (q (w 0x2bb6089879095d7 0x2bbe2a981550e61 0x1c7c57ec00111dd 0x10c2586c5fb1613) (w 0x17f2587c5a7156e 0x2b6a2fec97b0d6a 0x2c4e00084050952 0x1e42572c40515c9)))))) (q (q (q (q (q (w 0x464089874d1626 0x101415d8880962b 0x154439342bb8ade 0x26ec49e8585099e) (w 0x2812393c67f0d02 0x127c54d4a0587fa 0x10e621c85ba9537 0x2b2a2ddc6470c35)) (q (w 0x7f439e46478196 0x1dc408880010e9a 0x2c6641887ff021e 0x2c4258fc4050b09) (w 0x206458c879103fa 0x4543a680011062 0x2c9600086109647 0x9f4593c31d0d06))) (q (q (w 0x1ffc59187711657 0x206458c879105c2 0x16f43044b199062 0x2b2e10e8aca9647) (w 0x1f7e2a880010fbd 0x2b6a596c40515b5 0x101447b4b35893e 0x408c874d1677)) (q (w 0x1d3258ccb19167f 0x125c0008119165a 0x2d060f98b36965b 0x1aa5adc4dd09fd) (w 0x184433406b832a 0x2d860f981dc96bf 0x10e62c984390b2d 0xa94321870d09b2)))) (q (q (q (w 0x137c0e64b658c36 0xd3c54a8b3096d3 0x25dc3044b778696 0x8ce045823296f3) (w 0x2baa28fc3830a3d 0x1843a64b7b83ea 0x13942894b8390ce 0x191c0864b898ad6)) (q (w 0x2e360ca82be8c8f 0x88a5c7c001166d 0x1d616182bf00ea 0x1a52111cb410fc5) (w 0x1d341fb85530222 0x15bc15d88671102 0x206444380010aea 0x206444380010446))) (q (q (w 0x92437342239062 0x145c15e42bb8dc2 0x29541c886c28d2b 0xe4425b46c38c8a) (w 0x2e7e3228a551646 0x172429583910bd1 0x214448b4ba1972a 0xff4200815290a3)) (q (w 0x7cc39441539242 0x19e438881529757 0x10e20a9c1f311de 0x185415282210e1a) (w 0x14ec0ee81710082 0x1b7c4ee89550642 0x23bc39687310cf2 0x21ec423888309ae))))) (q (q (q (q (w 0xe8a5dac1950f76 0x16f45bb8b23096a 0xb8416e8791176a 0x21fc387872905be) (w 0x174c2f8884910fa 0x24425bbc88103e6 0x1b7c29d4bb58a2e 0x2b6a5e2c4d70e5a)) (q (w 0x1ca416d88ef0f4a 0x1f8c43381f307ee 0x219a3d2c56f0ada 0x1f8c5e3c575168a) (w 0x21ec423815297a3 0x221458c82550f76 0x1e944408bd11032 0x45e341538002))) (q (q (w 0x2f1c5d587e2978f 0x2f4616d88310002 0x24125bbcb771031 0x172432a805f80be) (w 0x17a32ac1f30c12 0x14843638b9512e2 0x195424b84b711c2 0xb8413a8791173e)) (q (w 0xfdc393831f122e 0x2ddc2b8886703e6 0x2f1c3f1819517a2 0x21f43d2888102a6) (w 0x458c88191092 0x9aa02fc2231062 0x1dc20a9c2470496 0x2912111c791021e)))) (q (q (q (w 0x55c4824655873a 0x1e962e489048e4f 0x206642087231065 0x27ea522c27f0f09) (w 0x71418a40e181c2 0x1e3a5bbc2d305b2 0xd7450a4b9585e6 0x166c2ce804a97a3)) (q (w 0x10141fb874a8097 0x2f5620284ce8b3b 0x270a2e7c4490b9d 0x21a24e1c8ef0cf2) (w 0x134424e8bdb87f2 0xe442384be5899a 0x2fbe2f485e70886 0x1d964fa8b550ec9))) (q (q (w 0x27d64fa8a6d0ed1 0x2902536c9510e89 0xe8a520c141001a 0x288c2c143a38b7a) (w 0x22864da88a096ab 0x1d024dac59d11ed 0x107a5f8c75904fe 0x2b6220fc0510a8a)) (q (w 0x1be44704ad983e6 0x12743a74bf595b2 0x24fc48b4bfb8eb6 0x1843c7493f91c2) (w 0x5744824bff8e72 0x13bc27585d69803 0x1ad41de84808baf 0x1ad624d872d15b6)))))))) (q (q (q (q (q (q (q (w 0x28b2608c12b161d 0x2b4a516c00d13c6 0x9243c04c139592 0x3066391880e982b) (w 0x19f260dc3031509 0x2342186c563061a 0x7cc54b48d18706 0x307e12085fa983b)) (q (w 0x4aa610c1430c45 0x17a2611c70f02c6 0x259a151c2a30b82 0x8a416945c1829a) (w 0x30962a9887092cf 0x1d6a17ec2fd0f79 0x1e7a613c87700c2 0x9fc43a4a45948a))) (q (q (w 0x443484c298ffa 0x179a615c00d000e 0x182a155c2ab0a46 0x34c30e4c2d896a) (w 0x16642f340d181a2 0x11441ac845281a7 0x166624f878886b3 0xb0a2fcc94b0bf1)) (q (w 0x28ec6158195019e 0x12ec30542c385d2 0x252e0e18a4085d3 0x106251dc14d123d) (w 0xc241614c2b85f6 0x176445a42c385b6 0xc1c27845d99156 0x65445a4c2f8612)))) (q (q (q (w 0xc1c4e64c31904e 0xc1c29249cd8612 0x4ec1064c338276 0x7d43a54c35826e) (w 0x30e65f78608986f 0x290452b4c3b8b92 0x30fe28b8838987b 0x21da620c4a90f3d)) (q (w 0x2562621c78f0952 0x311626884cd093a 0x22f2623c3b906cd 0x309443b4c419882) (w 0x312e06d82d49893 0x21d43a5862f10dd 0x21dc61285fe8c5f 0x30963c0899a8e97))) (q (q (w 0x295432283910e75 0x2f5c2938470989b 0x1f2a293ca550c8a 0x30bc5eb47cb8a92) (w 0x2fbc1c88b2308e2 0x30be2de8a550c8a 0xf0c46c843b0b71 0x1cbc28b89070802)) (q (w 0x302a2dcc8f7154a 0x313e1388465005a 0x1cae395850f0b4d 0x22fa069c50501a5) (w 0x144a284cb390a12 0x14242ef826708b6 0x109c39580d313de 0x116e5eb88a881a7))))) (q (q (q (q (w 0x1742284cb75124d 0x2f9444a472b96ea 0x22a62668c4517f6 0x1c3a493c40517f5) (w 0xfdc6214b758a1e 0x22da5f2c4cd09a2 0x3002622c829032a 0x8943e14c01826e)) (q (w 0x31465a28a468f87 0x1d6447e867511d9 0x23d647a8be48ceb 0x2f963c080070d9d) (w 0x340a0800713cd 0x167c06987e08283 0x142c2828c2f04e2 0x16f452a86450a46))) (q (q (w 0x14345a4847281a7 0x142e2308465070e 0x167a37bc6f70a49 0x279e2de86450fc2) (w 0x11ca629c30914c5 0x31562308465070e 0x2a0262bc5bd0dc1 0x11cc47183490772)) (q (w 0xdbe001836f155e 0x238e4cc82730d9e 0x28d611b83071469 0xc242b184d318a5) (w 0x24140bd840e89a7 0x5ee59c85e90b92 0x103e51889e10b99 0x9b4138817713c5)))) (q (q (q (w 0x278617d89850d3e 0x1602518c29517c9 0x241c26188ef0be6 0x1aea2c0c3f70a2e) (w 0x13261fb84d10992 0x9aa2f9c1cf0419 0x145c50f4b399842 0x2f960168168943f)) (q (w 0x18fc1a0855d1575 0x16cc2da828d0cd2 0x156c38888ed057a 0xa3647786ef0a2e) (w 0xd0656e898b1209 0x156e3a1806b0ea9 0x29322aec1f508f1 0x1c822d9c399032a))) (q (q (w 0x101433a45b58aa6 0x19a6477871111ee 0x1d1a33acb1f0eb1 0x2582390c337075e) (w 0x1ce24acc9590952 0x75c2bb498b880a 0x23dc562898a949b 0x2c7c59d875a963f)) (q (w 0x15743ad4b1f8226 0x46458f4c2192ca 0x1d1c0b18054963f 0x16ae2d5890698b3) (w 0x1e4c3cd86550f1d 0x31543168bd68cab 0x1e62316c42713ee 0x12224fbc79f0d0e)))))) (q (q (q (q (q (w 0x61c01b44898796 0x61e0eb88c4806f 0x1dd2462c0a912d1 0x3c4ec477589e6) (w 0x1d8e226876292d3 0x2a6a31dc4c70c75 0x4ec26949d9897e 0x271614989c489a7)) (q (w 0x28ba1cac0830729 0x12fc5724a2f844a 0xf2627583c89537 0x12ba519c2311465) (w 0x48438b44af94be 0x13062608bd48243 0x1b9a25fc4bf0d55 0x26e415d46ab9372))) (q (q (w 0xd6626283588577 0x1c52373c01312d1 0x131438544c7898e 0x104c0e189d2898b) (w 0x2d405781268827 0x10fc1a78b7c8e17 0x26d238ac3b70866 0x8f442347178ae2)) (q (w 0x1d8a42dc32d10b6 0x193e05c80ef0c9e 0x8946158541140d 0xbec5b382d30386) (w 0x73c6154969963e 0x1f0e17d87c3140e 0x2b963a7849f0e71 0x42c3e1837b13c1)))) (q (q (q (w 0x2c7c34f81d712d2 0x14fc24a82e88f87 0xd2402a81ab00a2 0x292c2e384710686) (w 0x5dc0c085e70bda 0xb4c2098a410456 0x44c17d898516ce 0x15da174c69f022e)) (q (w 0x4a462c854f1502 0x12ec1a283cb07a2 0x73c0e1860b1436 0x39c4f0827104da) (w 0xba408580ef01d6 0x75c34f87c3186a 0x4640898b1f05f6 0xba60e48a40839f))) (q (q (w 0x298449d83250d19 0x1f0e07580cb132a 0x23dc4c5840512f1 0xba41408969954a) (w 0xa541478297140e 0x26140898119039e 0x30f20e7cb1f05f6 0x30d451242e98f02)) (q (w 0x2c7c194811903ae 0x125c2e6860892f3 0x83461a89b29317 0x75c194897909a6) (w 0x83608c81cf163e 0x1d0c0fa851708f1 0x2d3a23cc821104e 0x23dc2ce89530ace))))) (q (q (q (q (w 0x25a455284970922 0x83418481190226 0xeb44da420d963e 0x25a455284970926) (w 0x2a9402e898a8613 0x834147832312d2 0x4640898b1f0612 0x8dc134812e80bb)) (q (w 0x3b4074849712be 0x83609b8969154a 0x167451a857115b9 0x2a9447b80e9092e) (w 0x2c7c0eb820d12d2 0x42c08c8113039e 0x15b4628405d80ba 0x178c26b88b8841b))) (q (q (w 0x16a42a888f30bb2 0x1824305847911fa 0x236436f859d0ae2 0x1cbc39688f7092e) (w 0x4640e78b1f154a 0x9a602e832304ea 0xa3c13484d30419 0x17658f805d052a)) (q (w 0x124c24887c70e41 0xd0c2bb89690ec2 0x171c32584710c02 0x1b840bd817702b6) (w 0x44c09b8c01120a 0x5ee08b8119052e 0x5ec1a081190e2d 0x17414b81d7039e)))) (q (q (q (w 0x30d44b1405d963e 0x15b44da417b860e 0x4640bd805d039f 0x2dd202ecb1f03ae) (w 0x39c1398b0f0a92 0x27f4169810b01de 0x1d1a106c2fb045a 0xf6c08580b500a6)) (q (w 0x159c1388345079a 0x2c6c194860b02ee 0x24742ad4053826a 0xa3e390849284d3) (w 0x9b4587810b016a 0x14c16d82690426 0x23bc55286bb092e 0x1c3c09a81af1636))) (q (q (w 0x83408c81d70aee 0x46438b8b1f00ba 0xb6c5f1832880a7 0x1aec4b582690f02) (w 0x84c55288ef092e 0x83408c81d715ba 0x1c5c0298b1f00ba 0x7d433a40538232)) (q (w 0x16a42a885db0eb2 0x23644dd86090c16 0x2a943978731092e 0x46402982750646) (w 0x2c7c0eb817b163e 0x14e08c81cf0232 0x2ba40d7c53d0e1d 0x16f46178bef0a4e))))))) (q (q (q (q (q (q (w 0x45c029829701a6 0x6c2029cb1f00ba 0xda4504405d8386 0x281c30483d70cb6) (w 0x26140bd80b9081e 0xdbc2bb41cf85f6 0x3bc073899302c6 0x27f4169804d0a62)) (q (w 0xbec0e7822d1362 0x46422686e70172 0x29ac13441cf822e 0x1aec30482db0646) (w 0x103c552849711de 0x73c08c817b0172 0x8360eb8b1f00a6 0x166c49882db0c8d))) (q (q (w 0x315421388e30426 0x1c3c23c85771692 0x45c08c81130172 0x14c10681d7039e) (w 0xd341614269963e 0x2434498866f08e6 0x9b4138859b02ba 0x109c2b881d702f6)) (q (w 0x2942161c50b0846 0x27641a486550976 0x9cc486866f08e6 0xb0c19189310e36) (w 0x1aec31586b30dba 0x167431b84d10d8e 0x15c420684270846 0x44c05c82690a16)))) (q (q (q (w 0x75c0e781170232 0x73e58f8053041a 0x26141bd8a3113c1 0x273c50c420d85f6) (w 0x44c6288309052a 0x4640bd820d0ada 0x15ac26981d70172 0x9a658f8053039e)) (q (w 0x1e7c3ca85b90f31 0x109c33789d90f16 0x1acc2c48c4f081a 0xa562ce84d10d76) (w 0x22343a78a1f1125 0x109c3168c0a8587 0xda64968c0a8613 0x26ec4fb89d90585))) (q (q (w 0x1aec36082750d66 0x167423c84d1052a 0x9a41848369081a 0x73c2b6856b041a) (w 0x2c7c2f881d702f6 0x46408980530172 0x193c20941cf822e 0x9c413689e10456)) (q (w 0x21c32d420d8172 0xa5c136820d046e 0x5ee08c817b0172 0x9c40bd80d318ad) (w 0x75c08b81cf052e 0x14e02980b9163e 0x1312069c3390b3d 0x26ec378417b89ae))))) (q (q (q (q (w 0xaf45518964839f 0x11c1ae888c841b 0x13a431c426988a6 0x154c548851d1252) (w 0xa5e1158128852b 0x83615e820d138d 0x22c2161c575102d 0x14c01143098b72)) (q (w 0xdbe05c826c86d3 0x1c9a1bdc5750b39 0x109c246440f826e 0x4641bd88f689a7) (w 0x142e24f889286f7 0x131a1b4c37b06d1 0x29021bdc8e1128e 0x154c33a453d833e))) (q (q (w 0x1c3a2adc8bd116a 0x28fc36a45d98ade 0x20f22edc677129e 0x124a316c8410b56) (w 0x172c31bc3af01da 0x2a9424b811111ea 0x18b631688388c73 0x1dfc3bb85ab0ef5)) (q (w 0x836106862d0516 0x236448b8c3f0bb9 0x134436386bf0d06 0x8361b4820c8b57) (w 0x23ec5bf81e3082d 0x8b437f83a907b2 0x28bc47d45dd953a 0x18b611688e70e1e)))) (q (q (q (w 0x191e11686611361 0x192e2ed80eb0c59 0x20455087cb13a1 0x191c325800b0f8e) (w 0x8341b485dd0046 0x23dc20287448c97 0x30840c38479166e 0x20ca23cc6390046)) (q (w 0x18e6391881b1682 0x18e432ac8630611 0x18e647787110bae 0x19be1d983af0aed) (w 0x11e6325836908f1 0x19d62168ac30921 0x1cac137813702d1 0x20406f88f50a12))) (q (q (w 0x168c2d3870f0cea 0x11e42ed822f085a 0xda42c480230c72 0x2afa106c20d0c96) (w 0x205c43b876f05c6 0x2d140eb857512b6 0x83432588ef0cf2 0x454334420d86d2)) (q (w 0x215c46e426f841a 0x29c32344798f92 0x1426106826f0bba 0x20ea1d6c3ad17b9) (w 0x26ec28e85530ada 0x1604398828d105e 0x20d43d788391082 0x1bcc410451d9056)))))) (q (q (q (q (q (w 0x175c32a8b410bee 0x2eac55286ef0e22 0x2fc28e858911de 0x9bc011825506d2) (w 0x73a28ec20d0a12 0x1a54398855302e6 0x20e4420883b051a 0x73e41588350f5e)) (q (w 0xa3641085810585 0x15d4152884315a5 0xc742eb8075023e 0x10040fd81f71766) (w 0x2cdc33c87110c56 0x18445a28aa511ee 0xb8c2c4825511de 0x229c1844075851a))) (q (q (w 0x15bc0e7807510c6 0x162405f82550a3a 0xda4106850904de 0x2fe08a859c80eb) (w 0x20c425f81110b31 0x2e9a0e7c0970172 0x1804249420d8cc2 0x1c3c0288ab9161e)) (q (w 0x9be47382d305b2 0xa3616a83031459 0x20ba161c49f097d 0x20cc1e383af168a) (w 0xb0e418883d0586 0xb0c137c22d04dd 0x2e44a781110f12 0x1d1404b840b015e)))) (q (q (q (w 0x8c41c85170aba 0xb0c205810c8587 0xa340d18a2c8587 0x1d41b482c2851b) (w 0x157414587368587 0x16aa184c51711b6 0xc243bb88fd0516 0x9be005826e8613)) (q (w 0xb6c37985510c19 0x1ca437785a9092e 0x12fe4778907154a 0xa2c428450983e6) (w 0x1d401185090eee 0x8ac093451d8586 0x14722c0c2d505a6 0x16ae07580c5818a))) (q (q (w 0x39c06d89930f85 0x19da2edc0a70c8e 0x16ac2ed80f1097e 0xb0c0f98075018a) (w 0x1a42062c51d0046 0xb0e07580e701b6 0x16e20b6c16d063d 0x1d1441a882b039e)) (q (w 0x8c41c85170aba 0x20bc24b8620839f 0x73c41984c9154a 0x73e05c805f0be2) (w 0x142425fc9a91755 0xda40e783090222 0x29c062802300ea 0xc262c48a2a839f))))) (q (q (q (q (w 0xa2414384ed11fd 0x1bcc1fe88cb119a 0x1bbc49086d3122e 0x23bc3978bab0cf2) (w 0x73c08644c98a2e 0xda4509894e839f 0x16b448341cf839e 0x232c26484ed0b72)) (q (w 0x1bbc36984010de6 0x7cc477872f176a 0x142401144c98a2e 0x44447e88f68a13) (w 0x31403a8509097e 0x20ea0e7c023039e 0x20bc2b683eb1192 0x23dc2dc8b4507da))) (q (q (w 0x1b4c28b88351056 0x13c41c85f10e5e 0x127c06b87888a13 0x2f742d9883a81af) (w 0x20bc06b88331212 0x2a942dc8b45092e 0x22441a882b0be2 0x14244a7872d0dbe)) (q (w 0x35e41c88110046 0x10043458b51122d 0x19e416f82dd0932 0x2eac55288f70d6a) (w 0x32c446850991de 0x208444b88530f8a 0xda40e780d70992 0x31403a85f10046)))) (q (q (q (w 0x147407184be8a3b 0x3140e780d70992 0x1d42f8802306d2 0x214c3e2850881c7) (w 0x8c2648821112e 0x37c25f45098be2 0x132433b8509111a 0x73c06b80cb0be2)) (q (w 0x8c1b48075018a 0x7a44c9402381c6 0x15d4417407581d2 0x15d443740c5968a) (w 0x37e24f88e081af 0xa9439481c10de1 0xa1c21d868f1786 0x233434a89070512))) (q (q (w 0x1b4c37785171196 0x23bc38885d70e5e 0x23dc55283fd0802 0x2d1406b40c5818a) (w 0x8e0118369018a 0x1242062c5991065 0xc142c040d7896a 0x20cc4ed882e81c7)) (q (w 0xe6411c41cf9076 0x154c26b8ab30a6e 0x2dc42ad88b500ae 0x1bbc36f82db0f3e) (w 0x23bc3968bab11ae 0x22bc45e862d1172 0x155c5c0405783e6 0x22d426b85370872))))))))) (q (q (q (q (q (q (q (q (w 0x8b40c581ab1172 0xb4c16a823f0426 0x1b7c4ee82db122e 0x23bc3968bab0cf2) (w 0xa340b788a30f9e 0x22bc45280570be2 0x62c59c40578fe2 0xb6c48b82cf04ea)) (q (w 0x8ac4778bab0cf2 0x1fc40f980570d32 0x2cec088875880af 0x209c58882398f3e) (w 0x1fc41b4883f03e6 0x8c1b4883f00ae 0xa344fd8c4080af 0x21d447081e502ae))) (q (q (w 0x1ca435d81e70aea 0x229416a82db11de 0x69c0118369107e 0x284c34c42cf80ae) (w 0x2a92167c023059e 0x224c11c84b5893e 0x15d402b42398046 0x2bec32d805e80af)) (q (w 0x12fe24b84930732 0x2382264cc1f0639 0x8e402b8875097e 0x23bc48c86bb0d46) (w 0x8c16788af06d2 0x8bc21685a680af 0x12d406c879e859f 0x8c02b80ed1126)))) (q (q (q (w 0x1a640748238897f 0x8e02b8023097e 0x15e07380eb0d31 0x10d41a5843d06f1) (w 0x836115820c8473 0x302a1bcc49f0f31 0x43c3bf42398472 0x8bc3e385a6897f)) (q (w 0xa46148826c8a13 0x147647786791451 0x1604028800b078d 0x16022adca5f0502) (w 0xecc1e3455d96a6 0x4a413245818016 0x11d623a882e8b33 0x1d3a03ac0ed00e9))) (q (q (w 0x113403a45ab97b6 0x16b604389a080eb 0xb022d9c65b0ab5 0x1a04339831d1216) (w 0x176e05a810c8baf 0x300a1ecc3d913fd 0x269c5c645dd800a 0x183631282b48c03)) (q (w 0x1846078822b04c9 0xf1e00580f3078d 0x117a310c3ab0919 0x432316c339066a) (w 0xad231cc0b900ea 0x4a43a38273014e 0x192e099812f024a 0x2a9a32ac0890cb5))))) (q (q (q (q (w 0x1884402466181da 0x19a61d783c68c43 0x11e233aca530029 0x194416c44798aa6) (w 0x1ad6203810c8d67 0x299a076c0ed16c5 0x18b44df46d585e6 0x154c1b04717917e)) (q (w 0x4e415689b886c3 0x1b54443471b827e 0x169236ac7911102 0x301a2d2c43f0892) (w 0x1c8619d83390026 0x1fda03fc07f0121 0x4267409193ea 0x1c9e0888742899f))) (q (q (w 0x3012395c0010f61 0x167456d4761816e 0x17e426347b18002 0x2a3c31345f98aa6) (w 0x1794283859e8c4f 0x1f0e49e88e08a0f 0x125c3e5c00115b5 0x214624b87048fe3)) (q (w 0x21a2431c0011681 0xe74559488d87ee 0x24455e87f6914b 0x426648bf8002) (w 0x1a4e1a48692899b 0x1ec2464c1f30635 0x32c32d47b18232 0x23363b283209197)))) (q (q (q (w 0x21da394c0010e51 0x5343a048db972a 0x4543a148dd8ea6 0x23be49187cc91c7) (w 0x1ff43b78b5d04f1 0x2fd247ac001105e 0x36c57a48ff8aa6 0x241e0d38126920b)) (q (w 0x24fa484c49711c1 0x4397490b84fa 0x24360008a968e5f 0x1ec2317c0010c5d) (w 0x1bdc47847b1892e 0x1aea37bc2fb0a4a 0x5f436148f195fa 0x24862788c248d87))) (q (q (w 0x24a65db804d13f9 0x23ca1b4c00106d1 0x422748f38002 0x134600084d0889f) (w 0x120248ec0011239 0x423f44818002 0x11f6000847c88ff 0x1152229c00108a5)) (q (w 0x422844558002 0x120e000848288a3 0x263246bc00111ad 0x4551492d8002) (w 0x1a1e0008686928f 0x1cb24a9c0011579 0x448c472d8002 0x1cc600087309233)))))) (q (q (q (q (q (w 0x824afc0011599 0x447b40218002 0x74e00081d291ef 0x1cfa37ac0010de9) (w 0x45d1473f8002 0x23ae00088ea92c7 0xfea39ec0010e79 0x457743fb8002)) (q (w 0x1ae000806a92d3 0x17f242cc00110b1 0x459a45fd8002 0x262e0008bc492f3) (w 0x2c42311c0010c45 0x460e498d8002 0x26ce0008baa9343 0x16e24dac0011595))) (q (q (w 0x402945b98002 0x1a56000869480a7 0x9a22dac0010b69 0x403942698002) (w 0x22a600088a880e7 0x2b1215ec0010579 0x448849bf8002 0x8e00080229223)) (q (w 0x73a4e1c0011385 0x45a241cf8002 0xc2e000830a938f 0x12d24edc0011769) (w 0x428e44b58002 0x34e19d80d28003 0xba28ec6af08a5 0xa845ce40398072)))) (q (q (q (w 0x14f24f0c69f05f6 0x1c4c4f082a1130a 0x1fca29ec69f05f6 0xddc28949e18ae6) (w 0x2be21bbc52315ae 0x126c26749f58176 0x2ff40f243ef87de 0x14aa4fbc1a701e6)) (q (w 0x24f42684385870a 0x28260b881dc93f7 0x2b4c1528ac90991 0x143e38c0a8993) (w 0x286e2f081a09433 0x28960ca8b931181 0x22ea514c1750791 0xb6c2a885f70c16))) (q (q (w 0x28245714a2b892e 0xe243f382709413 0x11ac14e84630bda 0x1f9e0758bce8713) (w 0x23aa2ffcb090bfd 0x6544af4a2d880a 0x28c61798a86945f 0x254251ac1110f39)) (q (w 0x193a4a8c7450ada 0x11c419464f93fe 0x8ac04082d89497 0x1c4435484528103) (w 0xc5408384928d53 0x8b4387826f161e 0x5741bb426f976e 0xfac2b684888e23))))) (q (q (q (q (w 0x39c327827094a7 0x4d40b5464f816e 0x19120b5cbf717f2 0x120a4f3c9e71762) (w 0x25b42284a6b882a 0x2a8e1ae88ae952f 0x2e721dac3cb0769 0xc0c16a4aa5890a)) (q (w 0x1da404e87f6954f 0x2463b28090957b 0x10ba55fc56f0fe5 0x52217c5c70e32) (w 0x2dca00ac00f0026 0x3ac146471995fa 0x11fe20a847e851b 0x2d62561c41508a9))) (q (q (w 0x1cba562c005016a 0x2bf43774acb8e02 0x2b5e614882e959b 0x11522fec4a10bf9) (w 0x199c5924adb8d5e 0x2be60f9871895df 0x1ca221bc4370e59 0x19743984afb83e2)) (q (w 0x2c4624e84cc8cbb 0x23a217ec30105f9 0xc0c33e48e98496 0x2c7e2a88553110e) (w 0x9d458f8b550641 0x17942f487bd0a2a 0x4ec10545e59532 0x1ad40d84b35826e)))) (q (q (q (w 0x221c37e87bc8d6b 0x2c7e2a88553163e 0x6c259bca390e61 0xb440268b398ae6) (w 0x137c114813b05a6 0x23a2026cb1917ce 0x2c645f3804d0a0a 0x9dc2558bc8809b)) (q (w 0x7ec55686d50bf6 0x2bf439486830e3e 0xc0c3c88887164a 0x1ef417e8b1f036e) (w 0x174c2c487bb10f6 0xbdc418888105b6 0x26cc41842f7826a 0x12ae2a98b0c85fb))) (q (q (w 0xbec2f388870b52 0x148c17e82db054e 0x15ac44082f70f7a 0x1ffc16d85730fc6) (w 0x132217bc04d1632 0x1c14200855305e2 0x9d452a888709a2 0x1c6434186bb0e3e)) (q (w 0x22044d98b2515fa 0x1eec43d81f30ad6 0x2784291816f108e 0x15c4433416f9062) (w 0x824440874d07f6 0xca42b5888703ce 0x148c0b782a714aa 0x1014575416f85ee))))))) (q (q (q (q (q (q (w 0x1f8c5bd820990b2 0x221c5968b2285fb 0x15ac17b888105fa 0x160c36d851e85fb) (w 0xbbc4dd827b054a 0x21644d987310e32 0x2e2c5f742ef83e6 0x21f442483fb8c8a)) (q (w 0x2e2c15644c98b7a 0x19f41eb84c90bca 0xbbc44385bd1646 0x7cc2b58881163e) (w 0x2c643f182fd1062 0x1ffc42487bb10f6 0xbdc2e984f910fa 0x1340b787bd036e))) (q (q (w 0x824418404d8ae6 0x27820b7c881121a 0x2472177c83103e6 0xbf657e82f78d76) (w 0x1ffc0b78b1505dd 0x5be443804d110a 0x1bdc3a685a91459 0x1ffc08b811912fe)) (q (w 0x5bc02688851632 0x15cc4d087e282df 0x22143ff816f1062 0x1cf2026c56b009a) (w 0x24fc032416f83e6 0x1a430c849f0c66 0x46c01f879110f2 0x4340ee80db01de)))) (q (q (q (w 0x25c04d809911ca 0x9e413e81e10cf2 0xc5c42387bb0ee2 0x25cc48b406983e6) (w 0x221c36386450d06 0x220424b8859099e 0x24ec2b686690c6e 0x3bc08680a50182)) (q (w 0x184433897910f2 0x1e4408a874d080a 0x7cc034810f07ba 0x1f8c3ff814d062e) (w 0x199c10840699632 0x2c74443409992e2 0x161424b84a90aa2 0x26436386fb099e))) (q (q (w 0x4643a681f5080a 0x44c0868791012e 0x127c576409981de 0x2bac4788405099e) (w 0x1a4418809910f2 0x1f8c3ff814d1632 0x2665c5864480d3 0x11c204dc7df140d)) (q (w 0x179c5c48445070e 0x5dc0c0809b0d4a 0x79c61a8b9d1296 0x45c34f82fb0e9a) (w 0x21fc026887d0232 0x2d7a04dcb1900d2 0x1dc408a874d0ae2 0x26c41887e302de))))) (q (q (q (q (w 0x1a6034887f0ffe 0x7cc518873d0445 0x1274470409b8fc6 0x26c58a883082df) (w 0x1a44438b250d06 0x22c11a40698ffe 0x77620284ce8137 0x1a413a8af90fc5)) (q (w 0x2c643f88b1c83c3 0x4643a684050fbe 0x1f8c0f0883116f6 0x846577825883c3) (w 0x88e3f18b7b0c45 0x220c0348275128d 0x784443887f009a 0x7660ec87e285df))) (q (q (w 0x29040d282091101 0xbbc44282a70542 0x21fc02681d9154a 0x1f8c43e87ff029a) (w 0x2c640f0888700d2 0x8420ecc223009b 0x9d43ff82d10426 0x62c0268b1900d2)) (q (w 0x136034832303b2 0x9d40268af91061 0x1342026c7e300d2 0x76635d806987ee) (w 0x1320f0c9c710cd 0x163c241404d978e 0x2ac2104c39d13be 0x27b4520421185f6)))) (q (q (q (w 0x67c29282490832 0x4ec2e485248447 0xbbe0fe838e854f 0x23ca191c6a31231) (w 0x45c15943878506 0x10661ce865c871f 0x282a222cbe905a5 0x132616985a70b5a)) (q (w 0x10fc24380890861 0x73e4d581ce890f 0x1cd21dec3bd0741 0xfc434743238646) (w 0x109c11a43f187ea 0x252439643f58852 0x147e4de893089bf 0x1ca22f2c4a90f95))) (q (q (w 0x147448c461983fa 0x17fe17185fe8a3b 0x8a319cc350651 0x1294139465d8ae6) (w 0x1a9659b853a894b 0x1b1e413827f1021 0x1b563f381ab16d9 0x257a36dc71d0921)) (q (w 0xa0c3ac46fb843a 0x14d442b471d8e6e 0x16da29ac32f0666 0xb8c2ff85fb0876) (w 0x2b622dbcafd0e3e 0x65431147359446 0xeda3b8c8251166 0x3c600580f10fa2)))))) (q (q (q (q (q (w 0x2a1a3ddc11914b5 0xd406447358e6a 0x3260028662806b 0x1523dec3051895) (w 0x1f7e16a8b9d009e 0xcfa3f8c305160d 0xfdc343433f8356 0x1ffe22189308d0f)) (q (w 0xb42424c27d04b9 0x27cc24a487d8606 0x84c26248838926 0x21344ca8494898b) (w 0x19dc35c84d7098a 0x271c42285710ada 0xce4116868d012e 0x7a41158129066e))) (q (q (w 0x1a3616d89b2898b 0x17a22e7c5cf17dd 0x27a4219843d887a 0x1c1448d8450910b) (w 0x29c2459c72f12da 0x289c0f248f183e6 0xd7456142e585ca 0x1b40e381b091e7)) (q (w 0x246e5258830838f 0x2d42624947907a 0x224407f888e898b 0x1fac0bd87e481ff) (w 0x5ee3f787e30fda 0x1f7a3f1c1f111ad 0x2a1c1f582db00a2 0x1c1447b80c507da)))) (q (q (q (w 0x2bf433c800f0222 0xfac1f684d08fcb 0x1ca416d82d500a2 0x24f43f28187128e) (w 0x3ac397891912da 0x98c04b822500a6 0xc07d822d04ce 0x23da3f5c0b9098a)) (q (w 0x61c39447ed87da 0xb6c02987e5128e 0x1fb41f580510fbe 0x17b407c800f044a) (w 0x99c2ba817b0fd6 0x98c109822d012e 0x3e605c84c50006 0x3e40bdc6af1231))) (q (q (w 0x104c3c040f98ae2 0x13140758263044a 0x8ac17285768827 0x3c1338263044a) (w 0x131400184130e22 0xb9605c822d09ca 0x384209c5cb0e09 0xddc14687810346)) (q (w 0x139405c80030aee 0x89413384c501f2 0x1ef408d40e1845a 0x1e040c082050dae) (w 0x7942ae81cb8396 0x8b417280e1034e 0xc1338263044a 0x131407580a7001e))))) (q (q (q (q (w 0x11c42f540e181f2 0xd3427b835309e6 0x29c05c826301c2 0x165420a80fe81c3) (w 0x3fe134886881f3 0xcfa102c9b3105d 0x251a134c7f30d1a 0x9a613489190d5e)) (q (w 0x15bc13480530fe5 0x2e404b822d01c2 0x26e41724053898a 0x19a4075858104c6) (w 0x1314029822d0172 0x22142e78a0281c3 0x26e43378377051a 0x99c13182250456))) (q (q (w 0x160427280a70006 0x2e433483c701d6 0x8ae2628053045a 0x26e411581cb13ed) (w 0x14c2ad82c701c2 0x8b405c80a701d6 0x13140018263044a 0x386220843480a7)) (q (w 0x17a20e5c1f31081 0xa3a115c06701c2 0x1c62133c00301e6 0xa743d1426983ce) (w 0x89c148428f9372 0xb961c18a288523 0xd360bc89d51481 0x9c21bbc09d08a5)))) (q (q (q (w 0x14413743c79502 0x131654b872e84df 0x13ce2b88c4d0681 0x11922adc05304e1) (w 0xdb61b6842b0166 0x1606016802b1361 0x165604081c50729 0x7141a684f11305)) (q (w 0x92c0bc822d13a2 0x4ac19c8aa0869b 0x27f41ca85cf824e 0x16545558aa08bd7) (w 0x2060058081010a 0x9b4139834d176d 0x143c323434d845a 0x9cc1a685ad0dfe))) (q (q (w 0x20611680050102 0x1e3c2fe80ef10d1 0x306c180867b10ee 0x7cc16d84f10636) (w 0x152441789fd090a 0x143c3f9870f0ada 0x5e413a83690dfe 0x32c116827304da)) (q (w 0x3bc587431b869a 0xf642f08463090b 0x16041a680810606 0x168412684f7000e) (w 0x8b4139826d02f2 0x1216116848487b3 0x27d42f086290569 0x27f45428577090a)))))))) (q (q (q (q (q (q (q (w 0x2040b1800707b2 0x13dc1398179069a 0x8b413685a1049a 0x1216075812487b3) (w 0xd34040836907b2 0xc6c550833904e6 0x57c2424577845a 0xc6c55083390aee)) (q (w 0x2041168273069a 0x2d405c8c108637 0xc045bb80eb01de 0x8b41b4813b0606) (w 0x26b40b443018102 0x9440a980d30752 0x1f9c1374251826e 0x1fca137c9d1045a))) (q (q (w 0xda42b98571040a 0x9bc2e7420585b6 0x3bc608426f93a2 0x944102826f01d6) (w 0x8b41b480b50172 0x20618d83010102 0x20449480b50bd5 0x50c5b040818636)) (q (w 0x2e2c01a420584e6 0x12c43da4035853a 0x9be07786b284a3 0x176a180c13b0965) (w 0x171c5bc431b81de 0x156c13543a98696 0x99e133874684d7 0x9aa242c00b0c21)))) (q (q (q (w 0x432259c15b0536 0x24a42f5455b872a 0xea61a983a88aef 0x8322cac62d155d) (w 0x268c310420d800a 0x17f63168ad08bd7 0x16ca0cdc11f0335 0x169426445b381d6)) (q (w 0x169600586d48993 0x289201ac3430069 0x177c21741bd837a 0x88e0d48222885f) (w 0x8a1d4c3470751 0xa4c5d046118ba6 0x18a60598a188c43 0xe2201ac0ab0069))) (q (q (w 0x16f421740ad815a 0x10be291870e8713 0x168a334c5750fe5 0xbec1698a65090e) (w 0xc0c17f84f08cdf 0x24e07e809289e3 0x24da07ec4f10c11 0xf3430542b38566)) (q (w 0x1b561758c088d67 0x13dc27a88510c09 0xc1e183869a89eb 0xba617d898505d1) (w 0x23da34dc7510dc1 0x27ec33946d78b3a 0x1d5446a888e8ce7 0x24b2388cb8d116e))))) (q (q (q (q (w 0x1d0c40d81f1093a 0x7c633987111052 0x19ce47b89590e09 0x10dc4ee80f91349) (w 0x141e2df850681f3 0x1c463b3828b104d 0x1e8e21582310b4d 0x2c8c57481d10f01)) (q (w 0x1b1c3fa47b59336 0x20e4343883e8d8f 0x7445744687905e 0x9fc5c847df9646) (w 0x1dbc51f88748fcb 0x127443b47eb90de 0x1ff439e876e910b 0x1e1c179882891ab))) (q (q (w 0x22144344937934e 0x124c02d8494910b 0xfac1ab850080b7 0xfb448a814d0afe) (w 0x11463578450928f 0x20ba02fcb3f00bd 0x24c01a494b87ee 0x256658087288127)) (q (w 0xafc02181b90335 0x9d41b741b98582 0x191e4ff864686df 0x8bc215836d0f05) (w 0x202450e88b486db 0x16f454c47839076 0x1e3c170882e92e7 0x260e0ca887092ff)))) (q (q (q (w 0x20ca0e7c72b039d 0x24824d1c77304fa 0x7cc2c249a592e6 0xc9459e8436934f) (w 0x271c43a49ab882a 0x19260028648935b 0x23dc4b0849f0b55 0x27c10d45ab8e0a)) (q (w 0x5d40b884fe813f 0x2a3c125892082e3 0x5d6591864512e6 0xd1c55b8bd714f9) (w 0x135c410421b8846 0x1ab4404424b9046 0x25860ca89148d5b 0x28ea0bac7df02e9))) (q (q (w 0xbd44b349bd8a2e 0xbd617a8bde92cf 0xbd43c086c30e25 0xfea337c5bd0cde) (w 0xa7455a43fb8b7a 0x1e061fc88f68d87 0x15340778a1b072d 0x125c06282511662)) (q (w 0x1344382884107da 0x444537878900e6 0x2bf435d882d106e 0x94016802906d2) (w 0x145c41f89c50726 0x247c0ad85150052 0x20f439889010286 0x312014c3691076)))))) (q (q (q (q (q (w 0x444562810d01de 0xa43828369016a 0x253c2b685711072 0x2bdc517402986d2) (w 0x94605a82730426 0xe6429c857d09a1 0x6540a18a810c46 0x1aec4ad88111076)) (q (w 0x15b43988a3915fa 0x256c408825107be 0xf7c040856d1076 0x4443c4439786d2) (w 0x234c41980cf0a9b 0x2adc1098a2f0196 0xe5c20483e71226 0x15c44ad883b0e1e))) (q (q (w 0x204441688370ada 0xa41b483df0102 0x29c2014c369129e 0x50c12840cf830e) (w 0xda40ca81870c46 0x256c1b4883b1022 0x15b41b4894f07be 0x94418d894e84a3)) (q (w 0xc921cbc3690052 0x32c06d8409818a 0x20f441888330bb6 0xe5c1b483df0102) (w 0xda40148251129e 0x9461ef80808053 0xf040e086970741 0x89415a439789da)))) (q (q (q (w 0x9cc13880310306 0x71a018c369005e 0x2b044d9405d80ba 0x1e620e3c7f300ba) (w 0xf1a112c8b105e6 0x311a015c3eb0056 0xe360018349071a 0xe3429484b30a55)) (q (w 0x26dc43d43a18ada 0x13bc2748889113e 0xc6c2b883a08783 0x1e443f188868743) (w 0x235c3c943c78e9a 0x1c62294ca6b112a 0x140148369030e 0x14ae33482750006))) (q (q (w 0x181a07cc0f90e59 0x106c1e3818f175a 0x165c2ed80db0b52 0x5c416d823f0b26) (w 0x22044e189b309ae 0x1d3443f884710f2 0xc0028029002e 0x1cc451c89010fe6)) (q (w 0x15d439689dd0782 0xf7c040831b0ae2 0x122428f802a802f 0x36c4d982db0c12) (w 0x179c45e43c78bb6 0xfb42c289db0bea 0x14a411283990056 0x176c06d80cb1366))))) (q (q (q (q (w 0x5c07c85a9078e 0x2c043f9852b0742 0x1adc00180050052 0x15d457e86ef1232) (w 0xf7c040831b0ae2 0x5c48e8756802f 0xf7c0408919127a 0x5c1098afe802f)) (q (w 0x1c6200bc56d0a56 0x4443cf43a19602 0xa451f8893093e 0x1c1400b8003000a) (w 0x1a2c5ab43c78636 0x26cc379830b0802 0x1df43af876b0932 0x1c141e183c70ee6))) (q (q (w 0xc002802911ee 0x27741e08afd0dde 0xc2a1e3c31b0e5a 0xf1c45787770516) (w 0x1fcc00180050052 0x94600b811504a2 0x58c1b880b50061 0xc62ba801704a2)) (q (w 0x71c1dc8a530d65 0xc0c2e3891307d6 0x242b682bb0dc2 0x5c00180050052) (w 0x944ff831b15aa 0x12cc56e826b1402 0x2be43f940178062 0xc0028029004b)))) (q (q (q (w 0x5e2b8801704ea 0x15d400b828f0061 0xc6622895e802f 0xd5425e81050069) (w 0xb6c0f840358012 0xf541e9848d03aa 0x244c1aa820f07a2 0xda41f683e70716)) (q (w 0x6d44dc87f30012 0xc3a082c0030ada 0xda410781d5021e 0x45400b8003036a) (w 0xac2b683cf079a 0x50435585bf020a 0x1d4412484f31372 0x9b410981630dc2))) (q (q (w 0x5c361815b0156 0x15d400180050052 0xd424841c7853a 0x71c1aa83b90126) (w 0x1aac2df81050056 0x1d4412484f30282 0x9b44dc86e10426 0x1b0c0b1815b0ada)) (q (w 0xa400480ab053a 0x15d400b8003000a 0xd606e89368057 0xb0441181f306c1) (w 0xc4414409389be 0xc606580350126 0x13cc01888510921 0x1cec3a88249071a))))))) (q (q (q (q (q (q (w 0x1401485ed0bd2 0x15b43f980170006 0x15c42ba8add0426 0x124401a89b28063) (w 0xd9c2f383b90ea2 0xd6001838b0722 0x24e238873b0b5d 0x1c1424b83490069)) (q (w 0xe442f3824909e6 0xa456e80310126 0x1fcc00b8003000a 0xac2b8856d0aea) (w 0xac13a80248057 0x15d400180050052 0x56c14d8054804b 0x960018009004a))) (q (q (w 0x2be2015c0051205 0x1a6c136403184ea 0x15c405d8a7504e2 0x26e2012c025006b) (w 0x12c430540558062 0xaec5c285650606 0x27d405d85dd1402 0x12cc4ff826b15ba)) (q (w 0x942b88009002e 0x1fcc0eb803100aa 0xc4406240258aea 0xe941e680071032) (w 0x2fb4149829b0bc2 0x23dc38283ed006a 0x20dc4fa8b8508d2 0xc00280290012)))) (q (q (q (w 0x2fb201ac02506d2 0x177447b83a507da 0x15b4387803507b2 0x2e1405d85710aea) (w 0x241b4883713ea 0xc00280250052 0xd648e8744804b 0xd3202ac0bb14e9)) (q (w 0x2a845878089010a 0x15f42ff4093845a 0x2572055cb8f0f96 0x7f441d410588b6) (w 0x108c2fe41c78eaa 0x4320eac34b08ce 0x218c4a741f181b2 0x141c22f420f929a))) (q (q (w 0x16da128cb8506aa 0x2f0c2c5828f8e1a 0x154c06a853703a6 0x2c9431587311472) (w 0xa3a14ec2e30956 0x23442c1428f9786 0x14dc0e9829d0b16 0x1cc451c89bb01aa)) (q (w 0x12ac21d8b250c56 0x154c2ff83c305c6 0xaec1c18b168577 0x21642c1827b0786) (w 0x1a0c39889bb124a 0xb8c255843b164a 0x21d215dc5530bfe 0x1a8c29988c70ae2))))) (q (q (q (q (w 0x187400c8452861f 0x2acc23b8077083a 0x1464457830f0b2e 0x217c3e7868f0702) (w 0x28e448c86af1146 0x10ec39689dd0e62 0x154c2ff82e30956 0x66635388270332)) (q (w 0xcf41df84d70791 0x1cc451c857f0332 0x154c1478bc30bfe 0x1f3c0fb812d104e) (w 0x275a0ccc8a303f6 0x290c0cc86f507e2 0x2f0c14787f3043a 0x1f3c15d81f3053a))) (q (q (w 0x2c9431588a310be 0x17fc17184ab0876 0x66641388b50aa6 0x1a0c0cc82771721) (w 0x14da0ccc827164a 0x43214ec11f0246 0xc3e07382bb8106 0x8d412281190c65)) (q (w 0xc3e187836916d6 0x1d5a188c14d1159 0x24f40ee833d8232 0x84445d43619232) (w 0x84624f84a91122 0xd8410881130f39 0xf7c3dd4211861e 0x15b4439430f8fde)))) (q (q (q (w 0x1dc21b3c30f06c3 0x202c0fa85710622 0xc3c439836706d2 0x84619e87ef0422) (w 0x20f41458af90fdd 0x1822145c77b0422 0x9d40a188bb0f4a 0x1dc45c9880b05b6)) (q (w 0x20f439e831f0642 0x1fbc1088b250d06 0x288413342b7856e 0x21cc31180250316) (w 0x28ac1358ad90286 0x20f40f9849710ba 0x1fbc39889bb05b6 0x271c1b042678422))) (q (q (w 0x202c1338825056e 0x2be44d9873d04ea 0x20f43bd87ef03e6 0x125c14588b90422) (w 0x127c51a42678e0a 0x99e13388910e0a 0x23dc24c83f30d1d 0x246449e83ef0e0a)) (q (w 0x99c17e87568517 0xade087879c84cf 0xada187c11504cd 0x99c108883d05e6) (w 0xc3c57d875684cf 0xade108883d0fde 0x294445d426784ce 0x125c15b82db04ce)))))) (q (q (q (q (w 0x2bf43e586ef134e 0x20f41878757080a 0x157a108c7ef0422 0xfdc2f24267878a) (w 0xc3e2ba8872856f 0x2b242558241164d 0xfdc18743119786 0x196a108c8f70422)) (q (w 0x188a187c3690816 0x1cc4480891f0af6 0xd861b486f6867b 0x26021b3c4d71149) (w 0x8421b8c4990936 0x30341084383839a 0xe3650b85248717 0xbc2b3834906e9))) (q (q (w 0x16b4264812f163a 0x2a0c17482fb059a 0x2a8c524402f821a 0x18bc017809711d6) (w 0x7940d381190b3a 0x16a42de81790306 0x9d4026852505d2 0x15d417d856f0652)) (q (w 0xda42b986ff1506 0x2c8c2438166805f 0x121c2cd8a6486eb 0x274c1ba838e8723) (w 0xda437f802f033e 0xe3a017c2fb0652 0x1aa4476437586d2 0x215442285a906ba)))) (q (q (w 0x15cc2ba809d01a6 0x21841ba829f0eda 0xcec19c87fb02ce 0xda40268329005e) (w 0x138a017c2fb0be2 0x7fc17482f50b8a 0xbe17d802f0406 0x7fe17d856f0a49)) (q (w 0xba40ff81df082d 0x6a41c641ff8406 0x7fc194853d154a 0x6a601782fb06d2) (w 0xbc0d4819f0601 0x2f86d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139531660124495928),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(11,963884132261617799),(15,10847144907794660253719),(16,103375185313601849316196424),(17,136354878382214),(18,136903090692231),(20,7896138809285666750528),(21,8929061901823173116039),(23,1139528366422450351),(24,12415672367),(26,193526932570176),(27,128103306305670),(28,495235863741076723981301710983),(35,1540294300586926102),(37,9187573052623585460403),(38,14362787926),(41,1121499123834839191),(42,968389382498607239),(43,1116995522328051832),(45,8929210537655118545042),(46,70729835076710823032340616),(47,14362820694),(51,1089990971155439762),(52,2883663),(53,481918149437308975),(55,1117020816129319062),(57,23623344157),(58,986406528176316550),(63,954879131560116373),(64,133603213631566),(72,1116998272919207993),(73,8966135553199758074039),(76,626472924476817982466171535513),(77,1089987120515678387),(79,11437373171306787553299),(85,68725651284027),(86,1121522765482352793),(95,13825679441),(98,981890282352779328),(100,873796744336531594),(102,100615649837142),(103,111228259602857261540180015),(104,122407096840672632358789126),(105,16376553667),(106,11585118260682304167978),(107,1139531116342124698),(111,193520154042397),(112,1103514964244193426),(113,626456299680560257235109888134),(118,129207382007947),(120,8634062628076712738963),(122,532370438769445160685260710023),(123,12349530259),(124,599233709661055631262449590322),(125,1035947225669755014),(126,9335151504415446753448),(127,846820508149536170097108508694),(130,76171477315281166639186055),(144,2028404386284037923462673126735878),(146,873790146729820294),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,4929100957977402469016370397888576),(153,873797843311214726),(160,1026919682631073959),(169,103916131229862),(170,1914089222441812010),(176,9187577528183787217046),(178,819750800968704134),(179,1139547611231699154),(180,1035923583082487942),(181,5111642646223766930734879345967238),(182,2398346971951317467174),(183,193522435842127),(184,1612345298024603689),(186,1139547611231650008),(189,343),(194,15638143161),(195,105562780344367),(198,9335174031210079281335),(199,2170465435547780508135207559380998),(201,139102919409821),(204,74962034730071763123183671),(205,262473513392659557448776220682),(206,10994736881380184383498),(208,9039994569494434865302),(214,837765199746654346),(215,15906685155),(216,1053937981860438154),(217,1053944578930204810),(218,1053944579064422538),(220,52174349017582079009859655311515041832),(222,7383589410300383460056998363914283),(227,1053947875585507377),(229,1135012667535532079),(230,9335174031210683580598),(231,599233709218279772077454524442),(233,562985691509047338),(234,9187573049875075080398),(236,3375183),(237,569517103203583678677785837703),(238,23623073809),(240,14362984534),(244,100615448510550),(246,120410617757883),(248,10537320587),(252,8929066404873044705419),(258,91280651690958681792700458),(260,7343088965789655503642497999257626),(262,8486344547653704138899),(263,76169410843047363365789743),(264,1982578),(266,13577731485333833187375),(269,8966135551550423122054),(273,5132048861618779749337566893433003),(274,9298194926832661831741),(277,9187568539678109270162),(281,950361788171845811),(282,1089971177462849682),(283,1089973376486105234),(284,599232500292500697545736077446),(285,11437499272096421175334),(286,1540294300586926150),(293,8634112156672665083962),(296,5050921699992237396808295236829378),(304,56826413437437686773571754),(306,76473192009122789901680778),(307,2515288693821595278891962281033762),(308,11878801464),(309,1121499123901980838),(311,986406528444940463),(316,1441187618577834009),(320,120409141239978),(322,1441187618846318617),(325,1837523629656105026),(326,9335079424828693086347),(327,20771621605574722358410737808524582946),(328,1094475326912929942),(330,4237642543515028428393852107909265964690407458),(331,7158178974346951868550),(334,199018853261347),(337,1121529912375025817),(338,15089887040847405711394),(339,1139547610627408053),(341,1121530463137374361),(343,1116998273120780440),(345,74960522101592658541912216),(347,8389255197),(349,12013748371),(350,8121024568),(353,102814740168732),(359,1094498968963309715),(370,297137347494756763937762803746),(371,96722551936191447609761817),(372,9334921798841533825192),(374,120409074057386),(375,1657393389530259473),(379,3375121),(382,17),(384,9335142475223409205418),(387,1139544311153041589),(388,569508639874179046496250413171),(389,8120705080),(390,9335174031210683146397),(391,968376736503873600),(392,1012672735015357649503190843426),(393,15369625702),(397,120409074098311),(401,3948067152569081397327),(402,517964540790104090),(403,981902926401323098),(405,80273610948675),(414,34760639186070445586989094),(415,129205234262155),(416,599232499111769452597506064552),(422,1094477526070411414),(428,56826586155609843818239467277732888582),(432,76473708774692820130160792),(433,9187568539678377894089),(434,15705333967),(435,109412398879115155631464527),(436,1581239),(438,8966171580347039801491),(439,118209782366265),(440,14315123812294747291714),(443,1540278906014588953),(444,1035913683048046683),(445,481935743771074586),(449,9335174026812032729202),(450,1049465171444301974),(451,66528238559257),(452,5132066197918740406717715165331656),(453,1017933926738837618),(456,626471110018100837005806428315),(457,864790096045736000),(458,103366643605651),(459,2211005499581924213504224828604426),(464,95667175825464),(465,76473745663672971553325268),(468,1139547609620979900),(470,1058466873409659027),(474,995415378242396298),(475,8634062630277010899082),(476,1053962173263995018),(477,28790456400),(478,12175256457150223441930),(480,1666464917665529957),(484,297137347494716228791800496162),(494,12550611091),(498,3210102807980673679430),(500,968389380350853254),(506,8080642294215360282803),(509,5132066197314092988935067343012024),(515,963870386017198219),(516,539799891323669417044549828634),(517,864793943195304000),(519,8929061902373466005673),(521,16913219740),(524,486447589735653418),(527,130305953980587),(535,1121524965713928361),(536,981902380739747986),(537,1089988771796639890),(538,1089990970819895442),(539,63779392602162),(540,921139219441970303187357696050),(542,1121530461929758904),(546,8633923006042299809964),(551,188022327492678),(552,235851083300886),(553,188022327394326),(554,1540278906820018198),(570,8486466157489234174016),(572,70726772624412777812230184),(574,1558296054712647754),(575,12765664863547799822362),(576,1558296054712582170),(577,1558295504352788506),(578,76473192153242926384005267),(579,121510397894811),(594,842273747109200022),(595,14942425704639981224002),(597,68727262240828),(599,8412701696994047139994),(601,1121499123834757255),(602,745501),(603,9335079443521531822237),(607,138549002207256),(608,193520221216785),(609,753743),(610,5839142934),(611,12765628834750780792858),(613,995415378779332754),(614,2883676),(615,23623073872),(616,2883664),(617,1094495670428688586),(620,194620672491619),(621,194621209362531),(622,194621209395299),(624,2398324453402820681750),(626,16242262243),(632,1139535512979595432),(634,2072805),(644,8966153571994233585811),(645,1117012562409136157),(654,5839044630),(658,1139544861848338604),(659,626472924476808980763803721880),(662,136355079848104),(664,1139539362880913579),(666,199027308986435),(671,130307833036971),(678,105562847576092),(679,1090000867967975594),(685,103366643630227),(686,58639839069354977142194310),(691,130307833036972),(692,138554371711148),(699,8965964399369407094918),(704,1094484123408851079),(714,972895730300936330),(716,5132029044302060292531397067882630),(718,13825605713),(722,8929282580404407320715),(725,119860593131664),(726,133605830647955),(729,73148092607368896418242694),(730,68727262240860),(732,4575337528513956446274),(733,10884029392041627942946),(736,108202698242195238399959087),(741,138553096110173),(742,1117027414004367540),(743,73449143448125039587704966),(744,1135043461982617780),(747,129361814882671981649944602),(748,15436898479),(749,12282183815),(750,8929206034605582499975),(753,13355929156955920621615),(757,1053963273782313099),(761,1067450430144184464),(764,37783211989518006096617498),(768,777502512753720606170252984367),(774,74960485199096212155089048),(776,126456119214201),(777,14351864145614343323654),(778,2089335797133173826439968242941962),(779,14499438098204019736582),(780,4362567697),(781,14315123789751604543522),(782,14942159955973048975366),(783,15089733908562725388294),(784,9335174024060367970472),(785,26391433527334),(786,101716571013289),(787,1121530463070650568),(788,8486470661088258408595),(789,3547451),(790,14497276099),(794,3318031),(795,120960977592459),(796,120410953146502),(797,12322906976431257542726),(798,14647165183078376472610),(799,14794739135668052885538),(800,12064621030353373036610),(801,3187043),(802,1139547611231617208),(803,73450729886136926427529366),(804,8966153565948462940307),(805,74960559017599351705911430),(807,7932942225992777425031),(808,986406528444915883),(809,968374534997622918),(810,118211661455507),(811,968374537145409671),(812,8634112159971199967296),(813,14429905050),(814,136351724200070),(815,73146948904731627220058258),(816,120960977576075),(817,873796744336457862),(818,118210050842763),(819,3547447),(820,1695790),(821,968379483135492160),(822,968391031765778567),(823,42041886288397654486520289972691763370),(824,120410953179271),(825,138552290803856),(826,7600716163088030679087),(827,1035908187906162790),(830,1139547611231781052),(833,3547457),(834,3187015),(835,9150621001736815902776),(836,3318091),(837,14942313105852063088706),(838,12684107823),(840,702641815480746012),(841,121510666248348),(842,8121016376),(844,1116972981198831736),(846,3383631),(847,1139516821147680944),(848,3481935),(850,58830449360938),(853,76171514204267911373553831),(854,8634112154473641828406),(855,3514711),(858,579420622632305915048553037976),(859,3514715),(860,1053922586415644778),(866,842274847292006575),(867,9150449853955188408377),(868,117660227076154),(871,8486326530506415587462),(872,1139513522210095274),(873,3449191),(874,14020088509751536082989),(875,1687696),(876,788223404620783751),(877,9150688562879261024410),(878,3383659),(879,3416427),(880,1121530463070388391),(881,136903694680169),(883,13087727702),(886,125903880405126),(888,1657391190574424112),(890,68726658236496),(892,3023201),(893,517946396431958042),(894,1139547610761617589),(895,1859759),(896,3449203),(897,1896078671618916402),(898,92),(899,73147133372170714242826386),(901,873798944500670602),(903,15705358563),(904,9150422813657874776121),(905,9335174003719671251113),(906,599233709255209296722970951818),(907,601708682971479263127449272524),(908,4362534960),(909,1121522214183026840),(910,9150269686871960772624),(912,133603750527158),(913,1024091),(914,75264044968212307621019794),(915,102265117949968),(916,4362567728),(917,347),(918,416),(919,420),(920,424),(921,517970588104056911),(922,486432194827878447),(926,35737819283481),(927,517972787932479526),(931,7158165463545855164550),(933,114857251076358489888112700),(944,968380584526274698),(945,118210050842758),(946,1116992773347090489),(954,1094502817254269082),(960,647185),(961,96723216208178772049739824),(966,1441187618846343197),(977,1094498968694907027),(980,819735405792378934),(982,837749804301860922),(984,14832746689),(985,481935743771099215),(986,626472924476817994562544238760),(988,927821796849270862),(990,139100771664029),(991,981864992377716826),(993,28790456399),(995,1035943925054292115),(997,753744),(998,8633918497494601515146),(1000,1053958323832209555),(1002,1135006073687965820),(1003,113261912137782),(1004,119311374590104),(1005,1121521114201645228),(1007,1139547611231649965),(1008,119861331779735),(1010,11806479223652350386231),(1011,129205167079563),(1012,1026942225639629000),(1013,74961887246206006582583343),(1014,209),(1016,139100771729565),(1017,1425454),(1023,76473561097148644541825180),(1026,8634067138824709456076),(1036,138553096405056),(1060,11437274089914821189654),(1064,221),(1068,68726658039856),(1069,1540364127829712963),(1073,68723839295535),(1086,1139513522008727722),(1089,9298145413631751454874),(1090,1135026966689980494),(1094,119860592590929),(1100,1035926881885814886),(1104,15369650290),(1108,1585405621930934416),(1113,120406858719254),(1119,74960485185570012660121622),(1120,13429788191944845393964),(1121,1139547610359202005),(1122,118207634554904),(1123,1504246261309063238),(1124,1441187618913452079),(1125,14429904923),(1126,11807033199947460124720),(1127,1089998115900416135),(1130,7600878297068635430960),(1132,3449209),(1133,9298086840439994327101),(1134,8486322008206566809616),(1135,1540278906819895321),(1136,23623073871),(1137,102264849514512),(1138,3383599),(1139,8966176068551893532811),(1140,136904768463029),(1143,601709588411321238805166506118),(1144,13577366647032892629039),(1145,103367400792108542871592982),(1146,62266764079616408204984367),(1147,80),(1148,121510733439126),(1149,9298276039463032750258),(1150,126453501706321),(1151,4612167954170353557551),(1152,3481959),(1154,118210050629767),(1155,7158178969948368552070),(1156,23624130639),(1157,3394556729670939041817),(1158,66524816007216),(1159,486432744583692336),(1160,6979977264),(1161,8412670175645416308881),(1162,11142297321521979711530),(1163,175926222979119),(1164,428),(1165,103371201321342812893478934),(1166,2883601),(1167,13208386729564038815782),(1168,76473745663674068514472104),(1169,8965991420966902775942),(1171,1135026962529230929),(1172,1094478076094898315),(1173,981886983818403975),(1174,50581897445424),(1175,139104596893867),(1176,9335151499467107565724),(1177,1121523864993988761),(1178,1139547611231568050),(1179,1135009371148263485),(1180,74960522106096258035064984),(1181,963850593868234838),(1182,3514721),(1183,414374600789917743),(1184,106115086557238),(1185,3449143),(1186,5132053817913626334644123978662043),(1187,7261850416460390495037289012781098),(1188,3416379),(1189,113262583226432),(1190,1134987379708313724),(1191,864771402066083904),(1192,1058451475212533807),(1193,30790016974870),(1194,3481903),(1195,9298280542513307254996),(1196,95667175825468),(1198,118761685926023),(1199,32438948806682),(1200,91277847448039477437923375),(1201,63779392733266),(1202,1135043460975263849),(1203,1094480824873951386),(1204,68726658187306),(1205,16980418780),(1206,3449175),(1207,1094495120404332698),(1208,3547439),(1209,1139547611231617193),(1210,1040432131183337622),(1211,9335079443522806939842),(1212,6107562013),(1213,3416445),(1214,1121496924475826326),(1215,7600923335263932358715),(1217,8634004010904221769771),(1218,16980418748),(1219,16309330098),(1220,1139516821147631770),(1221,517972787932512298),(1222,35738087718941),(1223,14698373270),(1224,10537320595),(1225,7932924192900087103622),(1226,102814740168794),(1227,12550586507),(1228,14430003350),(1229,1139547611231699122),(1230,43985767317574),(1231,1139547611231748312),(1232,66524816007215),(1233,8043645190834743615543),(1234,76473745663674070930456748),(1236,8486340029205837258813),(1237,56826413126651923451830359),(1238,16644685944),(1239,9298212941231439749181),(1240,1094477526070509718),(1241,4362567727),(1242,517946946456313882),(1245,3481969),(1246,108203325485547936780050479),(1247,1024029),(1248,7158165463547801387146),(1251,79),(1252,1117021365884239977),(1253,8486484158686758821927),(1254,9335169500120178032760),(1255,101167351947411),(1257,869297544030929050),(1260,1558295504352665629),(1261,66527366348848),(1264,1892398),(1265,8412557571359201657000),(1266,9150639008432972570679),(1267,5132066197314093011453614564507799),(1269,13651153631026661179442),(1270,1121502422705234089),(1271,1099011914909573335),(1272,139104060383445),(1276,1058466323049701515),(1279,1094477526137757831),(1280,68915671629080378624761991),(1281,120960977617083),(1282,2028448958775171461897076169121826),(1283,9335169527061367193780),(1284,411078048925822023393198867443441444667426),(1286,1693419988129865753),(1287,14429667475),(1288,1261591),(1289,12282183827),(1290,13208332681418425950255),(1295,1657391190238421009),(1303,481917599077490714),(1304,1441220604597755933),(1305,9003105611335123452051),(1307,139100838338653),(1308,3481963),(1309,108203104088588605979025455),(1310,846779546028318867),(1312,1026919682631098536),(1314,9150404801458388541468),(1315,927840490828922958),(1316,47834125090838),(1318,128658297176111),(1319,8486430115490425069607),(1321,995409880751325339),(1322,1139547611231748280),(1323,1139516821147631786),(1324,1139544861982597307),(1326,8633913996085943459883),(1327,14698438810),(1328,8043483057952845250653),(1329,1139544861915447469),(1330,1139544860908855483),(1331,1711436585058926652),(1332,8966144560948835467414),(1334,927847086018789423),(1336,1657393389530382384),(1337,8486186851289478258712),(1338,968389382498336903),(1339,3367548648892260790728930442054176270729756678),(1340,7084252354570109820987),(1341,118211594215559),(1343,9039899997201130422428),(1344,936862535503896711),(1345,1139544311555645621),(1346,8966176069101918019757),(1347,175926223011887),(1348,1116998273120706712),(1349,7084387452663326171179),(1350,10336018567),(1352,13356005718149585920047),(1353,1139539913039519898),(1354,133605831188693),(1357,193522435842065),(1358,138555110088899),(1359,120410617782426),(1363,1139513521673158810),(1364,68725584314442),(1368,120409141239986),(1369,1630371791766306890),(1372,1099011914909311159),(1373,202317388111945),(1374,7084369463005371957271),(1375,1925166),(1378,1089973376687325319),(1379,626472924476854024459007885506),(1381,371),(1382,369),(1383,2434178864865468816027776591470626),(1385,15053106169082238533698),(1387,9150512907648506642489),(1389,1932092074401251350),(1391,6863017558368784269427),(1392,1612355193965133894),(1393,411078048925814595148352666896638757109794),(1394,981870490338172944),(1395,8389353552),(1396,1139547611231781084),(1399,311),(1400,1121530461929537689),(1401,986403780672577675),(1402,14429667463),(1403,1228827),(1404,4362534959),(1406,413),(1409,2150183023526277184971203076702218),(1410,1139544861848600780),(1412,381),(1413,124806851911818),(1415,8966135553199758000274),(1416,23623344219),(1417,8388845585),(1421,133603012305043),(1422,1139540462862344379),(1424,2941275),(1425,1139547611231649980),(1426,432),(1427,4362567736),(1428,120960977551547),(1429,35738154885145),(1431,1657393389530579024),(1432,626472924144776597936163848386),(1433,626472924218563573681246240962),(1434,105565264421038),(1436,1053969317941829770),(1441,1711436585663029340),(1443,8929206035155875692742),(1444,1139544311555875029),(1445,972895730301067417),(1446,1139544311555596466),(1452,8929061901822569136274),(1453,108211921663782136115421222),(1456,1360122824748253222),(1458,4125806661722910743014263376384913609589063714),(1459,1139516821147566234),(1460,9335174031210683621558),(1463,8929066404872709161106),(1467,76169411027718040785748122),(1471,1094477526137757862),(1473,963883579619328047),(1474,9187505488733838868674),(1475,1040450275608289415),(1476,1089998668676251814),(1477,9187505488733100589209),(1478,11585037196439035723823),(1479,68723839295536),(1480,1441220604597854264),(1481,1441220604597854256),(1483,616564265785070719723181252782),(1484,1139539913106481325),(1485,1139547609687875765),(1486,8929070911221921120426),(1487,626472924476817976968210743453),(1490,515043509127709528072547041414),(1492,968376736504135827),(1495,130306826453197),(1500,1657393389530579023),(1501,1121529911972421813),(1502,1121530463204868153),(1503,1121523865061097589),(1504,14020088505352482938909),(1505,15089887047994768236578),(1509,1121529913046393045),(1510,1094478076094660755),(1512,108202661326189092844003375),(1513,102816485294234),(1515,133605831155925),(1516,981904030141407378),(1520,842273196279382070),(1522,1035937327380496551),(1525,103366643761299),(1527,9187577548526832779416),(1528,9150404794861318774800),(1529,1103514961828012178),(1530,486439342593024047),(1533,1135026962529230864),(1534,6899906535768877908119),(1535,927827294809350172),(1538,873796744135131270),(1541,8486470663288824971398),(1543,1094498968963571893),(1545,2535548816574497813508442351271970),(1546,1103507265045233832),(1547,73450582456316567458594962),(1548,138550679658550),(1549,9335147005211651268781),(1553,8634098644228005576842),(1555,1135020365459718191),(1558,1139540462795194525),(1560,9150639005135377129515),(1561,1139544861848379573),(1563,927820693310414895),(1564,76473745668169972097417368),(1565,76473745533047689356681368),(1569,1135020366264770638),(1570,9298212957725321977899),(1572,1135035762783133774),(1575,69521167673662056447795350),(1577,1139544861915488429),(1578,9150553451042148909206),(1580,8523269561548874596490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c00280130cc5 0x70c19481a31312 0x6a61b4830105f6 0xc040e487b11639) (w 0x1abc1bb41ff86d2 0x26ac48c87731002 0x12ec1e88a5306ae 0x6a408081ff01de)) (q (w 0x125c2d4804d0422 0xaa44978b1d0892 0xca409d81c9140e 0xbec1b483010386) (w 0x70c2de89388353 0x70e17d8369125e 0x2c7459185f31271 0x214409a82fb06d2))) (q (q (w 0x45c017869f040e 0x143c01c41ff8352 0x42c349812b0a1a 0x4d408c828101d6) (w 0x1c3c4e9810117d6 0x2c8c2de816718a6 0xb441c881ff0562 0x6a408b81c313a6)) (q (w 0xbec1b4813b026a 0x7342a1866e8073 0x16f433e852516d2 0xe417d898506d2) (w 0x112c03d808e8203 0x23e150825280f7 0x5f40c084430bdd 0x23c17489310e26)))) (q (q (q (w 0x44c1698ab100f6 0x7b43ff407b85f6 0x5f40c085450bde 0xba45ce809b0e26) (w 0x149452c811306d2 0x4642f9408f85f6 0x23c09b82450d3e 0x198a03dca5900f6)) (q (w 0xb3415d408f8016 0x76c093409b97e6 0x1a4c2b583450ada 0x1f9c073810b0976) (w 0x26c16984451562 0x2e74389817702fe 0x1ec2e4844905d2 0xbc17d83690226))) (q (q (w 0x111203dc1010072 0x2c7401780390a82 0xda403d8b9b173a 0x156a04dc2fb0202) (w 0x2e7404d8bf3059a 0x40403d8a651736 0xfaa03dc2fb06d2 0x15b42b383cd07a6)) (q (w 0x26e4288039163a 0x10140a6871d04b9 0x199c08c83691282 0x292422988fd0d62) (w 0xbc3f9809b06ae 0x4641b4804d00f6 0x1cdc50f87768137 0x287c3a041018efa))))) (q (q (q (q (w 0x40404e880d100e 0xbc3f9809b159a 0x4641b4804d00f6 0x133203dc1190dae) (w 0x1ad204dc91d15ca 0x5de07782810ad6 0x5dc08985710b55 0xda401c802f05f6)) (q (w 0xbe08b811900f6 0x305201cca1104bd 0x53401c407b89ee 0x5de2d382108073) (w 0xafa0bfc2fb0889 0x163c0bb41218242 0x30ca0c0c40d09aa 0x24d410841a98b8a))) (q (q (w 0x7364288ae88387 0x76e4f783f50db5 0x7fe1db808b05d9 0x1d2a101c6490421) (w 0x9dc0dc420791b6 0x293a0b9c173043a 0x1c120dcc8dd00c2 0x842129c387146e)) (q (w 0x162411b429f884e 0x89e1138210846f 0x842114c2290421 0x167c10842a18b42) (w 0xac62d182108553 0x84217ac5890b99 0x162427243019246 0x8d62c482348653)))) (q (q (q (w 0x84219dc5890869 0x170c10843758b7a 0xe36211821086ef 0x10ca1c7c4250421) (w 0x10b410843918b12 0xf0e2158210877f 0x8421e3c59b0421 0x16fc108422d845a)) (q (w 0x8c61188210879f 0x842117c22f0421 0x16244ab43d592de 0xf9e473821087b3) (w 0x8421f7cae90421 0x16245a343f19362 0xfd65a4821087e7 0x84220bcb1b0421))) (q (q (w 0x2f2c108441b952a 0x108e2c488ce883b 0xd8a212cbd70421 0x305c10843638b12) (w 0x10ae6078210884f 0x842216c58916b1 0x1624383418d831a 0x7e62c481f88867)) (q (w 0x1aaa21ac9450421 0x2f3410844438b12 0x112e4cd82108893 0x842229c8fb0421) (w 0x27bc10841318262 0x117e4ff821088b7 0x842233cab90421 0x19f4108447196fe)))))) (q (q (q (q (q (w 0x6862c481a088ef 0x842244cb4d0421 0x2954108448d953a 0x13265dd82108937) (w 0x84226fcac70421 0x1dd410844e3950a 0x13ce534821089cb 0x84227bca830421)) (q (w 0x16242a745079466 0x146659182108a1b 0x84228fc6450421 0x2c3c1084529973e) (w 0x14ce5b482108a57 0x216a1a0c5890681 0x149c108453d8b12 0x103e2c4840e8a4f))) (q (q (w 0x842284c5090421 0x16242ee42cf859e 0x8e62c482388a8b 0x8422a7c5890b65) (w 0x134c108455f8b5a 0x1596494821089a7 0x842186c30d0421 0x1c5c10845679836)) (q (w 0x15fe39082108afb 0x842025c04b0421 0x1624562458b91de 0x166e2c48b888b1f) (w 0x2e722cfc5890e29 0xe8c10845a18b12 0x59e0b382108747 0x842069c0d30421)))) (q (q (q (w 0x279c10845a3933e 0x26604c82108b4f 0x1692111c5890445 0x20410845a58b12) (w 0x8ae2c4822a8103 0x8422d6c5cf0421 0x15dc108434d869a 0x16be2c48b6e8aef)) (q (w 0x842033c58900cd 0x162407045b3930e 0x16062c0821081c3 0x84202dc58900b5) (w 0x16240e745b78fbe 0x16f64908210839f 0x8422dfc9a50421 0x1ed41084307860e))) (q (q (w 0x17164b982108b87 0x8421b6c36d0421 0x191c10845c98f46 0xfee1fd82108b9b) (w 0x8422e7c9670421 0x162407c425184a2 0xf062c483c081f3 0x842015c5890055)) (q (w 0x86c108417582ea 0x41608282108437 0x8420eac1d50421 0x6a410840938126) (w 0x7360e682108353 0x8420edc1db0421 0xa4410842a38546 0xa465f887448423))))) (q (q (q (q (w 0x13d41e3887d0281 0x78c37f84f7086a 0x5644828413071a 0x3bc0028a7b00ce) (w 0xc016859515ea 0x5062e587ca805b 0x18320acc5750dad 0x9c432b8245059a)) (q (w 0x9a613481e483c7 0x1c62a833b09ed 0x104c00289850a62 0xe340198188871b) (w 0x9a40ef819f0596 0x78c15780910d0e 0x15cc37f890500de 0x2bd4077856f0aea))) (q (q (w 0x56408c8115005a 0xe24230406f816e 0x17844ae41e38bbe 0x112c0f180e10312) (w 0xcc1b580050a4a 0xa9c070800708ca 0xb2c20985250896 0x1bfc00281df033e)) (q (w 0xce2ba85730ade 0x8041c288e9000d 0xcc0f282d10db2 0x15cc57a80ef120a) (w 0x1bc08c871b005a 0xce05b8159022a 0x1ec00386c50bcd 0x79436c8201070a)))) (q (q (q (w 0x2bd438d8033059a 0x46408a802d0ae6 0xce03780b702b2 0x79c10087190725) (w 0x9d414982cd03ca 0xcc13886570966 0xb40ac811900de 0x24c2016c0b715ea)) (q (w 0x11cc316403385ea 0xc0410d83750686 0x88c3878525022e 0x26242b9819f034e) (w 0xb45b382fb130a 0x241c16a406f8ade 0x76c209407b8892 0x1ec2b9870f08a6))) (q (q (w 0xda401685cf091a 0x386089806f0ade 0x194421981f903fd 0x104c0acc56f06d2) (w 0x384089806f0aea 0x6261c0863a81c3 0x167408981590281 0x280a0acc06f0232)) (q (w 0xa7c09483ab097a 0xb41378a5f07aa 0x75438785c90282 0x16740ac85730226) (w 0x1bc2b780e10232 0x12841bd406f8aea 0xd1c4f6803281c3 0x16840cf81271482))))))) (q (q (q (q (q (q (w 0xce17d86ed06d2 0x4cc0acc10b1331 0x32c070894d0066 0x3bc06d89950586) (w 0x15d43dc856f0d72 0x1bc073802d01d6 0x3860ac806e8067 0x25342d484a10bf1)) (q (w 0x241c0948a570542 0x15d43dc803301c2 0xb0c4ca812b0d72 0x1bc06580e701d6) (w 0x120a019c02d0ade 0x32c0bb840d0e56 0x1ae44ca87b9073a 0x4a409585750ade))) (q (q (w 0x1be07380eb005a 0x2e44628b2b17c1 0x3bc2ba840b0472 0x3ac01982db00de) (w 0xb442b9802d01ce 0xb407389070252 0x2cac462406f81d6 0x102c16882db07d2)) (q (w 0x194c5f0806f0672 0xcc01680e701d6 0x231413e895281c3 0x84c1f48133812e) (w 0x1bc19c8be101c2 0x39c019840b0ca6 0x822070c0eb005a 0x1cc44a986b71472)))) (q (q (q (w 0x25c462827d1232 0x62c166899902ee 0x1ee420580cb01c2 0x15d42b786b9132a) (w 0x2f8403783390256 0xb407380eb0ca6 0x15cc33b406f8066 0x16bc0c586a509ae)) (q (w 0x1ee412a806f073a 0x16ba070c02d0aea 0xb407087bf0ca2 0xeda070c25500de) (w 0x4cc4cc4159853e 0x49a099c2130252 0x4cc16c81770672 0xcc4a7806f01c2))) (q (q (w 0x1ae2070c02d0256 0x38601680e10ade 0x111c081824f0129 0x236230808d0186) (w 0x2560378a0f01c1 0x8c422483c30119 0x194c3d4408d8162 0xb404a8a0f0187)) (q (w 0x1aec01a409580de 0x3860f38afd0e52 0x97c3fb86190e81 0x7940a1872f1286) (w 0xcc0b5811101c2 0xb641098997012e 0x196c0d382d505b6 0xb6016806f012a))))) (q (q (q (q (w 0x169c0488b27117d 0x13d437f800d0c4a 0x2a404b800f0066 0xb641098bd303f2) (w 0xc0c32d899705b6 0x2540d382d5005a 0xfe43e5400d80de 0x1d9438c402d905e)) (q (w 0x1cc426b815480df 0x2e341218436812b 0x386592862b0432 0x247a081c9d90f3d) (w 0xb942c141338a2e 0x4dc31041558b0a 0x208451d87f483ab 0x100450241db9046))) (q (q (w 0x78e51d87f683bf 0x20ea0f2c7090871 0x26720f1c83903c6 0x271c40b41f987ee) (w 0x8064e387fc83ff 0x203a104c21d145d 0x12d4400421b937e 0x93e16d87288447)) (q (w 0x1cc2134c17b008d 0x2584457426f9202 0x9bc27f42af904e 0x40e08188928597) (w 0xba172c3bb0d01 0x7c12c40338066 0x24743a7401f84b6 0x11e357893d008e)))) (q (q (q (w 0xe2c2af808309e5 0x7e43fe4083884e 0xa7c2328a7506ae 0x96e05b84d30732) (w 0x13c12d80e90f51 0x214414f84d30922 0x104421d896281d3 0x8620a802084b7)) (q (w 0x8217ac2df16c9 0x126429e83c10c82 0x1c041fc840307fe 0x1cbc47b87050d5e) (w 0x105446f43479232 0xc721c0c9a306f7 0x2b6c48c431d84fe 0xe3608b84068713))) (q (q (w 0x268c12e43ab932e 0x21243bf43bb9002 0x29e442043c3901e 0x2c2453343e9926e) (w 0xffe2a9809487f3 0x2282201c275164d 0x104609f85b30466 0x4fc09c87290725)) (q (w 0x2ec0154427827a 0x2ee05d85448057 0x109e3f981f3084d 0x4f409f81390726) (w 0x21b221ac98505b6 0x125c21a85750986 0x2aec569443592d6 0x1f0427385530622)))))) (q (q (q (q (q (w 0x4e41c981fb109e 0x2272188c13d027e 0x2e4c3f983110ade 0x207c1c980ab10c6) (w 0x4f409c84350faa 0x2bf433c86ef027e 0x4fc09e81391132 0x1f5417184270ae6)) (q (w 0x4fc09c8393086a 0x23fa188c81f027a 0x77c47b4427893a 0x139c59387290482) (w 0x128c1c9884f0f82 0x4fc09e81390faa 0x2274255849712d6 0x125c4b587d50ade))) (q (q (w 0x90609f813d0272 0xe4c12089b30fe5 0x90609f813d0272 0x14402c807f0211) (w 0x4445018b29021e 0xd4409e813f0502 0x161202cc0e506a6 0x16203fc40503fa)) (q (w 0x222c3cb824105b6 0x25ac3ea849d0952 0x4fc09e8311092e 0x1f52072c7050272) (w 0x4f409c84f50e46 0xbe402c4241827e 0x1c1424b84a90f2e 0x1f5407282411116)))) (q (q (q (w 0x4fc09e813909ea 0x135c548866880b3 0x1cc451c84110626 0x16427a881f0faa) (w 0x4fc0728369027a 0x1a443640598272 0x16648c893d00b2 0x22744e3856d10d9)) (q (w 0x244c1f5405980b2 0x4e657c881081cb 0x8d2072c05901c9 0x16bc3e681b10276) (w 0xfa449b8810827b 0x9065fd84ce827f 0x135c397821d0e05 0xbe635c86770f5a))) (q (q (w 0x10c41a584410c4d 0x18da188c0850fc2 0x8c188831390a2 0xd4605c80b50ae2) (w 0xd4401480310e8d 0x21419c85750fe6 0x2fea1a8c0b9016a 0x13821a9c5cb0222)) (q (w 0x1ea433b87f3029a 0x19ac2b888c50aea 0x2dc1a88085012e 0xce411585a68727) (w 0x2102115c059010a 0x244554822b0786 0x25c12e83bb04ea 0xb9c3bb43bb881a))))) (q (q (q (q (w 0x203a173c3bb029a 0x2aa413a80910456 0xb9c3fb880115f2 0x19e43978943081a) (w 0xd44387866915fa 0x1be454d422b8ae2 0xec411542e794e2 0x8ae1cc8393075e)) (q (w 0x22ca1c9c8b30099 0x122c02683b1812e 0xd4411584070772 0xd3c1d284308777) (w 0xe942b683ba874b 0x1312115c0850456 0xd44026840d012e 0x1ea43e682f8874b))) (q (q (w 0x122c2b887610aea 0x103419c829f075e 0xbe605b8351010a 0x182c0ba8a0d1399) (w 0x2aa4397894d11b2 0xa841e583cd0b52 0x4bc09583b9064e 0xce43b088c50f52)) (q (w 0xe641a88085081a 0xc9e17c8459016e 0x402081c103104d 0x2252080c103141a) (w 0x172c23e888f0b6a 0xb642d4810102ea 0x246435b870f0542 0x2bf4377872f11b2)))) (q (q (q (w 0x5341bc847c8203 0x404109825f1396 0x1cbc4a189190d6e 0x1e1424f81dc8203) (w 0x404081c7411002 0x15d448c87f3127a 0x46408986930ae2 0x13c1d3805106aa)) (q (w 0x103419c8097064e 0x11741f9839906a2 0x8ac1d282f908b2 0x2c14209404f80b2) (w 0xd3c220843f0226 0xe9411582f9009e 0x2a41d2404f8ada 0xfb43e5404f809e))) (q (q (w 0x13c3f683ea8203 0x11741c4804c809f 0x103404b804f06ae 0x1014173404f86a2) (w 0x6e60dc86228457 0x25da173c05906a9 0x16400842f980b2 0x1e02c80068023)) (q (w 0x2e12193c0591665 0x164598435180b2 0xde602c8b8a86ab 0x1c921d2c059096d) (w 0x1643f443b980b2 0xf0e02c89e28777 0x137a1e5c0591401 0x16427943cd80b2)))))))) (q (q (q (q (q (q (q (w 0xfce02c852887d3 0x12ba208c0591481 0x1642be443180b2 0xa3602c828c886b) (w 0x244a04cc0590131 0x1642de443980b2 0x110602c85be887f 0xfea223c0590b85)) (q (w 0x16412843fb80b2 0x16602c808284a3 0x2c9c394843b159d 0x9aa041c4ab07f2) (w 0xa4e09d82930796 0xe9e1d783a70771 0x1a9207dc45701f5 0xccc19787f3032a))) (q (q (w 0x5cc5c943b99026 0x120a0b9c2e31722 0xf2e198832f15ee 0x534137c26f0a05) (w 0x2c0a1fcc333065a 0x7e4421443b8376 0xcb41fc88530ae2 0x7e21fcc7dd065e)) (q (w 0x210a0fcc32f065a 0x15d41fc44578ada 0x15e42b7853488bb 0x1a8451c84fd118e) (w 0xcb439787310da6 0x210c1fc8333065e 0x165a22ec85308ba 0x15cc22e44739596)))) (q (q (q (w 0x5ec22743f987f2 0xf920bdc331065a 0xcc4197832d07ee 0xfe43fc8081108e) (w 0x215c2ba83b887cb 0xf940fc88430ada 0xf9625683548773 0xf52227c1f908ad)) (q (w 0x15419583af00ea 0x7e4421844f06da 0xfe43fc83b9053e 0x1fe40fc8080875f) (w 0x232c241444f87f2 0x65429d86e50d6e 0xccc197845710ae 0x212c22788130662))) (q (q (w 0xfe43fc83b9075e 0x1e2c17085d688af 0xf2c0f880cb0d6e 0xda441580b90cb6) (w 0xebc425844f1026 0x7c61fc87f90772 0xcaa1e5c56f06d9 0x115c3ee83cb03e2)) (q (w 0x210c1fc87f9004a 0x2c8457041f18772 0x15c406588530906 0xccc197832d0cb6) (w 0x212c1fc87f90662 0x217c1dc8843075e 0x11ca0f8c1f903e2 0x84c0f883310666))))) (q (q (q (q (w 0xccc196826e83e3 0xda457c882a83f3 0x25d43ee83f90ff2 0x9d40a181f910a6) (w 0x2e40f8826d04e6 0xfe43fc817b108e 0xa4c259841082f7 0x7e625e880483e3)) (q (w 0x1a137c88511e9 0x73c41842738966 0x2dc058894c8657 0x13444938704865b) (w 0x126a197cafd0d76 0x2642198c527085e 0x127c4464333815e 0x2be21d7c70511ee))) (q (q (w 0xfdc4ed43b995ae 0xf2e0f9880d100e 0xee41e589a11359 0x2bc0d04317862e) (w 0x9ce14982728343 0x1b42149c31102cd 0x1b3a188c0070786 0xc5c55f43cb83ae)) (q (w 0xdb62b6836c87f3 0x104622584890569 0x18720c7c17b031d 0x5ec30f442f82f6) (w 0x115e0bd868a889f 0x185a22ec17b0c25 0x5ec30a447382f6 0x120e0bd84a688fb)))) (q (q (q (w 0x342244c17b14ed 0x5ec2dc40d182f6 0x77e0bd81de891b 0x304a145c17b0515) (w 0x5ec090449982f6 0x5ee0bd83708243 0x11221b8c1110b39 0xda4219444981ce)) (q (w 0x12862a785648867 0x3d21d5c3690755 0xda409840f5801a 0x129e1b4864a8263) (w 0x28ba159c3690565 0x13c08642218442 0x12b60ee87408957 0x20ec41187e51169))) (q (q (w 0x1242257c8b71012 0x172402c4491853e 0x117c2bb826c80b3 0x1634228445f845a) (w 0x2741c389531232 0x13ec2c142838506 0xe1e57e86230dde 0x80a228c1dd0eb5)) (q (w 0xb02101c0af06da 0xe1215fc2bf0086 0x20ea160c5a30b8a 0x154c20c436d9516) (w 0x15cc2b581b4870b 0x4441a38748836b 0x15c442243478f7e 0x13e41a38a610f66)))))) (q (q (q (q (q (w 0x1efc20a82550186 0x1b9c19b833903da 0x6d42d681a50d72 0x7b44264347824e) (w 0x15cc2b581b0882b 0x4ec59c4347868e 0x14b428944b38ad6 0x15cc0d8813502ca)) (q (w 0xcd41a1812b0ad6 0x12020b2c347024e 0x714065860b092e 0x6c43e686b7073a) (w 0x15c42b989190f72 0x8d42b586b90a7e 0x4ac3df816502ce 0xd1c09383450672))) (q (q (w 0xce40f684b3036a 0x5960da8127066e 0x26521a1c09704bd 0x154c3dc813d0832) (w 0x1efa09ec94d0d72 0x5dc16683b70832 0x1ee435c8553027a 0x25342b8856b0ae6)) (q (w 0x62c0da834702ca 0x4f609383390256 0xe639789430071 0x15d435c83850f71) (w 0x1efc01c87f30ade 0x2144305416594be 0xd142b7853f036b 0xb340b28865058e)))) (q (q (q (w 0x16b43d481770426 0xce40c5813d0cee 0x1fca0b2c1270256 0x84c16681650072) (w 0x4ac2d681770f52 0x4f433b81270672 0x7cc08c882c82cb 0x252163c56d0cea)) (q (w 0x188c16386b9067a 0xb1e33b87f3029a 0xb1a166c3ff0d71 0x49c0b2813d0316) (w 0x1b9c39987be858f 0xce42b687b903da 0x105219ec677066e 0xcf41664347873a))) (q (q (w 0x6d2166c677129a 0x1fec16681c9038a 0x49c09e8165058e 0x25c25241b58316) (w 0x7b437387bf11e6 0x15b43dc8b610286 0xda44a781b50362 0x1abc4aa82c70ff6)) (q (w 0x62c3f989190e62 0x59409383370672 0x1a920dac13d0cee 0x1ae43dc84d7068e) (w 0x5940da856f0aea 0x49c19b83390316 0x182a0b2c13d0cee 0xffc35d88651212))))) (q (q (q (q (w 0x4f433b818b15fa 0x14fc35c85750f72 0x6cc0e28127068a 0x19720dac1650ade) (w 0x84c0e9886502ce 0x5dc098833902ee 0x6cc09a81b50afe 0xce4095818b0ade)) (q (w 0x4c60b287ad024e 0x74c43281670045 0x5dc1b48213129e 0x1eb419c812b0afe) (w 0xb1e13a8916836b 0xb361b48adf129e 0x87437d80cb0071 0x2bf433c82cd0f52))) (q (q (w 0x4ec09a8169036a 0x1eb409887f3035a 0x19dc093818b02ca 0x125c0004039827a) (w 0x1d6438e82bc8003 0x93412282b08263 0x4f652f8760826b 0x114a0b2c4830259)) (q (w 0x11920d6c12b0252 0x26d2033c46300ce 0x66445e41b5827e 0x226044833a8333) (w 0x852122c46b02e9 0x4f417642158a2e 0x24cc4e3876e827b 0x15841f742b184ea)))) (q (q (q (w 0x10a40588460859b 0x46448e87548677 0x21c219ecafd0d76 0x7439f4345938e) (w 0x114352401b8036 0x67c3f940438086 0x168c29082f8808b 0x84c0c0419f82ea)) (q (w 0x6060a68bd104be 0x1ff44008733100d 0x60008704868f 0x5ea1c2c2df1411) (w 0x8f41bf80210d0a 0x246438288f70d5e 0x25b413480fe8043 0x3fe1a3872f013a))) (q (q (w 0x23da0bdc9c710dd 0x19e40b9423d8802 0x5ce396894915fa 0x1234406426990c6) (w 0x20a1a3c8071006 0xfdc191437f85c6 0x21d444988af116a 0x1c644f288088647)) (q (w 0x15841e6439d8d4a 0x7a1e6c46f06f2 0x113c366401f8b76 0xf84240441589ba) (w 0x1f9443b43e18f96 0x20bc40b88750ffa 0x209c363830a8833 0x13ac27685828617))))))) (q (q (q (q (q (q (w 0x10be217864c8853 0x7a227c90d104d 0xc7416f82dd03f6 0x14dc26a82a0803f) (w 0x64436a85590b52 0x114e08e8b60863b 0x662237c86310ed 0x268400f448184fe)) (q (w 0x201c10e890d04fe 0x2bf433c88970f8a 0x1d6a00fc72f1286 0x156429b44a58f02) (w 0x70413341918322 0xa2418c86f10b0e 0x2be4133c517050e 0x127c1f042879366))) (q (q (w 0xe2a1f0c9190d6e 0xc4c14f80550252 0x13b42fd42cf859e 0x7ec19044b389de) (w 0xc861fb881683f7 0x7ea122c8510489 0xd440ba41fb84f6 0x116413844b7859a)) (q (w 0x111c0b3829b02ae 0x11a45cb44c382ea 0xd2c2348434898b 0xa6c20744358692) (w 0x11a62ec8166881f 0x9d416d83f312fd 0x22da267caf91366 0x22c20b9c89b02e6)))) (q (q (q (w 0x145415844d383a6 0x1f1411d84ff04fa 0x1b4c4a1811d0246 0x2ebc302411d8e5e) (w 0x165c2d4840d160a 0x25a43e944d58b26 0x137608f81230f92 0x137e2688b111119)) (q (w 0x10da270c3cf15e1 0x25a440744e78b52 0x13ce356880914ba 0x63a091c1230829) (w 0x18c210bc21f042e 0x22c220ac06508e6 0x11ce0a688dd1536 0x13d63a184050d91))) (q (q (w 0x864070847b0589 0x882070cb250c56 0x384096847d01a2 0x25429d8557073e) (w 0x1b7c3d388030d5a 0x201c0a781470e5a 0x3860fa822a812b 0x86626689c71109)) (q (w 0x48c05081810711 0xd745e88063013e 0x2c94333852f029a 0x2382031c72f0da6) (w 0x48e48c893d0b96 0x2f02110cae71001 0x24743a142c58952 0x28ec2bd89608713))))) (q (q (q (q (w 0x135c2ba87f30bc6 0x1cbc3698b2512e2 0x23da1cfc72d0dbe 0x15c41cf847b91fa) (w 0x246449e8389067a 0xb121c4c1190ada 0x2c4c3c342c58aa6 0x1d6a1cfc8290e86)) (q (w 0x1b5a23ec405058a 0xe261c484f78232 0x4c227dc56d09ed 0x23f420287590a2e) (w 0x4c608b811911ee 0x13f608c85710dad 0x8cc0b341318262 0x13f438742338896))) (q (q (w 0x13ec1b481a90466 0x23da098c3890262 0x6a657e871f08fa 0x24f40d4891d0e71) (w 0x464089839f1232 0x4c627d833d0262 0x6a63bf837b1129 0x123a1bdc21d09a9)) (q (w 0x55c3f94389881a 0x57e0af87f282af 0x1fca0d8c1d70361 0x75c10541a7834e) (w 0x5a60eb81688417 0x1f421cfc6ff0fe5 0x75c3e3447d83ae 0xc260eb8308891f)))) (q (q (q (w 0x1fca132c1d704c9 0x18943f940f581ea 0x13ee32b87f289ab 0x1fca27ec9c10fe5) (w 0x28f43f9416182c2 0x141e0eb850689ff 0x1fca1a0c1d70681 0x75c284426184c2)) (q (w 0x8360eb820c8a13 0x1662289c55d0fe5 0x75c3e6452583ae 0x14a60eb858a8a4f) (w 0x18a2296c1d717c9 0x5ac3f9453183ae 0x11160eb844482d7 0x2cd2078c1d701e1))) (q (q (w 0x75c242453583ae 0x14de0eb8958890b 0xe8229ec1d70b99 0x75c02e43a183ae) (w 0x5fe0eb817e80bb 0x1fca29fc9070fe5 0x343f9407b80f6 0xce01987f2801b)) (q (w 0x1fca0ebc1d70989 0x130c3f9440f881e 0x11a623487f28987 0x1aa015c02b0fe5) (w 0xbae175831d0426 0x4c408c82fd0e81 0x271c417413186d2 0xfe2262c131063b)))))) (q (q (q (q (q (w 0xfe62b684c504aa 0x131215ec27f0579 0x271c43b454f8ada 0xc3415184408aaf) (w 0x12de42884b6861b 0xc341bc84b90599 0x47c0508488861b 0x53448a825f013e)) (q (w 0xd4446182e6813f 0xfc21d40a186c6 0xd8e3d58821122a 0xb7c04f87c516c9) (w 0x2be411f8363043a 0x19e40f989b303f6 0x2c94333897115fa 0x24c204fc72f0e02))) (q (q (w 0x2be416d827507e6 0x146221dc3751366 0x2be416d827507f6 0x13a42c943fb9366) (w 0x47431e448989de 0xf1446083630dd2 0x24442c184ed0382 0x1bbc2f882b10a2a)) (q (w 0x7cc592897115fa 0x1704435411d847e 0x13404f84eb112e 0x26cc0fd8af9023a) (w 0x17c42e9825504f2 0x1cbc3698afd0cf2 0x18c417411d898a 0x18e09888111072)))) (q (q (q (w 0xfec16d856108ed 0x12dc02680631366 0x9542b6811d0afe 0x18e1fc8abf0a5e) (w 0x6ec0ce8071085d 0x97401f8019023e 0x53448a823b04b2 0xb740a28b648033)) (q (w 0x1f1410e82df0476 0x7cc46480191042 0xfe0a682ca8033 0x26cc0fd827706c5) (w 0x2074408813903e6 0x25c457e86790262 0x14545df4071964a 0xd5c2068501086e))) (q (q (w 0x97c04b846308c2 0x1cbc3698b250cce 0x53408ec04d08d6 0x9d4458809f0efe) (w 0x95457c886304f2 0x122457e86790ba6 0x51610e872f0e02 0x153a0cec069105d)) (q (w 0x18c2b6855710c6 0x18e2978abf00e2 0x21044a58ae71065 0xb6016874480e3) (w 0x8ec16f81490549 0xa2c13e8b2b050a 0x2c943338afd0cf2 0x87439787010912))))) (q (q (q (q (w 0x2e3c39e877e8293 0x96601088328383 0x10c2031c56b00c5 0x454203428b81ba) (w 0xec408642b1821a 0xd8e0f985828597 0x26cc0fd827705e9 0xd2c1f242f595f2)) (q (w 0x59655d81648763 0xdea1f2c66903fd 0xdee428872f0e02 0xdec26b81d910dd) (w 0x19a4031834515fa 0xdc447b434587ca 0x1a443484b50f1e 0x19a41a28afd0d76))) (q (q (w 0x32c06e81b480d3 0x125c1c441b58262 0x2acc47085970732 0x2104417883b0cb2) (w 0x1cbc3808afd0d76 0x5921a2c72d0dbe 0x6442a980ab0b62 0x135c2c989c710ee)) (q (w 0x122439686df0dde 0x7ec3978701043a 0x13740bd8afd0cf2 0x6d4334834502e6) (w 0x18c0348131043a 0x52425f416587ca 0x22c443b88950246 0xbbc1a980aa8247)))) (q (q (q (w 0x2bf437784dd0246 0x594334807102e6 0xf9403180690262 0x48e13e877680d3) (w 0x20bc41983671075 0x7920a4c8391082 0x6c0c7863f043e 0x2a1c13b8b610376)) (q (w 0x4e40a685170a36 0x92c0ed88231022 0x4c43d5881d1042 0x25c457e867904aa) (w 0x1cbc38086d3164a 0x178a00dc06900c6 0x19640f189610af6 0x59612a88391076))) (q (q (w 0x27c0a682750239 0x95445580190ef2 0x12243338afd0cf2 0x6c0b28701043a) (w 0x1b4c39686df00d2 0x18c59289710e5e 0x9e445a85d30262 0x59457e86791342)) (q (w 0x1cb436f80690036 0x2c944b8872f0da6 0x8ea00cc13100c6 0x1ac0a689610632) (w 0x30b44e5409f843a 0x4b40a5855101a2 0x2be40fd8b6102aa 0x27c00f89a903e6))))))))) (q (q (q (q (q (q (q (q (w 0x114c16d82dd05be 0x640ca820900d6 0x6c10e848902ca 0x1bbc33c82550262) (w 0x2c94333897115fa 0x1b7c39787010da6 0x17c403480630e5a 0x4c40b288108033)) (q (w 0x1cbc3698b2512e2 0x1a4031872d0dbe 0xfb41f588168037 0x23c41ab839907c6) (w 0x208c4148a151566 0x2bf437788210496 0x1cb436f872f0da6 0x6400d806900c6))) (q (q (w 0x4c40a284ae803f 0x18c57e867904aa 0x7c00c801b00d2 0x65404f84d2823b) (w 0x6400f811d043a 0x25c433380690036 0x6e4f08019964a 0x7fa00fc11f08a5)) (q (w 0xbc40aa40698ae2 0x1a400c409f8aa6 0x642b8819c80d3 0x4760988afd0d76) (w 0x29120a2c1f30f05 0x7cc48b88cd021e 0x26cc1708afd0cf2 0x19e417a416584aa)))) (q (q (q (w 0x1c0410e848915fa 0x2c944b8801f0e5e 0x1dc273860682e7 0x52c01e855108ba) (w 0x245c5b0861b02aa 0x1bbc33c81f303f6 0x1cbc380848915fa 0x6545928971003e)) (q (w 0xb7c16e82db0412 0x35a035c21d00d6 0x5ca03bc3a90722 0x13e40b285d300d6) (w 0x6c00c811d0be2 0x1014067401980d2 0x9a445b406b8e8a 0x1cbc380821d0912))) (q (q (w 0x180408781c0819f 0x6540e981cb0c56 0x4740678131043a 0x18c59280690032) (w 0xc2c40840198036 0x91c153401b8262 0x954034c44b0466 0xe7c067c01900c6)) (q (w 0x47612a801b01af 0x20c382823d0931 0x20743d5801b0ba6 0x19e40fd81311022) (w 0x204400c825515fa 0x208c08e88290262 0x7cc227401b80c6 0x20e09888110036))))) (q (q (q (q (w 0x146427084b11261 0xb6c3b383f30132 0x2be44d9873d04ea 0x4c440881f3102a) (w 0x24241f7409986ea 0x1cd43408551127a 0x15445fa411d950e 0xb6c28c8477092e)) (q (w 0x264041411d823a 0x1c12041c01b0032 0x26cc200827b0932 0x2660f9885915f2) (w 0x20743d580831052 0x4c440880631046 0x145c15e401b8036 0x20e4246883e8107))) (q (q (w 0x17c40988165906a 0x272415e88b482e7 0x7f40418752831f 0x1e542464083921a) (w 0x1e3404181110f32 0x26b457e867904fe 0x6c2f881730cd2 0x17c40b240838032)) (q (w 0x63c0f982ae82cb 0x25c400c81651342 0x4c40418063164a 0xc720b2c9e10107) (w 0x4c404181738ae2 0x10c0688396831f 0x95c26d8a2f073a 0x55409686cd0296)))) (q (q (q (w 0xb7c15281d916c2 0x7ec4518c3104ee 0x268457c89b3028a 0x25c40c7801f03e6) (w 0x2bf459286790dde 0x64031825502ca 0x20c27c81310036 0x33a041c0d70087)) (q (w 0x33e031804306ca 0x133a06bc131063a 0x33c06b811d823a 0x9542bf801b0262) (w 0x10e04180430032 0x6645c889650579 0x18c57e86790902 0x2ee420c40838036))) (q (q (w 0x210441f86690a2e 0x1bbc25780831072 0x10c12a8afd0cf2 0x33e4f0813100c6) (w 0x85429c8399128d 0x20fc28b85530dea 0x1bbc04188391082 0x1cbc3698b2512e2)) (q (w 0x12bc0ca872d0dbe 0x10c0988afd0cf2 0x33c00d825500c6 0x20fc17582948107) (w 0x120457c40d79082 0x137404184f901ae 0x1bbc38f86df095e 0x33c57e872d0cf2)))))) (q (q (q (q (q (w 0x10c00d801904aa 0x672041c13100c6 0x4c457e86bb0cd2 0x4b42418704819f) (w 0x2aec06a81ef03d6 0x25a4377862b070e 0x1ebc41c8afd164a 0x10c4208553106a)) (q (w 0x20ec00d80cf032a 0xa2a06ac13100c6 0x1274241883306fa 0x1b2c3c483990e0a) (w 0x1b7c26d82c50a72 0x2bf439689690e3e 0x13e40ca8553106a 0x20ec00d801901aa))) (q (q (w 0x4c4021884100c6 0xd6c28040cf819e 0x11e42bd88ab02a2 0xdfc251819b0242) (w 0x137405581f7051e 0x1cbc3698b250c56 0x1c7c17184b3171e 0x19e45c8827b04ee)) (q (w 0x19a42ab40d595fa 0x95c5ad40d78086 0xafc2bd86cd1156 0x3541478bc306fe) (w 0x1b4c592862b09ba 0xb8c2598b8f0e5e 0x19e45c882770e3e 0x174c06780d715fa)))) (q (q (q (w 0x6400d80430106 0x22c2041c9e100c6 0x7cc43188b712c2 0x10c00d8b2512e2) (w 0x3560318083019e 0xf406883bd11ed 0x95c26d895f0a76 0x2d8434486430296)) (q (w 0x229c622812d0c36 0xb7416f827b116e 0x218c4b886df03b2 0x1cb426e89b315f2) (w 0x6c00c8afd164a 0x35427c80630086 0x22da00cc083019e 0x4543a2401b90c6))) (q (q (w 0x20a4391881a807b 0x1d1411588328087 0xd3c1d840639076 0x434088892a8107) (w 0x287c0118745016a 0x33e0988839107e 0xc22068c863050d 0x2e432d83cb010e)) (q (w 0x1044c5834681ab 0x4b431a82f700ca 0x53c0a382dd05be 0x218c0f9862315fa) (w 0x297440388091366 0x1fdc3fa87a71006 0x19a409883df0032 0x34445540418ada))))) (q (q (q (q (w 0x2bf4377889b1046 0x1965928971003e 0xdb2068c0230081 0x50c2c740d78262) (w 0x20ec41c883f0266 0x1cbc369856d0262 0x1fb454041218082 0x2ec02a858f0916)) (q (w 0x13d202ac0b5021a 0x4c409c8711022a 0x28bc1098204828b 0x5140a5c195028f) (w 0x25c42b6806500aa 0x4340658669164a 0x3440908041016a 0x30c40a388b480ab))) (q (q (w 0x32c0908055104e 0x25c406880b5021a 0x1042b68669164a 0x32c1098a2e80ab) (w 0x2e432d81218796 0x486090810c828b 0xd642aa839b0a71 0xd7c01d83131066)) (q (w 0x25c057851d129e 0x20440a2805f0242 0x20e441d88350f5e 0x2464357856d01ae) (w 0x19a4098872d0dbe 0xb3c06740d78082 0x35c00180050052 0x4c44168afd0dde)))) (q (q (q (w 0x1042b6870f0cd2 0x19445a402980aa 0xbdc471871080ab 0x25c40a58afd15f2) (w 0x32c05a8055164a 0xa406880b5021a 0xa6020856d0cd2 0xd8c48883c50379)) (q (w 0x1bac26c85930baa 0x2b8c15282b90d9a 0x19e437789710e02 0x1cbc16e82df0512) (w 0x26cc57c8afd164a 0xb741c2404183e6 0x2c944d98af912e2 0x15c4014405583e6))) (q (q (w 0x9d421e843a8053 0x10c57c837502ce 0x1c3c0148669102a 0x19621288c28087) (w 0xb0407d83a701c9 0x940b38065009e 0x27e11f809e819f 0x3465ec84cb02e9)) (q (w 0x35e11783bf0385 0x35c09581290541 0xdd406980250626 0x35c03283a281af) (w 0x247403c841480cb 0x65c00e85910b26 0x1b845b085030b52 0xf7c0ea8adf0286))))))) (q (q (q (q (q (q (w 0x2c944b88919127a 0xa439787010da6 0xbbc393401d8cd2 0x92c00e8829027e) (w 0x1ca4377856d1046 0x4e40f9827515fa 0x1eac3fa88111042 0x7633480190262)) (q (w 0x2541cc81931001 0x263431186a50f0a 0x13cc52e880903e6 0x6409887f70d5a) (w 0xc4c48d40798cd2 0x48404b80af129e 0x94098883b028a 0xa433489190d5e))) (q (q (w 0x6540d086b8812b 0x2b7c0a186e116c2 0x941898af904ea 0x2c944b8807903aa) (w 0x17a06bc0290cd2 0x16a415c80f901aa 0x2b7c0a186e116c2 0x9457c89b304ea)) (q (w 0x2c944b8807903aa 0x25406b80290cd2 0x35600e856d00f2 0xff444a814f06b1) (w 0x1abc4318b6100aa 0x24f42688b2512e2 0xec18983c11232 0x17c04b80af041e)))) (q (q (q (w 0x6c0ca81450242 0x2544b88701003e 0x640988b250e5e 0x15b403c80250cd2) (w 0x6e06a8029003a 0x1fd44318069101d 0x19a400c81310fee 0x15b4387801b0052)) (q (w 0x11ac06c811a803b 0x30c160810d019e 0x19428480d30172 0x19a400c813106ea) (w 0x1aa01dc029004a 0x20ec42082c50a9a 0x19633481311022 0x9402183130f59))) (q (q (w 0x2bf4377871f00ca 0x6c387803b0052 0xcba021c56d003a 0x10c10783130222) (w 0x1944d9813f004a 0xa457e86ef0e3e 0x1c3c00e803b0cd2 0x105c098801b0ada)) (q (w 0x1c7c0328af904ea 0xec3348afd0dde 0x6c2b6870f003a 0x760188c588037) (w 0x284a00dc5710035 0x14840eb4029810e 0x10e00d84c48077 0x19600d80190401))))) (q (q (q (q (w 0x140af80b50859 0x1a603289e10046 0x310a03cc221101d 0x167443b80ab0222) (w 0x25600d83f70642 0x302c31c86550471 0x19405c802b0036 0x5c4096402b93c2)) (q (w 0x96c0ef84570e32 0x4543b78705050a 0x2540ea8a47036e 0x23dc2ce840107fa) (w 0x1edc435886f09ae 0x103c021881710e2 0x2bf433c806513c2 0xac02f872f0da6))) (q (q (w 0x271c034801b157e 0x27ac09982668057 0x313c20689ad02f6 0x1cbc38086d31366) (w 0x1bbc214836f0426 0x25c400f81f315fa 0x9d41388143164a 0x19a034c0b915f2)) (q (w 0x1a421180750a22 0x9d4138865b139e 0x19405c801b15f2 0x4fa034c02b0086) (w 0x14b40ea806701ba 0x1d609b80b90262 0x7fc0ec80d912fd 0x21c11b807518b2)))) (q (q (q (w 0x9d4138826d0cb6 0x2bf40218af91366 0x2e400d802b0262 0x1a4032844d0dce) (w 0x6c4c1881680d3 0x23dc05f87ea80eb 0x10c00d802b010f 0x65402040ab938e)) (q (w 0x21d43db886b00aa 0x271c00d8019102e 0x10c01580ab09f2 0x44403b80468083) (w 0x56c092809701b2 0x8dc1a08adf04da 0x11bc4bf81d50666 0x4c448c8817108a))) (q (q (w 0xb6c57c82750036 0x11e02f802b1366 0x13e42b580751411 0x271c40b804705be) (w 0x25c411f8429003e 0x2c9457c89b30dde 0x10c0f9804115fa 0x6c015801900d2)) (q (w 0x6cc26a401f80ca 0x89c07a8a89056a 0x2bd455f84fb09fa 0x4c410180230006) (w 0xae4f0844d0dce 0x130a020c09511ed 0x10455f81d50e1e 0x194015804310a2)))))) (q (q (q (q (q (w 0x1e7a015c9e1003e 0x209c19182e101ba 0x11e00d8001164e 0x1aec09f80dd0431) (w 0x2afc57e8b27008e 0x2d427e810d04ea 0x8c00180050012 0x17c021801b0262)) (q (w 0x11e4f080650056 0x58414d88f9088d 0x2fbc223405f86ea 0x17c05382630662) (w 0x1c3c150808b01a2 0x2afc1ba81d508d2 0x17c020804280bf 0x7c0158065008e))) (q (q (w 0x271c043402b93c2 0x10600d802b0086 0x205c422811d08dd 0x271c00f801b0262) (w 0x7e01580410086 0x205c00c807500a9 0x15ac00d886b0f6e 0x7c02189c709f2)) (q (w 0x23cc3bb40198056 0x16a00dc76f0ee6 0x59a00fc495091e 0x17dc03f402b81a2) (w 0x71c3aa872903ba 0x20ec57e86ef0d76 0x10e11480188083 0x62023c2ff0031)))) (q (q (q (w 0x6ac00c4055834a 0x196180801880bf 0x62034c0f30031 0x3ac00c407581de) (w 0x1fe164801880ef 0x62043c0db0031 0xb4400c408b81ce 0x2ae16a8018812b)) (q (w 0x6205fc2d70031 0xc1400c40c385a6 0x34616c8018819f 0x62069c22d0031) (w 0x69c00c4045808a 0x35e17d801881ab 0x6206cc2310031 0xc0c00c40db8346))) (q (q (w 0x39e4ca801881bb 0x62075c3e70031 0x11f400c40ef87e2 0x3d65cc801881e7) (w 0x6207dcb9b0031 0x63400c411d97c2 0x49657980188243 0x62095c4330031)) (q (w 0x99400c412d96ce 0x4ce14080188263 0x6209cc40b0031 0x1bf400c413f87ba) (w 0x51e1e18018828b 0x620a5c9f90031 0x119c00c414f8ec6 0x556238801882a3))))) (q (q (q (q (w 0x620b0c4c90031 0x13fc00c416589c6 0x5ee52b801882e3 0x620c6c5070031) (w 0x83400c418f84c2 0x64e28980188323 0x620cac5250031 0x15c00c4197932e)) (q (w 0x38e071801880af 0x620ccc2c30031 0x2ddc00c419b86c2 0x6862938018833b) (w 0x620d1c5290031 0x168400c41a59752 0x6ae3f38018834f 0x620d9ca650031))) (q (q (w 0x2ca400c41b59406 0x6ee3278018836f 0x620dec28d0031 0x111400c41c18f7a) (w 0x3c607880188387 0x620e3c3950031 0xcfc00c41cb8b4a 0x75e0f6801883a7)) (q (w 0x62040c0810031 0xacc00c41d989e2 0x77e18d801883b7 0x620f2c26b0031) (w 0x156c00c405380a6 0x7b61a6801883d7 0x620fbc5770031 0x1fc400c41fb8b5e)))) (q (q (q (w 0x806558801883ff 0x62101c2e90031 0x160400c4209890a 0x3f607e8018841b) (w 0x62107c53d0031 0x24c00c42159312 0x5e00b80188127 0x62017c02f0031)) (q (w 0xc3c00c421d8cca 0x8862b38018843f 0x62113c2ed0031 0x263c00c42298942) (w 0x5fe0bf80188457 0x62116c53f0031 0x23400c407b80f6 0x360068018811b))) (q (q (w 0x62117c3ab0031 0xa5c00c40338066 0x7c60f880188463 0x62119c2730031) (w 0x19c400c423797fa 0x8ee55380188473 0x6211ec3110031 0x112400c423f88be)) (q (w 0x6609e8018848f 0x22dc3cd82b710e1 0x10ac08281ac827b 0x17aa02cc29f00b2) (w 0xa7c02c85d10836 0x8f202cc42b08b6 0x55c0f2410581ba 0x129443b41578536)))))))) (q (q (q (q (q (q (q (w 0x92e3088698835b 0x95640383ff101d 0x1e3a03cc7d700f1 0x22212dc3af138e) (w 0x8b2044c4611186 0x5c2130c04503e2 0xc92008c01101ba 0x2b5c0004171893e)) (q (w 0x132000c875105e 0x98e03a800d0596 0x19a447b83f70001 0x127c26340018066) (w 0x2bf435d82188067 0x633482630002 0x99600081df0045 0x1e42133c5db0045))) (q (q (w 0x220443c88670066 0x21a40b8878e8067 0x9a647b83f702e3 0x2afc48c86b70066) (w 0x92c05a815f01de 0x32c04380770116 0x994334800d04ce 0x8b40fd40018002)) (q (w 0x43404b801b0146 0x2464357804d01fe 0xce1318669001a 0x194117810f02d5) (w 0x34051822d0a56 0x364042817680cb 0x4341498065017a 0x34000803300f6)))) (q (q (q (w 0xce1318abf0e1e 0x86200dc0ff0035 0x43404b801b0056 0x1aec3578005151a) (w 0x1c3c57e89190066 0x1340008669157e 0x11fa019c263001a 0x21c06580e714c2)) (q (w 0x16aa032c08b00ee 0x37c3b9407b822a 0x1aec043807b0eba 0x29400d407b95fa) (w 0x1ec0b8401b812e 0x13407f80870196 0x93c0d3407b801a 0x125c57280fb03fa))) (q (q (w 0x1ea051c59d0f96 0x1ee13180330cd2 0x1c3c03d802b0825 0x98c0068001157e) (w 0xce019808b010e 0x1ee06a870b0455 0x89c02981970461 0x8c203dc1df00f6)) (q (w 0x98405580d1020a 0x55c0de81d50022 0x432008c0010066 0x3dc0f28261046e) (w 0x7c205ecb2704ea 0xb6c0558193008a 0x28e41b48149017a 0x1c3c04986690e62))))) (q (q (q (q (w 0x403d8abf001a 0x13f2008c0110066 0x79c0c7404581ee 0xcac593871905b6) (w 0xda40068abf0cd2 0x24a05ec2750196 0x11413080bd073e 0x3400880770116)) (q (w 0x6000803300f6 0x2aa006c2551011 0x1dba008c2db0316 0x2019c8db1656) (w 0x2af412f400193c2 0x11cc4e540458fee 0x1fdc4de883a80f7 0x85a05ec839107e))) (q (q (w 0x1cfc28d825f06be 0x20ec0f1814d07fe 0x35641c88351082 0x4ec0bf82491865) (w 0x3de0a6862281bf 0x1eba07dc18108a9 0x1432082c11f08a6 0x15a208fc3b300be)) (q (w 0x17c08f80ab03a2 0x7920a4c0ed00d2 0x14320abc29b02ba 0x15407a8563076a) (w 0x180c055415f8466 0x17c0768069023e 0x15602a823a80bf 0x3cc0d2851108c9)))) (q (q (q (w 0x1bbc04f40698166 0x27e57e8af91366 0x2ce0b183730b35 0xa9a04fc09f10e1) (w 0x1440684047808e 0xd8a076c3b7092a 0x110a079c4eb09da 0x9d40f28169026e)) (q (w 0x68208fc00115f2 0x5a600083130462 0x62c09381c70409 0x44d982db012a) (w 0x49c0fd40958462 0x8e41a8833b024f 0x6da0b5c075009a 0xbe40fd819500a2))) (q (q (w 0x403a80f10472 0x1ee41fb897882e3 0x4c20bbc0e70332 0x63e00081818cc6) (w 0x64e41780c511c1 0x8d406182db1366 0x246449e818f0016 0x63e2b580470002)) (q (w 0xca401d817115ea 0x5da0cbc56b0002 0x42c045806706e6 0xec0b8819700ee) (w 0x15ac1948001009a 0x167c11c819482e3 0x5de00080750412 0x1a4329837300cd)))))) (q (q (q (q (q (w 0x3344e78c58832f 0x1e4424f893f04ea 0x65c433883110f2 0x55c0de81e902ee) (w 0x3360b8856b0002 0x1d4549805f02d5 0x3340008a4d04b6 0x374531416b8222)) (q (w 0x6ec04482330bc2 0x2e432d814f0456 0x3340b58a4d03c2 0xb9a044c0010222) (w 0x20c17c81950cc2 0xec0c7800101e2 0x1342b580010652 0x1411a81308107))) (q (q (w 0x404180cd8006 0x662041c56b008e 0x19a0a7c0e712f2 0x22c0a78373016e) (w 0xf6c305406780ea 0x8d403e810906aa 0x20c0ff80cf074a 0x4026803b00ce)) (q (w 0x11c19480890b3a 0x61462c403b8ad6 0x1a432980b3170e 0xec0ab81bd1706) (w 0xee04480010ad6 0x96a033ca0f03f5 0x704033806980ea 0x61c02681b90316)))) (q (q (q (w 0x196c043811a80cf 0xec03381e1015a 0x65201dc0010112 0x602033c0010562) (w 0x33400080670016 0x113408880690002 0xb6c29b8a6c80d3 0x4c203ec2350186)) (q (w 0x403e800b0192 0x1d4043826880fb 0x20e034807d0196 0x4c4044c0530219) (w 0xb1c62c40ad8002 0x2b4065808b039e 0x6f42b5800102ee 0x2c94341808302ae))) (q (q (w 0x20e01d856b008e 0x11d455e894b1491 0x1f0c52740ad889a 0x5b424b80b38d02) (w 0xb6c0da818b063e 0x30140e38085044e 0x2b4086800103e6 0x20c01d8127022a)) (q (w 0x2cc0b640858396 0x6d424b81f3150e 0xd2c061839105b6 0x107c0a28327046a) (w 0x7ec02d80ad0316 0x2a4c0428005022a 0x20c01d844d0002 0x49c00d810c810b))))) (q (q (q (q (w 0x7aa00dc9190d5e 0x64c54380b385b6 0x2c9449e86830036 0x40e580851232) (w 0x6e08880830076 0x1a601d804700d1 0x272c07f83e10eb9 0x2c944b88b61149e)) (q (w 0x62c61d81a6810b 0x2be416d8275010a 0x1a0c08a80ad150e 0x6c0658075164a) (w 0x1134000811100d2 0x46a00dc0830076 0x198c09381ff027e 0x7ec0c581b880d3))) (q (q (w 0x72c0348005010b 0x11c03e40698002 0x6c0c3808300d2 0x28c06240698002) (w 0x21c0dc87cb0316 0x61c2ce806900ea 0x6e04180010036 0x7c118854b01a1)) (q (w 0x6aa00fc00100be 0x2540c9405f8112 0x2464592893d12e2 0x1a60008a4d003e) (w 0xec226805f0bb6 0x4041801b149a 0x57c032405f8222 0x1dc03a89190d6e)))) (q (q (q (w 0x1a6071806880cb 0xb6c06785370325 0x246449e806903a6 0x7e0008a4d003e) (w 0x17c00f80550465 0x20c00d8a4d00ca 0x6e000803b089a 0x72c00fca0f024d)) (q (w 0x253451886908077 0xdc105806c80ab 0x10841e883d90a46 0x494249888308b2) (w 0x1f2c1fb8032806f 0xdc03885cb00f2 0x7ec02880db0092 0x7c08681150016))) (q (q (w 0x2bd4088801b0002 0xadc420401f809a 0xaec0934033905e 0xac42b580010342) (w 0x6c201bc01f089a 0x6840fd82350276 0xac401b805f800a 0x400f844d0ad6)) (q (w 0xde33181a0803f 0x1bbc2c289c71891 0x6c2ce818715fa 0x7e2b5801f0002) (w 0x2b4032c0b31365 0x1a608a8a0f009a 0x2b44d989c711b5 0x45457a804d0222))))))) (q (q (q (q (w 0x40e58069024e 0x2034c01f0036 0x1a600f8069149a 0x1efc4a6816f0f71) (w 0x1e426f81a880fb 0x20e026893d0d5e 0x62c0fd808f01a1 0x1a40c3801f0372)) (q (w 0x61c04240898002 0x7c0348089000a 0x238446d401f8002 0x1c448c893d1366) (w 0x1d4034c0870b96 0x6c000801f010b 0x400e894e803f 0x50c5b08070803b))) (q (q (w 0x62c028815300b6 0x14c06880c3033a 0x10202dc111021a 0x1c4420806b0292) (w 0x51a038cafd0dde 0xb6c05580c301b6 0x16c0c38071063e 0x196c59289710d06)) (q (w 0x7c00d8157003a 0xcc3c4401d8002 0xccc1368275122e 0x72014c029015e) (w 0x2c9434180290bb6 0x7600f801b0002 0x1c2019c095129d 0x196c019805b023e)))) (q (w 0x2c94341802912e2 0x400d801f003a 0x6c042801f0bb6 0xeb4419401b8002) (w 0x77454d8041092e 0x246449e874500d6 0xecafd0dde 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1589294),(3,98967590600839),(6,76170960747876111647948842),(8,10335264811),(10,107212048482320),(11,117661637206151),(12,8080642271673492627594),(13,1121509569933607027),(14,62568995376889682708660271),(16,4243210559096877670478),(17,136354878382214),(18,136903090692231),(21,76473745587107379572523122),(22,927847086019018816),(23,16980295873),(24,12415672367),(26,193526932570176),(27,8633950009495437492271),(28,94018043199622),(29,71032324876109552725049459),(30,105563384446992),(31,468430992672481327),(33,12148170866),(34,767580859511576710444531204134),(35,139104932937909),(37,9187537010630480781426),(38,14362787926),(39,14161666199),(41,136901480046743),(42,792357793225320849991717625903),(43,136349844815992),(44,5111781309110205857634709642068082),(46,70729835063185730029289519),(47,70728875755928854975111215),(49,70730204092642245766283312),(50,84672260874287),(51,5132029050346947681050371894157446),(52,9298140911130964615215),(53,111228259602857261540048943),(55,1116992773347090480),(57,23623344157),(58,1794203),(59,1269899),(60,1135026966690709558),(61,7140032171786466048879597231398951),(62,106394770266998495251611782),(63,12685041819),(64,12281856078),(65,1062228724077236297220989583475),(67,1286299),(69,1269907),(70,118207835955314),(72,1116998272919207993),(73,1017933376915955826),(74,11142707219462855114817),(76,37782879916584636109938722),(77,193528677499024),(79,38884097362608422885964304792020181026),(80,5132066193384715113280602279264371),(93,8043748803868984664179),(94,7261716727097430374910370771370031),(95,103366039781530),(97,12617924762),(98,981890282352779328),(105,12282388594),(106,32704556093828235482006698954060852692935825022998),(107,16980123837),(108,12013690994),(110,16980091053),(111,1139539361538678831),(112,563008783400689681),(114,7822351843439679127697),(115,10402971738),(116,986406528108871734),(117,1058446528081911922),(118,8634062630277011095706),(119,100616455241842),(120,1053962723153567791),(121,202316918038575),(122,139103993299117),(123,463901001410535466),(124,70730646931578211273465906),(125,59489890163013391590610494728813535254),(126,1139544861378838696),(128,1712220),(129,12987489712676319395894),(130,166039141081123),(142,100065961099318),(144,1139547610090496114),(145,8486186877129209618487),(147,58639617559786961476042867),(148,873796743799586950),(149,869288196906827891),(150,139101174317210),(151,873791246241448070),(153,14698381482),(154,115461137539186),(156,105563519238208),(158,1135035762783518826),(159,1253523),(160,138553096110160),(165,129207314825355),(168,134155586691186),(170,101167352037490),(172,70730241089747271422132338),(176,136903292002418),(178,1058449278807416946),(179,1139547610090717298),(180,70730241053711879279689862),(185,15503720512),(186,1139547609688113266),(189,139101174382762),(191,9335106449724656681007),(192,76473192040634790737657903),(195,105562780344367),(196,100949254013981303954333769),(198,1099006961804787759),(200,1035928529676689455),(201,12987489725872874946624),(202,626468389196880210121209200687),(205,9335169528160744644760),(207,76473745609625927599800434),(208,1053940179675463727),(209,70729318477786623937232943),(211,846776797584769139),(213,15772041355),(214,138552290705532),(215,15906685155),(217,139104597278913),(218,14765744338),(219,14765744330),(222,139100503212171),(224,16979935389),(225,1053945678844493871),(229,1058445978326098035),(230,139104932954226),(233,15772123275),(235,14698561738),(236,139103456174248),(237,1116998822406758552),(238,23623073809),(245,12617728147),(246,100615649935474),(251,846777345394131058),(252,623992510040907897224212086940),(253,819748601005752435),(255,16980000925),(256,14698381490),(257,1139516820677820584),(259,940910600817528784348730998849),(262,109413688991858),(263,8486331036853211119663),(264,824258247879999602),(266,139101174382746),(269,138550679355421),(270,14429905035),(271,118209782005824),(272,1139539910623338610),(273,119858981683229),(274,9298194926832661831741),(275,14698299562),(276,986391684769210502),(277,1794198),(282,819754100241612915),(286,9334876754598251790471),(287,103366442541170),(288,12987642854854053462032),(290,1139547609352052850),(291,12617670770),(296,616563962963247941515067539570),(297,1139514067938369561),(300,539799889810977861153013219392),(301,14631420060),(311,623987673857924005401729810479),(316,1441187618577834009),(321,544998782669348889),(328,9150449851753615007760),(334,199018853261347),(335,120410953375858),(337,1121515066619011186),(340,134155586912370),(341,1121530463137374361),(344,963870386151366795),(358,9335174026811630264434),(370,21542699088),(371,116561924391106),(382,17),(387,1139531664957284466),(390,76473745627626578254176370),(393,14698537099),(395,9150621001736144822319),(398,13825998912),(402,517964540790104090),(406,1135025313731919996),(408,626472924144713527747822157938),(414,15705055338),(417,1396198901304148006),(436,1581239),(439,118209782366265),(442,139104933027954),(443,139104664330354),(444,1121515617918664857),(448,6937123884340047380452213776637977),(449,9335174026812032729202),(453,1017933926738837618),(454,963876435344416907),(455,120410819158130),(457,986405978353385494),(464,79169199734831),(471,14631419933),(476,74961001739456566415335471),(477,121510599155912),(483,134704335839346),(484,297137347494716228791800496162),(486,626472924181629552036997701746),(487,136905641074802),(490,986406529451376754),(500,986406526230118514),(503,1139547610761887858),(506,1139534964968824946),(513,12415672380),(515,963870386017198219),(516,539799891323669417044549828634),(520,626465971271593633750669525106),(521,16913219740),(526,1121520566459342962),(531,4612167953620597743663),(538,9187519000632232583282),(540,954878033860771985),(541,626472923554408715683728203823),(543,9335173996571838972018),(544,9335174016363585175666),(547,76473745587108476802629746),(549,1139547610090455154),(552,1585405616964206684),(557,1099002568590942322),(571,1139547610761625714),(573,15436218470),(579,121510397894811),(584,990912328974418034),(589,1139547610493157490),(595,9150458859502760444038),(597,14161666202),(598,1585367134056972342),(603,9335174026811294630002),(608,193520221216785),(613,995415378779332754),(614,2883676),(616,2883664),(626,1049459124130234482),(635,1687745),(645,1117012562409136157),(652,1139547609687883890),(655,1139547609419415666),(661,8338910223695174844530),(664,8486470661088258187311),(665,9335174026812368273522),(666,105565264420911),(667,79169199767599),(674,8043748803866770071667),(718,13825605713),(721,1139547610493419634),(730,68727262240860),(731,1139547609687761010),(738,1139547609419292786),(741,138553096110173),(749,12282183815),(785,26391433527334),(809,968374534997622918),(812,8634112159971199967296),(813,14429905050),(819,3547447),(821,968379483135492160),(822,968391031765778567),(825,138552290803856),(833,3547457),(838,12684107823),(842,8121016376),(846,3383631),(855,3514711),(873,3449191),(878,3383659),(881,136903694680169),(898,92),(901,873798944500670602),(903,15705358563),(908,4362534960),(919,420),(920,424),(980,819735405792378934),(984,14832746689),(991,981864992377716826),(997,753744),(1004,119311374590104),(1005,1121521114201645228),(1036,138553096405056),(1064,221),(1068,68726658039856),(1108,1585405621930934416),(1113,120406858719254),(1122,118207634554904),(1130,7600878297068635430960),(1138,3383599),(1147,80),(1157,3394556729670939041817),(1159,486432744583692336),(1163,175926222979119),(1164,428),(1165,103371201321342812893478934),(1174,50581897445424),(1175,139104596893867),(1176,9335151499467107565724),(1181,963850593868234838),(1182,3514721),(1183,414374600789917743),(1185,3449143),(1191,864771402066083904),(1192,1058451475212533807),(1194,3481903),(1206,3449175),(1208,3547439),(1213,3416445),(1214,1121496924475826326),(1225,7932924192900087103622),(1232,66524816007215),(1239,9298212941231439749181),(1241,4362567727),(1245,3481969),(1251,79),(1261,66527366348848),(1272,139104060383445),(1287,14429667475),(1288,1261591),(1290,13208332681418425950255),(1304,1441220604597755933),(1314,9150404801458388541468),(1318,128658297176111),(1321,995409880751325339),(1328,8043483057952845250653),(1331,1711436585058926652),(1334,927847086018789423),(1336,1657393389530382384),(1337,8486186851289478258712),(1343,9039899997201130422428),(1350,10336018567),(1357,193522435842065),(1359,120410617782426),(1374,7084369463005371957271),(1399,311),(1402,14429667463),(1404,4362534959),(1406,413),(1410,1139544861848600780),(1413,124806851911818),(1426,432),(1427,4362567736),(1431,1657393389530579024),(1441,1711436585663029340),(1445,972895730301067417),(1456,1360122824748253222),(1490,515043509127709528072547041414),(1502,1121530463204868153),(1527,9187577548526832779416),(1535,927827294809350172),(1538,873796744135131270),(1548,138550679658550),(1553,8634098644228005576842),(1555,1135020365459718191),(1563,927820693310414895),(1564,76473745668169972097417368),(1569,1135020366264770638),(1578,9150553451042148909206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577436 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x285200fc5710035 0xd5c41c87f70cb2 0xd3c08d80e51366 0x43400080a10152) (w 0x1cbc369801b0626 0x3140ee4029803e 0xa403385370e8a 0x24f40ff80c305b6)) (q (w 0xc4c0288919046a 0x15b40ca81fb008e 0x2062014c01b0002 0x1d72019c94f0626) (w 0x245c13e877f1462 0x61c03d86228083 0x2a400680410222 0x4340e583130316))) (q (q (w 0x24f4000812703f6 0x16e59286831232 0x19e01c8129017d 0x7c00d805b0065) (w 0x61c03140338052 0x253c0e583130562 0xac402a405b9082 0x1b8c01f40558222)) (q (w 0x26bc2e584d7095a 0x101c060810f044a 0x19c08681cb0626 0x14dc1d082db04ea) (w 0x2c9449e868300aa 0xa4019805b1232 0xa600f801b0002 0x2c000856d0301)))) (q (q (q (w 0x15b455e80d48017 0x21043fb801d022a 0x1cbc3698b250cce 0x283c026800b00ca) (w 0xa400f801b0002 0x97445983808017 0x24643578abd0ed2 0x763fb8b250cce)) (q (w 0x15b40d080470469 0x1fdc0a6801c8053 0x15b4006401d9072 0xe8407b8122801b) (w 0x340208111030e 0x1a0c0fd818b003a 0x2940268029164a 0xc002810d15ea))) (q (q (w 0x6c000801f0016 0x1dc5308704800b 0x2e03a808b010e 0x20ca006c0b70a89) (w 0x9c529401d8812 0x72421c860b00ba 0x30e40e181a70b8e 0x26cc57c82db04ea)) (q (w 0x3403b8001022a 0x15b4023823500ea 0x95c256401f8116 0x16a4311849701f2) (w 0x724497818b0c16 0xe8416d81c3034e 0x7400f81870a6e 0x15c411a8919127a))))) (q (q (q (q (w 0x21c065856d008e 0x2c006804d0116 0x6c00280750002 0x22541798792803f) (w 0x172c00e83251366 0x6c006804d003e 0x2c03a80870196 0x246a002c001000a)) (q (w 0x14c06182db1366 0x246408686af012e 0x94000856d02d2 0x7e00d80050cb6) (w 0x24ea013c56d02d1 0x39c5308653064a 0x1dc03a80870116 0x14012801f0196))) (q (q (w 0x271c1dc40058036 0x4002831d0037 0x962b880bc803f 0x940e5866b0219) (w 0x14000872f0da6 0x45401a4025803e 0x2464141893d0ed2 0x20fc012804d0fee)) (q (w 0x24457c4025800a 0x14000810d0152 0x1940934029804a 0x1302019c0010626) (w 0x291414889a10a16 0x61c08787190206 0x13408682b1080e 0x19a01ac919127a)))) (q (q (q (w 0x26cc16d803503d6 0x401280290066 0x246a00fc01f000a 0x2be448c86af1166) (w 0x25c052804d0122 0x400f810d15ea 0x6c0c9401f800a 0x4e200dc919127a)) (q (w 0x9602b811d1342 0x7600e800d0099 0x454014c4050521 0x23dc0f98af900de) (w 0x21c00d8025003a 0x400f80cb00ea 0x9c12c401b800a 0x20c427c831d138e))) (q (q (w 0x1410f88350046 0x8a404a401d8036 0x2c944d9897105b6 0x7e00d801d0002) (w 0x271c434802110cd 0x1bbc079802309f2 0x14000865b15fa 0x7600f801d0036)) (q (w 0x7400285710045 0x7600d85db0036 0x7403a808704b5 0x7c05d8016803f) (w 0x1dc03a808b094e 0x16002801b003a 0x41898c050341 0x6e1ae80fa802f)))))) (q (q (q (q (q (w 0x19ca00ec3690075 0x7e01781130232 0x86002801d000a 0xda406f82350429) (w 0x1443d881b6804b 0x141b4812b024e 0x246449e88a8804f 0x401280270232)) (q (w 0x502012c0050042 0x283c01240278b3a 0x4fc07880828067 0xcc0178919004a) (w 0x141b480010042 0x44c339402195ea 0x1408c8021005e 0x4641d78bfe8043))) (q (q (w 0x1d40438001000a 0x7400240218042 0x5c115401d95ea 0x24f404d401795ea) (w 0x46400e80171232 0x7600280210226 0x2a012c56d0041 0x8400e8075001a)) (q (w 0xda41c6810c8017 0x940008037001b 0x3402f80050016 0x141b48001004a) (w 0x1cc3c9401d8016 0x2bf419286bb112a 0x32c03a80870b96 0x2c017804d003a)))) (q (q (q (w 0xa42002c00506d2 0x61c1dc871900c2 0x150c24380be8017 0xab4303804302c2) (w 0x147c2e2817503b2 0x1dda00ec38306ea 0x250c000827d0036 0x111a00dc6d312da)) (q (w 0xcc45f7802181fa 0x84c1a1402586ea 0x1d41c583e90067 0x1f6c585820e806b) (w 0x411081210ad6 0xde00280d30356 0x1d4113870b03d9 0x6201dc00501a6))) (q (q (w 0xfa40a580b70072 0x6603a829f011a 0xcb43d4849d1215 0x2c405b87bf118a) (w 0xfc34681d2807f 0xfc034810c807f 0x6425b831d0002 0xc740f988d5000a)) (q (w 0x12c113403f8002 0x70425d8075092a 0x15243ec89f107de 0xe0c00e8547035e) (w 0x1d41c9401d8a66 0x10e01f822b012e 0x1afc341801b122d 0x403c84d1164a))))) (q (q (q (q (w 0x1a4508831d07ee 0x74021856b04de 0x4002803f009a 0xc742b583168037) (w 0x1b200dc01b0002 0x167424d818302fa 0xf6c1e9890f0a46 0x16dc58282db087e)) (q (w 0x73442885510c12 0x140f98375008e 0x2ef449f401d8002 0xb9c24b83bb079e) (w 0x10d424884e5153e 0x403a829f07aa 0x184120403f800a 0x1a042e5893d0222))) (q (q (w 0x10e1fb8917127e 0x1dca025c27d00f1 0x12c3bf8779084e 0x74000803f0086) (w 0x81a01fc31d0036 0x29c42ce81111886 0x19ec33f897b1376 0x1ff443b887104f2)) (q (w 0x6c00e803f0ede 0x76000831d03e6 0x1440fc81070265 0xf542488159153e) (w 0x293201fc075053e 0x7600d8001003a 0x402380310049 0x6c00e8005063a)))) (q (q (q (w 0x1edc04f8876803b 0x2932012c1f3138e 0x174c00e802509f2 0x6e00d8001063a) (w 0xc7400ecaf90001 0x55200dc01b0122 0x6f40ae80258806 0x14d45d24031800a)) (q (w 0xc541a483d1026e 0x5443878031097a 0xe3c083811b14fe 0x12416d80ed036e) (w 0xc07581c500a2 0x1d401d82270402 0x6c069831d0002 0x62c5b04003800a))) (q (q (w 0x56c33c823d11ca 0x264c07789170286 0x405c836f0a62 0x1411080d30356) (w 0x132c30740318ad6 0x76412681350a86 0x6440ad82b5047a 0x2c2c01180ef04da)) (q (w 0xdc2b580310126 0xc7400081ab0442 0xc002801b01a6 0x308c0bc84108047) (w 0x684077826d0116 0x34c000821d0172 0x762018c0050036 0x9d40aa823f02ba))))))) (q (q (q (q (q (q (w 0xc4049870f15f2 0x6c18e80010046 0x24fa011c003000a 0x9b404382750b96) (w 0x405c803183da 0xde002808101a6 0x20406980310001 0x6c0018023000a)) (q (w 0x143c0124031863a 0x2c2c16d81ab0e1e 0x24c01880b503ee 0x34c18e8023006e) (w 0xe00180050036 0x15b4001401b8ae2 0xac33689308047 0x8ac043813900fe))) (q (q (w 0x59c0c6804f021a 0x1400083750896 0x84c02240258e1e 0xc4c01a81a1009a) (w 0x2043fb800100ea 0xc6002800307be 0xc2012c0251031 0x20e4012814d15de)) (q (w 0x41ef80810fee 0xc00d80230e1e 0x107421d4025800a 0x634027822b0056) (w 0x1c3c000837502ce 0x29cc12f4031800a 0x16d4404403584fa 0x2be43338035101e)))) (q (q (q (w 0x6d42d48497164a 0x84c04b804f0552 0x1d418981a1021a 0x1c3c00083df0102) (w 0x8c0128031000a 0x188a01ac0030036 0x1ec0c385370022 0x20402080870222)) (q (w 0x1aec33c800507be 0x94018803515fa 0x6c00080230006 0x4460c88008023) (w 0xd400283df0102 0xc00d80250062 0x24434a40118046 0x1400183df0102))) (q (q (w 0x6c41c8011107e 0x44048801c8037 0x1400183df0102 0x214428c40038036) (w 0x94c4574011800a 0x76c0bf401b8eee 0x94200ec0030002 0x1421a829f153e)) (q (w 0x42c1e384648047 0x4b40bd812f06d6 0x15041bb820305ce 0x6cc18380f50ac2) (w 0x2144123860b03a6 0x96002800301ae 0x942b68119004d 0xc00281130032))))) (q (q (q (q (w 0x9600f80028033 0x4200cc0190ada 0x1d4011401181ae 0xf240c4874e8047) (w 0x6fc0f78c3703ea 0x29c4597829d0486 0x309c2a98a671686 0x26ec4bd81190b3a)) (q (w 0x1b0435e869d0dba 0x419e84cd0d76 0x172c2b884f90ba6 0x4600881130046) (w 0x640088571003d 0x116c49840118006 0x7e20e80d706ea 0x1403a8017007d))) (q (q (w 0x40088a4c802f 0x44c20940238032 0x107400f8017004f 0x1c3c00180050226) (w 0x11ea00bc0190022 0x84c04b825f029a 0xc4c08c81a1021a 0x44397894300ea)) (q (w 0xc01180010032 0x1ec019810c803f 0x400681190342 0x1cda006c369005e) (w 0x2743bf87731536 0x84c08c807b04be 0x7c006808b0a56 0x2bf439786bb1286)))) (q (q (q (w 0x1c3c00b802f009a 0x641b480050022 0xa006c0010006 0xd0a008c57109ee) (w 0x84c1e38c55029a 0x740cd83f50036 0x4397894301ae 0x6400680110e1e)) (q (w 0x9a00bc0050006 0x44387801700b2 0x640068369000a 0x12ac012400d8006) (w 0x125c2e581b500ea 0x44c006802f0e0a 0x3a4111400d8006 0xda400281130f0a))) (q (q (w 0x86a008c00d0006 0x343c28011005e 0xe00183690226 0x11040ec856308ed) (w 0xc00282a30b8a 0x141c183cd001b 0xb9451840118006 0x341c140178952)) (q (w 0x14186400d800a 0x12c401040198006 0x67c1ba83790556 0x6e0018005008e) (w 0x112c06c82450055 0x114200ec003000a 0x26cc57e82f30d76 0xf5c1bc85a2803f)))))) (q (q (q (q (q (w 0x37401584770a0a 0x63421f82450b6e 0x6c1ba80470556 0x6e00280030002) (w 0x2bf4377811500d5 0x4001883b1082 0x4f442c8c268043 0x43c011c59d03e6)) (q (w 0x960008003022a 0x9e1898a8d0345 0x403a8021004a 0x15ac00d8003000a) (w 0x20cc070803c8043 0xc000883b1082 0x940118000804b 0x6c001810f022a))) (q (q (w 0x6e2b880210ad6 0xc00081150015 0x8608a80028017 0x6c0b985710015) (w 0x403a80268017 0x29b200dc003000a 0xb6c08a8187125a 0x11b41668931092e)) (q (w 0x64008800d06f2 0xdd400180010ada 0x6c00e400d800a 0x4006870f149a) (w 0x43c001400d8016 0x1d1420289da8023 0x660c38839107e 0x641d0802911ed)))) (q (q (q (w 0x2c000800d0042 0x844a880008017 0xc0878bfe801b 0x5e0d68001002e) (w 0x2c010859d001a 0x5c536400d8ada 0x4010800b0b3a 0x7c04c87a0802f)) (q (w 0x14dc2e589af0206 0x26ec0798afd0d76 0x41400880010e62 0x2c012873112aa) (w 0x60008021001a 0x34000801b002d 0xb6c593802c8003 0x1c3c11081650b96))) (q (q (w 0x58c0638b4b0126 0x129c003820d022a 0x21c04582750532 0x8441ef807700ea) (w 0x3bc0f6826d12fa 0x406980a70102 0xa000c003000a 0x24000c001022e)) (q (w 0x1619c80008007 0x2003c3350001 0x4c0004009801e 0x3619b80008017) (w 0x24001800b0071 0x1f40e08a60801f 0x24f442283f70f96 0x2400781d71232))))) (q (w 0x34002800b0006 0x2984080400f8002 0x240eb811107d6 0x1c007800b0006) (w 0x52002c005001a 0xc000800505fa 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h44 h48 h55 h56 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577436 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4040,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1211,(R u56 (R u48 Z2028 48) 56),Z3222⟩,⟨⟨(R u65 Z443 65),Z4119,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1402,(R Z2300 u61 61),Z3618⟩,⟨(R u80 Z701 80),Z1534,(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨(R u82 Z1009 82),(R u34 Z1802 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3942⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4059,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1254,Z2091,Z3328⟩,⟨⟨Z532,Z4148,Z532,Z532⟩,Z1433,Z2339,Z3684⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2681,Z3874⟩,⟨Z1052,Z1874,(R (R Z2960 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4078,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1303 18),(R u98 Z2151 98),Z3493⟩,⟨(R u80 Z598 80),(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3761⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R Z1729 u2 2) 34),(R u119 Z2730 119),Z3901⟩,⟨(R u18 Z1094 18),(R u34 Z1911 34),Z2995,Z4002⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4100,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1369,(R (R Z2219 u111 111) u123 123),Z3575⟩,⟨Z652,Z1503,Z2537,Z3805⟩,⟨Z961,Z1768,Z2787,Z3921⟩,⟨(R u119 Z1162 119),(R u7 Z1962 7),Z3113,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4045,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1225,Z2044,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1412,Z2311,Z3633⟩,⟨Z722,Z1541,(R u119 Z2626 119),Z3847⟩,⟨Z1021,(R u98 Z1828 98),Z2912,Z3946⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1268,Z2103,Z3337⟩,⟨⟨(R u79 Z545 79),Z4152,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1439,(R u48 Z2345 48),Z3716⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1654 u95 95) u128 128),(R Z2694 u120 120),Z3880⟩,⟨Z1064,Z1886,Z2965,Z3984⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4082,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1323 82),(R u98 Z2160 98),Z3517⟩,⟨Z615,Z1479,(R u63 Z2399 63),Z3765⟩,⟨Z926,(R u98 Z1735 98),(R u119 Z2739 119),Z3905⟩,⟨(R u82 Z1109 82),(R u34 Z1922 34),Z3004,Z4007⟩⟩,⟨⟨⟨Z353,Z4104,Z353,Z353⟩,(R Z1388 u95 95),Z2257,Z3585⟩,⟨(R u79 Z657 79),Z1508,(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨Z966,Z1780,(R Z2805 u120 120),Z3925⟩,⟨Z1184,(R u119 Z1996 119),(R (R Z3120 u123 123) u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4050,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1233 u120 120),Z2067,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4130,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1423,(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨(R u80 (R u79 Z805 79) 80),Z1550,(R u119 Z2639 119),Z3858⟩,⟨Z1032,(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨Z172,Z4068,Z172,Z172⟩,Z1280,Z2112,Z3384⟩,⟨⟨(R u79 Z551 79),Z4157,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1444,Z2363,Z3724⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1668 1) 34),Z2707,Z3884⟩,⟨Z1072,Z1894,Z2972,Z3988⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4090,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1332 82),(R (R Z2193 u44 44) u59 59),Z3538⟩,⟨Z637,(R (R Z1495 u95 95) u125 125),(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z3786⟩,⟨Z937,(R u98 Z1740 98),Z2753,Z3910⟩,⟨(R u82 Z1120 82),(R u98 Z1942 98),Z3017,Z4014⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4109,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1392 u95 95) u123 123),(R Z2271 u112 112),Z3594⟩,⟨Z663,Z1515,(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨(R u18 Z972 18),Z1791,(R u127 (R u119 Z2849 119) 127),Z3929⟩,⟨Z1190,(R u56 Z2014 56),Z3177,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1242,Z2080,Z3321⟩,⟨⟨Z515,Z4142,Z515,Z515⟩,Z1428,(R u48 Z2330 48),Z3668⟩,⟨(R u80 (R u79 Z811 79) 80),Z1617,(R u56 Z2653 56),Z3862⟩,⟨Z1043,Z1852,Z2947,Z3955⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4073,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1287,(R u34 Z2125 34),Z3446⟩,⟨⟨(R u79 Z557 79),Z4165,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1452,Z2375,Z3756⟩,⟨(R u82 Z909 82),(R u98 (R u65 Z1694 65) 98),(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R u18 Z1077 18),Z1903,Z2990,Z3994⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4094,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1363 u31 31) u59 59),Z2200,Z3543⟩,⟨(R u79 Z646 79),(R (R Z1499 u95 95) u125 125),Z2511,Z3792⟩,⟨Z949,Z1754,Z2762,Z3916⟩,⟨(R u7 Z1135 7),(R u98 Z1949 98),(R (R Z3093 u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4114,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1397,Z2285,Z3614⟩,⟨(R Z694 u16 16),Z1529,Z2594,Z3831⟩,⟨(R u82 Z998 82),Z1795,(R u56 Z2871 56),Z3935⟩,⟨(R u56 Z1198 56),(R u48 Z2020 48),(R (R Z3198 u61 61) u64 64),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4042,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1213,(R u48 Z2029 48),Z3223⟩,⟨⟨(R u65 Z446 65),Z4121,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1404,(R Z2302 u61 61),Z3619⟩,⟨(R u80 Z709 80),Z1535,(R (R Z2620 u55 55) u59 59),Z3839⟩,⟨(R u82 Z1010 82),(R u34 Z1811 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3943⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1259,Z2093,Z3331⟩,⟨⟨(R u79 Z539 79),Z4149,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1436,(R u48 Z2341 48),Z3686⟩,⟨(R u18 (R u1 Z840 1) 18),(R u80 Z1644 80),Z2682,Z3875⟩,⟨Z1057,Z1877,(R (R Z2961 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4079,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1306 18),(R u98 Z2154 98),Z3495⟩,⟨(R u80 Z604 80),(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3762⟩,⟨Z917,(R u98 Z1730 98),Z2733,Z3902⟩,⟨(R u82 Z1103 82),(R u34 Z1916 34),Z2997,Z4004⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4101,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1370,(R (R Z2221 u111 111) u123 123),Z3577⟩,⟨Z653,Z1504,Z2538,Z3806⟩,⟨Z963,Z1769,Z2788,Z3922⟩,⟨(R u119 Z1168 119),(R u7 Z1971 7),Z3117,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4047,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1230 u120 120),(R (R Z2063 u112 112) u120 120),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4126,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1413,Z2320,Z3637⟩,⟨(R u80 (R u79 Z751 79) 80),Z1542,(R u119 Z2627 119),Z3848⟩,⟨Z1023,(R u98 Z1836 98),Z2921,Z3947⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4065,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1273,Z2106,Z3339⟩,⟨⟨Z546,Z4153,Z546,Z546⟩,Z1440,Z2348,Z3719⟩,⟨(R u82 (R u65 Z866 65) 82),Z1659,(R Z2696 u120 120),Z3881⟩,⟨Z1069,Z1887,Z2966,Z3985⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4083,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1325 82),(R u98 Z2161 98),Z3521⟩,⟨Z618,Z1481,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3773⟩,⟨Z934,(R u98 Z1736 98),(R u119 Z2742 119),Z3906⟩,⟨(R u82 Z1113 82),(R u98 Z1936 98),Z3013,Z4008⟩⟩,⟨⟨⟨(R u80 Z397 80),Z4106,(R u80 Z397 80),(R u80 Z397 80)⟩,(R (R Z1389 u95 95) u123 123),Z2259,Z3589⟩,⟨(R u79 Z658 79),Z1509,(R u34 (R u18 Z2557 18) 34),Z3817⟩,⟨Z967,Z1781,(R u127 (R u119 Z2843 119) 127),Z3926⟩,⟨(R u56 Z1186 56),(R (R Z2006 u71 71) u111 111),(R Z3121 u123 123),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4051,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,Z2068,Z3317⟩,⟨⟨(R Z510 u66 66),Z4131,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1424,(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨(R u80 (R u79 Z806 79) 80),Z1551,(R Z2644 u123 123),Z3859⟩,⟨Z1037,(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z173,Z4069,Z173,Z173⟩,Z1282,Z2114,Z3385⟩,⟨⟨Z554,Z4159,Z554,Z554⟩,Z1445,Z2364,Z3733⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1669 1) 34),Z2719,Z3885⟩,⟨Z1074,Z1898,Z2977,Z3991⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4091,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1337,(R (R Z2195 u44 44) u59 59),Z3539⟩,⟨Z638,(R (R Z1496 u95 95) u125 125),(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3787⟩,⟨Z940,(R u98 Z1742 98),(R u56 Z2755 56),Z3912⟩,⟨(R u82 Z1121 82),(R u98 Z1943 98),Z3071,Z4015⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4111,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1393 u95 95) u123 123),(R Z2275 u112 112),Z3595⟩,⟨Z664,Z1516,(R u98 (R u82 Z2583 82) 98),Z3828⟩,⟨(R u18 Z981 18),Z1792,(R u127 (R u119 Z2850 119) 127),Z3930⟩,⟨(R u56 Z1191 56),(R u48 Z2016 48),Z3194,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1247,Z2083,Z3323⟩,⟨⟨Z520,Z4143,Z520,Z520⟩,Z1429,(R u48 Z2331 48),Z3670⟩,⟨(R (R u80 Z829 80) u112 112),(R (R Z1628 u31 31) u64 64),(R u56 Z2654 56),Z3866⟩,⟨Z1046,Z1860,Z2948,Z3956⟩⟩,⟨⟨⟨Z194,Z4074,Z194,Z194⟩,(R u18 Z1290 18),(R u34 Z2134 34),Z3458⟩,⟨⟨Z558,Z4166,Z558,Z558⟩,Z1455,(R Z2377 u112 112),Z3758⟩,⟨(R u82 Z910 82),(R u98 (R u65 Z1695 65) 98),(R (R Z2726 u55 55) u61 61),Z3898⟩,⟨(R u18 Z1081 18),Z1905,Z2991,Z3995⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4097,(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R Z1364 u31 31) u59 59),Z2205,Z3553⟩,⟨(R u79 Z647 79),Z1500,Z2512,Z3800⟩,⟨Z951,Z1756,(R u56 Z2767 56),Z3917⟩,⟨(R u7 Z1141 7),(R u98 Z1950 98),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1399,Z2294,Z3615⟩,⟨(R Z695 u16 16),Z1530,Z2598,Z3832⟩,⟨(R u82 Z1000 82),Z1796,(R u56 Z2872 56),Z3937⟩,⟨(R u56 Z1200 56),(R u56 Z2021 56),(R (R Z3199 u61 61) u64 64),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1214,(R u56 (R u48 Z2031 48) 56),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1406,Z2307,Z3620⟩,⟨(R u80 Z710 80),Z1536,(R u119 Z2621 119),Z3840⟩,⟨(R u82 Z1011 82),(R u98 Z1826 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1262,Z2096,Z3333⟩,⟨⟨(R u79 Z543 79),Z4150,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1437,(R u48 Z2342 48),Z3697⟩,⟨(R u82 (R u65 Z859 65) 82),(R u80 Z1646 80),Z2683,Z3878⟩,⟨Z1058,Z1880,(R Z2962 u123 123),Z3982⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4080,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1316 82),(R u98 Z2157 98),Z3496⟩,⟨(R u80 Z609 80),(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3763⟩,⟨Z922,(R u98 Z1731 98),Z2736,Z3903⟩,⟨(R u82 Z1107 82),(R u34 Z1917 34),Z2998,Z4005⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4102,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,Z1375,(R (R Z2222 u111 111) u123 123),Z3578⟩,⟨Z654,Z1506,Z2539,Z3808⟩,⟨Z964,Z1777,Z2799,Z3923⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z1979 u55 55),(R (R Z3118 u123 123) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4048,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1231 u120 120),Z2064,(R Z3228 u125 125)⟩,⟨⟨Z455,Z4127,Z455,Z455⟩,Z1415,(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1546,(R u119 Z2632 119),Z3849⟩,⟨Z1025,(R u98 Z1837 98),Z2922,Z3948⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4066,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1274,Z2109,Z3341⟩,⟨⟨Z548,Z4155,Z548,Z548⟩,Z1441,Z2361,Z3721⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1663 1) 34),(R Z2699 u120 120),Z3882⟩,⟨Z1070,Z1892,Z2968,Z3986⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4084,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1329 82),Z2170,Z3524⟩,⟨Z624,Z1490,(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3774⟩,⟨Z935,(R u98 Z1737 98),Z2745,Z3907⟩,⟨(R u82 Z1114 82),(R u98 Z1937 98),Z3015,Z4012⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4107,(R Z402 u71 71),(R Z402 u71 71)⟩,(R (R Z1390 u95 95) u123 123),Z2265,Z3591⟩,⟨(R u79 Z659 79),Z1510,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z969,Z1789,(R u127 (R u119 Z2846 119) 127),Z3927⟩,⟨Z1187,Z2011,(R (R Z3122 u123 123) u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4052,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1236,Z2076,Z3318⟩,⟨⟨(R Z511 u66 66),Z4132,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1425,(R (R Z2328 u111 111) u125 125),Z3661⟩,⟨(R u80 (R u79 Z808 79) 80),Z1552,Z2647,Z3860⟩,⟨Z1038,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨Z176,Z4071,Z176,Z176⟩,Z1285,Z2115,Z3388⟩,⟨⟨(R u79 Z555 79),Z4160,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1446,Z2365,Z3735⟩,⟨(R u82 Z906 82),(R u98 (R u65 Z1689 65) 98),(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨Z1075,Z1900,Z2978,Z3992⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4092,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1341,(R Z2196 u59 59),Z3540⟩,⟨(R Z640 u15 15),(R (R Z1497 u95 95) u125 125),Z2488,Z3789⟩,⟨Z941,(R u98 (R Z1745 u66 66) 98),(R u56 Z2756 56),Z3913⟩,⟨Z1126,(R u98 Z1944 98),Z3086,Z4016⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4112,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1394,Z2276,Z3596⟩,⟨Z669,Z1527,(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R u18 Z985 18),Z1793,(R u127 (R u119 Z2852 119) 127),Z3933⟩,⟨(R u56 Z1192 56),(R u56 Z2017 56),Z3195,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4057,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1248,Z2086,Z3325⟩,⟨⟨Z522,Z4144,Z522,Z522⟩,Z1430,(R u48 Z2332 48),Z3680⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u56 Z2665 56),Z3868⟩,⟨Z1048,Z1866,Z2958,Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4076,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1297 18),(R u98 Z2145 98),Z3488⟩,⟨⟨Z562,Z4167,Z562,Z562⟩,Z1464,(R Z2381 u112 112),Z3759⟩,⟨(R u82 Z912 82),(R u34 Z1719 34),(R u119 Z2727 119),Z3899⟩,⟨(R u18 Z1083 18),(R u34 Z1906 34),Z2992,Z3996⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4098,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1366 u31 31) u59 59),Z2211,Z3572⟩,⟨(R u79 Z648 79),Z1501,Z2513,Z3801⟩,⟨Z952,Z1763,(R u56 Z2768 56),Z3918⟩,⟨(R (R Z1151 u31 31) u55 55),Z1955,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4117,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1400,(R Z2297 u61 61),Z3616⟩,⟨(R u80 Z698 80),Z1532,(R (R Z2615 u55 55) u59 59),Z3833⟩,⟨(R u82 Z1007 82),Z1799,(R u56 Z2875 56),Z3938⟩,⟨(R u56 Z1202 56),(R u56 (R u48 Z2025 48) 56),(R (R Z3200 u61 61) u64 64),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1222,Z2041,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4123,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1407,Z2309,Z3632⟩,⟨(R u80 Z713 80),Z1539,Z2623,Z3841⟩,⟨(R u82 Z1012 82),(R u98 Z1827 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1265,Z2102,Z3335⟩,⟨⟨(R u79 Z544 79),Z4151,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1438,(R u48 Z2343 48),Z3706⟩,⟨(R u82 (R u65 Z862 65) 82),(R u80 Z1649 80),Z2693,Z3879⟩,⟨Z1063,Z1882,(R (R Z2964 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4081,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1319 82),(R u98 Z2158 98),Z3498⟩,⟨(R u80 Z610 80),Z1478,(R u63 Z2396 63),Z3764⟩,⟨Z924,(R u98 Z1732 98),(R u119 Z2738 119),Z3904⟩,⟨(R u82 Z1108 82),(R u34 Z1918 34),Z3003,Z4006⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4103,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1381,Z2252,Z3579⟩,⟨(R u79 Z656 79),Z1507,Z2541,Z3809⟩,⟨Z965,Z1779,(R Z2802 u120 120),Z3924⟩,⟨Z1182,(R u119 Z1987 119),(R (R Z3119 u123 123) u128 128),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4049,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1232 u120 120),Z2065,(R Z3229 u128 128)⟩,⟨⟨(R Z507 u66 66),Z4128,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1421,(R Z2324 u111 111),Z3641⟩,⟨(R u80 (R u79 Z804 79) 80),Z1549,(R u119 Z2633 119),Z3854⟩,⟨Z1027,(R u98 Z1838 98),Z2932,Z3949⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4067,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1277,Z2111,Z3375⟩,⟨⟨(R u79 Z550 79),Z4156,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1443,Z2362,Z3722⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1666 1) 34),Z2700,Z3883⟩,⟨Z1071,Z1893,Z2969,Z3987⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4088,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1331 82),(R (R Z2191 u44 44) u59 59),Z3536⟩,⟨Z628,(R Z1494 u95 95),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3784⟩,⟨Z936,(R u98 Z1739 98),(R Z2751 u125 125),Z3908⟩,⟨(R u82 Z1115 82),(R u98 Z1938 98),Z3016,Z4013⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4108,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1391 u123 123),Z2269,Z3593⟩,⟨(R u79 Z660 79),Z1513,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z970,Z1790,(R u127 (R u119 Z2847 119) 127),Z3928⟩,⟨(R u56 Z1189 56),(R u48 Z2013 48),(R Z3123 u128 128),Z4031⟩⟩⟩,⟨⟨⟨⟨Z88,Z4053,Z88,Z88⟩,Z1239,Z2077,Z3319⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,Z1427,Z2329,Z3665⟩,⟨(R u80 (R u79 Z809 79) 80),Z1606,(R u56 Z2652 56),Z3861⟩,⟨Z1039,Z1850,(R (R Z2938 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4072,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1286,(R u34 Z2122 34),Z3390⟩,⟨⟨(R u79 Z556 79),Z4161,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1447,Z2374,Z3739⟩,⟨(R u82 Z907 82),(R u98 (R u65 Z1692 65) 98),(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨Z1076,Z1901,Z2989,Z3993⟩⟩,⟨⟨⟨Z275,Z4093,Z275,Z275⟩,Z1343,Z2198,Z3542⟩,⟨(R u79 Z645 79),(R Z1498 u125 125),Z2499,Z3791⟩,⟨Z948,Z1746,(R u56 Z2757 56),Z3915⟩,⟨Z1129,(R u98 Z1948 98),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4113,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1395,Z2281,Z3613⟩,⟨Z671,Z1528,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u82 Z997 82),Z1794,(R (R u119 Z2855 119) u120 120),Z3934⟩,⟨(R u56 Z1197 56),(R u56 (R u48 Z2019 48) 56),Z3197,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1251,Z2089,Z3327⟩,⟨⟨Z528,Z4147,Z528,Z528⟩,Z1432,(R u48 Z2333 48),Z3683⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2671,Z3873⟩,⟨Z1051,Z1872,(R (R Z2959 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4077,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1299 18),(R u98 Z2148 98),Z3491⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3760⟩,⟨(R u82 Z914 82),(R u34 Z1723 34),(R u119 Z2729 119),Z3900⟩,⟨(R u18 Z1087 18),(R u34 Z1910 34),Z2994,Z3998⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4099,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3574⟩,⟨Z651,Z1502,Z2525,Z3803⟩,⟨Z960,Z1766,Z2778,Z3920⟩,⟨(R u119 Z1159 119),Z1958,Z3111,Z4021⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1401,(R Z2299 u61 61),Z3617⟩,⟨(R u80 Z700 80),Z1533,(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨(R u82 Z1008 82),(R u34 Z1800 34),(R u56 Z2878 56),Z3939⟩,⟨Z1210,(R u48 Z2026 48),(R (R Z3201 u61 61) u64 64),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
