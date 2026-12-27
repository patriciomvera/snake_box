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
private def s2568235 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12685058227) (lf 1117012018828214424) (lf 3490145)) (node (lf 100615582834835) (lf 103916399648923) (lf 15638257863) (lf 113259898847256)) (node (lf 368681) (lf 118211393151111) (lf 134156727894194) (lf 128657491050586)) (node (lf 7315365933) (lf 1728595) (lf 3482023) (lf 7315365933))) (node (node (lf 110511187370119) (lf 101717107859607) (lf 6241869909) (lf 3539307)) (node (lf 10330573028832560988180) (lf 35738221977629) (lf 128108541313192) (lf 1277980)) (node (lf 100616656707719) (lf 15638077641) (lf 139104933028021) (lf 138555109113976)) (node (lf 1450033) (lf 1089990970819895442) (lf 3326247) (lf 1450033))) (node (node (lf 3154255879) (lf 66524816023605) (lf 139103053652125) (lf 3375481)) (node (lf 102814874558611) (lf 139100905906333) (lf 15772442795) (lf 136351656640566)) (node (lf 11342766217) (lf 1053955576194228362) (lf 136904835801273) (lf 11342766217)) (node (lf 797232803100295312) (lf 1761367) (lf 3522871) (lf 797232803100295312))) (node (node (lf 12013723795) (lf 106115288604825) (lf 1585337443887546448) (lf 85771570872336)) (node (lf 10537361557) (lf 1679561) (lf 1925295) (lf 136352327729216)) (node (lf 102815948431499) (lf 14832738445) (lf 139104597278908) (lf 102815948431499)) (node (lf 133602945163411) (lf 8120901719) (lf 3342661) (lf 133602945163411)))) (node (node (node (lf 9799024774) (lf 12685058197) (lf 12765570287955625000986) (lf 3359079)) (node (lf 100615582834823) (lf 103366643826858) (lf 15504007335) (lf 128653061865496)) (node (lf 1482925) (lf 963883583378350214) (lf 2007157) (lf 138553095848026)) (node (lf 15906218155) (lf 63227757748243) (lf 3162383) (lf 15906218155))) (node (node (lf 221195) (lf 101167352135830) (lf 68725718605853) (lf 3285391)) (node (lf 14564139161) (lf 68723839311901) (lf 59930564976683) (lf 119858445107246)) (node (lf 127005875298439) (lf 58829979639883) (lf 1135041812513849524) (lf 127005875298439)) (node (lf 26941189333009) (lf 6241853525) (lf 3440943) (lf 26941189333009))) (node (node (lf 5301985287) (lf 106115288719541) (lf 1135028616763637916) (lf 3219847)) (node (lf 120409073885339) (lf 9298023808193998979228) (lf 1941613) (lf 117660227125306)) (node (lf 15637815465) (lf 7315497035) (lf 136904768684216) (lf 15637815465)) (node (lf 32439284441139) (lf 12617996332616565440534) (lf 3473723) (lf 32439284441139))) (node (node (lf 14161436819) (lf 7084382990303170461848) (lf 194621209395299) (lf 117657408552976)) (node (lf 14832607389) (lf 1630279) (lf 128658297176238) (lf 126457662455886)) (node (lf 129205167022219) (lf 5436465223) (lf 25636634718) (lf 129205167022219)) (node (lf 1089971177462849682) (lf 5973385241) (lf 3162451) (lf 1089971177462849682)))) (node (node (node (lf 11208302727) (lf 31339772796967) (lf 121510733439131) (lf 3539303)) (node (lf 118209782145171) (lf 1548349) (lf 66527500755017) (lf 100066027552796)) (node (lf 56628003282983) (lf 7047028807) (lf 13724918087124272185396) (lf 138553901154406)) (node (lf 8707709976289488486540) (lf 133605361361107) (lf 3375389) (lf 8707709976289488486540))) (node (node (lf 11476770955) (lf 35737953558581) (lf 6241755165) (lf 3424627)) (node (lf 32437539397651) (lf 139101174472891) (lf 1630362445917274154) (lf 133052584837166)) (node (lf 1384489) (lf 113813212455051) (lf 66528305946681) (lf 1384489)) (node (lf 11215841098488869093392) (lf 14564368595) (lf 3211569) (lf 11215841098488869093392))) (node (node (lf 1812127763) (lf 106115288719513) (lf 778319) (lf 3359103)) (node (lf 14698111115) (lf 1441222253865304120) (lf 1639378441399271468) (lf 138550948364346)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 14020102025498824900668) (lf 8560118009301034123400)) (node (lf 11289920813158069854226) (lf 118211661586583) (lf 3375425) (lf 11289920813158069854226))) (node (node (lf 954862087519273109) (lf 9150449853405299277976) (lf 16242262243) (lf 1179664)) (node (lf 1286289) (lf 56630687948871) (lf 1666395641519816754) (lf 136353267253326)) (node (lf 1053944578930204810) (lf 1712209) (lf 1056889) (lf 1053944578930204810)) (node (lf 4094074931) (lf 136903762043093) (lf 3490135) (lf 4094074931)))) (node (node (node (lf 13356032135) (lf 1396146674501730326) (lf 120960977617050) (lf 3342697)) (node (lf 118209782145159) (lf 68723839311931) (lf 136904835915977) (lf 117658213859356)) (node (lf 56628540137479) (lf 14027399367) (lf 136905641320629) (lf 1982578)) (node (lf 11879702699) (lf 133605361344659) (lf 3227941) (lf 11879702699))) (node (node (lf 909820593553113227) (lf 66524816023607) (lf 139103053766861) (lf 3277173)) (node (lf 10537361555) (lf 139100906021021) (lf 15906726059) (lf 119858981978166)) (node (lf 7046832169) (lf 120410416439435) (lf 13872528070710125068344) (lf 7046832169)) (node (lf 97318524493969) (lf 16443449557) (lf 3408183) (lf 97318524493969))) (node (node (lf 5570256915) (lf 136901614297241) (lf 12987084340327049003088) (lf 3473791)) (node (lf 8043618171440365453450) (lf 12953559217) (lf 138554371817676) (lf 126456722931776)) (node (lf 58827831894059) (lf 14832771277) (lf 139104664395965) (lf 58827831894059)) (node (lf 133602945179827) (lf 118211594469526) (lf 3547567) (lf 133602945179827))) (node (node (lf 47832447000599) (lf 1414163272303001626) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 1581201) (lf 113812943986823) (lf 134706483716275) (lf 1753174)) (node (lf 4094009387) (lf 5436448785) (lf 3187075) (lf 4094009387)) (node (lf 4094074901) (lf 136903762043033) (lf 3318163) (lf 4094074901))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 1794139) (lf 3514795)) (node (lf 10268893319) (lf 103916399583387) (lf 15638257831) (lf 117657945423896)) (node (lf 160532187676712) (lf 127007486173319) (lf 134156727763122) (lf 1785946)) (node (lf 11879686315) (lf 63227757764691) (lf 3514795) (lf 11879686315))) (node (node (lf 900803498022609030) (lf 100617327796375) (lf 6241869901) (lf 3244397)) (node (lf 12416393367) (lf 68723839311925) (lf 136355079848104) (lf 136349911810076)) (node (lf 127005875314855) (lf 15638143177) (lf 136905641074869) (lf 127005875314855)) (node (lf 35737416622125) (lf 1089990970954113170) (lf 3244331) (lf 35737416622125))) (node (node (lf 5301739527) (lf 35737953443865) (lf 1135028616763703500) (lf 3424633)) (node (lf 120407060603027) (lf 9298023808194401697948) (lf 15772246187) (lf 138550679928886)) (node (lf 15637749927) (lf 1053962173263995018) (lf 136905574121688) (lf 15637749927)) (node (lf 864788446912544912) (lf 12617996333166656897094) (lf 3359035) (lf 864788446912544912))) (node (node (lf 14161207443) (lf 136902151184553) (lf 1585337443753328720) (lf 100065222246416)) (node (lf 14832345243) (lf 1745097) (lf 1892559) (lf 138551351017536)) (node (lf 129205167038635) (lf 15906480269) (lf 139104060407996) (lf 129205167038635)) (node (lf 133603213598867) (lf 5973401625) (lf 3211591) (lf 133603213598867)))) (node (node (node (lf 1105927) (lf 16443220149) (lf 12765570287955624935450) (lf 3408231)) (node (lf 118209782161559) (lf 103366643826842) (lf 15503777959) (lf 1245208)) (node (lf 12081004712) (lf 1035941177416278150) (lf 68727597867123) (lf 1884262)) (node (lf 12685025453) (lf 63228026183699) (lf 3375385) (lf 12685025453))) (node (node (lf 614411) (lf 101167352037526) (lf 8389369941) (lf 3482023)) (node (lf 119309428007049) (lf 68723570810909) (lf 58830516477995) (lf 126455514972206)) (node (lf 819750800968704134) (lf 50033081278475) (lf 1135043461982617780) (lf 819750800968704134)) (node (lf 35737416622097) (lf 7852466261) (lf 3457327) (lf 35737416622097))) (node (node (lf 1216014781417340934) (lf 101717107974297) (lf 1135028616360984732) (lf 3375485)) (node (lf 12550627475) (lf 1581121) (lf 68726792478797) (lf 119859250413626)) (node (lf 12416524425) (lf 6241787981) (lf 1121530463204868280) (lf 12416524425)) (node (lf 63225878454323) (lf 119311441748167) (lf 3506491) (lf 63225878454323))) (node (node (lf 7748434236364146507923) (lf 9150449853405433594008) (lf 133606435250403) (lf 119856431841296)) (node (lf 1269911) (lf 47834058006599) (lf 1990771) (lf 128656685744206)) (node (lf 837765199746654346) (lf 12322848423588720623686) (lf 8658067577) (lf 837765199746654346)) (node (lf 1089973376486105234) (lf 8120901705) (lf 3359063) (lf 1089973376486105234)))) (node (node (node (lf 13355786375) (lf 30239992635415) (lf 121510733373595) (lf 3178857)) (node (lf 12282159239) (lf 35738222026805) (lf 66527500754985) (lf 102265050841116)) (node (lf 56628540153895) (lf 5973352521) (lf 13724936103172250435636) (lf 1917034)) (node (lf 1433647) (lf 133605361377491) (lf 3490077) (lf 1433647))) (node (node (lf 11476885643) (lf 31339772813337) (lf 8389369885) (lf 3506547)) (node (lf 32437539397643) (lf 139100906021045) (lf 1630361895557480490) (lf 105565330604086)) (node (lf 3288670247) (lf 129207314784459) (lf 66527500640313) (lf 3288670247)) (node (lf 106114751783085) (lf 14832804051) (lf 3162419) (lf 106114751783085))) (node (node (lf 3422740499) (lf 136902151184567) (lf 6376087639) (lf 3383707)) (node (lf 14698373275) (lf 1441222253865304112) (lf 139104127639757) (lf 113262583201856)) (node (lf 1400875) (lf 14832738507) (lf 14020102025498824769596) (lf 1400875)) (node (lf 11289920815357093109778) (lf 118761685926086) (lf 3440961) (lf 11289920815357093109778))) (node (node (lf 1237015) (lf 1531963) (lf 1892455) (lf 133050571571216)) (node (lf 1581213) (lf 56630687883271) (lf 1666395641519685682) (lf 138552290541646)) (node (lf 1053944579064422538) (lf 5436465229) (lf 8658034753) (lf 1053944579064422538)) (node (lf 7852171315) (lf 119311441764505) (lf 3359067) (lf 7852171315)))) (node (node (node (lf 891803995751907463) (lf 1396146124410372118) (lf 120960977551514) (lf 3359083)) (node (lf 7896026202252887867526) (lf 33539064504349) (lf 136904835915945) (lf 119857237147676)) (node (lf 10847144912192706764806) (lf 14564270279) (lf 139104664576213) (lf 2031736)) (node (lf 11879702695) (lf 1089990970954121427) (lf 3260709) (lf 11879702695))) (node (node (lf 112711552868493) (lf 31339772715033) (lf 121510733389981) (lf 3309941)) (node (lf 10537361547) (lf 139101174472885) (lf 130307900334251) (lf 126456051843126)) (node (lf 7046897705) (lf 129206509461643) (lf 13872528070709319761976) (lf 7046897705)) (node (lf 106114751766673) (lf 14564368533) (lf 3424567) (lf 106114751766673))) (node (node (lf 10134659219) (lf 106115288703129) (lf 1585318752055656528) (lf 3506559)) (node (lf 51131384569883) (lf 12953526449) (lf 130307833036972) (lf 128655746220096)) (node (lf 58827831861259) (lf 15906513101) (lf 139104127525053) (lf 58827831861259)) (node (lf 133603213615283) (lf 1777753) (lf 3178821) (lf 133603213615283))) (node (node (lf 47832446984211) (lf 1414163272302936090) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 10537345169) (lf 127008023060679) (lf 134706483585203) (lf 136353804124246)) (node (lf 4094042157) (lf 114912858316945) (lf 3326211) (lf 4094042157)) (node (lf 7852236853) (lf 136903762026649) (lf 3375457) (lf 7852236853))))) (node (node (node (node (lf 1204359) (lf 12685090997) (lf 50033349713947) (lf 3539297)) (node (lf 12282175639) (lf 102816351084699) (lf 128108608413863) (lf 119856968712216)) (node (lf 1417385) (lf 127008023044231) (lf 1099011914909499570) (lf 133055537627226)) (node (lf 12684992683) (lf 63228026200147) (lf 3547567) (lf 12684992683))) (node (node (lf 900812294652502150) (lf 828762948696850582) (lf 8389369947) (lf 3309933)) (node (lf 14563877015) (lf 35738221912093) (lf 1925227) (lf 138548935098396)) (node (lf 100617059360903) (lf 1663051) (lf 1135043461982863540) (lf 100617059360903)) (node (lf 26941189365777) (lf 6241820755) (lf 3359023) (lf 26941189365777))) (node (node (lf 5301985297) (lf 66524816023593) (lf 995415378645057692) (lf 3449251)) (node (lf 102814874558603) (lf 9298023808194401632412) (lf 129207851638955) (lf 105565599039546)) (node (lf 12416589993) (lf 1679437) (lf 136905574121656) (lf 12416589993)) (node (lf 864788446912512144) (lf 12617996333166656897046) (lf 3391803) (lf 864788446912512144))) (node (node (lf 12013756563) (lf 136902151184537) (lf 1859683) (lf 102264245534736)) (node (lf 12684861589) (lf 1745101) (lf 1892527) (lf 117661569302606)) (node (lf 102816082649227) (lf 1695823) (lf 1139544861982818492) (lf 102816082649227)) (node (lf 837769598330101906) (lf 66526426882073) (lf 3457359) (lf 837769598330101906)))) (node (node (node (lf 188423) (lf 9002857885867424759956) (lf 12765570287405265141786) (lf 3424615)) (node (lf 12282159251) (lf 103366643761306) (lf 1044962122311188646) (lf 136349643374616)) (node (lf 1368103) (lf 1035945575462789254) (lf 66528306159669) (lf 133056342933606)) (node (lf 15906250925) (lf 12470512453668838203410) (lf 3490073) (lf 15906250925))) (node (node (lf 2885902347) (lf 100617260679318) (lf 6241820701) (lf 3359091)) (node (lf 7969822186296669536392) (lf 106115557187765) (lf 1630362445917470794) (lf 128654538260526)) (node (lf 1035923583082487942) (lf 58829174300683) (lf 2039929) (lf 1035923583082487942)) (node (lf 35737416605713) (lf 5973385237) (lf 3506479) (lf 35737416605713))) (node (node (lf 44533509398541) (lf 136901614297269) (lf 778331) (lf 3391869)) (node (lf 14698111123) (lf 35738222010417) (lf 68726792478765) (lf 1523770)) (node (lf 15637881001) (lf 7315529805) (lf 2072701) (lf 15637881001)) (node (lf 32439284424723) (lf 119311441748119) (lf 3522875) (lf 32439284424723))) (node (node (lf 954848893111279762) (lf 9150418326558640242840) (lf 15705358563) (lf 126453501706256)) (node (lf 1261718) (lf 56630151028807) (lf 63228563054643) (lf 1687630)) (node (lf 1053944579064430763) (lf 14027448523) (lf 1056893) (lf 1053944579064430763)) (node (lf 1089973376620322962) (lf 5973286937) (lf 3408215) (lf 1089973376620322962)))) (node (node (node (lf 11208417415) (lf 1396146674501828646) (lf 120410684874907) (lf 3211625)) (node (lf 14429642887) (lf 35738222026797) (lf 1621353597059530792) (lf 105563585773596)) (node (lf 30239724199943) (lf 7047094345) (lf 139104933028083) (lf 136355146301546)) (node (lf 1360113478899417126) (lf 120410953375891) (lf 3178789) (lf 1360113478899417126))) (node (node (lf 13624369291) (lf 35737953558569) (lf 139103053766869) (lf 3539315)) (node (lf 50031738724379) (lf 103916399599773) (lf 15906726115) (lf 113261912113206)) (node (lf 3825541159) (lf 120410282221707) (lf 13872528070710125199448) (lf 3825541159)) (node (lf 97318524526737) (lf 16443416787) (lf 3326259) (lf 97318524526737))) (node (node (lf 5570224147) (lf 101717107875993) (lf 6376087631) (lf 3408255)) (node (lf 120409073868947) (lf 1441222253865271344) (lf 139104127639725) (lf 117660629778496)) (node (lf 32438747504683) (lf 15906480331) (lf 14020102025498287898684) (lf 32438747504683)) (node (lf 102816619602099) (lf 118761685926038) (lf 3506497) (lf 102816619602099))) (node (node (lf 47830433718291) (lf 33539064487979) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 1253521) (lf 12027736550504451858438) (lf 1666395090623021106) (lf 126458199326806)) (node (lf 1417261) (lf 5436465225) (lf 1056833) (lf 1417261)) (node (lf 3825639445) (lf 136903762043081) (lf 3391835) (lf 3825639445)))) (node (node (node (lf 84122371432583) (lf 101717107957927) (lf 120410617757850) (lf 3391851)) (node (lf 31337759301653) (lf 33539064438813) (lf 136904835670185) (lf 126454307012636)) (node (lf 100617059377319) (lf 15638012103) (lf 139104664576181) (lf 2064508)) (node (lf 11745452199) (lf 981902380739747986) (lf 3309861) (lf 11745452199))) (node (node (lf 918820095555379338) (lf 66524279136281) (lf 139103053766813) (lf 3342709)) (node (lf 12550643867) (lf 139101174472877) (lf 130307900137643) (lf 128655075131446)) (node (lf 11879653543) (lf 129207314768011) (lf 136905641238745) (lf 11879653543)) (node (lf 106114751733905) (lf 16443482325) (lf 3473719) (lf 106114751733905))) (node (node (lf 10403094675) (lf 136902151184565) (lf 1585337443887579224) (lf 3539327)) (node (lf 10478164998020038606868) (lf 106115490054320) (lf 1925351) (lf 1572928)) (node (lf 10994736874783114616842) (lf 14027432077) (lf 139104597410012) (lf 10994736874783114616842)) (node (lf 102816619585683) (lf 5973401685) (lf 3195205) (lf 102816619585683))) (node (node (lf 47832446984199) (lf 1414162721943142426) (lf 15638257891) (lf 102264782405656)) (node (lf 12953264273) (lf 118210990497927) (lf 133605898215603) (lf 138552827412566)) (node (lf 3288702989) (lf 114912858284177) (lf 3350935) (lf 3288702989)) (node (lf 7852171285) (lf 136903761928345) (lf 3408225) (lf 7852171285))))) (node (node (node (node (lf 1204363) (lf 16443187381) (lf 12765570287955625001034) (lf 3342691)) (node (lf 14429659287) (lf 846779546229620890) (lf 15504007367) (lf 126454038577176)) (node (lf 1482921) (lf 1035945575865450695) (lf 133605831098546) (lf 136354072559706)) (node (lf 11611234445) (lf 63228026216531) (lf 3383707) (lf 11611234445))) (node (node (lf 900812294652559497) (lf 101167352135846) (lf 6241869853) (lf 3342701)) (node (lf 14563877013) (lf 68723839311917) (lf 59930565173323) (lf 117659421818926)) (node (lf 127005875364007) (lf 50033081294923) (lf 1117027414004367540) (lf 127005875364007)) (node (lf 35737416622121) (lf 7852433491) (lf 3408175) (lf 35737416622121))) (node (node (lf 5301985291) (lf 66524816023577) (lf 1135028616763703452) (lf 3187075)) (node (lf 120407060603019) (lf 9298010295745849426076) (lf 1062978719843958954) (lf 113262180548666)) (node (lf 11879653513) (lf 6241755211) (lf 136905573990584) (lf 11879653513)) (node (lf 1466419) (lf 12617996333166656798742) (lf 3440955) (lf 1466419))) (node (node (lf 14161240211) (lf 136901614182553) (lf 63229100089443) (lf 105562780467216)) (node (lf 14832345237) (lf 14228750536) (lf 1695919) (lf 119860592590926)) (node (lf 129205167055019) (lf 5436465227) (lf 1056863) (lf 129205167055019)) (node (lf 1089973376620331187) (lf 8120901717) (lf 3490127) (lf 1089973376620331187)))) (node (node (node (lf 581639) (lf 1499191) (lf 121510733439179) (lf 3457383)) (node (lf 14429642899) (lf 102816283967642) (lf 1908841) (lf 138548666662936)) (node (lf 30239724216359) (lf 1646665) (lf 68727597867061) (lf 136354877866086)) (node (lf 15906349229) (lf 133605092925651) (lf 3162395) (lf 15906349229))) (node (node (lf 10403029131) (lf 1515577) (lf 8389369933) (lf 3391859)) (node (lf 1269787) (lf 106115557187757) (lf 1630362445917470762) (lf 1425454)) (node (lf 1035927981128999046) (lf 120410416455883) (lf 66528306077785) (lf 1035927981128999046)) (node (lf 35737416572945) (lf 7852499029) (lf 3522863) (lf 35737416572945))) (node (node (lf 936845489248239752) (lf 106115288719529) (lf 778327) (lf 3416479)) (node (lf 12550627467) (lf 11806492703664571351088) (lf 1639370194860736556) (lf 136351925076026)) (node (lf 15637749897) (lf 5436448781) (lf 14020102025498824900700) (lf 15637749897)) (node (lf 63225878470707) (lf 119311441649815) (lf 3350935) (lf 63225878470707))) (node (node (lf 954862087519248530) (lf 9150449853405433495704) (lf 16242229475) (lf 128652524994576)) (node (lf 1286297) (lf 56630687899719) (lf 1666395641519816786) (lf 133054732320846)) (node (lf 1053937981860438154) (lf 114363102478534) (lf 8658067521) (lf 1053937981860438154)) (node (lf 3825639475) (lf 8120901657) (lf 3424599) (lf 3825639475)))) (node (node (node (lf 13355901063) (lf 1396146674501828630) (lf 120960977617098) (lf 3309929)) (node (lf 14429905047) (lf 35738222026781) (lf 1621361843598065704) (lf 113260167282716)) (node (lf 56628540203047) (lf 7047159881) (lf 136905641320661) (lf 138554169589866)) (node (lf 97318524510375) (lf 133605092909203) (lf 3195173) (lf 97318524510375))) (node (node (lf 13624500363) (lf 35737953558553) (lf 121510733455517) (lf 3178869)) (node (lf 10404368996933625331722) (lf 139100906021037) (lf 15906726091) (lf 117659958689846)) (node (lf 3825606697) (lf 129207314800843) (lf 13872528070710125199416) (lf 3825606697)) (node (lf 106114751783081) (lf 14832836821) (lf 3359031) (lf 106114751783081))) (node (node (lf 3422773267) (lf 136901614297257) (lf 6241853521) (lf 3441023)) (node (lf 120409073868939) (lf 12953559225) (lf 139104127393965) (lf 119859653066816)) (node (lf 58827831877675) (lf 13758980237) (lf 139104664527037) (lf 58827831877675)) (node (lf 100617462112403) (lf 118761685827734) (lf 3522881) (lf 100617462112403))) (node (node (lf 47830433718279) (lf 1414163272303001642) (lf 1612345848116297766) (lf 138548129792016)) (node (lf 1581209) (lf 118211393167559) (lf 134706483716307) (lf 128657222615126)) (node (lf 3288703019) (lf 5436465169) (lf 3162371) (lf 3288703019)) (node (lf 7852204085) (lf 119311441666201) (lf 3490139) (lf 7852204085)))) (node (node (node (lf 92918464454791) (lf 101717107957911) (lf 1810525) (lf 3457387)) (node (lf 48932092846103) (lf 68723570860061) (lf 136355080093896) (lf 128653330300956)) (node (lf 96218610196615) (lf 14564335817) (lf 139104933028053) (lf 136355683172466)) (node (lf 96768768688294) (lf 1089988771796639890) (lf 3326245) (lf 96768768688294))) (node (node (lf 3154255883) (lf 35737953542169) (lf 139103053717661) (lf 3252619)) (node (lf 14698127515) (lf 139101174472861) (lf 15772442827) (lf 1490998)) (node (lf 12416524455) (lf 981897982156300426) (lf 136905641107641) (lf 12416524455)) (node (lf 864788446912544936) (lf 14832803989) (lf 3506487) (lf 864788446912544936))) (node (node (lf 10403111059) (lf 136901614280857) (lf 1585337443887579216) (lf 83572547584016)) (node (lf 10478164998020038606860) (lf 178126521466952) (lf 1925327) (lf 133053792796736)) (node (lf 102816082665643) (lf 15906611405) (lf 139104597409980) (lf 102816082665643)) (node (lf 133603213631667) (lf 5973401673) (lf 3293509) (lf 133603213631667))) (node (node (lf 10268893331) (lf 103916399648939) (lf 128108608643271) (lf 105563317338136)) (node (lf 105563586494608) (lf 127008023109831) (lf 134156727894226) (lf 126458467762266)) (node (lf 7315267629) (lf 114912656949392) (lf 3449251) (lf 7315267629)) (node (lf 12416622771) (lf 977398781112287384) (lf 3440993) (lf 12416622771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdaa391c39307a5 0xc7c173472588a2 0x1ca617483d28e4f 0x16a2304c6530c11) (w 0x1742395c60d0c8a 0xfbc345472d8ca6 0x16142eb472f8e36 0x1cc632286428baf)) (q (w 0xc7c20047338ba6 0xfde1fb82e68e6b 0x17fa2d2c6530b49 0x118432187378c8a) (w 0x19442b446438a72 0x194c2fd45878b0e 0x1cee32986508e73 0x118439ec5690bf6))) (q (q (w 0x170e32985c28e7f 0x17e42ce47418bf6 0xb7c3a1c1030bbe 0x183e2c0860e8e8b) (w 0x1cec320474788f6 0x1d2611782288e77 0xdee1bd837d05cd 0x1a821bec1170329)) (q (w 0x15a23a5c703084e 0x161432e474d8cb6 0xa5c350474f8ad2 0x1c2c09186be8ea3) (w 0x1d560f180088ea7 0x7442ca86470b65 0x25c07641d18206 0x1d5e11c82148b67)))) (q (q (q (w 0x14aa167c299059d 0x440124759840e 0xc6418f83d68eb7 0x1d7624583d68633) (w 0x157a3afc1ff03c9 0x17423b0c1850312 0xfe42a447638b86 0x1d9e28a85028ecb)) (q (w 0x180212dc25b0215 0x1da62ea86018c06 0x18ac2f2476b88be 0x179e30185e68bcb) (w 0x17ca2bfc57f0b75 0x17ce2fd85bb8ca6 0x17123b6c5830b95 0x1db42fb45c58c9e))) (q (q (w 0x195e32b85688edb 0x96a3a7c74f0b81 0xcbc20d425b84c2 0xfcc1fb42618872) (w 0xfde2c085aa87e7 0x160606680d10011 0x14e22d5c6530b6d 0x16ac2e847338e66)) (q (w 0x16fa3b8c2190edf 0x19142f745838b06 0x17ae32985ea8ee7 0xb9a2d7c5850b5d) (w 0xf8436047758872 0x17ac2fd46b78d6e 0x1de6327864c8eef 0x167a3bdc1430215))))) (q (q (q (q (w 0x1d0a2bec1030afa 0x151a0fac2df03ea 0x60c144459f8a2a 0x1dea3a1c2af05ba) (w 0x1dee2a385490a32 0xb4a3bec2b10515 0x34c076477f8ed2 0x1e0e06580088f03)) (q (w 0x33c0764785819e 0x1e262e285b88f0f 0x14023c5c21b04f2 0x193c2fa478d8a2a) (w 0x10243c7c5ed0beb 0x15bc2b586e08f23 0x1e5628a85428f27 0x1e5e2ba85710dc1))) (q (q (w 0x1c3638683870dfd 0x1e6614c82970d49 0x15a4169872d0ca1 0x1b5c1c386de8ca3) (w 0x1a7c15487168e5b 0x196e301865a8f37 0xa223cec5710e35 0x8a23cfc2ad03aa)) (q (w 0xdfa3d0c08103ba 0x186a1bfc2e305ca 0x56413d461b8ca6 0x41c13547a3853e) (w 0x424136426b84de 0x6ac16a426f820a 0x18c632286308f4b 0x1ea627887a78b8e)))) (q (q (q (w 0x1bfa316c6530c59 0x16e2329c6b9022e 0x118a3d5c62f0c9e 0x81414547418e82) (w 0x191c2bb47ad83fe 0x40c00085950f5f 0x1ece1f785388f63 0x23dac64f0c5d)) (q (w 0x182a2bbc5790aee 0x1e2410d45798b8a 0x169a305c1cf04ee 0x8e434647b78c9e) (w 0xb1c16e47b9846e 0x1eee0698418858f 0x154a2c2c5850b99 0x8f43d945cd8a16))) (q (q (w 0x1ef604780ec8f67 0x11ea3dfc07301d9 0x14242ae47c1822e 0x142414885608f87) (w 0x1e263c482148f8b 0x1dd23e3c06301d9 0xe5420e4775886a 0xee429347c981aa)) (q (w 0x1dbe3b782168f97 0x18ba3e6c2030ac1 0x13243e1462f8f6e 0x104414647b789de) (w 0x1f3e06a84188f87 0x9e230fc62b0c3d 0x564258462b839e 0x1876327861c8fa3)))))) (q (q (q (q (q (w 0xed41cf47d38b72 0x1f5e26485628fab 0x158a3ecc58504ed 0x191c2f447db877a) (w 0xac42b045e98bb6 0x1f7e0d586708fbb 0x71c11447e18d5e 0x1b8611e86e08fc7)) (q (w 0x199a3f2c06501d9 0xe4c20e47e7808a 0x1836322860c8fd3 0xf62322c29f0d29) (w 0xb9a3f5c0150032 0x641b747ed876e 0x1fc600c83d68fdf 0x1b4a3f9c0cd01d9))) (q (q (w 0xc041ec47f5808a 0x1fe608282708fef 0x14a23fdc3b305cd 0x1ff62a18549040e) (w 0x70a3ffc41101d9 0xdba0e1c1c5020a 0x1edc25641c5865e 0x200624785488f6f)) (q (w 0x1282401c1ff04d1 0x20162a18547029a 0x12c2403c33d0839 0x4fc09644b18c3e) (w 0x8b4405c2291013 0x203e1d983d2901b 0xb7c00087af0bb5 0x1ebe270846c8bb7)))) (q (q (q (w 0x7343d8481189ca 0x82c29541c98392 0x119428047b18ab2 0x20560ef822c9027) (w 0xa3240bc1df051d 0x82c1644819855e 0x15d4371481b8ab2 0xc6c184481d8ada)) (q (w 0x1dfe3bf845c8613 0x111e22382e50891 0x106a224c39307a9 0x13fa40fc4390666) (w 0xfd42a14821877a 0x5342a34823893a 0xc6c1ea48258a86 0xd84027482787b2))) (q (q (w 0xd4c20c482986b2 0x77c283482b883a 0x20be0eb8228905b 0x1cee2b4873b0a71) (w 0x1cf422e48318a16 0x20d62fa86549067 0x109441bc569080e 0x176a41cc44d0ada)) (q (w 0xd02195c3270656 0x20ee20c8417006a 0x20f610184fb0a4d 0x1cce2b9873305a1) (w 0xa3a41fc0d30515 0x1316069841d098a 0x21061e3877708c1 0x210e101820b0511))))) (q (q (q (q (w 0x85a422c1df0a01 0x160c2f8474f8e9e 0x17bc39b845c8b07 0x1cde0b488168bdf) (w 0x1172423c37508c1 0x4f4096484987de 0x15a432d85f09097 0x195632a85688cb7)) (q (w 0x1952426c4331065 0x153c326c64d0c9e 0x213e21288328c9f 0x16da2f0c5e105bd) (w 0x180c2f845b78e72 0x1ce62c2865c8be3 0x1702428c56904fa 0x5c1ea45c18bb2))) (q (q (w 0xa7c13c45d987a6 0x176418583d290a7 0x215e12b854890ab 0x89c11480150259) (w 0x17fc3b983c490b3 0x2176031822890b7 0x157242fc20b0515 0x50c25048618a2a)) (q (w 0x154a432c54910c7 0xb7a433c8050a12 0xccc20b45df8bbe 0x141c101852a90d3) (w 0x19642b4486b89fe 0x17a62f482de8cb3 0x105a2fbc6030bed 0x35c20e486d876e)))) (q (q (q (w 0x1ce639c856890df 0x9e2438c0af01d9 0x1cf422f47398e72 0x15a441a840890e7) (w 0x21d617f83d2906b 0x89a43bc09507ad 0x151a43cc229002a 0x5043ad487b84a6)) (q (w 0x1d6e1de87b08283 0x21023d8c5710f65 0x15d43bf47b3889e 0x2106226884e8eff) (w 0x40a000c57b0001 0x165c081457b8b2a 0x165e2cc81028b2b 0x40a2ccc59b0205))) (q (q (w 0x177416f41038b3a 0x15a632e856885bf 0x164a2c6c6030b19 0x191c2c445938c06) (w 0x163e323858e8b13 0xb7a2cac6490b29 0x18fc2cb42df8c92 0x166631485988b2f)) (q (w 0x16822cdc5f90bbd 0x173c2da459d8b9e 0x62e780008b43 0xb3a2dac3b51079) (w 0x15b442042cf8ade 0x177605a88528b9f 0xb422efc21f0ebd 0x17d432a45f9852e))))))) (q (q (q (q (q (q (w 0x18a619488368c07 0x18fe1ce80690a01 0x191e24884930e89 0x8a411380931095) (w 0x1976019816e8c93 0x20de00280631019 0x20f6145818502dd 0x1c0338841851e)) (q (w 0x213e2c385d09097 0x8aa429c2e906dd 0xcd420d487d821a 0x20861d9882090ff) (w 0x220628083b50a0d 0x136a441c48707a5 0xa2a442c561031e 0xa9c2be4887817a))) (q (q (w 0x24c04680089113 0x2236031839c9117 0x181a447c1290455 0x213c16a40018002) (w 0x213e2e882d28c0f 0x71c448c3810a05 0x225600280d89127 0x8a2409c1c71025)) (q (w 0x1d2244bc1e1011a 0xac42b14749838e 0x2bc1c084189133 0x77c41e88169137) (w 0x22761cb83d8907b 0x25444fc30507b1 0xcae1c5832a9143 0xf4a1c5c64d0aa5)))) (q (q (q (w 0x98c08548a38902 0xa7c1c548a584ba 0x22a61da8560914f 0x185a455c0790789) (w 0x185424a46178b36 0x34c20d44958b2a 0x22b602f80088c2b 0xf52442c8850ab9)) (q (w 0xa6432848af8702 0x22ce12985489163 0x149a41bc069106d 0x22d62ae85630416) (w 0xf52007c00f05e9 0x110417342f5810e 0x189a45cc43f116f 0x18c1d048bb8afa))) (q (q (w 0x133a45ec3d707a6 0x21c1eb44cf8c46 0x3e007836a8c47 0x22fe28d838f09fd) (w 0x1402460c08b07ad 0xd1c1b548c38a3a 0x1541c648c58696 0xd0202ac3c3078e)) (q (w 0xed445a438d86aa 0x26444f48b58aba 0xd441a384ac913f 0xd4617d83d2868f) (w 0x12b6168876908b9 0x5ba3b4c33d0835 0xa32463c28f056e 0x13ec14548c98562))))) (q (q (q (q (w 0x216c22e48cb8ac2 0x233614b877e90b7 0x7a2467c30507ad 0xa3c468c28d0402) (w 0x23560e3821691a7 0x5a446bc0c50519 0x236e2e882d491b3 0x237620d8067073d)) (q (w 0xf0a46fc0650451 0x1a442548e185e2 0xa2c0c1865c9097 0x23961c084f291c7) (w 0xd0420d48e7838e 0x23ae0ef822691d3 0x23b639d87c505a1 0x10de21d843705cd))) (q (q (w 0x57221dc5090a89 0xb720aec5970b46 0xc943db45a384a6 0x1ede20c841b0702) (w 0x8b411581ff03d5 0x23c6049812911df 0x23ce17d83f507ad 0x23d61fa83f105cd)) (q (w 0x233a0b5c03302d5 0xfec17348cf8132 0xd6439348f787fa 0x14a42a34727876e) (w 0x237646e841691f3 0xb4247dc2050215 0x30c20c48fd8532 0x23fe14c82d28187)))) (q (q (q (w 0x5409f82210255 0x1512095c3d7091a 0x1522110c521049a 0x158a095c2fb0256) (w 0x1582480c4d5056e 0x131a481c5210566 0x207c26985630506 0x1940f449058666)) (q (w 0x11ba483c289051a 0x18c4277490989ba 0x2436233890b8cae 0x8b2012c025009d) (w 0x2446048890f83ba 0x14a2489c48f08f1 0x126c42b49158416 0x21c60398870922f))) (q (q (w 0x246625081070a51 0x2382195c3850655 0xf6c4194385870e 0xe1632d838491c3) (w 0x105a48dc77510c1 0x218248ec35f06aa 0x224447491f8872 0xe4c48e88f4911f)) (q (w 0x248e1ac82e69243 0x140a492c1df0515 0x247a493c51903b6 0xb4248fc8f51242) (w 0xae422249218546 0x24a628a88610abe 0xb7231fc63f09fd 0x524250492b855e)))))) (q (q (q (q (q (w 0x237619788dc925b 0x16c2291c5230a8d 0x20120d8c1b10b2a 0x157a2cac2e30a3e) (w 0xf8c45545b189aa 0x237617288dc9157 0x22f221bc4370835 0x1112497c2e305ee)) (q (w 0x44c23b493185c6 0x7bc0e844938926 0x166c31d851083df 0x24ce1a987ec8a23) (w 0x14460fd83ab0a21 0x24d61cb809107a9 0x14462aa85110a9d 0xf522a7c3b107fd))) (q (q (w 0x8040f24937872e 0x1fee1a987fa9273 0x12ca49dc3e108c1 0xe64061493d82b6) (w 0x24fe1d883a08187 0x1512319c5f10c65 0x136a4a0c49b04ae 0xe1c1e2494385ca)) (q (w 0xfce1f98622928b 0xa2a311c3870785 0x1db413d49478eaa 0x252e0e382269293) (w 0x15124a6c5210a8d 0x1c9c2a1494f8772 0x161413d47278aba 0x254e0c6855e92a3)))) (q (q (q (w 0x15144aac3b90a51 0x256607c81c092af 0x7aa4adc20b0a89 0x2576113822b011a) (w 0x224afc0b50811 0x258e00a896180c6 0xf5a4b2c09501d9 0x59414649678602)) (q (w 0xd3c1d681f492d3 0x37c06e813702fa 0xaa4219877e82fb 0xd3e12386c083eb) (w 0x23fa1d6c0870cf5 0xeb23b5c4250ed6 0xeb636086b707de 0xa3a35bc29f0aa9))) (q (q (w 0x91c25646c182d2 0x90449044ad87de 0x68c0d3857a9243 0xd361a684d092d7) (w 0xb42466c4271199 0x40a4b6c293047e 0x1072081c1a3034e 0x804147496f81a6)) (q (w 0xa5c4274971851a 0xec427f484f8b0e 0x6ac3b549738772 0x25de03f80ec92eb) (w 0xec41ce4979819a 0x188c1c3879092f7 0x22361d8888c8f23 0xa2a4bec1db0511))))) (q (q (q (q (w 0x6342b1497f83c6 0x76c28c85009303 0xa24067816e9307 0xa340328288930b) (w 0x262605a87a2930f 0x2ae055814b004d 0x10624c5c30106dd 0x2464402498d8eea)) (q (w 0x80c0f447fd8ffa 0x13bc3d582189233 0x150c2a48509045e 0xf4c4b183d68f57) (w 0x263e04787f292c7 0x62c4c8c2010591 0x2656111828e9327 0xf5a3b8c77105a9))) (q (q (w 0xc043fb8997927e 0x266e03080089333 0x107420d83b31245 0x13fc10181e49247) (w 0xc6c185499d8a0e 0x67a4cfc3d907aa 0xe4c28349a18342 0x13fc10185069347)) (q (w 0x79428349a58726 0x10024d2c393134a 0x114437649a78152 0x26ae0b288d29353) (w 0x1dc24d6c4e71351 0xec41eb4771846e 0x9e24d7c3010fee 0xab40f447898f12)))) (q (q (q (w 0xb9a4d8c28d051e 0x7ac11449b385f6 0x4b4083813f136b 0x113438149b791de) (w 0x11124ddc5811373 0x26f62b0855f06be 0x13ba4dfc5010502 0x13ca277c27b0f4e)) (q (w 0x142427747a7839e 0x13be2b1855d0522 0x1c7421987410f45 0x564233835b09de) (w 0x1a8438c86cd05ce 0xc64389870b0d5e 0x137c271836f06e2 0x2fc1c984150822))) (q (q (w 0x26b42b389b901a6 0x1fdc1c089af015e 0x26ec18083d707b6 0xdc41b7431981d6) (w 0x1d0623387aa89df 0x6523d1c7b509e5 0x73c10a47ab8b5e 0x118c2db82189377)) (q (w 0x1d0438d872f047a 0xdbc1b889230642 0x107c1c083cd07a2 0x1fa420d841d0e32) (w 0x1a2c38981170672 0x1afc38586af0012 0x138c04380730ace 0x137c2d9808f012a)))))))) (q (q (q (q (q (q (q (w 0x3b44dc89ad0632 0xc741eb43198632 0x12fc43644638646 0xc6618c89a8897f) (w 0x9a22b3c29f0d41 0x151c412820505ae 0x1d062ac89148b6f 0xf5224fc463093d)) (q (w 0x3343e3486d8802 0x248e28a84fe8f8f 0x11b2463c8c70515 0xecc20d49a989c6) (w 0x26a4d6c86f073e 0x3b24dcc003000e 0x4344a549c19116 0x16bc2c2819504ee))) (q (q (w 0x89c049899a9297 0xecc1cf49c38456 0x271e2368500938b 0xc6618c844f0df1) (w 0x272617383911319 0xb8c21a88a91319 0x41409e82c6886b 0x24c0968107058f)) (q (w 0x3b2454c229044e 0x1f9411449cb810a 0xc7418649cd811a 0xc3618d830c939f) (w 0x21124e8c46709e1 0x9fc0f249d38a2a 0x157c1a98201098e 0x131a4eac4d30aba)))) (q (q (q (w 0x15742af840f04fe 0x1f0e2ad87c293af 0x1f0c2b082810835 0x1d7c4eb84b70972) (w 0x23d4191863f0a8a 0x13fc03489d505ce 0xa064b985150a02 0x42c26a82b70abd)) (q (w 0x151c412875f03fe 0x140427f80690502 0x11433842818a2a 0x6a3e1c6ed096f) (w 0x10cc22e49d5860e 0x2766043826893af 0x15a24edc0d30519 0x277e14c89dd8fb2))) (q (q (w 0x27860db81b30215 0xa3a4f1c18502e1 0x139409749e581a6 0x33c146412f833e) (w 0x10441d983a093cf 0x157c1de852693d3 0x494044822c93d7 0x1404440875893db)) (q (w 0x27c605482f493df 0x1b524f9c0cf0011 0xa224fac6d905e2 0x27ac48049f7840a) (w 0x241a4f5c2b709aa 0xecc1ce49f9856e 0x1f6e3ed852693f7 0x157c4fec35f09b5))))) (q (q (q (q (w 0x28063b089ff8ac2 0x158c501c18909b5 0x281650082e5077a 0x67a4fbc1ff13ed) (w 0x1492503c145027e 0xddc37645258fb6 0x109421386a48fb7 0x6405489628d4b)) (q (w 0x32c1428009045a 0x362504c0850066 0x7ac07789f10726 0x27b6125800513da) (w 0x19e24f8c8110a01 0x1a12505c6a307de 0x1b1a506c70707de 0xfd40554a0f808a))) (q (q (w 0x13fa055c3d70036 0x1a4a508c3d50a7e 0xca41b54a13884e 0x28561cb899e86d7) (w 0x265e3f58019132d 0xd0620e882b0681 0x2250bc0cb0f79 0x34c4b2898f931e)) (q (w 0x4941164a1982ca 0x28760f4828a9437 0x21b250fc99b01d9 0x21b617082e50742) (w 0x2872510c0cf0b65 0x13042364a1d8f5a 0x1a6c21987089447 0x11437346a58d4a)))) (q (q (q (w 0x34c4b24a258cd6 0x28a628a855e944f 0x27da2f7c5ef1289 0x59c4fe4a2b8332) (w 0xa224fec5610abe 0x14244484a2d8566 0x28be13f8a069123 0x28c60dc811f033d)) (q (w 0x22e41ac87750889 0xc8c4314a33877a 0x28de2a28547146b 0x14a41dc82e310c9) (w 0xac416e4865946e 0x157c51985629473 0x1484159855e9467 0xc642ba88329477))) (q (q (w 0x28fe1318a38947b 0x102a520c2630a89 0x32420c4a438652 0x22f4002830a8193) (w 0x23d44bd4a458742 0x53419184a2948f 0x564257414d8a82 0xb0c08482c48947)) (q (w 0xb16129892a8587 0x15062b685710e41 0x1282524c253044d 0x8dc3034a4b89c6) (w 0x1d1c32c4a4d8aea 0xf8c346474788ce 0xfbc341468d87c2 0x13ec03481ea8d07)))))) (q (q (q (q (q (w 0x1a0c37d4a4f8406 0xf8c37246838d1a 0x80c11346fb8d02 0xf4c18e885494a3) (w 0x29561f1868894a7 0xb7252bc46d0a0d 0x67a52cc1b3057a 0x15b44ba4a5b82a6)) (q (w 0x251431984f492eb 0x1e142d94633870e 0xf4c18e854894bb 0xf6c2a4868294bf) (w 0xb8417283fe94c3 0x22361e6888c94c7 0x27a23a0c3bd0e81 0x15bc47f49e980ce))) (q (q (w 0x17362b585cc91ff 0x286a4a2c4531289 0x15ac4904a1b8132 0x27ae08489ea9243) (w 0x297a532c57505a1 0x144784a5f87ea 0xe1622a838491e3 0x20c24bac44d12e9)) (q (w 0x11343b548318ad6 0x12b62b884ac8ed7 0x188a455c44f1155 0xfd4497462388a6) (w 0x241621c8904925f 0x26aa466c44d1199 0x115431449ab800e 0x1dae2ba876a8c53)))) (q (q (q (w 0x22c23c8c4530f21 0x15bc4ef48b18ade 0x27b600189ec93bf 0x104e01a84130685) (w 0x14ae440852b0a01 0x67a533c12511dd 0x107c20c49e393c6 0x29ae233847694d3)) (q (w 0x3b444ac0031129 0x29be13782dc94db 0x29c612482bb05b9 0x29ce37983770ced) (w 0x29d633083770d2d 0x20ba53bc24905b9 0x14096482f811a 0xc2c1eb4a7983d6))) (q (q (w 0x29f60938a3694f7 0x141a53fc0b901d9 0x29f41154a8180ce 0x27243ba887e9507) (w 0x2726244850090ff 0x2562542c13d12b9 0x26d24acc1070212 0x2a1e09680050126)) (q (w 0x2a264e181250011 0x237a545c08d0fe5 0xca420648df811a 0x2a3e19484b2951b) (w 0xa2a548c3b507a9 0x19741454a9380be 0x197615681090f3e 0x6423cfc1df13dd))))) (q (q (q (q (w 0xa2201ec4d9007a 0x57c26cc19f043a 0x2a560ea810a93df 0x14a254bc1b31255) (w 0x142c38c4a99876a 0x6dc16e450b8e3a 0xe4c27f4a9b84c6 0x2a7e1c985d8953b)) (q (w 0x21ba112c1210449 0xad454a4aa1867a 0x131a551c28f051a 0x77c14449099212) (w 0x23ac00a8228954b 0x2a541144aa783be 0x157a00ac0150242 0xc6c3f64aa98a4a))) (q (q (w 0x27aa555c3d507b2 0x27ae1578163154a 0xe72556c3e51289 0x250c2934aaf8822) (w 0x81c4a1c9ff1552 0x147c1db85469563 0xc8418f85489567 0xbe617c836e863f)) (q (w 0x14a60ef81d50a51 0x2ad64a1818d1551 0x29a221dc43b09e1 0x48c54a4a698702) (w 0xb7255bc2290456 0x19342e64ab984fe 0x22442a9456b8ad6 0x161c2fb864b0812)))) (q (q (q (w 0x255c45945cd8e9a 0x15144aa85488c9b 0x2556131849b1123 0x42a4abc1cf042d) (w 0x29062a28a4104ba 0x2aee12682570215 0x211255ec2b30515 0xdc3f4485f90be)) (q (w 0x9a42a34abf8066 0x2b0e04980089583 0x42a562c84b0a05 0x45c35a4ac7849e) (w 0x25c1ff4ac98dd2 0x652565c9b7014a 0x1512317c4f10c5e 0x185c24b4acd8a2a))) (q (q (w 0x283e5078664959f 0x45c25187d30429 0xa223e9c1cf08ce 0xe9c30b4ad18562) (w 0xc4409c84970692 0x11ec25984f509e2 0x5643e9819508ee 0x187c30783f708ce)) (q (w 0x8542dc87b50b7a 0x157a1fbc117039e 0x1ddc22d46178562 0x1dde03c83e3128a) (w 0x19ce33980450ddd 0x1cfa3e9c57110e5 0x1eac2b44ad38ae2 0x20ac55584188f57))))))) (q (q (q (q (q (q (w 0xc8c3914ad58726 0xce45294ad7863a 0x140c23f80610012 0xef44108a9f0e46) (w 0x1fa456b82e71266 0xe4c20c882b15aa 0x11dc284881295af 0x15fc30685370eae)) (q (w 0x76c46145378e62 0x2b660b18aa49027 0x86a56dc08301d9 0x23454441cd839a) (w 0x1e9e1c387a695bb 0x6fa56fc7df0db9 0x8e43034ae1828a 0xabc0b08aa48c0f))) (q (q (w 0x2414270816a95c7 0x77c281416b898e 0x2044260816e920b 0x1fe608487f895cb) (w 0x166a4a4c9490815 0x91c5324ae78856 0xa8e151888895d3 0x2226217842b0bc1)) (q (w 0x2b9a423c3eb108d 0x2241154ae7885e 0x74e02981d295d7 0x141a576ca95044d) (w 0x12ba42ec1e110ba 0x165c2674aef8c3e 0x165e4a88568899f 0x161a4a8c64708ed)))) (q (q (q (w 0x2bce3258af18632 0x220628388810739 0x1a64219837710e5 0x1554254840a95eb) (w 0x2bde086819e8953 0x146457cc25d0a8d 0x2bf6213895e95f7 0x239257fc3a70a25)) (q (w 0x2bc39c48e58a12 0x2c0e18c85689603 0x1582582c2d10bae 0x73c39c4b078a2a) (w 0xa7614e857a9613 0x152a585c42710e5 0x148457c4b0d893a 0x11ec188849695f3))) (q (q (w 0xfac22c431188ee 0x125e0ac89dc88b3 0x13d24eec5751609 0xa0257fc4f115fe) (w 0x126c520446b88d6 0x5560aa81949483 0x19a2587c06903c9 0x1232588c6e5008a)) (q (w 0x3b2589c4dd08e2 0x56413b4b019602 0x2c5e18c88b0962b 0x9ec13b805703dd) (w 0x28dc101886483df 0x81c102855e9633 0x2c7623384f49637 0x167c56683231259))))) (q (q (q (q (w 0x2c1c19188b8925b 0x151a58fc59f159a 0x88429084a10646 0x2c8e0ec88c29643) (w 0x134245dc8bb09a1 0x187425944d18692 0xc42592c4670caa 0x89a593c57d0c32)) (q (w 0x1f42594c201040a 0x4744ae47d18652 0x1b8c2e786d69657 0x1c842128706965b) (w 0x235e0b288d6965f 0x1bc2551c0c51545 0x117422f83e106ee 0xa3c0c282c89663))) (q (q (w 0x6bc16a4b338516 0x1f0259ac235035f 0x12742a44b3785e2 0xdd43d94b3985ce) (w 0x19d2175c2eb07be 0xf7e598845d07c2 0x2cc63518a751275 0x10cc3908a731275)) (q (w 0x19c21efc3df1662 0xef429447db8fb6 0x2cc61bb86e69277 0x2cee22e8461084a) (w 0x15141db832307fd 0x10942f74b3d8a8e 0x2d06212838a967f 0xd3e3dc834f0cf5)))) (q (q (q (w 0x1b863dc86e10cfd 0x151a3dcc7f50ccd 0x18fa3fac52104be 0x1f6c39f463f8a2a) (w 0x19d411c86629687 0xdc25e838c968b 0x19dc212866a871b 0x1a84154871c968f)) (q (w 0x2d2e0e387389693 0xb425a6c12312b9 0x2a5455e4b4f9692 0x80c0854abd8216) (w 0x2d4e148819096a3 0x2b625aac0030615 0xb045144b57856e 0x14a42a342c189aa))) (q (q (w 0x2d66232847a8a53 0x2d6e23681290011 0x102222cc37508b1 0x151a195c40b0656) (w 0x14ea5aec25f0a32 0x2d7e2ba823907c2 0x19da0edc1db0515 0x198233bc6f3008a)) (q (w 0x126c2a24661808a 0x15d4427426784ce 0x1404034875e909f 0x165459c4b6189fe) (w 0x2d8e15b810a9673 0x151228cc5190a89 0x109c34a4b6589f2 0x2da6222856296cf)))))) (q (q (q (q (q (w 0x29aa5b5c1830215 0xac44a14b6d822e 0x19a457a86fc96df 0x2bd615e810a8cd3) (w 0x42a5b8c3e10e75 0x27fa5b9c2bd0576 0x1c725bac1090576 0x5643894b778ada)) (q (w 0x19a43724b798d9a 0x41c08481c08dcb 0x2df6086815096f7 0x1c2a5bfc33d0011) (w 0xfbc3784b8185e2 0xfbc3674b838d02 0x19d41f7865e970b 0x117422f8b8306ee))) (q (q (w 0x1a3c1f787208ceb 0x2e165c2867c87df 0x1bce34b84330de5 0x118422e842514e5) (w 0x1c7421986a0970f 0x2e2e1a182f89713 0x2e3633a842507dd 0x1bf634783e30df9)) (q (w 0x2e1a5c7c1bb0215 0x23ac3264b87971a 0x93c083813d0292 0x2e46397845c971b) (w 0xf8c343473d8e7a 0x2e5605e828c9727 0x292a5cbc4250e05 0x2e66566859f0646)))) (q (q (q (w 0x167c4b9849d07fd 0x130441e4b9b959a 0x2cf45b98b06907b 0x2cfc38c4b9d8a2a) (w 0x267a59fc71d0e06 0x2e7e11583d90032 0x2e8652484890a0d 0x1c8a5b2c47d16c9)) (q (w 0x12325d1c8b30902 0x2e8c29e8223079e 0xe4c5d08b65153a 0xb941de883a879f) (w 0x120c45947598eb2 0x94c1148a49111a 0xf34241822a96cb 0x2d94527887b0a8a))) (q (q (w 0x22ca5b2c25309d2 0x283459d48a39146 0x19d45c38b470e12 0x2d1e1248ac69677) (w 0x50c5c3ca4f0a89 0x2e86114822b173e 0x11745d1cb970e39 0x2e9e244846c974b)) (q (w 0x8a440a82530f3e 0x2640044ba983be 0x5643d54bab8122 0x1c744188718975b) (w 0x23bc00c89b69063 0xf541eb8baf906e 0x2d325d9c3db1763 0x75432e4b4d820e))))) (q (q (q (q (w 0x1974241864c8cbb 0x1c6a5dac4dd04a6 0xc8c47c48319062 0x75432684a105c6) (w 0xf5a47cc25310b2 0xf3c4464bb785fe 0x11f45ce822b09fe 0x2b342cf849b0906)) (q (w 0x22fc20043cf8a2a 0xf541ec831b090e 0x254e4a989fe9773 0x14542cf888d09fd) (w 0x2ef615e85b09777 0xf541ec831b0801 0x2f0628a8a36977f 0x1cd417083430fdd))) (q (q (w 0xc18089630802 0x2f0e116880d0e6b 0x1f360f582bb0f99 0xaf426a85251779) (w 0x25740a18a868a4b 0x22ce45985470a42 0x149a509ca130d95 0x2a523e5c7cb1522)) (q (w 0x28e4114822b027a 0x2b64236879e950f 0x2f160c681c09523 0x2f1e5bd820b0b45) (w 0x4b25e4c86512b9 0x29e44ae4bcb8032 0x142c4e84a7990b2 0x42a5e6c7190e26)))) (q (q (q (w 0x77c26e87430cba 0x20ca5e7c8eb0246 0x12242954bd19712 0x13740ef88eb0cba) (w 0x17ec1ef86e497a7 0xc7c51943df8b0e 0x28ce1c98b648dcb 0x4b400180d91381)) (q (w 0x25c5cf822b0726 0xce40044b65912e 0x29cc2198a7497ab 0x2f5e419873f14e7) (w 0x19d41f784331415 0xfbe2c385fb17ae 0x198621986610de5 0x159e0ac85671295))) (q (q (w 0x19c426681a903a1 0x9ec2aa81f300ae 0xb741488553162a 0x56433085670342) (w 0x1b342c284eb041e 0x17f43bc87130cee 0x15e3ed84610c0a 0x6a634583e30df1)) (q (w 0xf6c0d48a331145 0x3cc26e84e300ae 0x295437b40578326 0x25c3ae822a83e7) (w 0x2f5c2b3c3db0d06 0x15e079805709c6 0x2d92330c0f317a1 0x1a2a33ac0971742))))))))) (q (q (q (q (q (q (q (q (w 0x19a6334867787c6 0x1b2633e83e30d91 0x19d433086690df5 0x64c02b80f309be) (w 0x19a607984df07de 0x1a8233ac19309d1 0x229c35046f3909a 0xf8c34c46f788ae)) (q (w 0x21cc21986998cf2 0x1b242a385090dee 0x1bde5e883db0dfa 0x293c3fb82c70259) (w 0x1bdc04b822b146e 0x3cc45481d90cea 0xb1e33480570326 0x1772334c68317a1))) (q (q (w 0xe4c5068afd0eda 0xf6c50583d50702 0x25c38e86cd0de6 0x22a40e382c70cd2) (w 0x15e02b819301e6 0x22a45bd820105b9 0x1cbc5e842c79792 0x1512163c2c70cd3)) (q (w 0x2572326c64d178e 0xf6c2a38bc70906 0x3cc0c9864d17a2 0x159c5e8448380ae) (w 0x3cc16380f30906 0x15e07c819300ae 0xb1e00481291385 0x2d0a02bc0f700ad)))) (q (q (q (w 0x1a0c33044838d06 0x1a7c3e886968acf 0x12fc4b946618d36 0x12fe1c98a9f177e) (w 0x94c12880f30cd1 0x17bc588466980ae 0x104a2f7ca250ce6 0x6f45c7441386a6)) (q (w 0xdae22a836a837b 0x1492339c44d15f9 0x18454945258212 0x1bde08389548de7) (w 0x211a3b6c1d510bd 0x15c422c47d188a2 0x211e0f18ac488b3 0x1dda321c5710c85))) (q (q (w 0x15b45a0444f889e 0x1f462b887d08eef 0x290a228c45108b1 0x114c319445988aa) (w 0x181e2b9860688a7 0x5aa226c44d0eed 0x1154195416b89a6 0x115635285ee8657)) (q (w 0x1cdc01b836f09d1 0xffc18d831f0012 0x1dec5e78a370a2e 0xabc14788eb154e) (w 0x14aa2f7c1df0516 0xab42f78bd31446 0x225c075828b051e 0x17be0ef80f70452))))) (q (q (q (q (w 0x2b6414580eb1751 0x77c2f78b4705ae 0x24ac0c188188bdf 0x1bdc5da8aec8c67) (w 0x1dee4d680088eef 0x219c37e485f96fe 0x17f43bc845507b6 0x1f6c42f86a508be)) (q (w 0x2f543bd486789be 0x228e59f86f88ef7 0x1bf440285090715 0x1dec35288a307b6) (w 0x24c046886709d2 0x168c115829100e6 0x23e45c68143093a 0x3cc32686330eee))) (q (q (w 0x19a42f780f701f2 0x3e41ef838b8326 0x1dde271864d81e6 0x24c046885f08a9) (w 0x1a0c0c985ef00e6 0x19a426f80f301ee 0x1156076838b01f2 0x217e38d850b0aa5)) (q (w 0x219e38d8bcd0e15 0x217c148828b038e 0x17ec2fe862d0ef2 0x17f638e86a5174a) (w 0x11542fe877b0c99 0xe2c07b86830eee 0x19a407981930bde 0x23a21c5c08d0126)))) (q (q (q (w 0xd041cf83b305ca 0xe2e1c580ec88ab 0x11742fd862d10cd 0x8ac0e38b190d06) (w 0x3ac2f780f70452 0x3cc33480d30d4a 0x120a2fec38b0326 0x17f4271822b176a)) (q (w 0xe2c07580f701f2 0x120e0c986690bde 0x8ac26f8b1907bd 0x3ac24184dd0452) (w 0x17bc07c80f30716 0x159a1c5c1930cd2 0xe2c12983df81ee 0x34c4cb8a5c8717))) (q (q (w 0x7742d98483812e 0x159e04b822b0452 0x8b4142803d0215 0x33c065848310da) (w 0x3cc04b85b301a6 0x92412780f701f2 0xf616b825305b6 0x94c01e84df07dd)) (q (w 0x3cc07c80f70ace 0x1e0a01ec38b0cd2 0x2b8c548828b0252 0x8a45a38253055e) (w 0x25c01e81df102a 0x2aa201ec6690716 0x60c0ea8b6f0972 0xf415888c90516)))))) (q (q (q (q (q (w 0x2aa40c68b6e8717 0x2a1a1f7c2b10cba 0xe2c07583ef13d6 0xe2e01e8a390326) (w 0xdc501841d16d1 0xffc17089c302d2 0x15142a487d50a3e 0x42c0ee813d0292)) (q (w 0xac4464828b0c66 0xfbe51c80f701e6 0xb1c48487ef09d1 0x11141a983590012) (w 0x6340c185631566 0x33c0658a870456 0x2dec1f780eb01a6 0xac40c98a390716))) (q (q (w 0xe2e07c80f3007a 0x20ca1f7c1890215 0xfbc4ed85678e96 0x9241298aa90d06) (w 0x3cc07b838b049e 0x2ad21c5c03d0562 0xb7407c819316f6 0x149c2b045ef807a)) (q (w 0x2dec5424527883e 0xb742f785250382 0x3e41c5803d0326 0x98426d88b48bdf) (w 0x107c20c873f0fb6 0x3e407985671066 0x17bc15e80f70d06 0xcdc5a145ef807a)))) (q (q (q (w 0x159c419841f0836 0x20cc21a85268bfb 0x17bc12482d70ace 0x3e4079803d0bfa) (w 0x2221ac0f70d06 0x34406681eb044a 0x2162112c1070ace 0x107c3ed87cd09c6)) (q (w 0x159c419873f019a 0xe2c01e8193044a 0x3dc34180f901e6 0x1c7a112c43501d6) (w 0x2dc438984a308ce 0x1b3438585090992 0x138c2b085630df2 0x1cfc20f861d0fb6))) (q (q (w 0xe2c01e88330caa 0x8bc07b868301f2 0x42a21ac22505ae 0x93c12484350a4a) (w 0x2f52112c03d044a 0x160420d8419106e 0x168c2ac84e90ace 0x22cc09e812107b6)) (q (w 0x41c5a6895d146e 0x1f6a21ac25301e6 0x159e39f852789c6 0xe2c21a8a7901f2) (w 0xf411282530326 0x1b245d681f28bdf 0xaf416e81a10bde 0x94c4ae810d0216))))) (q (q (q (q (w 0xe2c112843501ee 0x29da0f9c193007a 0x1cfa21ac2bb16f6 0x137c45987db07b6) (w 0x3e421a81f309ba 0x894129838b0326 0x13045d341f3807a 0x34c065822d1102)) (q (w 0x77c552828b01d6 0xe400442258562 0xd541b180eb0126 0x158c09e84db0456) (w 0xe6082889705ba 0x106a1b1c4970e25 0x2204075809317aa 0xa441b181c70452))) (q (q (w 0x225c419841f0072 0x13a4236810502da 0x3dc34186cd0326 0x159c01e81f3044a) (w 0xe607b868301f2 0x42c148898105b9 0x1b34419841f06c6 0x8940c98859038e)) (q (w 0x3dc341803d03e6 0x1a0c07c85670072 0x14e438d403981ee 0x107c39885610a12) (w 0xb5c34188330cae 0x3dc01e8039045e 0x3e401e8193086a 0x5b602286ec8073)))) (q (q (q (w 0x1a0c01c84df1685 0x11b201cc0f701f2 0x2e6c4308225896a 0xf3c28a8b9d167a) (w 0x7cc07b803904a6 0x60c0b74039807a 0x16cc4f48aaa83e7 0x1f2c554856106be)) (q (w 0xe2e1588435012e 0x24094873509d1 0xcc50280d30196 0x77c40a8aa50516) (w 0x3e404b82b10716 0x1f8c1b1438b81ee 0x107c2b0829105ae 0x25c3e588330d9a))) (q (q (w 0xe41c580f9086a 0x287a1b1c193007a 0x13060f5800700ca 0x109c33985f31721) (w 0x1d741164567941a 0xf545d788f10982 0x25c1b183db07ae 0xe41c580f9086a)) (q (w 0x2c021b1c193007a 0x71c27d89bd0522 0x22fc5df83931786 0x25c23686cd09d2) (w 0x64c1c580f701e6 0x130601e803906c6 0x13ec0918af51379 0x64c21a82290456))))))) (q (q (q (q (q (q (w 0x17be5dc838f0726 0xb8433084450fad 0x1d7451284010ce6 0xb5c4de85b5045a) (w 0x17ec2dd861b0bde 0xe3c3ed8a0f08c2 0x2ee427183810726 0x3e407980970982)) (q (w 0xd8c0c9838b01ee 0x159a260c03d0072 0x2e141ea83810726 0xd8c26083db1416) (w 0x25c01e81930716 0xd8e07b80f30072 0xe2e4f58ac7150d 0x17f412788df1369))) (q (q (w 0x10d41c580f30216 0x14940c9809701f2 0x2ecc01e803906c6 0x10d41b184dd0716) (w 0xf401c809701f2 0x12fc4cf44c18326 0x29b44cf44bf8726 0x1a8433987028a4b)) (q (w 0x1b3423085fb0b76 0x159c5c245b58fb6 0x14941c085b51416 0x13741c584c1097e) (w 0x64c21a836309be 0x3cc01c8097007a 0x18ca1b1c0f701f2 0x8a454381dd0906)))) (q (q (q (w 0x16ca1c5c0970456 0xe2c0f584bf80ca 0x10d404b82530452 0xf3c5e041eb81f2) (w 0xd8c129822b03d6 0x25c01e819301ee 0x119c22940398072 0x7ae32d8aac807b)) (q (w 0x1bfa064c3810191 0xd8e1e3894505e2 0x1a821c5c1dd0011 0xe435743cf81e6) (w 0x75408e810a8983 0x149654b82290456 0xb6c16b89ef0215 0x159e2928249049e))) (q (q (w 0x16d626083df012e 0x75c04b819b11dd 0x66e2da89e107be 0x13040cd80970451) (w 0x4344a8419b87be 0x72c4858227074a 0x132c2668467038e 0x219c366856b0aa2)) (q (w 0x1c2c38c850b0e26 0x195c32587b50c1a 0x1c6c14885870caa 0x66c2da82dd0e3a) (w 0x75e39788308337 0x66e0cd8251045e 0x3f41d2c4e70fb5 0x10cc357872f10e6))))) (q (q (q (q (w 0x1a8438e8057109a 0x1d6202bc5b501e6 0x3f654e839309ce 0x26240e389a30e05) (w 0x165a266c29f092e 0x1c0c21480b50952 0xa7c26686af01fa 0x15a42c287130e3a)) (q (w 0x19542fa85870c96 0xf7c02b86cd079e 0x15e0cd85b508da 0x16ec13c889312bd) (w 0x138426040fd8b86 0x41c595405780ae 0xf7e1278b4c8337 0xb9a266c393082d))) (q (q (w 0x1394260435186a2 0x22ba02bc0570b6b 0x208443545c387b6 0x66e127819a8bdf) (w 0x1cfa2f9c0970455 0x3e45a143a5874a 0x130427380f70d06 0x1c6c1f086f88bfb)) (q (w 0xe9607c83a48c5b 0x1302326c4270e0d 0x143432343a5874a 0x198607c87da8cb7) (w 0x42c334cb230e31 0xba4086811d0e8e 0x9441eb8a590456 0x1c2c389872f0116)))) (q (q (q (w 0x13841d283db08da 0x15e02b84c10bfa 0x57c08542518b6a 0x140c1dc8bbe874b) (w 0xe5c49a81e10122 0xce4068841a8773 0x75c123868a8983 0x210a0ebc2510dba)) (q (w 0x1e7c29588eb033a 0x16d60ef881113e2 0x1cdc236876d0a55 0x202c40a45fd83be) (w 0x33c2fe46c983be 0x20f440b45fd8012 0x1c41b805f105a 0x75c2da86c90bfa))) (q (q (w 0xcf419c84e883af 0x1bfe14c8ae88bfb 0x1a2a38fc0f10d49 0x1b7438e86cd0dfe) (w 0x9440eb85870ba2 0x1bfe1b8885283af 0x1cd60ee80911019 0x2043d08809121d)) (q (w 0x3142fe841a8eb3 0x20cc3508703083e 0x2438e884d0b9e 0x19423aec1d70eb2) (w 0x222457382a30206 0x32448541039066 0x119c20f86a10e06 0x1c4c419884d0b9e)))))) (q (q (q (q (q (w 0x142c38c84e10e16 0x2032064c75d0e3a 0x18b404583d511ce 0x19543da850b0e32) (w 0x1d7606483db03ae 0xf5438983811219 0x1c6431684e10116 0xf6c3ae870b0a16)) (q (w 0x1b22064c1d70192 0x75c06485b5010a 0x14d424881028193 0x90438e870b0a16) (w 0x1abc36e8831048a 0x16d612885870c82 0xf8437c808b1761 0x3240eb85b507b6))) (q (q (w 0x191c0bf86508b6b 0x10bc21585350aa2 0x15ac320864b0482 0x142c38585871062) (w 0x1b7438e82990e32 0x90606486cd04a2 0x142e116806911dd 0x1c643a384e10e25)) (q (w 0xba4285810d0e16 0x1be404583d507ae 0x16d412083db07c2 0x10da120c0c903ae) (w 0xc3c5bc833d018e 0x30c08181ef0012 0x1a8438181a70346 0x22c449082d1083e)))) (q (q (q (w 0x13ac419884d0b9e 0x16142c385d10532 0x83c35786cd0ad2 0x139c07d87da8187) (w 0x30c569884d0d42 0x75c12886dd0e3a 0x1f6a061c2410192 0x4443a240c781ea)) (q (w 0x11e4167817f0692 0x14bc298850f0aaa 0x11342e8864b0c1a 0x1abc41c85870cae) (w 0xa6438583eb07ce 0x11d207dc4250d9a 0x18342978555094e 0x161c32b844d0c96))) (q (q (w 0x3ec27087131072 0x1b343818299084a 0xba436e871d0e16 0xf541eb83810726) (w 0xf6c1f086f90116 0x75c06482410186 0x202c48740c384a2 0x22042ac841a8193)) (q (w 0xa3c2368037108a 0x2af207dc7370516 0x3ea081c28d056e 0x58455e40fb83be) (w 0x1c07d41038206 0x4461c5828a81f7 0x161c14885d114c9 0x1c0c4d68037051a))))) (q (q (q (q (w 0x1be407d871903d6 0x1cc04b8247000e 0x1b74061868b01da 0x15720ebc9cb04a2) (w 0x1d2c284841b097a 0x91c2568733083e 0x7ac3ac868a83d7 0xa3c31682910572)) (q (w 0x77439a8111118e 0x1b7406181d70012 0x216a061c78504a2 0x107420d8381083e) (w 0x7ae27589b683af 0xf6c1f083d50df1 0x1a2c12387a48483 0xb3e07880ef0ce2))) (q (q (w 0x1f7c1f5c0f50d15 0x1a8414b884f15d2 0x1b742c385d1059e 0x1d2a167c6cd04a2) (w 0x20cc21bc0cd0172 0xb3c35742418482 0xe3c28140c38186 0x142e5b386d6859f)) (q (w 0x1b4a21ec43d0831 0x143e36d86d7151a 0xbc4297c4e70dd9 0x1cc37c862d078e) (w 0x1d3407685b30be2 0x37a061c0c30e16 0x213c5858591009a 0x3d433882970b0e)))) (q (q (q (w 0x1d2c14b84ad0d16 0x34436686a10e06 0x2bc36e80cf0176 0x17c0338240809b) (w 0x944061804d0012 0xec453d404d8e36 0x322061c3a105c6 0xe1c58e40c983ba)) (q (w 0x906213869c81bf 0x1b6436f87470db5 0x30e061899e8a63 0x141a0d7c245035d) (w 0x8a2122c1e1106e 0x1744476424b8496 0x1c4d645358b0e 0x15464ed8111006e))) (q (q (w 0x26b2088c9690221 0x1b4a2dac007067a 0x5dc0e8473393ea 0x19ae598866a83a3) (w 0x1542032c0651501 0x24456a47358b66 0xb443a482788eb3 0x3b23aec5d50b96)) (q (w 0x1e7c553476d8126 0x1dee00289988eef 0xa3a3cfc0d101d9 0x52c02747a182ca) (w 0x146c16747cb95c2 0x7841cb8506859f 0x1f5e50382708f9b 0x1f8e06a81dd118d)))))))) (q (q (q (q (q (q (q (w 0x202600380d71359 0x3b2405c335082d 0x2032418c0970b02 0x2eac44e44bf897e) (w 0x20ea41bc4710012 0x434246480b9016 0x20f619c88089077 0x1afc38581170ead)) (q (w 0x216e047893690a7 0x1aba3b4c0d10ed1 0x26cc391485390a6 0x217e18088768e47) (w 0x151c41288030a01 0xecc1de85049007 0x120624083d68a0b 0x1aca436c2690a95))) (q (q (w 0x207422f48778dc2 0x111a449c31901e6 0xc64301489781e6 0x228e0778400913b) (w 0x173618c8b4b0b99 0x110e17082e30885 0xc64453c7db10e5 0xa7c05a85cc9153)) (q (w 0x22be1cb81e48b9b 0x173435080f11151 0x1842ef45cd883e 0x17342b786dc9153) (w 0x11fc27f45cd912e 0x97445748978a86 0x21ec2a384ff0a02 0x225e44b83d290f7)))) (q (q (q (w 0x173638e85cd0e05 0x1002439c31910e5 0x257c34f440181ee 0x267234fc3190c52) (w 0x22be42d83d5012e 0xc6432a85f50d3d 0x172c2fb86728d3f 0x3645aa83d69163)) (q (w 0x1a2206cc5b3012e 0x18a430087151092 0x20ca344c3190e9a 0x1cf2424c319141a) (w 0x22ce3cb873d8632 0x22cc17a83810d3d 0x1a7e38186ed0f2e 0x22ce37386730d2d))) (q (q (w 0x2e4234fc41f0d3d 0x1d34300831901de 0x22d618c8797083e 0x257c350469f8d3e) (w 0xe0446fc6550bea 0xc643cb841f10aa 0x23a6170893091cf 0x137447488e70e05)) (q (w 0x237a34fc8b50d3e 0x25c24048b58632 0xf5c10289d88903 0x1e34167847f137a) (w 0x150c2cf84810ebe 0xb3e42d8515104a 0x11b406c875f0a01 0x167c28a885b059e))))) (q (q (q (q (w 0x173434f827311d2 0x14041cb85de81b3 0x1264231846d14a6 0x167c13980d91172) (w 0x173434f85150a86 0x9a425a8b1a81b3 0x2012167c0970502 0x120626e851511d2)) (q (w 0xb3a25ac5750db9 0x22e418e846307e6 0x167c06c84810882 0x1a7c28a8543104a) (w 0x121c45740d98b9a 0x1e7445342cf87a6 0x3621f9c0f90632 0xb3c42a448181e6))) (q (q (w 0xc6430188b2859f 0x3dc34488488aeb 0x1e7416783810aea 0x23a406c8273083e) (w 0x1e7445a42cf8902 0x120407c8a248903 0x23a426e88550702 0xb3c27086af083e)) (q (w 0xb3e06c80f301b2 0x126423f880f05cd 0x2ef4514846d06be 0x21ec12e810b16e6) (w 0x14542cf8543104a 0x173413980d9059e 0x107c3cb88e081b3 0x1b4a167c31901b2)))) (q (q (q (w 0xc64419447f947a 0x15d63a886dc8903 0xb522efc41f0901 0x10041674603869e) (w 0x3cc06c83b711d2 0x12d422e42cf859e 0x2d407e44018632 0x1a7e18c845c81fb)) (q (w 0x3f6350831901f9 0x14541ed84010bf6 0x198422d44018522 0x100407e85fb0632) (w 0x1c0c148851507b6 0x173428a83b7137a 0x22dc06c82cf083e 0x3641db82cf07ea))) (q (q (w 0xc6432840d98b9a 0x1c842b986e281fb 0x1fc436442cf8f26 0x121c2f74401902a) (w 0x45c33145cd87a6 0x235c4a345ef8cda 0x11fe5c1847e8ca3 0x2052330c7551081)) (q (w 0x2974331c1290132 0x13f407488868cdb 0x36422386cd0b9a 0x17341db88a28b9b) (w 0x11fa2e6c4470886 0xe0416780ef0d12 0x107c2e6882110d6 0x30400442cf888e)))))) (q (q (q (q (q (w 0x1c4a2e6c8d70ca2 0x11742fd861b151e 0x24062828d02a6 0xc641ed8465103a) (w 0x314060897e818b 0x220c450841f0dda 0x30606c84470d9a 0x1b3406084fd110d)) (q (w 0x89a060c0d9088e 0x3160ef8abb0246 0x30622380e90181 0xb540ca822f16f9) (w 0x224c30285d70b5e 0x1f9c085849b0fb6 0x8c3aa815302c2 0xa2c14681c315be))) (q (q (w 0x207405e80ef01e2 0x8e37689830d5e 0x8c30dc0bd12c9 0x30436680e9083e) (w 0x364167844309ca 0x111c0798703088e 0x186c07485cc8047 0x13a406c84470d9a)) (q (w 0x59400440238046 0xb3e11c85368183 0x110e1d983b710a9 0x14de1d983bd1209) (w 0x1bca06cc0d90d99 0x186c076800901d2 0x45c35f4651817a 0x5a432846898e16)))) (q (q (q (w 0x2f4074828c8e43 0x8c06c84470e42 0x249c4128ac08047 0x195a223c3b3077a) (w 0x1cc46a46578632 0x15a455585070b82 0xc6420f86290702 0x181e18c86068ad3)) (q (w 0x1bc423f80c70fa5 0xf6c17a447f8632 0x161c2fd84811722 0xc643cb86290702) (w 0x11fc381841f0e26 0xf9c2ed42f5883e 0x1174024804700a6 0x18043ab82190922))) (q (q (w 0x174c2ea85ab059e 0x8e408b82d50ba2 0xf9c3a242cf8632 0xb4422e84510542) (w 0xf9e18c85d30bfe 0xf5c18580131051 0x11741ed848088bb 0xf9c2bf821900e6)) (q (w 0x68456f81a70346 0x1c2c11c8117059e 0xd1420f871b0d42 0x1afc47487970dda) (w 0x110c27084450d5e 0x1b7447482f509ba 0xc8c41d8194859f 0x13e42e883510b4a))))) (q (q (q (q (w 0x1f842af860309f6 0xa2c07881531406 0xae405e80ef051a 0x110427286af05f6) (w 0xb3c45c8797087e 0x1c4a17ac0d90046 0x11b411c87030ad2 0x1e5c22086ed0e36)) (q (w 0xbd617a8023059e 0xe0441983ad1555 0x1ae435a86bd0c52 0x1e5c220841f05ea) (w 0xbd618c8023059e 0xeb615c88d90ca1 0x8c16780d905ea 0x20cc1ed835085eb))) (q (q (w 0x1b4c36d86290702 0xd4636b84dd0632 0x1b6c2b480ef0dc1 0x8a1f3c6d308da) (w 0x107c1a883e7075a 0x1e5c06c843f0882 0xb3c17a86b30dae 0x1e7439e42cf8046)) (q (w 0xb3c20f83f285eb 0xd4618c8834859f 0x67a1d6c1451259 0x42c1d68a071782) (w 0x260c4de82b704fe 0x139423689f1117e 0x8c167851501b2 0xfce44680ec87cf)))) (q (q (q (w 0x2b32223c3b7088d 0x117623e810b0f96 0x117427f89bf07e5 0xadc15980ff0b6e) (w 0xf9c2748515137a 0x111c222836106b2 0xd8601182cf01b2 0x110c1f3cb631379)) (q (w 0x8c167851501b2 0xecc1f343f391d2 0x209412f83f3112e 0x3641b083f90b3e) (w 0x97e01182cf0a2a 0xf6c56f877f0db9 0x107c0a788290632 0x52c41480fe829f))) (q (q (w 0x1abc1d6814f159a 0xfe4222829109c2 0xacc15b810b104a 0x13744748443137a) (w 0x8c28a825f01b2 0xecc44b414f859e 0x23d447489bd100a 0x53c158861706be)) (q (w 0x8c167851501b2 0x200c0518462829f 0x150c24c8b1f08da 0x97e28a82b911ea) (w 0x135425d89f70215 0x2c7c411825f0502 0xae445c85150882 0xfbc07188c884bf))))))) (q (q (q (q (q (q (w 0x2c7c411825f04ba 0x10fc15c89291172 0xb3c28a814f0882 0x2a920a7c02301b2) (w 0x36212fc9250066 0x22167c14f0cda 0x211450d875b04be 0x77c167846d09d2)) (q (w 0x267a167c14f01b2 0x2043e68837090e 0x1400383b9072e 0x8a2040c14f059e) (w 0x77c04b8401134e 0x14dc47484dd09c2 0x2060a780d90102 0x20415c80bd1249))) (q (q (w 0x206011814f01b2 0xacc15b80c50215 0xe5c331800904be 0x8a2062c515120a) (w 0x2d5c55d859f111a 0x77c48280c508da 0x20406c851513a6 0x2912011c023029e)) (q (w 0x20601188550886 0x1182062c3190785 0xc6420540d98632 0xb3e18c8408829f) (w 0x117a1b0c319080d 0xc6422d43b98632 0xf1e18c83c68787 0xf121e4c3190791)))) (q (q (q (w 0xc6420643c58632 0xfce18c877e87cf 0x1cea200c3190e9d 0xc6432a44078632) (w 0x102e18c874c8813 0x3a206c3190cb1 0xc64428400f8632 0x15618c8054887f)) (q (w 0x12b2223c3191189 0xc6439f445b8632 0x117e18c89de88bb 0x257a0fac31903e9) (w 0xc643a344618632 0x124618c890a88ff 0x2932256c3190c85 0xc6432744f98632))) (q (q (w 0x15a618c856a8a6f 0x25222b5c3190e71 0xc6456945878632 0x12a618c84a88b4b) (w 0x2c2a24bc319092d 0xc6459245d38632 0x17fe18c87aa8bb7 0x213a2cbc3190b2d)) (q (w 0xc6458446438632 0xe618c80388c9f 0x275a1b1c31906c5 0xc6459d46518632) (w 0x196618c884c8cab 0x14c2128c31904a1 0xc6428745318632 0x15e18c80568a1f))))) (q (q (q (q (w 0x75a026c3190099 0xc6429a41d78632 0x148e12e85228633 0x6a29ac5f1078d) (w 0x145c4124027804e 0x161e05a85868cc7 0x28e4158825d120d 0x19b412e83a48cdb)) (q (w 0x17821d2ca39147e 0x1aba35ec3e907da 0x29442a3472189ca 0xc242464739849a) (w 0x259a184c49b122e 0x108c1dc448d8132 0x26540cf473b86e6 0x128239ec16501ae))) (q (q (w 0x180406c473f88c6 0xc74431822a8e8f 0xfe412c83d70a92 0x1b0606786c08e9b) (w 0x10fa2aacaf30aa9 0x15cc18c474f82b2 0x120e55384828633 0xa3a3a8c9450dad)) (q (w 0xd0202fc1dd00be 0x106a3abc0d500c6 0x3ec44082c901d2 0x3ee49281df08da) (w 0x104a3bfc1230611 0x8aa209c36f09be 0x120e04a80cb0906 0x26444c98105025d)))) (q (q (q (w 0x2eec48f859e825f 0x1e5e1c383508f27 0xcfa387c2f10e1d 0x16dc2b0433f86a6) (w 0x20940c2810a8b6f 0xb3a3d5c547040a 0x27dc48347cb815e 0x1f4e0e786cc8f9b)) (q (w 0x18ba3f3c05d01d9 0x1aca317c117039e 0x21da3f8c67f00f2 0x11f4236434f869e) (w 0x203e27086ae9007 0x147c1cdca450735 0x20860d6857c903b 0x40a411caf111b5))) (q (q (w 0xe1c1e44833819e 0x1404988ee906b 0xbbe1778474906f 0x102241dc5f10791) (w 0xcdc20e47a38f46 0x12c6258840c909b 0x256a427c4250d3d 0x4240df4205840a)) (q (w 0x97428c41bf820e 0x214612e82dc8a33 0x198a435c61f0819 0x23dc2cf466392e6) (w 0x21ee03481e890ef 0x42a441c427029d 0x27fc10189431536 0x14844ff489382be)))))) (q (q (q (q (q (w 0x4e424a48978212 0x22861088310892b 0x101a451c5e70815 0xa8c53248a7847a) (w 0x22be07b826e8547 0xa2a258c3290961 0x19455748b3930a 0xe7245ac28b0a0e)) (q (w 0x22de1d9841100ce 0x143a45cc42510e5 0xe4c0f4450f8e5a 0x1714204472d872a) (w 0x15b42198872917f 0x220e05a8882918b 0x14d617885350815 0x155246ac7c70681))) (q (q (w 0x139402645558532 0x236e1598b6291b3 0x237e07681250f09 0x1e7412848e18456) (w 0x195c318886691cf 0x28bc4a148ed956a 0x219c47081d5152a 0x159c25a86570c62)) (q (w 0x237c40a84e109ca 0x23b40cf48f9838e 0x219c47c815f056e 0x139427086570c62) (w 0x7540e388df102a 0x208a433c567096a 0x159c36e84b51342 0x95c085815f045e)))) (q (q (q (w 0x237c0ea88e110ce 0x1e822b3c8df045a 0x23404980090f0a 0x1e862b3821f0ace) (w 0x15e02b82b10a81 0x15c25a809311b1 0x2a2202bc56709ca 0x159c02f805713ce)) (q (w 0x59444540578f42 0x159a02bc56700ae 0x29f2433c7a115ba 0xa1c08188650416) (w 0x1e842b38223023a 0xc3c2881700ae 0x40e433816509ca 0x1d04229880b0e05))) (q (q (w 0x15242a283db0faa 0xa340c5810b0292 0x75438984e708ce 0x89c270819f038e) (w 0x139438c870b0206 0x25c3c286f9102e 0x15c3d0856700e6 0x219c0b280070006)) (q (w 0x40e43584b280af 0x114e360816911a1 0x10fa2b3c75b0831 0x160c4ab443f839e) (w 0xc8c2504583878e 0x35442583408eb7 0x8405647a1800e 0x2b60028a1e8043))))) (q (q (q (q (w 0x270a405c2b91729 0x219e1468907006a 0x279a435c2b9110d 0xedc4de488782d2) (w 0x236611b821891a3 0x14a246fc2b70511 0x224425082e30646 0x10ea294c1d503be)) (q (w 0x24ec59e443b8c62 0xe7c1d8854691c3 0xf8c32f43b19532 0x120453483c48cbf) (w 0x67a476c6570ee6 0x20d247cc9e11572 0x1d4436a483585e2 0x1c0236fc6df0ea3))) (q (q (w 0x1aa2382c70513a2 0x1a9c35686ab007a 0x1d2c24046a78d62 0x1c2a354c4b501e2) (w 0x1be43898703007a 0x77c03981c70e32 0xe201ec09707b6 0x12d422e46ab96ee)) (q (w 0xdfc48a46ad86e2 0x1ab407c8a3905ba 0xdfe18f84a10292 0x3f2355c8c90d55) (w 0x12d435486df15be 0xdc43382910d56 0x33c0ea837f06de 0xf42a489cf0a8e)))) (q (q (q (w 0x1cc11184e70d4e 0xc10f81c703be 0x102a1bfc0971116 0x28e45bb46a9896a) (w 0x18cc08580390292 0x15241bf85f10d52 0x7540e386a7007a 0x139c067821f00e6)) (q (w 0xf60ef80971116 0x25c1bfc0850351 0x42a01ec4e3007a 0x33c10f81d50c66) (w 0x23e427446a79116 0x1dfc111821f03aa 0x11c444580030d4e 0x1202353c09703be))) (q (q (w 0x6a435286ad896a 0x20cc08581611546 0x25c00184e90612 0xf43538471010a) (w 0x77c0ea82231116 0x224440580fe8d63 0x62c08581490372 0x5940cf81110317)) (q (w 0x7540ef86a70d62 0x2140018223043e 0xf601e888b019e 0x6e627983870e09) (w 0x25121b1c3630dcd 0x1be435485f10352 0x1aba358c7190e06 0x5a427086b10d56)))))))))) (q (q (q (q (q (w 0x25c03981df007a 0xf644580cf010a 0x20f406785b50d4d 0x222c01e81df012e) (w 0xec447087ba8d4f 0x7742fe83091066 0xc111821f03aa 0x33c2da8471010a)) (q (w 0x77c04b883d1012 0x1cf2184c88b007a 0x9fc35383090316 0x214067803d0aa2) (w 0x87c0ea81df012e 0xe8201ec88b0006 0x524294418b876a 0x77c44884e5033e))) (q (q (w 0x594111821f03aa 0x2d2416942239116 0x62c2a3427f8dba 0x6844114309927e) (w 0x8ac55b8b188763 0x7540ef810b04ae 0x7641254529807a 0x4fc3d6810a8497)) (q (w 0x16d603c83c68aa3 0x1fbc11545fd87c6 0x3ee01b80fa8d4f 0x254a01cc0390d5d) (w 0x14bc01c46ab8a2a 0xeec02d806c8a5f 0x148415d894d041a 0x1e4c33183fe80b7)))) (q (q (q (w 0xc8c24d84df08da 0x2574566859f014a 0x198e12781070456 0x1d2c1b783250b0d) (w 0x130418f831b0e06 0x1a8436680091596 0x1ea458a431b811a 0x119c18d8229038e)) (q (w 0x14242ac851f0e32 0x215c5bc8291057e 0x1abc16e8a371782 0x4f409181430ea6) (w 0x1c4c331811d0242 0x83c37686cd09be 0x2ddc297424f849e 0x93e297879d049e))) (q (q (w 0x168a18dc79d0a5d 0x42c53c82bd125a 0x139c2718b77086a 0x93c07c852f0dda) (w 0x29e2127c31b04a6 0x2dd218dc4e31732 0x28d452444358a42 0x14660ec8afb0a32)) (q (w 0x1922128c54104a1 0x754124865d09ba 0x15c127424994e2 0x226437284128a83) (w 0x4f45e5818d0c66 0x192401e822b150e 0x94c2d186ed09c6 0xac42a0852f0f3a))))) (q (q (q (q (w 0x2ddc01c452f849e 0x3ac14345418a5e 0x42c1568a77032e 0x14942948227023a) (w 0x9441298541152e 0x218a0cbc24f0a5e 0xf4115424f890a 0x12161298a4904a3)) (q (w 0xf62292c3810189 0xbfe17f83970122 0x14a600c80171029 0x14be02f81850de5) (w 0x150640b81850aa1 0x20b22a8c6f30011 0x17c031852f15ca 0x1504492405f800e))) (q (q (w 0x14be0ef8229045a 0x19440884890d91 0x1402f822d0a5e 0x137c376405f83be) (w 0x77c116848908da 0x156606988808a83 0xadc3bb853f07ae 0x42c294852f00be)) (q (w 0x8a409f8501040e 0x1562319c1df045a 0x2824138455983be 0x13a42ac848d0a7e) (w 0x42c3198aa515b2 0x4fc297805f0252 0x8a42808207045a 0x17c0cb89f303be)))) (q (q (w 0x27ca2a0c5410a5e 0x8b42978541024a 0x2b0a2a0c05f03be 0xadc15a8b33019e) (w 0x17c0ef81970212 0x27c44e4812c856b 0x4b6083820b1652 0x205c0ef86c101f5)) (q (w 0x82e27186ec81f7 0x82c4f980fb0011 0x65c0498097025a 0x150415a805f03be) (w 0xbf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,195164521971718),(7,827042477460455760500823244872),(10,6899911046515666509959),(16,65289410679054060817121415),(17,1094496220117393614),(18,515043509127709528072547041414),(19,495235863741076723981301710983),(28,106115154428032),(30,1121499123834839191),(38,1117019163707097216),(42,846853145309220565352855535686),(43,12550856879),(45,5132066182200896750109936692953239),(47,1094478625850712142),(50,133605830647955),(64,69521389070625237620080840),(85,616559126632667573607482916999),(86,98416626655370),(96,842269349062525062),(97,599232500292500697545736077446),(98,1540279456911474758),(99,13825679441),(100,69520134534379144305860742),(108,193522637144144),(111,111829881547431942942285874),(126,70373106745392),(129,576519582752784426),(136,6936818045462168944774),(149,616564265785070719723181252782),(151,5111642646223766930734879345967238),(160,109962371203209),(166,15638143161),(167,1558296054712582170),(170,11142099159290017587238),(174,32038452888361113923944458),(181,626468692609219500911581560987),(182,13824811025),(190,47189460052425859839010432891090083866),(197,1103514964244193426),(203,12953509966),(205,8929093428670369226921),(212,14362542169),(215,11806492734451232350225),(216,1918682085339255078928),(220,7505090787060335931266263843266610),(222,106114953126033),(223,105565264421038),(225,105564995960976),(226,986402681496641734),(228,17833685210871661313736710),(230,11437247068317056942099),(232,282266651374322594358569009170),(233,11289920815357093109783),(235,66196141802131443239542806),(237,1094478076094881946),(245,569508639874179046496250413171),(247,6368958884011645846577117779017768),(249,1053939631262097546),(250,562998336295403549),(258,136904768463029),(261,1892430),(272,1139547610493149365),(273,76171513956544093009338519),(274,15906685155),(288,1035913683048046683),(290,8966153571994233585811),(292,9334921798841735225518),(293,1094475326912929942),(295,128106528039079),(296,9187320823005027131558),(301,106115288629401),(303,1094478076094898315),(304,1139531116141191322),(307,1121530463137374361),(309,1116998273120780440),(311,1116994424628682904),(319,11807051219843796697136),(320,9335174031210683580598),(334,14314948153214964662301),(337,15090877872899011051560),(352,9335174031210683146397),(353,1135012671898730652),(354,9187347846252058771629),(355,1040432681274458250),(359,1558296054712647706),(367,216059672625224),(373,576508586361430038),(375,13208337187768711700553),(378,16644243548),(380,936862535504175239),(383,8966158069548157690003),(388,9187568539678109270162),(390,1035947225669755014),(392,108816532174561988472799270),(396,9335043359741414219832),(397,5132066186432210919250982914605224),(399,136903225057464),(405,856689267197407851383156326406),(415,995415378242396298),(416,8634062630277010899082),(419,1630361895557636173),(422,1639378441399312428),(423,1116998272919207993),(424,576511335945879578),(432,1558296054712647754),(433,6937153602761000305435512970862614),(437,12322906976431257542726),(445,116562259992721),(446,11142297321521979711530),(447,117660026331225),(450,38689869442725882091987023),(453,842273747645841542),(454,130305953980587),(461,599232500292505204447992463560),(466,626472924439766858985140256943),(470,9335174031210347634857),(472,97315369525304),(476,193522637176912),(481,193520221225040),(482,1540279456911474710),(483,1540279456911376406),(484,1540278906820018198),(487,1581084),(495,8929264569304701395113),(499,1558295504352788506),(501,1187864),(503,130304208887976),(505,414379548592275504),(507,297140369993872321539377389615),(512,576491542320398358),(515,576527280542253112),(516,3408000),(517,3506304),(518,3473536),(521,995409880751325339),(538,1139547610627449013),(539,10403078237),(541,127248630037924704332562482),(542,1139531116342124698),(543,4722884429266077171738),(545,8486497687635838484680),(547,1504253408134668358),(548,1094495120471548054),(550,68727262109756),(551,34760011924705551545983001),(552,1585333595462557769),(553,73148682898672904771354763),(554,599233709255209296722970951818),(556,12765628834750780792858),(557,544986136809275417),(558,8590655568),(559,562985691509047338),(560,12765561280206010277917),(561,128107534688406),(565,9335174031210683621558),(575,4722884455657577693222),(576,8590688344),(577,7932942225992777425031),(578,1121502422638190758),(582,972895730905047175),(584,576524531696156754),(585,13208413748962376736809),(586,3874275662226906292268),(587,4722848401019082522671),(591,1117020816129319062),(593,13355929156955920621615),(596,63145347830456800377835441619514777626),(598,544999332492476472),(600,4722852930459380867114),(602,1572993),(603,9664323631),(607,69521167552047272040751238),(608,120960977592459),(610,8670992152169519997106),(614,1094495670428688586),(615,4021867631414115401768),(616,1639378441399263276),(620,56826413437437686773571754),(631,113813011087441),(636,35737819283481),(642,1094498969097773234),(645,981890282352779328),(647,7018312956572696246457826399485978),(648,63140926257734053179022696360545189960),(652,9187573049873598439605),(657,1121515068766822581),(658,1540347076943732806),(659,15503327313),(660,1094484123408851079),(661,9298276039463032750258),(663,1094477526070411414),(664,599233709660938544266187636774),(666,4722830402015615115286),(667,576529479565672540),(672,1094477526070378574),(679,977398781045178520),(680,846779544417419398),(682,4722929492202868973627),(691,9150688562879261024410),(692,563016481593065532),(693,576493741612089370),(698,105563585749051),(699,213856219643910),(700,2941243),(701,213308745809960),(702,224853617901608),(703,3449143),(704,14698111110),(705,284752808613717738307371589654),(706,3547451),(707,27808651491857247890653213),(708,3186959),(710,3514649),(711,3186971),(713,3514653),(714,1139547610359202005),(715,576493741612023834),(716,220455571390504),(717,222656742391880),(718,3350823),(719,1139547611231617208),(720,3350835),(721,1121502422705299632),(722,8120893520),(725,3383607),(727,3547439),(728,1139544861915447469),(729,14429905050),(730,12617969311017995788313),(731,76473745668173272511332504),(733,3383643),(736,3547447),(737,118207567044691),(738,3416379),(742,8965964399368870273158),(743,8389353560),(745,70374851739677),(747,3547457),(748,118761685926023),(749,4722884455657577725994),(750,11585118278274758623261),(751,14832107608),(752,224306009833544),(754,3481935),(755,3514703),(756,186372858675272),(757,3383639),(759,8486322008206566809616),(760,3514711),(761,118209849516198),(762,3416411),(763,3514715),(764,11806492703664504242205),(766,1540278906014588953),(767,576487143736950822),(768,3514721),(769,96723215973969597569703984),(771,66524816007216),(772,3383655),(773,34758831188952051322503190),(774,3449191),(775,3481959),(778,120960977551547),(779,1139544861982597307),(781,118210050629767),(782,3416427),(783,3481963),(785,12618090910408166268998),(788,4722848418613416312911),(789,11585073225236054728730),(790,16644751449),(791,2353044271366085089298874074783786),(792,3449203),(799,76473745663672971553325268),(801,35738087718941),(802,7084252354570109820987),(803,36573880323514957748928556),(806,1117012562409136157),(807,4722884429816101527578),(808,1585337445967921181),(809,8486484158686758821927),(810,871585959134110393705593700480),(811,3440768),(812,70377133506589),(813,299616854830509825973505589292),(815,684626314170916880),(816,73450877460084016599351430),(820,1139534962821079154),(821,981897978128842833),(822,626472924439766858985140256938),(825,1558295504352665629),(826,128658297176111),(827,10201276503),(833,136353804386393),(836,126456051392551),(838,136349643120727),(844,963856092365529116),(847,193522637176920),(850,138553096110173),(851,62871780481835524919836807),(852,3506368),(853,9335174031210616160433),(854,12885655640),(859,114852675792881974466011165),(862,224306345377817),(864,129205167079563),(868,73450729886136376067539078),(880,1116998270905163831),(889,103366643605651),(891,9298280542513239957673),(893,963883580156223566),(894,1135024764043100249),(895,113813010128967),(902,8929260079443331440723),(903,9150620954450769600583),(911,138553096020061),(912,1892398),(913,73450766923757856256327884),(914,1504246261309063238),(915,9335174031760506552529),(916,118761685925959),(917,2941231),(918,8080642294215360282803),(919,16644243545),(920,3449209),(921,8486466157489234174016),(922,73148092607368896418365574),(923,8966176068551893532811),(924,1121515066753458342),(925,1585337443686146125),(927,1049465171444301974),(928,134706416558269),(929,869297544769192109),(930,3099395317540793450536),(931,235853834813520),(932,100615380738099),(933,14631010397),(934,9187514494831434080406),(935,4722848400468722704410),(936,846816881224440323224990384150),(938,1094477525801844870),(939,70730241049204429214081162),(940,8966104026351018393747),(941,128108541452456),(942,1059731987519132603201716969498),(943,837771247731761298),(944,139104596893867),(945,2629947),(946,1121523864993988761),(947,1139547611231568050),(948,129207382007947),(949,4612095889978306289712),(950,12282183815),(951,1445686270402904086),(952,38688024552122086167093270),(953,3449175),(954,139103053766856),(956,3416445),(957,8929206034605582499975),(958,1139516821147631770),(960,14698373270),(961,102814740201606),(962,12550627462),(963,12550586507),(964,18136064262251954405949466),(965,18136064257745605194104854),(966,1139547611231699122),(967,2842967),(968,34760011924706101771681818),(969,76473745663672971351752855),(970,1139547611231748312),(971,4722884447410435317786),(972,1134992872366907451),(973,9298212941231439749181),(974,2031745),(975,14698070155),(976,8634062628076712738963),(977,576524531696025650),(978,11806492703664302841873),(979,111829918476942290041921591),(981,1121530462130905259),(983,15436898479),(984,1693419988129865753),(985,4722762847470978908182),(986,3416435),(987,7505387898412236316570225952514146),(988,927847086018789423),(989,120960977617083),(990,14429667475),(991,1261591),(992,13208332681418425950255),(993,13825605679),(994,139102985822269),(995,14698569875),(996,986406529451647123),(997,1558330689396105298),(998,8929070911222122463402),(999,990912328639144083),(1000,193522167308361),(1001,102262299353139),(1002,1103514963975757970),(1003,74960485199096212155089048),(1004,1950091627960090666),(1005,13825605713),(1006,1139544860908855483),(1007,79169199677487),(1008,95667175825457),(1009,626468390119366052937771147402),(1010,12013715603),(1011,10067550355),(1012,1094495120404332698),(1013,118211594215559),(1014,121510599164104),(1015,936862535503896711),(1016,7084369463005371957271),(1017,14698070163),(1018,1139547609419391129),(1019,968389382498336903),(1020,1116998273120706712),(1021,121510196502728),(1022,76171514204267913521299656),(1023,121510733439126),(1024,136903694680169),(1025,15705383139),(1026,1121530463070650568),(1027,1058466323049431179),(1029,139100771664029),(1030,8486326530506415587462),(1031,1925166),(1032,1859759),(1033,1139544311555645621),(1034,1094477526070509718),(1035,1094477526070542490),(1036,869297544030929050),(1037,9039899997201130422428),(1038,42041886293353041494925658299154677960),(1039,1139539913039519898),(1040,15089729414860783288337),(1041,70373106712624),(1042,136905573990569),(1043,118211594494102),(1044,995408229403074696),(1045,120410617782426),(1046,1094498968359362743),(1047,101167352160403),(1048,120410953146502),(1049,1139513522344231051),(1050,103367400792108542871592982),(1051,1089973376687325319),(1052,68725584314442),(1053,1932092074401251350),(1055,120409141239986),(1056,8633918497494601515146),(1057,134702725243050),(1058,1099011914909311159),(1059,9003105611335123452051),(1060,9150566928850178768986),(1061,1053958323832209555),(1062,1058466323049865370),(1063,1585337445967945816),(1064,1121502422705283248),(1065,93700237342158465247223858),(1066,8486475169637500305608),(1068,8486331036855090659496),(1069,133605160050835),(1070,1094498966614499475),(1071,118761685901447),(1072,1139547611231781084),(1073,128108541313191),(1074,76171514204267911373553831),(1076,1058466873409683661),(1077,139100771729565),(1078,5050924176174104597016547096330392),(1079,986403780672577675),(1080,221207),(1081,8590688336),(1082,1040450275608510671),(1083,9335174031208602861721),(1084,101167352135815),(1085,1089987120515678387),(1086,101167351906343),(1087,9335146996416430424203),(1088,8966135553199758000274),(1089,1558295503815794717),(1090,1139544861848600780),(1091,129205234262155),(1092,224308761436232),(1093,12282159242),(1094,119861331779735),(1095,1040432681274515591),(1097,5132048863432168478759510655492267),(1098,981886983818403975),(1099,1139547610627408053),(1100,1139540462862344379),(1101,120960976576539),(1102,2842752),(1103,1040449725516931207),(1104,7302553858654304744000000899833896),(1105,2744448),(1106,136902151184556),(1107,4722911482202137485337),(1108,102266997989527),(1109,1540278906819895321),(1110,85222285721734),(1111,1116998822876594349),(1112,1418683915904180253),(1113,8633923006042299809964),(1114,601707171555927807610074914994),(1115,121510397894811),(1116,70377133531216),(1117,4575283464424284061736),(1118,8929206035155875692742),(1119,2580608),(1120,972895730301067417),(1121,1139544311555596466),(1122,8389263389),(1123,76473192009122789901680778),(1124,1139516821147566234),(1125,76473524199153047258488986),(1126,3357703773920434716701),(1127,1040450275608289415),(1128,76473561097148644541825180),(1129,8929066404872709161106),(1130,8634062628074497925258),(1131,846779546028187787),(1132,11437274089914821189654),(1133,139100906021032),(1134,8929215044004330725581),(1135,1139513522008727722),(1137,70729097265498520244568235),(1138,1666466566462398514),(1139,16644579511),(1140,121510666248348),(1141,1094477526137757862),(1142,8080367529002049134614),(1143,8929061901822569136274),(1144,1089998115900416135),(1145,1121523315238314134),(1146,136903762043084),(1147,136903761952921),(1149,103916265373864),(1150,11806492736650255753272),(1151,1441220604597854256),(1152,1139539913106481325),(1153,1139547609687875765),(1155,8929070911221921120426),(1156,1090000867967975594),(1160,968376736504135827),(1161,1612416766616059942),(1164,1103514961828012178),(1165,9335174031210750632136),(1166,130306826453197),(1167,9335174031209609765079),(1169,1139547611231699154),(1170,1094478076094898330),(1173,869297544769175725),(1175,9187568539678377894089),(1177,121510599155912),(1180,851282596369686674),(1182,13355924648406880313355),(1183,1089990971155439762),(1184,1121530463137489065),(1186,12618090910408166268950),(1189,1072111691360620170398830813226),(1190,1139547609419415733),(1191,1121523865128444088),(1193,1139544861848338609),(1195,11437499272096421175318),(1196,106115020234926),(1200,116008611299462),(1201,972895730300936330),(1202,14429667463),(1205,1747432393037717551),(1206,11806492703664504217625),(1207,120410617757883),(1208,102816485294234),(1209,133605831155925),(1210,37782289530702285125312529),(1211,10336018579),(1212,14698094739),(1213,981904030141407378),(1214,1094478076094881962),(1215,1094478076094660755),(1217,1121529913046163637),(1219,103366643761299),(1221,968388282987135111),(1222,1139531116342476954),(1223,120410952777862),(1224,9298023808193931870364),(1226,6899906535768877908119),(1229,98416425255046),(1231,8486470663288824971398),(1233,1094498968963571890),(1234,73450582456316567458594962),(1236,15705333967),(1237,8929066404873044705419),(1239,968391031765778567),(1240,73147133372170714242826386),(1244,963870386017198219),(1245,11437499272096421175334),(1246,9335151499467107565724),(1247,5132053817913626334644123978662043),(1248,12282183818),(1249,101167352037514),(1250,1089992620221554834),(1251,1099011915446534322),(1254,12349530259),(1258,569517103203583678677785837703),(1261,120409141239978),(1262,4362567736),(1264,106114953126063),(1265,70729134154481968390389898),(1266,120409074057386),(1270,532370438769445160685260710023),(1272,134156727500975),(1276,76473487157030168680571050),(1277,995415378779332754),(1278,76473560948512811589664939),(1279,1139544861848338604),(1280,1139544861848338603),(1282,1139539362880913579),(1283,101716571013289),(1285,1116978479696125980),(1286,1117012564556595289),(1288,75264598406562216347639958),(1289,981886983817895994),(1290,73450730012249808406995078),(1291,14429937811),(1292,986406528444915883),(1293,968374537145409671),(1294,73146948904731627220058258),(1295,98416626581638),(1296,118210050842763),(1299,120410953179271),(1300,1139547611231781052),(1301,842274847292006575),(1302,1139513522210095274),(1304,788223404620783751),(1307,1121530463070388391),(1308,1139516821147680944),(1309,1139547610761617589),(1310,6174736449),(1311,9335174003719671251113),(1312,9187577554022981533865),(1315,9187460452737296728210),(1316,1121502422369714342),(1317,128106997809320),(1319,134704335896755),(1321,8597218685024632193230),(1323,1094503367748239538),(1324,1139516820946280621),(1325,96768768655403),(1326,118210050842758),(1327,1121514518809747640),(1328,1044952773643403353),(1329,119311374590104),(1330,175926223011896),(1331,73146875099735434166681735),(1332,120406858768467),(1333,13208386729564038815782),(1335,74960522106096258035064984),(1337,9298086840444423741521),(1338,927827294809628700),(1343,10537320595),(1345,9187577528183787217046),(1348,828762948495360138),(1349,14698340499),(1351,13355924648408021327914),(1354,842273747646120104),(1356,1135041812513841332),(1357,1121502422705234089),(1358,1099011914909573335),(1360,1058466323049701515),(1363,1094477526137757831),(1364,9335169527061367193780),(1368,626472622319213121990771024044),(1373,136901614297260),(1375,1094495120404078731),(1380,8486430115490425069607),(1382,1139547611231748280),(1383,4427691501835755520040),(1384,1139516821147631786),(1386,1094495120403939478),(1387,1094502817254269082),(1388,8966176069101918019757),(1389,10336018567),(1391,105562780344367),(1396,1441218405574606873),(1397,828762947891437703),(1399,1914089222441812010),(1400,3383424),(1403,96768768688167),(1404,1139547609419489461),(1405,1121529912375124149),(1407,921139219441970303187357696050),(1409,3539072),(1410,70373106745400),(1411,1139547611231649980),(1414,9187577545777181294761),(1415,950361788171845811),(1416,963883579619328047),(1417,1089998668676251814),(1418,11585037196439035723823),(1419,68723839295536),(1420,76171514204267911373545639),(1424,76473745605103084304244904),(1427,886401339703391376240919511078),(1430,1135026965750415424),(1431,1135043460169924701),(1434,11806492703664235683857),(1435,108202661326189092844003375),(1436,76473745605120677899600041),(1438,9187577548526832779416),(1442,9150404794861318774800),(1444,138548934615101),(1447,11807051200050707832888),(1448,134702188298408),(1449,8707655931444491026493),(1451,9335147005211651268781),(1452,1612413468081176614),(1453,8634098644228005576842),(1454,1121529912375025817),(1455,13872496536164938293303),(1456,9003105606937009922230),(1461,98967926169768),(1462,108203104088588605979025455),(1466,1139544861848379573),(1467,2064513),(1468,128655343083563),(1472,126449676312647),(1474,1116994972370542650),(1475,9187523499831867146419),(1476,16912711773),(1477,579421832517504857892526833799),(1481,1035911484024758359),(1483,14630756445),(1485,626472924476808980763803721880),(1487,69521167673662056447795350),(1489,16913219677),(1499,1040450275608486038),(1502,1139544861915488429),(1503,9150553451042148909206),(1506,1067450430144184464),(1507,75264672044902129350328464),(1508,623997044361362731071933178036),(1514,986402131471908998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568235,get4 s2568235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c12f80930aa1 0x1624309405f8a82 0x119c01583110096 0x1ba40d381ab0bb6) (w 0x8b40868129032a 0x54c296800b1116 0x2c0c2d786d30dde 0x65c25a86570c1a)) (q (w 0xa2c01986eb0f06 0x2032025c28902c6 0x231434a40fb915a 0xdec5028b4f0e3a) (w 0x175c56f804f06e2 0x4405e8b030bfe 0x3ec049822d021a 0x12c2718859045e))) (q (q (w 0xcc0b18183030e 0x12d4145828902a6 0x414357805f032e 0x96447b80208023) (w 0xce21c88dc8043 0x1db2025c10913f1 0xf8434f40fb81a6 0x61e1288226825b)) (q (w 0x1492113c0070fc5 0x95c0c3425185e2 0x1bcc07642b58242 0x14962b686508623) (w 0x213a2a0c56f11f9 0x97c2a845598ada 0x32600280c88aa3 0x6ba2c4c0070ead)))) (q (q (q (w 0xccc0b541af8ae6 0xcce171844282d7 0x1cd2221c56d0cb1 0x141445a4573819e) (w 0x114e00384528a0b 0x16a13fc4b504fd 0x14f440e405b84ba 0x184e0b388928bb7)) (q (w 0xb4e16584b505a5 0x1552298c4b50a61 0x93459045558ade 0x8604480208adf) (w 0x176a045c08b0e99 0x126c23645db8a2a 0x192627386ae8c67 0x28a2037c0e100dd))) (q (q (w 0x236c173856106be 0x38628a849b0932 0x94c24d8acd07bd 0xc7412743df91ce) (w 0x11b45cd819a849f 0xf7e473825307be 0x1abc12481bd096d 0x94c0cb80571472)) (q (w 0x17cc1ef424991ce 0xf7e4738253023a 0x13841ef84350215 0x11435780f714b2) (w 0x9244738253032e 0xf7e07c86708493 0x12de5bb82498492 0xb142d182ad0215))))) (q (q (q (q (w 0x12dc01c42c591ce 0x15122f9c4e10073 0x66c10187390eb6 0x139412482531792) (w 0x239c2428a490072 0x27844f185a28337 0x66c28c84850be6 0x66e473803909ca)) (q (w 0x24473825310b9 0x1394236819b024a 0x20bc00444858072 0x94c124848510ca) (w 0x66c09288e709ca 0x49601c84e10072 0x267c0cdca4f146d 0xd9404b82290456))) (q (q (w 0xc4738253032e 0x231434c4485824a 0x3dc28cc45d0dfa 0xd9412484b70fb6) (w 0x12160798485032e 0x47414382d90589 0x9243c381650446 0x33c4738253030e)) (q (w 0x1cdc2744223824a 0x33c1118bc710ca 0xd942428187146e 0x9244738253032e) (w 0xe2092c0f9024a 0x172a01cc12509ca 0x25d438041258e8e 0x65e58a87170cde)))) (q (q (q (w 0x1b2c0d5842507e5 0x4940cb86d10cca 0x11745398480824b 0x1ed40dc870c832f) (w 0xe0416741ab8f46 0x88e15c85cc8373 0x9261cb81e30a0d 0x2c1c430818f0215)) (q (w 0x1b7411c871a84a7 0x63c43042878d7e 0xaa436842c5960e 0x312167c7990d26) (w 0x271420e40c585e2 0x2e0437644858836 0xf544568418896f 0x13341c985d9067a))) (q (q (w 0x1be0378020899b 0x2222274c7e101f9 0x168e34f80d906ea 0x9dc016817702b9) (w 0xc4c0be402d84f2 0x5de55386c882bb 0x7b20bec0730801 0x21f423c45cd80c2)) (q (w 0xe5c17f8a568be7 0x145441242ff83c2 0x12d444e850e8ca3 0x19660ac85968a1f) (w 0x171431587c50f4d 0x8dc36b465d8f6a 0x194408546638d0a 0x1c0c25887128ccb)))))) (q (q (q (q (q (w 0x12d414382d08963 0x1c4c06f870a8cdf 0x37e37c87190e06 0x11ea349c259111d) (w 0x1182179c2f30232 0x11861c389450f1e 0x19aa34ac0051429 0x120422e8a75084e)) (q (w 0x25ac0aa857a8cd7 0x7320aac231046a 0x4d423b407b80f6 0x194447d41358276) (w 0x151a0e6cb070b3e 0x15b429b469996c2 0x104407189bc8a6f 0xecc034875f051a))) (q (q (w 0xb1428a89230f1a 0x624112826f0e32 0x1044222418f831e 0x9be2b084ff0766) (w 0xdf2358c3e108b9 0xb140e646c982b2 0x76e15681da839b 0x28fa365c2ad12f9)) (q (w 0xeb6365810b075a 0x1172368c25915d5 0xe436e46df86ee 0x1bae1b2805e8dcb) (w 0x740a581d504e1 0xe400d822d0456 0x1c44154869c803b 0xdbc00b86a683ab)))) (q (q (q (w 0xb841908b8a802f 0x2b7c41143218006 0x8bc3728039096a 0x6ac20446a78c92) (w 0x10243da80de8357 0xe425a84e30ddf 0x1bf607d836500be 0x1a9c37e81c710f1)) (q (w 0x1f8441146a789be 0x196a380c22f0dfb 0x14e438c817b075e 0x91c29d8ae91046) (w 0x2bc43208b030bae 0x91e22e84810696 0x1c1c21380f10d45 0x120435386e5048e))) (q (q (w 0x1a2c07d8039096a 0x3d4375870b0d06 0x24c00e42478d4e 0x1a9c12381290606) (w 0x12d426f86ee803b 0x71c55380fb0072 0x91e00e82b510b2 0x1ed40e384df01bd)) (q (w 0x77c01c84b50812 0xa4400840df81f6 0x93408580df160a 0xe425a8247045e) (w 0x741b282b50dca 0x82008c4e709c6 0x76173844b01ce 0x6441ed82910249))))) (q (q (q (q (w 0xd741ad8549082e 0xb9c52581c306b2 0xdc41b6831f06f6 0x5cc3578039096a) (w 0xb0a010c00309be 0xe40e1819101de 0x3d4008800302e6 0x5c26f835706aa)) (q (w 0x42c43285170042 0x28dc52782030636 0x22411481c70252 0x1b9400886d10242) (w 0x106206fc25909ce 0xb9c1a1806f003a 0x145c010801701be 0x80c18d810b10ca))) (q (q (w 0x8a451b81c7149e 0x1b44094812109be 0x14372808904b2 0x7627380110006) (w 0x1b32010c0bf059d 0x2bc01088bf04f2 0x1a2c1f18a3c8043 0xc6c0108419083e)) (q (w 0x292c52782030642 0xe425a85490a8e 0x137c00886f90dca 0x139c42c81c7003a) (w 0x8420c406f89c6 0xbe42a28343149e 0x71c001831f0646 0xffc525894e8043)))) (q (q (q (w 0x107c17080208113 0x1514101831b0902 0x1bc1ed80890646 0x1b9401c84b510b2) (w 0x138c26f84e70022 0x3c42ba401d803a 0x12d437e8b050d9a 0x1b9400e822f0072)) (q (w 0x270a00ec4e70022 0xc00e812104ae 0x860028a66803b 0x270c1148863170d) (w 0x271a037c4e30006 0x2ac29f821d09be 0xc0437584e300de 0x12341fa80990fee))) (q (q (w 0xcbc173406f803a 0xdc400b806f0ef6 0x12341fa8099135e 0xe425a845d003a) (w 0x1c0400e848d07b6 0x5e0c98039096a 0x11741b881c505cd 0x26bc3bd83db07ea)) (q (w 0x12d424680990602 0x2d4a037c01d0072 0x22616a82d10342 0x1754300871f0d3d) (w 0x1fec1aa82c50112 0x23d41bd803b1316 0xe4c26f81730216 0x26bc02f83db07ea))))))) (q (q (q (q (q (q (w 0x7424680990fee 0x8bc126825700de 0xe425a800306ca 0x8a200bc0170326) (w 0x2643fb822b0336 0x158a00ec01d09c6 0x23d426b82b70872 0x2643bd80151632)) (q (w 0x2a9c0c38859091a 0x742718011056a 0x139c3578193002e 0x2643fb40178dca) (w 0x19c031852e803b 0xee0ef882d1102 0xb8c1f8838f10a9 0x2262b688b880df))) (q (q (w 0x1782055c06101d9 0x120422e842106ea 0x102c300873b0d7a 0x69c121882281bf) (w 0x2c142c9815c81cf 0x10cc2058443118a 0xc5c2998ace824b 0xf942da413b8276)) (q (w 0x64604380ec82e7 0x1c620cdc8a306d5 0x268c38c41c38502 0x10fc44d87a2838b) (w 0x2ac44ff421d839e 0x136c17083068487 0x141400488990036 0x3b4158828500ca)))) (q (q (q (w 0x12b438787b28037 0x1f6c376801b00e6 0x59407c879d0d06 0x145409f814b033e) (w 0x96c4ff810b0a12 0x138416e822f0df2 0x204440984e70562 0x22dc491401b89ca)) (q (w 0x13ec3ee414b960e 0x52c4574247916e 0x204400d815f1032 0x6e15882dd0072) (w 0x42c365851d13f9 0xac400d81b70366 0xac427089fe8037 0x52c0cc88428297))) (q (q (w 0x90a0a5c1b70216 0xb741d287cd02ce 0x6c15880390296 0x52c0af804a8297) (w 0x287200dc0390036 0xb740b0877d015a 0xe402582b10306 0x1a2c22787028297)) (q (w 0x3e406987db0d7e 0x99420f87190df2 0x52c0c182dd1552 0x62444c81090562) (w 0x1c0a0b3c0390096 0xba434583e30f22 0x34c22283590826 0x52c05780e302ce))))) (q (q (q (q (w 0xef420f86f90e32 0x2aa413287611132 0x60c16e81090312 0x12e15880390096) (w 0x1d840c1851514dd 0x29ba0a5c2b10072 0xe444c8b07178a 0x12020b3c1050562)) (q (w 0x28a420f86830f3a 0x28e40dd818d02ce 0xac402580f70036 0x121c244802682cf) (w 0x33c07588e90012 0x261c08280f913b6 0x2ef4236881901c6 0x9b458385151246))) (q (q (w 0x2064144824702ce 0x41402580f70296 0x9e15880390212 0x11ac14084bb0759) (w 0xe428a8a2913fe 0x1b2025c0270562 0x83202ec3bf00ba 0xedc2a5414b84ba)) (q (w 0x26f451f81450292 0x20fc02e814b0216 0x17615880f30516 0x12f42a5896f11a1) (w 0x21ec51f81450292 0x3cc01c810b120e 0x51615889ff0c2e 0x7fc51c80f91789)))) (q (q (q (w 0x185c02e8145020e 0x246414280aa80bb 0x137c4ea80088157 0x32c07588e909ba) (w 0xa2c459883f0d82 0x28fc09e81470156 0x174290810b120e 0x6c158803901e6)) (q (w 0x22ca02ec04b004e 0x226400d80270972 0xe402e8903120e 0xc42055c2b10096) (w 0x241c0558919050a 0x12c02e87dd1206 0xdba025c2b10072 0x137c26d835506b6))) (q (q (w 0x1a0c2ef80271132 0x1a7a02ec04b0f3a 0xf1c2f585fb0e96 0x1e74341805d05d2) (w 0x17607986f90096 0x75c19b833902dd 0xac402e80d313b6 0x6c3ce8683004e)) (q (w 0x1afa00dc6f90096 0x6c013c68b00f2 0x117200dc0390df2 0x1a0c07c801b0fb6) (w 0x36200dc04b0f3a 0x3dc00d404b8ae2 0x1762d5858a8037 0x23d413788030f29)))))) (q (q (q (q (q (w 0x28a4583835f01c6 0x232444b89070a2a 0x2ddc3ce82b10036 0x54c055c4b50072) (w 0x1efc10d40d996f2 0xdf43958b6c81c7 0x7b42e687e4827b 0x246400381f2828b)) (q (w 0xe44a98897120e 0x79a0a3c6ab096a 0x1e74355814712b2 0x2ddc0c984b50072) (w 0x1be447a83d4828f 0x18842e0821700f2 0x1a44918465095e 0xfbc05588a90ebe))) (q (q (w 0x2c1c514835f0992 0x1c4c0ff822f038e 0x1a2c13180390d7e 0x59e25a879d04ca) (w 0x1bcc3b0853f07a9 0x21ec00d866d0216 0x98c0b381e703d2 0x7fc06c80390f3a)) (q (w 0x2ddc0a384b505ba 0x11b4520810a828f 0x1a428a892302cf 0xac415e893903ce) (w 0x12d401c879d16ee 0x51e0a381898402 0x9da0c6c5070e31 0x6de0e78a6b0af2)))) (q (q (q (w 0x12d20ebc2b11165 0x238c56841e781ee 0x1194276818c83db 0xb6425a41f38702) (w 0x6f60de84b4841b 0x1dea121c0f90969 0x1df441f878501d6 0x1c641fb86cd0036)) (q (w 0x138c236870b0f1a 0x14b433880450dda 0x1c4c0a382dd045e 0x2ddc12180390d7e) (w 0x171a123c79d096a 0x6dc13b848f0876 0xac416b86cd039e 0x1afc06c82470522))) (q (q (w 0x1c6423380390d12 0x1c4c0a3846d0f1a 0x11437684e30e16 0x12d45bb82430ce2) (w 0xac40f641b78f3a 0x1c9c284862f0d9a 0xc9426482e906de 0x183425984af08f6)) (q (w 0x169c2d4848f0c3a 0x6dc0d08195027a 0x1c2c3c6871908ce 0x1bb4271846d0d12) (w 0x2ddc1218671008a 0xe43ce87130d7e 0x51c06c8193096a 0x4f607984b481b3))))) (q (q (q (q (w 0x51e3c6851502cd 0x2dd20b3c1e70d15 0x127408541b78a3a 0xc8c26987ec83cf) (w 0x14842a2855f0ac2 0x7b625a825d0576 0x23a2123c7670e31 0x158c29f808101e6)) (q (w 0x137c15e8bbd05ba 0x12d406c8b7709ba 0x96e45284b48103 0x172c2c9842701b9) (w 0x1e2c3c48279013a 0xafc0e786a1016a 0x28e416e86cd0522 0x45c381808104b6))) (q (q (w 0x3645bb84dd0e16 0x20625a80390d7e 0xe6a04ec02310c1 0x294c2ca82bd03ce) (w 0x1d941fc87f505ba 0x1c64040868b04ca 0x137426f84b5013a 0x151a040c0d916ee)) (q (w 0x96c47a82dd0aae 0x12d404084d509a6 0x42a040cb7701b2 0x3764a685490292) (w 0x1354269825b11ea 0x2dda0f3cb7701b2 0xf0a06ec25b01ba 0x54c0ca85ad0c02)))) (q (q (q (w 0x158c20f8933098e 0xfd40de87db041a 0x2ddc06e83db03da 0xe435f811701b2) (w 0x6560f381a1096a 0xb9c0c582db14bd 0x242419f8353000e 0x2ef40c185630a3e)) (q (w 0x2742378195057a 0x1374385808103ce 0x3645bb84b509be 0xe40b1866c8103) (w 0x2204ecbbd0a2a 0xf5404780eb100e 0x1ed427983810bb2 0x1b340e789bb0b72))) (q (q (w 0x145429f8719013a 0x8bc12d8bbd0a12 0x1c2c08b8b7705ba 0x1afc04080d909ba) (w 0x207a04ec4b50072 0x23d459c416b82d6 0x5ac48d846e832b 0x42c0ca82e109a6)) (q (w 0x12d415e82bb04b6 0x20406c84dd16ee 0xcf42ec898e82d7 0x3740c18909081e) (w 0x158c514877507ea 0x2040b5809d03ce 0x1f0a040c0d916ee 0xf0a04ec4b50376)))))))) (q (q (q (q (q (q (q (w 0x180412187db0352 0x8bc13289bb0b7e 0x45c26f809d05ba 0x1b3401c86bf0e16) (w 0x145438c80810036 0x13542b1841f177a 0x2ddc25a82bd01b2 0x118204ec0d909ba)) (q (w 0x2b3438c841f14c2 0x17b4530894481bb 0x2b3438c80dd0cba 0x1a2c05a814900f2) (w 0x3e407b86a10382 0x1be435f819301e6 0x20400d86cd0072 0x27412d84b516ee))) (q (q (w 0xe1c458862a81bb 0xa4401c86f90d7e 0xb7415f86a1016a 0x1b3404e825b01ba) (w 0x12d45bb80810036 0x153c281416b8e06 0x161413c81c701ee 0xc8c08b84770c22)) (q (w 0x2b343858465091e 0x11ac14085150cca 0x1a8405a816b0e32 0xb7414882bf0576) (w 0x36435f870301ba 0x20400d86cd0072 0x27412d84b516ee 0xc8c112891a81bb)))) (q (q (q (w 0x11ac140859f159a 0x12d45bb803901b2 0x27606e809d04b6 0x3642fe84df096d) (w 0x1e410d85bf0be2 0x73c37c80f70d16 0x6c366809d0e32 0x1c2c08b8b770102)) (q (w 0x137425a80390d7e 0x2aa040c79d01b2 0x27604086af02be 0x18d42e08af71375) (w 0x1abc25a80390d7e 0x139438540ab8102 0x142405584f108ce 0x1abc0d98a59045e))) (q (q (w 0xe435f81cf0102 0x8bc05540d9896a 0x20435781b314b2 0x12dc2c140ab896a) (w 0x135c47a86f900f2 0xe435f84e50abe 0x1abc52c822f0f3a 0x1a2c1ed84b50102)) (q (w 0x20435784e701ee 0x12dc23a40dd896a 0x1e44ab85bd0c1e 0x13d41c083d30df2) (w 0x1c2c2508467063a 0x3742a1848f09ca 0x1c640e780d90156 0x8bc36687130d7e))))) (q (q (q (q (w 0x139c07b868b14b2 0x1abc3ce80391536 0x1a62055c4b50102 0x20435780391022) (w 0x1d7a06cc515096a 0x20444f884ff0732 0x2c1c06c83b7137a 0x4f401c80ab0a2a)) (q (w 0x2043578a590f3a 0x21c413e40ab896a 0x18d42e0858512ae 0x1c2c284846709e2) (w 0x1c640e784e51402 0x2ac0a983ef1452 0x2a6c0848a59045e 0xe435f80810d5e))) (q (q (w 0x12d43ce86cd0e26 0xeec3f3806c8157 0x12d409e814b00b6 0x3dc0a2879d0a42) (w 0x2ac08581b715f2 0x2043578a9b0072 0x42a02dc4b50f3a 0x2a6c02d8435013a)) (q (w 0x12d43ce80810d5e 0x1b6040880e80b7 0x12d416c805b80b6 0x18ec1198512813b) (w 0xbb4039859b12ae 0x139c17486ed07b2 0x15141a2848f08ea 0x183c296854d032a)))) (q (q (q (w 0xe9c1c0857f0b92 0x13c4284816709ea 0x119c0e785c70c62 0x18ac38984e50e16) (w 0x1b40c481470e32 0x96c04086af0522 0xaec15e879d0216 0x1bb2055c4b500b6)) (q (w 0x56c25984e7065a 0x8cc57f86370aee 0xbcc1c4807912ae 0x13d40b380ab0df2) (w 0x183c30f857f0c62 0x153431585c90b8e 0x119c0e7852d0522 0x20435784e50e16))) (q (q (w 0xaf40a387190e26 0x16c15d879d0312 0x18d2055c4b500da 0x15ec57f81570fb2) (w 0x153408c85770c6e 0x73c098852d0522 0x1abc272870b08ce 0x51c38c87130102)) (q (w 0xaec0c482bd0216 0x2ac05880b300da 0x16c15f879d0d42 0xbcc2bb40d9896a) (w 0x17040ab86110af6 0xa4406c821b0c16 0x1c2c23381cf0262 0x1c4c04086af09ca)))))) (q (q (q (q (q (w 0x1b40c481470e32 0x59c03c80b10166 0x42c15f86a10156 0x16c15d82bd0f3a) (w 0xf6c58640d9896a 0x1ed43db80a10eea 0x16fc2dc861f0b1a 0x7dc0fe89570b7a)) (q (w 0x1c2c233825b01b2 0x1c4c04086af09ca 0x1b40c481470e32 0x1e405a8703015e) (w 0xafc35080ab02ce 0xaec15e879d0216 0x296a06cc4b500b6 0x161410d8277021a))) (q (q (w 0x73c14886350b82 0x1b40c481470e32 0x59c03c80810d5e 0x16c15d82bd0f3a) (w 0x36204ec09d096a 0x73c04e84f10a12 0x1abc272870b08ce 0x51c38c87130102)) (q (w 0xaec3ce8189057a 0x1b625a806d00b6 0x106c1ca83350011 0x6544b284391056) (w 0x2d4381806d0df2 0x42c27280ab015e 0x1abc3ce825b0d42 0xaec15f82bd0102)))) (q (q (q (w 0x1afa036c4b500b6 0x1b3403684b50072 0x2ddc25a805b0562 0x159a036cb0300b7) (w 0x2792040ca9d0e5a 0x1c6204ec34100d2 0x8c401640ab8d2a 0x5f2016c137039e)) (q (w 0x11456440d980b6 0x244c2a440dd8bde 0x4c61c987188233 0x1c6209ec1d90e31) (w 0x140c38c41458a02 0x52e3aa8718828f 0x1c620adc4eb08e1 0x13dc38c416789fa))) (q (q (w 0x5f627581e882d7 0x1a7a0c1c4eb0741 0x145438c418980b6 0x6ce28d8718832b) (w 0x14ea0ddc05b0a71 0xe3c38c41bd80b6 0x79e1c8871883b3 0xe8a0f4c4eb073d)) (q (w 0xe6438c41ed89d6 0x7f61cb871883ef 0xee2106c4fb0e31 0x16c2a9423380b6) (w 0x77e0ef87188487 0x1c620f1c1e30e31 0x1fa438c41e183c2 0x97627587d484b7))))) (q (q (q (q (w 0x1c62136c05b0901 0x16c200426f8e6e 0x9e6430871884ef 0x22f2140c8150e31) (w 0x16c57842bb89d6 0xafe02d8406857b 0x1022161c05b0cad 0x16c20542d180b6)) (q (w 0xb5e02d840c85ab 0x1442176c05b0c51 0x13ac47842f380b6 0xc0648f871885f3) (w 0xe12181c8cb0e31 0x25cc38c430780b6 0xc7e275892e8637 0x1c62190c05b12d9))) (q (q (w 0x13ac4774323934a 0xd4e02d845c866f 0x1ff21aac05b0ee1 0x260c38c435789d6) (w 0xd7627589b086b7 0x1c621b5c4eb1355 0x13ac3a0436d937e 0xe16508871886fb)) (q (w 0x1c621c4c05b08fd 0x16c248438f92fe 0xe4e3c687188723 0x1c621cbc52b0e31) (w 0x16c439439990fe 0xe7e42287188737 0x1c621d0c8eb0e31 0x230c38c43a39452)))) (q (q (q (w 0xeb627586f6874b 0x1c621dbcacd0e31 0x246c38c43b9957e 0xf0e02d856a877f) (w 0x1c621f2cad90e31 0x2b5438c43ef95ae 0xfde409871887e3 0x24221ffc8470e31)) (q (w 0x16c254440189d6 0x102602d8496880f 0x1c6207ec05b01f9 0x167c38c440b960e) (w 0x103e4408718881b 0x174a209c46b0e31 0x16c2ff441780b6 0x10ee02d87a4886b))) (q (q (w 0x2cd2222c05b0b2d 0x16c175444f80b6 0x117602d864e85d7 0x1c62230c05b0ca9) (w 0x16c35b446b9736 0x11c6275853088df 0x132122c2450e31 0x16c3ae404d80b6)) (q (w 0x11fe275877a88eb 0x1c62061c4eb0185 0x13ac2b944818eb2 0x1960328718890f) (w 0x2122011c0230e31 0x16c301448f80b6 0x97e12f87188923 0x1c62160c2c10e31))))))) (q (q (q (q (q (q (w 0x1c8c38c449796ae 0xd4602d8350893b 0x1c62250c85b0e31 0x13ac41b44a98cc2) (w 0x12ce02d8796895b 0x1c6225ac4eb1625 0x13ac22a44bd902e 0x135e275890688ab)) (q (w 0x1c6226dc05b1045 0x248c38c44ed8c7e 0x13de3ca871889e7 0x1c6227dc7930e31) (w 0x13ac54c44fd95f6 0x140643b871889ff 0x17e221fc05b087d 0x16c29a450380b6))) (q (q (w 0x40e02d81028a0b 0x184a283c9250e31 0x13ac229451189d6 0x4b602d812c88a7) (w 0x1c62289c05b11d9 0x13ac184405f80be 0x145602d85188613 0x1c62070c0e10e31)) (q (w 0x154438c45178a5e 0xce27580328a33 0x24fa28dc4eb11a5 0x16c0cb451d89d6) (w 0x147e02d87a2832f 0x62a290c05b169d 0x14a438c418b89d6 0x121627584848a53)))) (q (q (q (w 0x19aa162c2c50e31 0x13ac287452b80b6 0x88e11187188a1f 0x1c62297c6650e31) (w 0x94c38c44cd899a 0x13a602d84e884a7 0x1d3a258c05b0961 0x16c453453180b6)) (q (w 0x14d632887188a67 0x1c6229cc05b0b45 0x92438c42ff85fe 0x5de0bb87188493) (w 0x39a1d8c05b0761 0x76c38c40e780b6 0x14ee02d865883b7 0x6aa2a5c05b0df9))) (q (q (w 0x37a0d5c4eb00b6 0x13ac01040df80b6 0x7360e687188043 0x21ea224c4490e31) (w 0x16c36f44eb89d6 0x49602d81248a9f 0x1c62037c06f0e31 0x16c358403b8076)) (q (w 0x66e02d819a8aa3 0x1c6202dc05b0439 0x20438c41b7836e 0x8765ae87188103) (w 0x199a125c24b0e31 0x15d43664553968a 0x83446f810a8aaf 0x67440883f706da))))) (q (q (q (q (w 0x1a94136419d83b2 0xf6c08f861b033a 0x34c00287eb0a3a 0xc00c896312ca) (w 0x676352839a823f 0xe6a1b6c3db06a5 0x139c2afc7db0e96 0x15864b280d30c36)) (q (w 0x286c0ff82850fad 0xec40cf45678456 0x2efc0c183f68763 0xfde0028a050216) (w 0xfdc2b5c6a505e9 0xfdc00f815087ef 0xec40cc815f0506 0x159c135834f0dba))) (q (q (w 0x1394408861b093e 0x47c4b280d309c2 0x2542b080f901ea 0x14f42ed83d484d7) (w 0x54429f85d88763 0x27fc1c983b10316 0xe041a84151800a 0x9b41ed870307aa)) (q (w 0xbf40a843518d4a 0x62c08583d9003e 0xd444ff8393112e 0x140cc815f0506) (w 0x13942708811015e 0x814085401f89ce 0xa2451881b50e7e 0x34c30d801f033e)))) (q (q (q (w 0x9ac08f84e512ca 0x151200fc0950ac2 0x1cfc5a8810b1456 0xa140cf8a31036a) (w 0x47c2728965003e 0x7e13580950ac2 0x1df40b285110295 0x47e00f88c90562)) (q (w 0x5461c780c10519 0x11b41cb80810ad5 0x7c0ed815109ca 0x3cc08f84e10072) (w 0xdac04e408181ee 0x138401c8a1906ba 0x47c273856b013b 0x20604080f701e6))) (q (q (w 0x1f6c079809d0339 0x1eea04ec11f01f2 0x4c400483350896 0x192a0ccc01f04b6) (w 0x6d62848243057a 0x11b412481990339 0x27427280f300de 0x138404080f90fb6)) (q (w 0x7c3c284e7023e 0x7e00f80088103 0x277204ec0cb019e 0x824038411f846e) (w 0x1ac05383bb01ca 0x1ef400f406b87aa 0x7f4035401f813a 0x1ae04781e3071e)))))) (q (q (q (q (q (w 0x1b72038c7bd0011 0x1afa053c1a101fa 0x434161857f0436 0x1cc04080a7033e) (w 0xa4414781c70f0e 0x7c2d98165051a 0x101c13d401f813a 0x27605a8429053e)) (q (w 0x29e36983770735 0x9da072c3710465 0x119c5774199839e 0x174050419f85ae) (w 0x2c540fd851e80bb 0x28603685850396 0x15ba0edc6730d45 0x107c1364205820e))) (q (q (w 0x926509826c8413 0x1a2c35f82370331 0x73c29841998dba 0x1804228832a84b7) (w 0x12ca135c2d50bee 0x1dcc1614283816a 0x183c16b4285928a 0xcd63b78490853f)) (q (w 0x147a1a8c41f0735 0xa7c23b4397870e 0x76e0ed87068763 0xe6c2a8864d0d45) (w 0x18644508afe8777 0x8d42cc857d0c72 0x69c59343f78462 0x18041194407822e)))) (q (q (q (w 0x20400d44298baa 0x114626f80228103 0x714032806107e1 0xebc1c840618646) (w 0xc5417740658706 0x19f42138282838b 0xdaa141c6790d0a 0xda431142ef819e)) (q (w 0xc8e0138276862b 0x198c1b4c3871155 0xe1e11c8a648707 0x26e21c8c83b05a9) (w 0x12463c3847781ee 0x86224fc7c708a9 0x1a3a288c6b90cc6 0x1b8a29ec6c311b2))) (q (q (w 0x27722b0c2cf0c8a 0x2640104567845e 0x26604c847e8043 0xdba2b5c2590ec9) (w 0xb3c362437b86f6 0x65440242cf8ac2 0xb8c1da88048ac3 0x15b6031888d073a)) (q (w 0x15be20f81a904d9 0x138c026856d0982 0x2404b8093010a 0xe42260c09300c6) (w 0x25822b8c38100e6 0xc2427d4573812a 0x14f4371430980c6 0x8bc1a788390612))))) (q (q (q (q (w 0xe0403982190a22 0xb0c2bf86bf0d12 0x138c260846d0c92 0xc942b983390676) (w 0x1a3c08b83548613 0xcee36187110dc6 0x1cc37c86770a25 0xc244dc8343082a)) (q (w 0xcbc1ce43438982 0x137c1a1432f85ca 0xc260318309065e 0xb542f881a90789) (w 0xd0e1c080730df2 0xd5604a806317a9 0x1a2a0edc1db0d9d 0x1c0a0edc1db0f62))) (q (q (w 0x76c0e686a506c2 0x11b40a2828f0a12 0xb0c39882d50bee 0x45c120836083b7) (w 0x76c0e3821b0ca6 0xb0c2bf82d50bee 0x138c27386af0d7e 0xdc17380f311d2)) (q (w 0x1cc2b980350662 0xaec19284c10702 0xd0c1aa83cd07a2 0xd8424740358612) (w 0x17dc44288050d4a 0xecc07984e305aa 0xd417182e5076a 0xc24192838106aa)))) (q (q (q (w 0xd626f8343079a 0x1a9422b85010775 0xd842a3870683b7 0x17dc1e283e103b6) (w 0x1be419286a90be2 0x1cc07b80ef0146 0xed40f6888d0702 0xd4043832f073a)) (q (w 0x18c0418bd500c6 0xdc41cd4035806a 0x107c01a83d106de 0xe4437f839a83b7) (w 0xe0403981db0df2 0x76e01a841b083e 0x7b60ed80d112c1 0xf6c34181cd0a29))) (q (q (w 0xe0416a85f1078a 0xb8c402424186e2 0x1a0c12081e904ba 0xb542f883c507b6) (w 0x7b404a80830df2 0xe04039836f09c6 0x2fc208803500c6 0xe4437c41db83b6)) (q (w 0x1cc0ed82e907a2 0xba42b841db8702 0xcea0f4c3d10df2 0x3bc0798adf172e) (w 0x1abc1cd86a501e2 0x1cbc043862c83db 0xe6c1a9841f039a 0xdbc1b881ed111a))))))))) (q (q (q (q (q (q (q (q (w 0xd40f484e709c6 0x90603984c103b6 0x14bc134818f0c2d 0x654206853506b6) (w 0x139c03981ec831f 0x137c44284c109c6 0x60c1d982e50316 0x13bc03181db0482)) (q (w 0x10d201ac03503d2 0xa6c14e40dd81ba 0x2cc05884090aee 0x43c08a825b039e) (w 0x2ce070846c8163 0x4241268015030d 0xce41988a46802b 0x43e1e5830c81c3))) (q (q (w 0x45643a8035176d 0xa642a0802d11fd 0x5ae0b58542805b 0x5600a82b50215) (w 0x1b520c5cba304d9 0x143424a41db8a1e 0xeda0ddc1bd0376 0x1afa0dec46b0c66)) (q (w 0x181c35f41e98646 0x22ea0f6c71b0dba 0x29fa120c17f034e 0x7c42be424d811a) (w 0x9dc4ee80e70346 0x97611b84f901be 0x9de13684270e05 0xa6e15e85d10cdd)))) (q (q (q (w 0x25ac02480470aed 0x854303805303e2 0x1a2438d82870432 0xb0c2bf86ed0d7e) (w 0x53a14ec2cb0536 0x155c3c087030e96 0x15dc015802901e2 0xb442fa854b001a)) (q (w 0xa1c10c807300a6 0x214c0f8896b0d12 0xb2c14d82c30afe 0x1c6c35f81930c0e) (w 0x37c073857c801b 0x1b8419a40298d16 0x141c35f80270826 0x167408d402b8596))) (q (q (w 0x37c27c843500ee 0x21ac0e3802b050a 0x1b3435084b1017a 0xa940bc81810e3a) (w 0x40415382950346 0x11cc201868b0df2 0x85a015c1a90522 0x141c35f802700ba)) (q (w 0x1a8436680bd072e 0xa4c0f881f903f6 0xac014823f0542 0xa4434586f90352) (w 0xae24f83408053 0x1c92029c56d09e5 0x51202ec36108ae 0x2e4c37a40778a12))))) (q (q (q (q (w 0x65c1bb865e8203 0xf84025411b8a2a 0x42c54a8a2c8097 0xae40578302829f) (w 0xbb42fb874b07ce 0xe0441c871d05aa 0xca4182809507b2 0x8c26e87130e06)) (q (w 0xf7a0bcc20b06ca 0x8520c0c6af008a 0xa2435781c70d12 0x58c35f82af09c2) (w 0x35406b800883e3 0x1b742ab89dc81ab 0x7ee0c9880c83f3 0xb4c532813703dd))) (q (q (w 0x21020f7c5d70b0a 0x23c1f8421780ae 0x6a42894289819a 0xa2437c80cd004e) (w 0x6d2144c0cd12ee 0x78436e81470532 0x1b3438e81f70072 0x91c316826c836b)) (q (w 0x120420c841f036a 0x7dc14481e1019a 0x52c262818c836b 0x1c0fb81b5000a) (w 0x11b427288408513 0x140a58289031a 0x1c06681f7036a 0x1c4cd87f2836b)))) (q (q (q (w 0x6a40c44289800a 0xa9614e880e8543 0x1f2420e82510df1 0x1eac26186ed07b6) (w 0x1c2c145828f09be 0xa2426e82d50be2 0x84c1e44251819a 0x139c25b42138712)) (q (w 0x1be41c084f50426 0x1ed419287c9083a 0xb5416881030be2 0x1afc272870b08ce) (w 0x94438982171082 0xa3c0a981b5000e 0x85a109c0cd0512 0x1b7210bc00703ba))) (q (q (w 0x1c7422f825181e6 0xa9e06687c7087a 0xa9c35080b101c5 0x15fc54586bf039e) (w 0x6d43578b790586 0x3343e3884d0e26 0x1c6a058c4e70d9a 0xa4420f82130ad2)) (q (w 0x6d43e387cf06fa 0xa24145877d0e3a 0x1b72071c0b1019a 0xa1a153c0e313ba) (w 0xa441be82a70426 0x85c3e781b50516 0x2c406687c7109a 0x15ba058c28901c6)))))) (q (q (q (q (q (w 0x1eec3c0807f011e 0x119c38940e38f8e 0x3cc3df81988427 0x1b345458979019a) (w 0x263210bc1b501c6 0x6a438e839514be 0x1c6c3ed854f118a 0x1bb4066822f047a)) (q (w 0x1afc4bc868b0162 0x255a058c6711516 0x1b3406680b10f7e 0x6d407182c30afe) (w 0x85c3508a8b0d7e 0x3e403981988163 0x1b3406680b101da 0x2a2c4bc81b501c6))) (q (q (w 0x3362c8815c8163 0x105a071c43712ed 0xaf40fc8643019a 0x3dc36e85570d5a) (w 0x2e436686a101c6 0x144bb80af0f0a 0x62205cc0b10e06 0x8dc21d40cd8e96)) (q (w 0x1094214854081c7 0x1b7407980cc8333 0x26ec10d8237013e 0x1a2c35784e30d12) (w 0xaf42fd81cf0172 0x2c435f806d0b82 0x1425f409f89ce 0x27e04f84e709c6)))) (q (q (q (w 0x1c720dac4df05fd 0x14cc38d81950b9e 0x1a2c3f281470a12 0x1afc25083db0172) (w 0x1c0c04f81fd036a 0x6940e4409f8162 0x1c4c364803f0082 0x1b7407c867109be)) (q (w 0x86410d82370476 0x1e4107870b0d12 0x1be405c868b0c92 0x27c03685c10b5e) (w 0x140c3a483c2807f 0x9cc3508557016a 0xe436e82bd0ba2 0x1c0c01f86bf14fe))) (q (q (w 0x8dc281403f8162 0xfe271803e8083 0x3c433880e30c91 0x94434580410d42) (w 0x23435f82bd0ba2 0x332020c0b9007e 0x2e4020809f8352 0xfc04782bd0bf6)) (q (w 0x208406f403f8162 0x1b7427c844f0642 0x174407880f30ce2 0x1c0c05c868b057a) (w 0xfe01f86ed0162 0xfe01f824d0d7d 0x1061c983a504e1 0x27c06685c30ce5))))) (q (q (q (q (w 0x9da06fc6a10e06 0x17dc06f40e38352 0x23c15e82d50bf6 0x2c401f86a101c6) (w 0x285c366403f8172 0x21ac3a540df807e 0x38e2e7826d0e3a 0x1b34058870303ba)) (q (w 0x2e406f81a9007e 0xa140a580e2834b 0x1be40d481a5004e 0x1c0c003800501be) (w 0xfc36680b90162 0x1abc0d18406807f 0x13b4059846509c2 0x8c434583f907f6))) (q (q (w 0xe8438586bf046e 0x8bc2a281430936 0x17ec2eb860914ca 0x1b741f981890c0a) (w 0x236c158874b104a 0x65429682910572 0x2cc104840a8167 0x2ce2e784030e3a)) (q (w 0x1c7416e82910899 0x209429a82630a12 0x8540e9821881bf 0xf3a071c7450226) (w 0x1af42d080e30556 0x1afc22685370996 0x17041f683e90072 0x118a071c42500da)))) (q (q (q (w 0x20142a181c701b2 0x1c740718509028a 0x7c4389846d031e 0x9cc385806d0b82) (w 0x8bc0ba80390d7e 0x99405981a90d16 0x60437640e39256 0x38e07184e509c6)) (q (w 0x13f407180df0215 0x37c1ed80b281bf 0x6a407583d481bf 0xb645b5828d01ee) (w 0x5240858743041a 0xb6c2a384fd0a92 0x37e06f80b307b6 0x1a2403685c10431))) (q (q (w 0x602071c6bf0d5e 0x1c6a089c20b003e 0x1afc071823d01be 0x50e00f87030072) (w 0x232419c83330895 0xee443784191056 0x1a2c08981430262 0x3cc3c280870012)) (q (w 0xfc2089c073007e 0x44c076414381aa 0x1cbc06641138f0a 0x3cc38180df0293) (w 0x3dc06982d50c02 0x21b206fc11312ca 0x12744c883bd020a 0x1c6c07188f509ee))))))) (q (q (q (q (q (q (w 0xa44074823708b6 0x27944ed89710d16 0x37c36e801f010e 0x50c03983ef1056) (w 0x1afc0988419083e 0x2c400483b9097a 0x1a82058ca2701aa 0x129c17940d581e2)) (q (w 0xc5c38e84251072 0x3429680b30ac2 0x11ec23c84df0e26 0x1abc3bc860d0d12) (w 0x139c1a282d10586 0xbdc02f870b05ce 0x1c0c36e8365022a 0x44e17480df0162))) (q (q (w 0x66c3a580f10fb5 0xc2c26e871305da 0x1bb417480b10e06 0xf5c1c081d90226) (w 0x1d2c176414387aa 0x1abc148871311ae 0xa742eb8387054a 0x1c6c026806d0d7e)) (q (w 0x60637687030dba 0x5a4264816b098d 0xc94193871305e6 0xb4441c82ed0ef2) (w 0x1c74212852d0702 0xc740c080b3039a 0x240a1830f05f6 0x8c37680df0e06)))) (q (q (q (w 0xe040fe81d90226 0x50e05883d707aa 0x17438e83670111 0x1bb438180b30ac2) (w 0x2c416a85f70bce 0x17418c818a8113 0xa1c15287130652 0x179c2fb80890e36)) (q (w 0x5e429482fd05aa 0x44c37680230286 0xf54174838103b2 0x2c438186dd07ae) (w 0x3543ed405d81be 0x2cc38d85a504ee 0x2c4381805d07b6 0x138c00686488113))) (q (q (w 0x2241b2805f0dba 0x1c0c02e83db0166 0x2d62006c0df0162 0x71c1e9818d05d2) (w 0x1834345821b07f2 0xb0c11b82870afe 0x139c35780e30d12 0x1cc06f86dd0e16)) (q (w 0x17c35f800d006a 0x1a2a02ec4e306ca 0x37c36e825d010e 0x3403980b10e06) (w 0x1bb400f86af0d7e 0x36006809700ba 0xd7202ec0cb071d 0x121c12f40898072))))) (q (q (q (q (w 0x2ce01c84908163 0x107206fc01f13d9 0x34419c879f006a 0x11b40b3889e8227) (w 0x59e14f8a6a8287 0x2aa0b5c29113b9 0x24f2055c08d036a 0x18c41fb4179865a)) (q (w 0x136c23382950c1e 0x2c5c07e82d70586 0x6220c0c7130c0e 0x17ac30083c514d2) (w 0x1cfa0c5c5d10baa 0x10fa0c7c4f70a6a 0x49407e419b815e 0x12dc0b941258552))) (q (q (w 0x1f4c35f41738d16 0x6d611784da834b 0x51e10381ff028d 0x7261eb851d07b1) (w 0x60a0e9c82705cd 0xfe40e6406780ce 0x76626982788307 0x23e1ca808f07a9)) (q (w 0xf4c11782e90231 0x46603980350432 0x4020afc15f0d5d 0x12643ba41dd85e2) (w 0x47a0f8c1cd09ee 0x71c0f941fd8532 0x45c59b821b03e7 0x1ae418386ba83ff)))) (q (q (q (w 0x17a402a42098d6a 0x1794223842b06ea 0xb5c13683530ee6 0xa141b140558586) (w 0x82416180790ee6 0x826545800880f3 0x171415e85d10059 0x134c1df402d85a2)) (q (w 0x7ba105c3fd11ee 0x423442158346 0xdcc21782328003 0x8ee35e8538842f) (w 0x8f610b823f0afa 0x85211fc12d0e35 0x1c745bc8b170532 0x161a126c06d0d9a))) (q (q (w 0x40a128c427052e 0x2bfc13a84af09a2 0xa542be86270c7a 0x97e16186310526) (w 0x55e0ab817f095d 0x97c09c813302cd 0x4ce23389dd09b6 0x60a09cc59b0c49)) (q (w 0x23d40e641678046 0xf34115417f83b2 0x94c2798257023a 0xfd4095411d839a) (w 0x60e3d784f28257 0x6541808a530a85 0x55c1fb422b8262 0x1c5a131c4670266)))))) (q (q (q (q (q (w 0x98c0c0402d805a 0x221448e855c84c7 0x13c427a85090702 0x9ce2ac870284cb) (w 0x201213ac3f90891 0x148c1ea859509fe 0x9f208cc11905c6 0x16140e580a1080a)) (q (w 0x31c1cd40a180da 0x1f6c1a840c785ea 0x34419e848484ef 0x9cc38e427d800e) (w 0x8fe11f8b2f07c2 0x403e81ff0721 0xbc459b804700f6 0x1b42e084a5022e))) (q (q (w 0x922000c2c30c1a 0x173c02a4249970a 0x1be41f1828280ab 0x1c742ee87028507) (w 0x161435086cd039e 0x10cc237428980da 0xe0404a87f6853f 0x119c27a803f0012)) (q (w 0x18c438984e30e16 0x1b340e781130586 0x138c38542a789be 0x221428484f108ce) (w 0xcc341826d083e 0x1c4c36681cf054e 0x137c161863101ee 0x23d40478008854f)))) (q (q (q (w 0x2bc13089650553 0x986089864904b6 0x1424136841f1109 0x1c2c23384f10352) (w 0x73c130803309c6 0x3dc38982a70d9a 0xce26f82c30c62 0x282c05a825b0c91)) (q (w 0x1c2a124c249141a 0x201428484f108ce 0xb0c318831f022a 0x92436681cf0506) (w 0x180401980cd07b6 0x3dc26f871305aa 0xf6c42f403381e6 0x1a8438e80090886))) (q (q (w 0x110a08ac113007e 0x454350871d0352 0x3cc07b80330512 0x1f6c39783528067) (w 0x92604a8008822b 0xe0428f85090b6d 0xe4047824907aa 0x107c0d4876901ee)) (q (w 0x45436681cf07b6 0x3e43ed839b06a6 0xe6c3a5803301ee 0xcc07c87db01e6) (w 0x23c5c4839a811f 0xcc07c87db01e6 0x96c06d8408811f 0x119c37484e50d5e))))) (q (q (q (q (w 0x73c20b86e704ca 0x1c4c07986c70d2e 0xe6c20f82c30c62 0xcc07c87db011e) (w 0x12ac0cd841a81b7 0xb7c2f1800f064a 0x1a74343843107da 0x179c13284671726)) (q (w 0x107c161863105aa 0x16a007c1cf0752 0x1abc0ac84090f8a 0x1d2c00781cf09ca) (w 0x3cc07b80db0d9a 0xe6c20f83530e26 0xcc07c87db011e 0x1f6c079839b1712))) (q (q (w 0x452007c03301f2 0xce26f80f701f2 0x89407c827704f1 0x137c26e80330386) (w 0x110a019c00f0072 0x16e350871d0e5e 0xf6c20f84cd0d49 0x1f6c0cb85150736)) (q (w 0x3dc07c80f309be 0x14ca019c00f0066 0x1cbc38d81e500ee 0xe40db803f0d16) (w 0x3dc019846d001e 0x16e07b80f300b6 0x3dc07c84e30229 0x2c3c279405b80b6)))) (q (q (q (w 0xdb427b40778726 0x138c07c87db08fa 0xe40db807708da 0x16e007805b0066) (w 0x2740d480610e05 0x1b34350871d0886 0x161432580f701e6 0xb5403682bd0bee)) (q (w 0x2312047c03908da 0x3cc350871d0a4e 0x3c02d808f01f2 0x1c22007c0330e26) (w 0x1bea019c68f06d2 0x1f0202dc1970236 0x64c0b7408f896e 0x36e0b286ae813b))) (q (q (w 0x70208ac1270d5d 0x2044357411b8326 0x5960c9884a824f 0x1aba0b7c19303d5) (w 0x64c463419786d6 0x37e06f86ae8337 0x1aba0dbca070d5d 0x2a2435741c19436)) (q (w 0x7ae54186ae83cb 0x1aba112c19307fd 0x64c122425b89b2 0x3260c980c8848b) (w 0x2102088c1110d5d 0x64c25442618326 0x4be09786ae84cb 0x1aba13bc1931165)))))))) (q (q (q (q (q (q (w 0x64c3d0405780ae 0x6fe0c981be8507 0x13a2113c193044d 0x64c0bb42898326) (w 0xa9e0c9854a82ef 0x75a111c2230d5d 0x30435741d78326 0x5460a886ae8183)) (q (w 0x1aba00fc01f0d5d 0x20435742ab85de 0x38e0c980e28103 0x1aba095c1930255) (w 0x60c357411d823a 0x8601086ae8307 0x3e01c800f0d7d 0x83c15241938dba))) (q (q (w 0x7e2152c4df0326 0x3c15ac2a701e2 0x239452942398472 0x14ba15cc5490a8e) (w 0x8a15dc2c1043a 0x7620bfc17f0456 0xaee15d88f70882 0x15da15cc3f90571)) (q (w 0xae437c807b00fa 0x11c11782370d16 0x6944dd821b02aa 0x64c36686890dda) (w 0x1b42e085af041e 0x1c2a03dc2c30c62 0x11940bf86f9011e 0x83c26f807b0386)))) (q (q (q (w 0xa9440782c30c1a 0x1f608b83b080f7 0x155414f8425016d 0x8c42c784cf00a2) (w 0x11c22e81a3034e 0x15040aa821b042e 0x1a243768299162e 0x170426f86dd0e3a)) (q (w 0x17442fd864b0b5e 0x1b3415e806d039e 0x1294107800f101e 0x21c13a404780f6) (w 0x1bb434580010df2 0x1c740c981fd0e16 0x1b34023807b09be 0x1552000c2a5101e))) (q (q (w 0x8c410b8425099e 0x1bb438181a3034e 0x1b7438e8b170a82 0x17ec366800109be) (w 0x3c40782bd0ba2 0x199a000c07b094a 0x13740004047814e 0x3b407a89b88003)) (q (w 0x3b4039851280a3 0x23e078867080f7 0x14343e881570e89 0x1c6c0c086ed0926) (w 0xaf42fd80c7068e 0xe9c168861d0c1a 0x1c2c23384f109ea 0x1c4c0e782c30c62))))) (q (q (q (q (w 0x1834131870a814f 0xb0c31882d10c3a 0x1b74053852d0e26 0x4007854d0c92) (w 0x10c2bb40a78d9a 0x8d42bd80590362 0x13d40bc845d0462 0x119c14c854102ae)) (q (w 0x1c2c38e81810dda 0xb4430e82bd0ba2 0x1b7401682c30c62 0x29c00781cf0c92) (w 0x1c2a016c6cd0002 0x438940438426 0x1b2416689ba80b3 0x1c2c0e78409022e))) (q (q (w 0x3c36686dd00b2 0xb403685c10b5e 0x23a02cc721005b 0x138c047c6ed008a) (w 0x1c4c20482970d42 0x1640168193039e 0x225a016c6cd0002 0x83c1c980770402)) (q (w 0x49c02cc02d0002 0x1f440d7874480ef 0x1bb421184210ce2 0x192406380f10e06) (w 0x17ec236802d00c2 0x5ec107828703f2 0x1c6c1c382930c0e 0x1b3400082bd0ba2)))) (q (q (q (w 0x191a030c00f0dba 0x2d7c15f834b075e 0x1be4316812d0096 0xe1c0bd829300c2) (w 0x1b7438d82870c0e 0x1744366820f0e16 0x3c15e86410bf6 0x1b7411c871a8097)) (q (w 0x1c82025c00f0096 0x83c36e8287056a 0x1dc025c04b001e 0x12c4d4805880c3) (w 0xf6c35640778002 0x1c0c13c81f1083e 0x1bb42518a8f0992 0xb4430e871316f2))) (q (q (w 0xb4366800f00ee 0x12c02c846d08ca 0x1c74000c00100c2 0xde41d58744805b) (w 0x231412181ad0626 0x1a845c486710886 0xa6432580ef01ea 0x150411a8231162e)) (q (w 0x7f434582bd0ba2 0x1b340008193005a 0xb601a818e8003 0x134025c0010d7d) (w 0x1fbc1b8835280b3 0x7425683db082a 0x24c0768099091a 0x71409c834c803b)))))) (q (q (q (q (q (w 0x1c2c021819f00ca 0x56413d8299052a 0x4b42a8834b0d9a 0x137c389801d0df2) (w 0x1b42c282d50c02 0x2bc32482c30c1a 0x64c025809301da 0x14c200ec71b00b2)) (q (w 0x1860fd80af038e 0x3b2032c0970b66 0x19a4138406180c2 0x1a84126812101de) (w 0x71c14b822d0452 0x3c36685310a76 0x24c389846d0002 0x16404980ed015e))) (q (q (w 0x137c324801d0326 0x5740c4401d8096 0x140c21380b5082e 0x18042c982970c86) (w 0x16615e85d105aa 0x181200ec4e30039 0x17dc23a407783de 0x2de10a8604814f)) (q (w 0xdea063c31b0b29 0xd40c7810f01c2 0x38600b84f3018e 0x43e4bd89fb0399) (w 0x240f081f7048d 0x13b209cc0170226 0x1d42063c139018e 0x2433f811307c6)))) (q (q (q (w 0x1be4039808d010a 0x3c36d806500c2 0x192416a85f1002e 0x44c1044139803a) (w 0x55600e804b002e 0x8bc12f82411295 0x4cc09a83490142 0x1c4c021819f0206)) (q (w 0x554385870316f2 0xb44306861d0272 0x1924296806d0586 0x7436684df0096) (w 0x6a42e740438a9a 0x44c050c7030e3a 0x18404680850012 0x5c324871300ca))) (q (q (w 0x7436684df0096 0x2ec07f40438086 0x63c07680e107f2 0x31c12280970012) (w 0x7400b8649001e 0x41268192803b 0x11b4025801d0c92 0x76271804309be)) (q (w 0x4aa021c50b0965 0x20c406140618932 0x8404b8337022a 0x6a42824021803a) (w 0xcdc032c073010a 0x203c3898389021a 0x74376870b096e 0x12c01f80210df2))))) (q (q (q (w 0x2ba41f540218e42 0x16942ba87db011b 0xf5c0e483db017e 0x1b7402680190b66) (w 0xaf42e8871b001e 0xfc19b86cd003a 0x1a82061c04b012e 0x160405d870300b2)) (q (w 0x30c17c80090b66 0x1b3400786dd0096 0x2ba434540bb807e 0x1b7407880f50aea) (w 0x1be42a887db0187 0x1c6c15e85d10176 0x2ee00e86cd001e 0x3f421681a30e89))) (q (w 0xd142ba86a106ea 0x23d405f835304da 0xc841eb81c907b6 0x642d985d101ce) (w 0x22c0b782bd0d16 0x1b3400786dd0042 0x25c19b801d0dda 0x6602580bb007e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523767),(6,14429937778),(7,1581242),(8,963884132261617799),(10,1121499123834781831),(11,136903090692231),(12,126458267123827),(13,139102583791803),(14,1695930),(15,14429937710),(16,12483190830),(17,995415378846400626),(18,515043509127709528072547041414),(19,100065759387671),(20,571992981289415139073108451375),(21,70730241085243671794761843),(22,626472923997148599402649739378),(25,846827157241300861127171432503),(26,14161666199),(28,1581239),(29,8338910223695779127410),(30,1121499123834839191),(31,147),(32,626465971271593633750669525106),(33,539799891323669417044549828634),(35,927847086019018816),(37,1523894),(38,136354878382214),(40,963870386151366795),(41,626472923997193637048391753842),(42,4612199477169258881094),(43,12550856750),(44,50032141623325),(45,76170222770012481041596503),(46,103366643572850),(47,102816619053134),(48,9187519004480523280431),(50,7896030705299537715279),(51,981901281160552563),(53,968376734557823090),(54,432),(55,9187514494833447780466),(56,118207835881606),(59,874020124519684469009362026538),(60,569518312129322200471960215577),(61,120406858727511),(62,468430992672481327),(64,139101174456366),(68,7121285479051029528691),(69,1121522765482352793),(70,1441231603472277564),(71,13825712175),(76,8043748803868984664179),(78,1053936882281431087),(79,1585386929964417176),(80,138553096585368),(83,104881067035475740862144538),(85,1035946124077326450),(86,98416626655370),(88,8080520683831348519046),(89,117660697714827),(91,7159972860065255170124694056984618),(92,1253523),(93,16644522099),(96,842267148361449518),(97,1441257443606601787),(98,12618036865563303231567),(100,8486344547652093501487),(102,193528677498968),(106,1187868),(108,83016886444082),(109,102815813951534),(110,69520835506133846121111594),(111,64986588923837544903270446),(113,1035927973611823126),(114,23624032348),(115,35737282355225),(125,120409074098311),(126,4362567728),(128,1035945572240769113),(135,76473745551076383328977010),(136,6936818045460759494702),(137,14698537099),(140,32704556089744182181060765097817427390148238565414),(141,797231703320035375),(142,5132066192175863080629072191963182),(143,35738154885145),(146,68723839049754),(147,1859630),(150,193522167414871),(151,5111642646223766930732129627193390),(152,120410953375858),(157,472926894779105337),(158,100617462112370),(160,109962371203209),(161,70730536237639808068935794),(162,134155586650226),(163,115461137539186),(164,1585403422907269272),(165,842271545871089778),(166,15638143161),(167,9334894775044209459368),(168,6936818029516498550830),(173,15705333875),(175,102815948431406),(178,1053958323831988271),(179,76473745551076932749303922),(181,12684107832),(182,13824811025),(185,103371644007149795074039863),(187,69520134538887691735285807),(190,819754100241612915),(191,76473745627646373356224626),(193,9335174024062179360814),(195,1121499123901980838),(197,11843796068308227907606),(198,124258908258418),(200,14429667481),(202,139104933027954),(203,6899902023371278147630),(204,4612095889978306289720),(205,76473192009122788559372335),(206,138553096110160),(212,14362542169),(213,70730646931578211273465906),(217,139104664330354),(218,12415672368),(219,101716235460654),(220,1558361475721682970),(221,7626485627222915987498670978637868),(222,626472924144713527747822157938),(223,105565264420911),(224,968374537145081902),(228,8043748798918967836787),(232,282266651374322594358569009170),(233,968390482211733654),(234,9298194926832661831741),(235,76473192036149335736811567),(236,9335174026811630264434),(237,579421832738861276574572347418),(238,69521130518900802700566599),(239,102816619585650),(241,102816350888050),(242,828762946549137454),(243,120410819158130),(244,819738700904071218),(245,9187577528183787012142),(246,136352328237104),(248,9335174024612539990130),(249,6644457523),(250,562998336295403549),(252,105565599793208),(255,7261870192064704909931283600498710),(258,1139547610358931637),(261,76473745627640326176055410),(262,134704335839346),(267,193522435743821),(270,1121515066619011186),(272,1139547610493149365),(273,9334894760748007702574),(274,9003065053097269018671),(275,76473192153242926383783983),(277,76473745605122327905419378),(281,23623073872),(285,15054128499940607492121),(286,871547569503648999651615768601),(287,1585405623944298583),(292,118207634620554),(293,824258247879999602),(295,15637995687),(296,3357640723525651480605),(297,9335174018562608398450),(301,56826413437437686773530670),(302,27505977274560675336888342),(304,8633918497493259206703),(306,70729060223369592003510319),(307,1121530463137374361),(309,36574249208860684530696198),(310,753752),(311,8670811988389457387634),(313,193528677245016),(315,8633923006042299793455),(318,1058466323317743731),(319,1441290432109838384),(320,842273746773524594),(321,8634062628076712517679),(322,517963990832963606),(323,136352328237113),(324,79169199767599),(333,1116998272918495292),(334,9150621001736144822319),(336,193528409030748),(337,15090877872899011051560),(339,79169199734831),(340,9187464955236942168198),(341,842273195205484590),(349,9335174026807401980018),(350,413),(353,420),(354,1139547609687761010),(355,1040432681274458250),(359,1135012671697158205),(362,428),(363,424),(373,47834058006550),(380,1040433780785995891),(387,4243215057748501389391),(392,103366643630227),(394,103367400738063698075721807),(399,9187460451637516640371),(400,1441187618846318617),(405,856689267197407851383156326406),(411,6863013045421294633075),(415,995415378242396298),(416,8634062630277010899082),(423,1116998272919207993),(427,76171514150217021142925427),(447,117660026331225),(449,6937123884340047380452213776637977),(450,75263971167721363864731762),(451,1441218405574606903),(453,842273747645841542),(454,130305953980587),(456,47834259308566),(457,1139547610090455154),(460,9335038899576925937778),(461,753744),(463,1099002566443196530),(464,842274297670320242),(465,1139547610761625714),(470,9298280536463375671411),(481,32989308665882),(483,1540279456911376406),(498,8670816494190054449266),(504,986406526230118514),(505,414379548592275504),(512,1062978718233084019),(516,481918149437308975),(518,1139547609419415666),(519,8338910223695174844530),(538,26391433527334),(545,8389328925),(546,32989308600346),(548,986407080079573106),(552,1058467423098429554),(553,8670811987839701573747),(554,579422134970316159343226077299),(556,12765628834750780792858),(560,106394770402113085169139856),(568,70730646814484068185931814),(570,129361814882671981649944602),(571,963876435344416907),(575,8043748803866770071667),(577,7932942225992777425031),(578,8080637785666051260531),(587,9335110950026084720754),(601,517964540790104090),(602,1044962120431878259),(603,126457662332999),(619,6936818044912748806259),(621,4362534960),(629,950359589014364275),(633,1139547610090717298),(635,1139547610493419634),(636,35737819283481),(642,463919145969901590),(645,981890282352779328),(647,579421832443650278667359617050),(649,986372986695770134),(651,842273745968218226),(652,6936818045460558168178),(653,6899902032168378056819),(656,1441290429693173816),(658,193522435817501),(660,896319142465953906),(661,981897978934591576),(663,9335174016363585175666),(666,1139547609419292786),(672,1441220604597854264),(680,8120885328),(681,9150449851753615007760),(684,193522435842136),(687,119860593131664),(691,12415672380),(693,1121523864993980569),(698,105563585749051),(703,3449143),(704,14698111110),(708,8634062628076712550547),(714,1139547610359202005),(728,1139544861915447469),(729,14429905050),(733,3383643),(736,3547447),(747,3547457),(760,3514711),(761,108205650081569638412247110),(763,3514715),(768,3514721),(774,3449191),(775,3481959),(778,120960977551547),(790,16644751449),(804,1695790),(826,128658297176111),(833,136353804386393),(836,126456051392551),(838,136349643120727),(841,1121523313090437255),(850,138553096110173),(852,3506368),(864,129205167079563),(893,963883580156223566),(912,1892398),(916,118761685925959),(919,16644243545),(921,8486466157489234174016),(930,3099395317540793450536),(933,14631010397),(936,846816881224440323224990384150),(944,139104596893867),(945,2629947),(948,129207382007947),(949,4612095889978306289712),(950,12282183815),(954,139103053766856),(958,1139516821147631770),(960,14698373270),(962,12550627462),(963,12550586507),(973,9298212941231439749181),(975,14698070155),(988,927847086018789423),(990,14429667475),(993,13825605679),(997,1558330689396105298),(1000,193522167308361),(1005,13825605713),(1006,1139544860908855483),(1007,79169199677487),(1016,7084369463005371957271),(1020,1116998273120706712),(1023,121510733439126),(1024,136903694680169),(1029,139100771664029),(1031,1925166),(1037,9039899997201130422428),(1039,1139539913039519898),(1044,995408229403074696),(1048,120410953146502),(1049,1139513522344231051),(1050,103367400792108542871592982),(1055,120409141239986),(1064,1121502422705283248),(1076,1058466873409683661),(1077,139100771729565),(1089,1558295503815794717),(1090,1139544861848600780),(1091,129205234262155),(1093,12282159242),(1098,981886983818403975),(1099,1139547610627408053),(1103,1040449725516931207),(1120,972895730301067417),(1124,1139516821147566234),(1126,3357703773920434716701),(1127,1040450275608289415),(1130,8634062628074497925258),(1133,139100906021032),(1145,1121523315238314134),(1147,136903761952921),(1152,1139539913106481325),(1160,968376736504135827),(1184,1121530463137489065),(1202,14429667463),(1208,102816485294234),(1226,6899906535768877908119),(1229,98416425255046),(1231,8486470663288824971398),(1244,963870386017198219),(1246,9335151499467107565724),(1248,12282183818),(1254,12349530259),(1262,4362567736),(1266,120409074057386),(1277,995415378779332754),(1279,1139544861848338604),(1295,98416626581638),(1296,118210050842763),(1299,120410953179271),(1309,1139547610761617589),(1326,118210050842758),(1329,119311374590104),(1330,175926223011896),(1360,1058466323049701515),(1373,136901614297260),(1384,1139516821147631786),(1389,10336018567),(1391,105562780344367),(1416,963883579619328047),(1430,1135026965750415424),(1438,9187577548526832779416),(1444,138548934615101),(1453,8634098644228005576842),(1466,1139544861848379573),(1468,128655343083563),(1487,69521167673662056447795350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568235 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11d4027860101c9 0x15d43a580af005e 0x6843ef80f10b66 0xcaa017c0970dba) (w 0x233402485f707da 0x1a843a580af08ea 0x1f0c07885b30aea 0x15ac3458141005e)) (q (w 0x20c438181c9049e 0x6417c88f30012 0x1b740108097066e 0x1bb401f86cd001e) (w 0x6602580bb003a 0x2bc06281f30785 0x3b423d81a90aea 0xcdc08680f501e2))) (q (q (w 0x12dc0b6867100ca 0x1bb401f86cd0e16 0x183400786a90be2 0xbe00e86f90586) (w 0x72c218842d0e89 0x4dc15082eb0346 0x3d403980fd0812 0x3b42ba86a103f2)) (q (w 0x1c4c022867101e2 0x3c36e827d01a2 0x1b3415e85fb0dda 0xbe4004801d0df2) (w 0x12c0108019005e 0xa41444049807e 0x16435080f101de 0x6401780490e06)))) (q (q (q (w 0x12c36e86cd0dda 0x6600e8021001e 0x1fe41388171036d 0x7040f2813d01be) (w 0x1340018965101e 0x86390800f0156 0x203c102846d0239 0x203c0a181c08053)) (q (w 0x4c45cf899f070a 0xe043e585b2805f 0x2992024c097133e 0x1ffc129404b8ec6) (w 0x13e0ca81eb04ae 0x1660de8b3d04a5 0x43c0278085043e 0x60c236814500d2))) (q (q (w 0x13e4078195040a 0x21a4167841f07e5 0x74c1ed80bf08da 0x11241f88b9f070a) (w 0x25c007822b0262 0x19d2034c01d00de 0x227c2c040ab82fe 0x2ee04b813107e2)) (q (w 0x1b43ed85d70185 0x1c6c01086f90aa2 0x1b3400c801d001e 0x122010c0010d7e) (w 0x17ec0f285bb0006 0x10940cc8233045e 0x2bc05388828093 0x1f6c07885b30d42))))) (q (q (q (q (w 0xca438e82990092 0xbc01187030052 0x8e376803f012e 0x85c12c813b0be5) (w 0x17ec0d483dd0a82 0x1c7402a860f0bae 0x19416b806d057a 0x8c37c804f096e)) (q (w 0x1b3400786dd0e16 0x6400086bf0dda 0x203c389801d0042 0x30c3e140218e42) (w 0x74366800f0bae 0x8e38d802100da 0xca4128808f0d41 0x1374381871316f2))) (q (q (w 0x1b7400086bf0176 0x7437686cd001e 0x4c41488688053 0x267c0e981a10fbe) (w 0x1b74098806907b2 0x1afc04b8021001e 0x8c00c806f0002 0x2b7c3b54013803a)) (q (w 0x3c36e801d0fb6 0x6e2017c0210d9a 0x225423a899f0bee 0x3c435085b3016a) (w 0x25c3818425005e 0x8c055871d0532 0x6401080010d7e 0x3c36e86cd003a)))) (q (q (q (w 0x2e7c2368384805f 0x25c01781310026 0x435f8019003a 0x1d40e840138046) (w 0x141422283c301fa 0x2bc2ba80e70642 0x3b4078868b0352 0x3c36e801901ea)) (q (w 0x1bb438580650d9a 0x1b42eb80010d7e 0x1be4010816d0ce2 0x1f0a009c01d0026) (w 0x9ea017c021003a 0x8bc05785750096 0x1e7c16380ed01e2 0x3c36e84dd16f2))) (q (q (w 0x435f803f0d9a 0x12601780130042 0x2de4194825101a9 0x12438184dd0e26) (w 0x1b3400786dd005e 0x4c010801d0dda 0xa840ba8076805f 0x2214110841f0216)) (q (w 0xe644a08a630932 0x3c36e819503e2 0x13745bc80850d9a 0x8401180130052) (w 0x24c00480d10032 0xfc00086bf005e 0x7d405b85248047 0x15d435080230e3a)))))) (q (q (q (q (q (w 0x6a4366800f0dba 0xbc26e8b79010a 0x435f80130052 0x942000c0210032) (w 0x1a8400087030652 0x1c4c5bc87c301e2 0x1bb4010801309ba 0x7400786dd0d9a)) (q (w 0x3e10b823a8003 0x1a0434288350d0d 0x6608784f28027 0xa3c0cb84eb0681) (w 0x200ec00112e2 0xacc0004021855a 0xa60b180008047 0x2017c1690001))) (q (q (w 0x35c00040498296 0x13e06980008097 0x202ac0cf0001 0x32c0004065817a) (w 0x1be146800080d3 0x203ac28b0001 0x77c0004077851e 0x29e0af8000811f)) (q (w 0x2055c0db0001 0xabc00040b58562 0x2ee0f18000816f 0x205ec1610001) (w 0x1e1400040bf856e 0x31613780008187 0x2063c2810001 0x240400040cb82ca)))) (q (q (q (w 0x2260448000819f 0x2068c8c90001 0x28ec00040d38336 0x35e550800081ab) (w 0x206dca5d0001 0xe8400040df873e 0x3961f2800081c3 0x2073cad10001)) (q (w 0x96c00040fd844a 0x32606480008207 0x2086c1110001 0x984000410f8f0e) (w 0x45613280008223 0x208ec9110001 0x1b04000412b89ae 0x4d63ee80008267))) (q (q (w 0x209bc5890001 0x120c00041398c2a 0x4f641980008277 0x20a0c80b0001) (w 0x15c000414384ee 0x516141800080af 0x20a5c4530001 0x17c0004155910e)) (q (w 0x55e46d800080bf 0x207dc0fb0001 0xf40004159830e 0x5761888000807b) (w 0x20afc5170001 0x146c00041618a32 0x596435800082c7 0x20b4c83f0001))))) (q (q (q (q (w 0x14a4000416d844e 0x5c60bb800082df 0x20bac77d0001 0x44000403b8076) (w 0x6e00d80008023 0x20bbca210001 0x27940004179892e 0x2c6058800082f7)) (q (w 0x20bfc2230001 0x75c00041818f02 0x30606080008307 0x20a8c1510001) (w 0x7c000406b80d6 0x2ce0598000803f 0x20c3c2ab0001 0xe2c00040818102))) (q (q (w 0x5600a80008313 0x20c7c9950001 0x53c0004193944e 0x360068000829f) (w 0x1a82000c05d0001 0x17636e871d024a 0x19e1ea859500cd 0x49605380150181)) (q (w 0x61c02786490055 0x1bb2015c01f101e 0xf84381870b060e 0x192400f86f90e36) (w 0xf8438d402b8056 0x13c00f86f900f6 0x1ccc0b5807480f7 0x1cc06c83c7038e)))) (q (q (q (w 0x2b6c0768683069e 0x7c16a85f10df2 0x4b41c3850a81b3 0x5440bf871b0522) (w 0x1ec01586f901b2 0xaf42fd85d10102 0xae00f86490d7e 0xf8429580f502e5)) (q (w 0x1162040c2d50be2 0x1c5437886a3084e 0x2bc03280810e0e 0xb542fb86bf0056) (w 0x192403d801f0df2 0x8fc37c402b901e 0x1ec01582bd0bf6 0x302015c057003e))) (q (q (w 0x13c00e818711aa 0x4ba00ec649101e 0x3dc07780a3081a 0x30404d83db02f6) (w 0x60403981370a26 0x13c0a8801f0df2 0x1924407802b003a 0x144c0ee86fa803b)) (q (w 0x1cc02bc6f90722 0x2b6c1a081810702 0x1924407801d0006 0x1e200ec04f003e) (w 0x3040b1407987c6 0x3b4039801300fe 0xb542f886f900f2 0x1ee00e8649003e))))))) (q (q (q (q (q (q (w 0x12405980ef025d 0x7c03f80c1081e 0x2ec031818c8093 0x3b402980490136) (w 0x7c015807b02a2 0x12600e880f08da 0x282009c0790025 0x3b403980130032)) (q (w 0x1242f8800515b6 0x1924407846d05aa 0x7400f86f90056 0x1cc04180128093) (w 0x14e07a809e8027 0x19415e85fb0abe 0x7c00e80490c92 0x1264458180803b))) (q (q (w 0x43c0c440638156 0x3ec031817b007a 0x4940c780ec80c7 0x277411789cd02b2) (w 0x434053801480f3 0x1b7403c829100de 0x1e600e802b0072 0x40a03dc9cd03c9)) (q (w 0x277426d82910342 0x7c407864903b6 0x1fe11780af0072 0x49403f81270075) (w 0x1e402a806900f6 0xac00e8063003e 0x7e05b806e803b 0xae148815300dd)))) (q (q (q (w 0x1ca2031c29100e9 0x1c8400e407987b6 0x60c1018b74803b 0x84428407b8212) (w 0xcf401784008043 0x95c091815880ff 0x135419f84008103 0xa600a8029019e)) (q (w 0x12c03f855b00dd 0xf62017c02f0ed2 0x244065811d0916 0x4a418284b48097) (w 0x8e011889680df 0x68c0d3823d0545 0x3e2e885fb001e 0xd0420e803700ed))) (q (q (w 0x44c0c4811080ff 0x64c1544091803a 0xdc09c409b8df2 0x64c3ba81630012) (w 0x28e00e804f028a 0x47a053ca1f01a5 0x1a2c35f817d00c6 0x8c031c03f0dba)) (q (w 0xc1406140ab89ba 0x2ce07580690392 0x1be403080a30156 0x18626e815b003a) (w 0x5b422a81930011 0x722051c01d009e 0x1be40258009060a 0x20409e888b0146))))) (q (q (q (q (w 0x18205bc4dd003a 0x26a030c0b701ea 0xbe027881f005e 0x52c3de89650011) (w 0x19c1ed80cc8137 0xb5430080c3012a 0x19d4017809b016f 0x3c4030801d0df2)) (q (w 0x14fc05f85b0805f 0x60409d8067002a 0x1be404b85b301b6 0x74030802f0cea) (w 0x1be40c880aa802b 0x140be80d2805f 0x13c05940618006 0xb1a017c6f9005e))) (q (q (w 0x2403788cf029a 0x20409e8b110096 0x5400e84dd005e 0x12e3de8162805f) (w 0x504025804f016d 0x2b7c37c80dd02a6 0x16cc03280fe8097 0xbc02586f90116)) (q (w 0x2200ac01d002a 0x1c053402f80a2 0x74030801d005e 0x12c02780528097) (w 0xb5430083c101e2 0xa4414487b88097 0x34a030c17d00ea 0x740308007015a)))) (q (q (q (w 0x7402587c2800f 0x19e01e80ec80c3 0x27a037c01d01a6 0x28c03780c30d26) (w 0x4f426e83c101e2 0x1374037408b8102 0xb1a037c081027a 0x13c034850f036a)) (q (w 0x22c56f806f015e 0x18040308081027a 0x7426e802305aa 0xfc0044061802a) (w 0x62c532406f8296 0x1a2c35f81a9046e 0x3540be80750522 0x121403986dd071a))) (q (q (w 0x1407680f502c6 0x1be00a83c100de 0x17c4004801301d9 0x52c037803f05aa) (w 0x12a009c061002a 0x14a025c0150046 0x4c02782d50c02 0x541e080f10096)) (q (w 0x59405c80fe8027 0x37200aca1f0012 0x54002816302a6 0x1a00ac01d0296) (w 0x2b7c03080150046 0x157a003c01d0026 0x1c00ac04f00ca 0x19c09940078026)))))) (q (q (q (q (q (w 0x18400386751382 0xa40614013803a 0x1b72014c055009e 0xa4009404b8512) (w 0x7403080070cea 0x4e0a58070800f 0x1afc014c2370d15 0x1b42eb86dd0a42)) (q (w 0x186078800701ea 0x58c0be81090139 0x442033c0050222 0x1c600e806f943e) (w 0x18603087c30039 0x9ca040c6750039 0x17c435f80330352 0x172019c6f90c02))) (q (q (w 0x27a045c0af00ca 0xf403b8037090a 0x1f0c07880ed01ea 0xb5430085b30012) (w 0x1db400e8061007e 0x1e003808b00c2 0x21c031406189c6 0x12a031c0ed0046)) (q (w 0x1d41488063005e 0x7426f802302fa 0x1e4596404b800e 0x52c0898471006a) (w 0x1acc004811701da 0xa429040638db2 0x2b7c34484348053 0x1d635f802901e2)))) (q (q (q (w 0x58c0768153010e 0x18c03685d7003a 0x12c0308007003a 0x1afc400807c80c7) (w 0x3bc0ea879b08ce 0x3b40a589b9014a 0xa24153822f0012 0x12c03186dd005e)) (q (w 0xbe01f8061003a 0x8641f185130705 0xb542f887f10cfe 0x12e359806d0b82) (w 0x137c088802302f9 0x1acc08b804a80c7 0x58c0a980750db2 0x1be4031806d0bae))) (q (q (w 0x1407689650106 0x74030802f0006 0x25423f4005800e 0x10e02186d6805f) (w 0x13c017806500a5 0x6ac10886be8097 0x1d840a98509086a 0xa9c14881430256)) (q (w 0x10c0258adf0512 0x138c0be82d50c02 0x19405784df0046 0x30c01786f900d2) (w 0x1c002804f003a 0x1403280af00ba 0xf40b2809e800b 0xb540768601010a))))) (q (q (q (q (w 0x16cc00b84df0122 0x24201ec007000a 0xdfc2ac404b89be 0x180438e870301da) (w 0x5c02585b305aa 0x30c0028007007a 0x160038005002e 0x6ec003c0f50e5d)) (q (w 0x1f4426d8adf0346 0x1bb423982870e36 0xb5430086dd053a 0x7400282bd0c82) (w 0xd3c27180e2802f 0x740768073010e 0x136a00bc017000a 0xf60288adf050e))) (q (q (w 0xa4401e815d0011 0x7436e80170536 0x144c3a84017800a 0x5a201ec2d50be2) (w 0x7a41488703038e 0xd3c142803d0536 0x1cc04186f90d1a 0x1400b80ed12ca)) (q (w 0x1d2c005826a802f 0x1bb438d80090e06 0x10c01786f8807b 0xa9c003826c8087) (w 0x30c02182870e96 0x13c0328069007a 0x7400b80af00aa 0x2341444007800a)))) (q (q (q (w 0x1b405885d70522 0x7401f871b0012 0x5e36e8007000a 0x1be431683150aa1) (w 0x1c0c16a85f10b66 0x1400b86ed0e36 0x138c0264017800e 0x1db40038017000a)) (q (w 0x1d2c1354017800e 0x2bc376871b0e06 0x240058065009e 0x1400b805500d2) (w 0x1404c8010800b 0x15402780690012 0x22002c007002e 0x7fc33d40078296))) (q (q (w 0x144c37d810107c6 0x1b42e086f900ae 0x442005c2c30c1a 0x4600e81131336) (w 0x16a009c0390025 0x1be400d80f301f2 0x2e40098005002f 0x1e0028039000e)) (q (w 0xe403d817d02e9 0x46c010810a807b 0xe6a01fc3ad0043 0x4e420f80f90fb6) (w 0x140448009006e 0xfe05e803e8087 0xeb401f801f0041 0xb543008460803f)))))))) (q (q (q (q (q (q (w 0x10c07c8071003e 0x3dc003801d007a 0x1f6c0ce401f800a 0x7c00380808043) (w 0xca01fc7bd003f 0xb5400f80b9028a 0x74003803f0036 0x1e4b280050072)) (q (w 0x1be400d80f300b5 0x1407c80f7000e 0x1e00280f9002a 0x4e4b280130009) (w 0xf2008c0110301 0x1400e80b502ba 0x464b28010802b 0xf6c385811906ad))) (q (q (w 0x170416a8601019a 0xc7c161860d00da 0x52401c86bf0d12 0x5400882d50c02) (w 0x4c07b801d09c6 0x46002800701e6 0x30a009c4df000d 0x1c008804f005e)) (q (w 0xe423b80ec800f 0x4c00e806f0023 0x440338005000e 0x1401c801d0026) (w 0xf8c2924011800e 0x17ec384869b0d0a 0x1a9407b82bd0966 0x44057804f00ca)))) (q (q (q (w 0x14003801b0df2 0x136c0228552800b 0x162003cadf0dda 0x3c27c4011832a) (w 0x14006400f857a 0x2aec44581708027 0x4cc00e817909ba 0x92200ac005011e)) (q (w 0x4c403583f101ae 0x2c00e401f809e 0x13740c08073009e 0x974381400b8026) (w 0x1afc3458027005f 0x2c376801d0dba 0xa82005c0130df2 0x299420f85d50c02))) (q (q (w 0x27fc5318291110a 0x8bc13481050a6a 0x1b740ca80230022 0x2e0058013000a) (w 0x1afc345800f0e39 0x7436e800b0dda 0xbc02785128017 0x1bb435f868b004e)) (q (w 0x2c00986f90d06 0x38a005c6dd003a 0x159c070400f804e 0x1409e81230023) (w 0x41c0df8024804f 0x112c16482e106b2 0x206c06f846d004e 0x4e40f380e901fe))))) (q (q (q (q (w 0xdc018829100fe 0x5a400180c5030a 0x74027804902f6 0x14005808f0dba) (w 0x12ec4fd85648007 0x53c0ab8207028e 0x8a4064812104e2 0xec445804d018e)) (q (w 0x5e400a84dd0026 0x2c047801d0266 0x10200ac003000a 0x8a40348b5b027e) (w 0x5dc04b8111018e 0x14005808f003a 0xaf42fd809e804b 0x23c0b28015004a))) (q (q (w 0x5600180050016 0x14842ea8601013d 0x57c1148065045e 0x540098005011e) (w 0x5636e800b0006 0x4cc23684890021 0x24c0b0888b0522 0x1b74009803b002a)) (q (w 0xc002800b011e 0x2e00786f88007 0xa007c4e30005 0x3400c401189be) (w 0x13cc07e80350302 0x14236801d032a 0xa240158434801b 0x194078868915be)))) (q (q (q (w 0x141b2805f0052 0x1b7400682bd0ba2 0x3c00e80110006 0x141b2805f0d7e) (w 0x4c005400d8006 0x3c006834f003a 0x14001836500be 0x3ac10683d88007)) (q (w 0x344073800905fa 0x134c25c81b305ce 0x42b18155026a 0x7c00180b508a2) (w 0x3e40104001800a 0x3cc00f800109be 0xa000c003000a 0x600084df002e))) (q (q (w 0xc00984e3002d 0x400e86750017 0x86c08b870a801b 0x44407681c700e6) (w 0xb0c2bf804f0226 0x3400e80010016 0xc009801b0142 0x1b0c1f184428003)) (q (w 0x19ec009801b0df2 0xe407980010d22 0x13541d140018006 0x87429a852f02ae) (w 0x82c001c001000a 0xaea005c001000a 0x94a006c001000a 0x65447b82670872)))))) (q (q (q (q (w 0x4002802303e2 0xfe40168166801f 0xe4c27980bb0032 0x13da008c001000a) (w 0xe8c23e835f11ee 0x59c16280bf0032 0x99c07e84e30216 0x7400781950046)) (q (w 0x452007c0050002 0x9fa009c11315b6 0x174407a8adf01de 0x7426e800f057a) (w 0x3d4003400f8002 0x2003c001003a 0x138c003401581ea 0x4a003c00f0dba))) (q (q (w 0x4002801d009e 0x2b7c1f987b8801f 0x26f420f829101ea 0xf6c47b83fb03b2) (w 0x137c006800b0006 0x140ca8001003a 0x19d400780108007 0x1c00e800308da)) (q (w 0x1e07780008007 0xc00a8adf03d9 0x1c5a44003803a 0x5400186dd0512) (w 0x27740234003803a 0x5e407286a50522 0x2a4460803b08da 0x42c0b780f50252)))) (q (w 0x1a411782550012 0xd9402a804f00ca 0x31c0af82290496 0xc047808500be) (w 0x2001c001000a 0x301ee 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h48 h55 h56 h59 h61 h79 h80 h95 h111 h112 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2568235 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1319 82),(R Z2275 u112 112),Z3762⟩,⟨Z541,Z1479,(R u119 Z2626 119),Z3928⟩,⟨(R u18 Z890 18),Z1790,(R (R Z2960 u123 123) u125 125),Z4128⟩,⟨(R u18 Z1094 18),Z2064,Z3335,(R u18 Z1094 18)⟩⟩,⟨⟨Z176,Z1375,(R u48 Z2330 48),Z3809⟩,⟨(R Z588 u16 16),Z1512,(R (R Z2696 u114 114) u120 120),(R (R Z3957 u56 56) u120 120)⟩,⟨Z951,(R u98 Z1837 98),Z3004,Z4167⟩,⟨Z1182,(R Z2115 u97 97),Z3506,Z1182⟩⟩,⟨⟨(R u7 Z306 7),Z1407,Z2375,Z3858⟩,⟨Z650,Z1546,(R u119 Z2739 119),Z4048⟩,⟨(R u82 Z999 82),(R Z1901 u97 97),Z3117,(R u82 Z999 82)⟩,⟨(R Z1231 u120 120),Z2170,Z3579,(R Z1231 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z1437,(R u48 (R Z2460 u16 16) 48),Z3896⟩,⟨(R u80 Z698 80),(R u98 Z1735 98),(R u127 (R u119 Z2847 119) 127),Z4077⟩,⟨Z1057,(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128),Z1057⟩,⟨Z1277,(R u48 Z2229 48),Z3641,Z1277⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1331 82),(R Z2299 u61 61),Z3784⟩,⟨Z546,(R (R Z1495 u95 95) u125 125),(R u119 Z2633 119),Z3935⟩,⟨(R u82 Z910 82),(R Z1794 u97 97),Z2965,Z4132⟩,⟨(R u82 Z1109 82),Z2080,Z3382,(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1390 u95 95) u123 123),Z2339,Z3823⟩,⟨(R u80 Z610 80),Z1516,Z2710,Z4024⟩,⟨Z963,Z1866,(R Z3016 u114 114),Z963⟩,⟨Z1188,(R u34 Z2128 34),Z3539,Z1188⟩⟩,⟨⟨(R u7 Z319 7),Z1421,(R Z2379 u112 112),Z3868⟩,⟨Z654,Z1552,Z2753,Z4054⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),(R (R Z3122 u123 123) u128 128),(R u82 Z1009 82)⟩,⟨Z1236,(R Z2196 u59 59),Z3594,Z1236⟩⟩,⟨⟨(R u65 Z452 65),Z1441,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3907⟩,⟨(R u80 Z713 80),Z1746,(R (R u119 Z2855 119) u120 120),Z4108⟩,⟨Z1069,(R u7 Z1965 7),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1069⟩,⟨(R Z1285 u81 81),(R u48 Z2236 48),Z3697,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1343,Z2309,Z3792⟩,⟨Z554,Z1500,Z2655,Z3944⟩,⟨Z924,(R u34 Z1802 34),(R Z2989 u50 50),Z4157⟩,⟨Z1126,Z2096,Z3451,Z1126⟩⟩,⟨⟨(R u65 Z226 65),Z1395,(R u48 Z2344 48),Z3837⟩,⟨Z624,Z1530,(R (R Z2724 u55 55) u61 61),Z4031⟩,⟨Z970,Z1882,Z3087,Z970⟩,⟨(R Z1205 u56 56),(R u98 Z2145 98),Z3546,(R Z1205 u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z1426,(R u63 (R u48 Z2390 48) 63),Z3880⟩,⟨(R u79 Z659 79),(R (R Z1629 u16 16) u31 31),(R (R Z2779 u50 50) u56 56),Z4064⟩,⟨Z1021,(R u34 Z1922 34),(R Z3199 u61 61),Z1021⟩,⟨(R Z1259 u17 17),Z2211,Z3614,(R Z1259 u17 17)⟩⟩,⟨⟨(R Z511 u66 66),Z1446,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3914 u56 56) u120 120)⟩,⟨(R u80 (R u79 Z805 79) 80),Z1763,(R (R Z2934 u59 59) u61 61),Z4112⟩,⟨(R Z1074 u81 81),Z2011,(R u63 (R u48 Z3270 48) 63),(R Z1074 u81 81)⟩,⟨(R u18 Z1293 18),Z2252,Z3722,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3800⟩,⟨Z558,Z1504,Z2681,Z3950⟩,⟨Z937,(R u98 Z1826 98),Z2995,(R (R Z4162 u56 56) u120 120)⟩,⟨(R u119 Z1159 119),Z2109,Z3491,(R u119 Z1159 119)⟩⟩,⟨⟨(R Z244 u71 71),Z1401,Z2363,Z3847⟩,⟨(R u79 Z645 79),Z1536,(R u119 Z2730 119),Z4040⟩,⟨(R u18 Z983 18),Z1893,(R Z3094 u59 59),(R u18 Z983 18)⟩,⟨Z1214,(R u98 Z2157 98),Z3574,Z1214⟩⟩,⟨⟨(R u1 Z424 1),Z1430,(R u48 Z2456 48),Z3884⟩,⟨Z669,(R u80 Z1646 80),(R (R Z2800 u114 114) u120 120),Z4073⟩,⟨Z1038,(R u98 Z1942 98),Z3222,Z1038⟩,⟨Z1265,(R (R Z2222 u111 111) u123 123),Z3620,Z1265⟩⟩,⟨⟨Z522,(R (R Z1470 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨(R u80 (R u79 Z811 79) 80),Z1779,Z2947,(R (R Z4120 u56 56) u120 120)⟩,⟨(R u18 Z1081 18),(R u48 Z2026 48),Z3318,(R u18 Z1081 18)⟩,⟨(R u18 Z1305 18),Z2259,Z3756,(R u18 Z1305 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),Z2276,Z3763⟩,⟨(R u79 Z543 79),Z1481,(R u119 Z2627 119),Z3929⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1791,(R (R Z2961 u123 123) u125 125),(R (R Z4129 u56 56) u120 120)⟩,⟨(R u82 Z1103 82),Z2067,Z3337,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1381,(R u48 Z2331 48),Z3813⟩,⟨(R u80 Z597 80),Z1513,(R (R Z2699 u114 114) u120 120),Z3959⟩,⟨Z952,(R u98 Z1839 98),Z3007,Z952⟩,⟨Z1184,(R Z2116 u97 97),Z3521,Z1184⟩⟩,⟨⟨(R u7 Z307 7),Z1411,(R Z2376 u112 112),Z3860⟩,⟨Z651,Z1549,(R u119 Z2742 119),Z4049⟩,⟨(R u82 Z1000 82),(R Z1903 u97 97),(R (R Z3118 u123 123) u128 128),(R u82 Z1000 82)⟩,⟨(R Z1232 u120 120),(R Z2191 u59 59),Z3589,(R Z1232 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z1438,(R u48 (R Z2461 u16 16) 48),Z3901⟩,⟨(R u80 Z701 80),(R u98 Z1736 98),(R u127 (R u119 Z2849 119) 127),Z4078⟩,⟨Z1058,(R u98 Z1950 98),(R (R Z3227 u125 125) u128 128),Z1058⟩,⟨Z1280,(R u48 Z2230 48),Z3644,Z1280⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1332 82),(R Z2300 u61 61),Z3786⟩,⟨Z548,(R (R Z1496 u95 95) u125 125),(R u119 Z2639 119),(R (R Z3936 u56 56) u120 120)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1795 u97 97),Z2966,(R (R Z4154 u56 56) u120 120)⟩,⟨(R u82 Z1113 82),Z2083,Z3432,(R u82 Z1113 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1392 u95 95) u123 123),(R u48 Z2341 48),Z3830⟩,⟨Z611,Z1519,Z2719,Z4028⟩,⟨(R Z964 u81 81),Z1867,(R Z3017 u114 114),(R Z964 u81 81)⟩,⟨Z1190,(R u34 Z2131 34),Z3540,Z1190⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),Z1423,(R Z2381 u112 112),Z3873⟩,⟨(R u79 Z656 79),Z1606,Z2761,Z4055⟩,⟨(R u82 Z1010 82),(R u34 Z1916 34),(R Z3123 u128 128),(R u82 Z1010 82)⟩,⟨Z1242,Z2198,Z3595,Z1242⟩⟩,⟨⟨Z455,Z1443,Z2525,Z3908⟩,⟨(R u80 (R u79 Z751 79) 80),Z1751,Z2912,Z4109⟩,⟨(R Z1070 u81 81),(R Z1979 u55 55),(R u63 Z3265 63),(R Z1070 u81 81)⟩,⟨(R Z1286 u81 81),(R u48 Z2240 48),Z3716,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1355,Z2311,Z3793⟩,⟨(R u79 Z555 79),Z1501,Z2656,Z3945⟩,⟨Z926,(R u34 Z1810 34),(R Z2991 u50 50),(R (R Z4158 u56 56) u120 120)⟩,⟨Z1129,Z2102,Z3456,Z1129⟩⟩,⟨⟨(R u65 Z237 65),Z1397,(R u48 Z2345 48),Z3840⟩,⟨Z626,Z1533,(R (R Z2726 u55 55) u61 61),Z4035⟩,⟨(R u18 Z971 18),Z1886,Z3091,(R u18 Z971 18)⟩,⟨Z1210,(R u98 Z2148 98),Z3553,Z1210⟩⟩,⟨⟨(R u1 Z420 1),Z1427,(R u63 Z2394 63),Z3881⟩,⟨(R u79 Z660 79),(R (R Z1630 u16 16) u31 31),Z2787,Z4067⟩,⟨Z1023,(R u98 Z1936 98),(R Z3200 u61 61),Z1023⟩,⟨(R Z1260 u17 17),(R (R Z2217 u111 111) u123 123),Z3616,(R Z1260 u17 17)⟩⟩,⟨⟨Z512,Z1447,Z2594,Z3915⟩,⟨(R u80 (R u79 Z806 79) 80),Z1766,(R (R Z2935 u59 59) u61 61),Z4113⟩,⟨(R Z1075 u81 81),(R u48 Z2013 48),(R u63 Z3271 63),(R Z1075 u81 81)⟩,⟨(R u18 Z1297 18),Z2253,Z3733,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3801⟩,⟨Z562,Z1506,Z2682,Z3951⟩,⟨(R Z941 u17 17),(R u98 Z1827 98),Z2997,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u119 Z1162 119),(R Z2111 u97 97),Z3493,(R u119 Z1162 119)⟩⟩,⟨⟨Z289,Z1402,Z2364,Z3848⟩,⟨(R u79 Z646 79),Z1539,Z2733,Z4044⟩,⟨(R u18 Z985 18),Z1894,(R Z3096 u59 59),(R u18 Z985 18)⟩,⟨Z1222,(R u98 Z2158 98),Z3575,Z1222⟩⟩,⟨⟨(R u65 Z434 65),Z1432,(R u48 (R Z2457 u16 16) 48),Z3885⟩,⟨Z681,(R u80 Z1649 80),(R (R Z2802 u114 114) u120 120),Z4074⟩,⟨Z1043,(R u98 Z1943 98),Z3223,Z1043⟩,⟨Z1268,Z2223,Z3632,Z1268⟩⟩,⟨⟨Z528,(R (R Z1471 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨(R u80 Z814 80),Z1780,Z2948,Z4122⟩,⟨(R u18 Z1087 18),Z2041,Z3327,(R u18 Z1087 18)⟩,⟨(R u18 Z1306 18),Z2265,Z3758,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),Z2294,Z3764⟩,⟨(R u79 Z544 79),Z1490,Z2630,Z3930⟩,⟨(R u82 Z906 82),Z1792,(R Z2962 u123 123),Z4130⟩,⟨(R u82 Z1107 82),Z2070,Z3339,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1388 u95 95),(R u48 Z2332 48),Z3816⟩,⟨(R u80 Z598 80),Z1514,Z2700,Z3960⟩,⟨Z960,Z1852,(R Z3013 u114 114),Z960⟩,⟨Z1185,(R u34 Z2122 34),Z3536,Z1185⟩⟩,⟨⟨(R u7 Z310 7),Z1412,(R Z2377 u112 112),Z3861⟩,⟨Z652,Z1550,Z2745,Z4050⟩,⟨(R u82 Z1007 82),Z1905,(R (R Z3119 u123 123) u128 128),(R u82 Z1007 82)⟩,⟨(R Z1233 u120 120),(R Z2193 u59 59),Z3591,(R Z1233 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z1439,Z2488,Z3902⟩,⟨(R u80 Z709 80),(R u98 Z1739 98),(R u127 (R u119 Z2850 119) 127),Z4103⟩,⟨Z1063,Z1958,(R Z3229 u128 128),Z1063⟩,⟨(R Z1282 u81 81),Z2233,Z3684,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1337,(R Z2302 u61 61),Z3787⟩,⟨(R u79 Z550 79),(R (R Z1497 u95 95) u125 125),(R Z2644 u123 123),Z3938⟩,⟨Z917,(R Z1796 u97 97),Z2969,Z4155⟩,⟨(R u82 Z1115 82),(R Z2089 u33 33),Z3437,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1393 u95 95) u123 123),(R u48 Z2342 48),Z3833⟩,⟨Z615,Z1527,(R (R Z2721 u55 55) u61 61),Z4029⟩,⟨(R Z966 u81 81),Z1868,Z3071,(R Z966 u81 81)⟩,⟨Z1196,(R u34 Z2132 34),Z3542,Z1196⟩⟩,⟨⟨Z369,Z1424,(R u63 (R u48 Z2385 48) 63),Z3874⟩,⟨(R u79 Z657 79),Z1617,Z2762,(R (R Z4061 u56 56) u120 120)⟩,⟨(R u82 Z1011 82),(R u34 Z1917 34),Z3177,(R u82 Z1011 82)⟩,⟨Z1247,Z2200,Z3596,Z1247⟩⟩,⟨⟨(R Z507 u66 66),Z1444,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3912⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1752,Z2932,(R (R Z4110 u56 56) u120 120)⟩,⟨(R Z1071 u81 81),(R u119 Z1987 119),(R u63 (R u48 Z3267 48) 63),(R Z1071 u81 81)⟩,⟨(R Z1287 u81 81),(R u48 Z2241 48),Z3718,(R Z1287 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1363 u31 31) u59 59),Z2320,Z3794⟩,⟨(R u79 Z556 79),Z1502,(R (R Z2670 u50 50) u56 56),Z3946⟩,⟨Z934,(R u34 Z1811 34),Z2992,Z4160⟩,⟨(R (R Z1151 u31 31) u55 55),Z2103,Z3488,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1399,Z2361,Z3841⟩,⟨Z628,Z1534,(R u119 Z2727 119),Z4038⟩,⟨(R u18 Z972 18),Z1887,(R Z3092 u59 59),(R u18 Z972 18)⟩,⟨Z1211,(R u98 Z2151 98),Z3561,Z1211⟩⟩,⟨⟨(R u1 Z421 1),Z1428,(R u63 Z2396 63),Z3882⟩,⟨Z663,(R (R Z1631 u16 16) u31 31),Z2788,Z4068⟩,⟨Z1025,(R u98 Z1937 98),(R Z3201 u61 61),Z1025⟩,⟨Z1262,(R (R Z2219 u111 111) u123 123),Z3618,Z1262⟩⟩,⟨⟨Z516,Z1452,(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z1770 u33 33),(R (R Z2938 u59 59) u61 61),Z4118⟩,⟨Z1076,(R u48 Z2016 48),(R u63 (R u48 Z3274 48) 63),Z1076⟩,⟨(R u18 Z1302 18),Z2257,Z3735,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨Z172,Z1369,(R (R Z2328 u111 111) u125 125),Z3803⟩,⟨Z568,Z1508,Z2693,Z3955⟩,⟨Z948,(R u98 Z1828 98),Z2998,(R (R Z4164 u56 56) u120 120)⟩,⟨(R u119 Z1168 119),(R Z2112 u97 97),Z3495,(R u119 Z1168 119)⟩⟩,⟨⟨(R Z295 u66 66),Z1404,Z2365,Z3849⟩,⟨(R u79 Z647 79),Z1541,Z2736,Z4045⟩,⟨(R u82 Z997 82),Z1898,Z3111,(R u82 Z997 82)⟩,⟨Z1225,(R u98 Z2160 98),Z3577,Z1225⟩⟩,⟨⟨(R u65 Z437 65),Z1433,(R u48 (R Z2458 u16 16) 48),Z3886⟩,⟨(R Z694 u16 16),(R (R Z1654 u95 95) u128 128),(R u127 (R u119 Z2843 119) 127),(R (R Z4075 u56 56) u120 120)⟩,⟨(R Z1046 u17 17),(R u98 Z1944 98),(R (R Z3224 u125 125) u128 128),(R Z1046 u17 17)⟩,⟨Z1273,(R u48 Z2224 48),Z3633,Z1273⟩⟩,⟨⟨Z532,(R (R Z1473 u31 31) u61 61),(R u119 Z2621 119),Z3924⟩,⟨(R u80 Z820 80),Z1781,Z2958,Z4123⟩,⟨(R u18 Z1088 18),Z2044,Z3328,(R u18 Z1088 18)⟩,⟨(R u18 Z1308 18),Z2269,Z3759,(R u18 Z1308 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R Z2297 u61 61),Z3774⟩,⟨(R u79 Z545 79),(R Z1494 u95 95),(R u119 Z2632 119),Z3934⟩,⟨(R u82 Z907 82),(R Z1793 u97 97),(R (R Z2964 u123 123) u125 125),Z4131⟩,⟨(R u82 Z1108 82),Z2076,Z3341,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1389 u95 95) u123 123),(R u48 Z2333 48),Z3817⟩,⟨(R u80 Z604 80),Z1515,Z2706,Z4023⟩,⟨Z961,Z1854,(R Z3015 u114 114),Z961⟩,⟨Z1187,(R u34 Z2125 34),Z3538,Z1187⟩⟩,⟨⟨(R u7 Z316 7),Z1413,(R Z2378 u112 112),Z3866⟩,⟨Z653,Z1551,(R Z2751 u125 125),Z4053⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),(R (R Z3120 u123 123) u128 128),(R u82 Z1008 82)⟩,⟨Z1235,(R Z2195 u59 59),Z3593,Z1235⟩⟩,⟨⟨(R u65 Z450 65),Z1440,Z2499,Z3903⟩,⟨(R u80 Z710 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u119 Z2852 119) 127),Z4104⟩,⟨Z1064,(R u7 Z1962 7),(R u63 Z3235 63),Z1064⟩,⟨(R Z1283 u81 81),(R u48 Z2235 48),Z3686,(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1341,Z2307,Z3789⟩,⟨(R u79 Z551 79),(R (R Z1499 u95 95) u125 125),Z2647,Z3939⟩,⟨Z922,Z1799,Z2978,Z4156⟩,⟨(R u82 Z1120 82),Z2093,Z3441,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1394,(R u48 Z2343 48),Z3835⟩,⟨Z618,Z1528,(R (R Z2722 u55 55) u61 61),(R (R Z4030 u56 56) u120 120)⟩,⟨(R Z967 u81 81),Z1880,Z3085,(R Z967 u81 81)⟩,⟨Z1199,(R u34 Z2134 34),Z3543,Z1199⟩⟩,⟨⟨(R Z402 u71 71),Z1425,(R u63 (R u48 Z2388 48) 63),Z3875⟩,⟨(R u79 Z658 79),(R Z1628 u31 31),(R (R Z2776 u50 50) u56 56),Z4063⟩,⟨(R u82 Z1012 82),(R u34 Z1918 34),(R Z3198 u61 61),(R u82 Z1012 82)⟩,⟨Z1248,Z2205,Z3613,Z1248⟩⟩,⟨⟨(R Z510 u66 66),Z1445,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3913⟩,⟨(R u80 (R u79 Z804 79) 80),Z1754,(R (R Z2933 u59 59) u61 61),Z4111⟩,⟨(R Z1072 u81 81),(R (R Z2006 u71 71) u111 111),(R u63 Z3268 63),(R Z1072 u81 81)⟩,⟨(R u18 Z1290 18),(R u48 Z2242 48),Z3719,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3799⟩,⟨(R u79 Z557 79),Z1503,(R (R Z2673 u50 50) u56 56),Z3949⟩,⟨Z935,(R u34 Z1813 34),Z2994,Z4161⟩,⟨Z1156,Z2106,Z3489,Z1156⟩⟩,⟨⟨(R u65 Z239 65),Z1400,Z2362,Z3842⟩,⟨(R Z640 u15 15),Z1535,(R u119 Z2729 119),Z4039⟩,⟨(R u18 Z981 18),Z1892,(R Z3093 u59 59),(R u18 Z981 18)⟩,⟨Z1213,(R u98 Z2154 98),Z3572,Z1213⟩⟩,⟨⟨(R u1 Z423 1),Z1429,(R u48 Z2446 48),Z3883⟩,⟨Z664,(R u80 Z1644 80),Z2799,Z4069⟩,⟨Z1032,(R u98 Z1938 98),Z3221,Z1032⟩,⟨Z1264,(R (R Z2221 u111 111) u123 123),Z3619,Z1264⟩⟩,⟨⟨Z521,(R (R Z1469 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3917⟩,⟨(R u80 (R u79 Z809 79) 80),Z1777,Z2946,Z4119⟩,⟨(R u18 Z1077 18),(R u48 Z2020 48),Z3317,(R u18 Z1077 18)⟩,⟨(R u18 Z1303 18),Z2258,Z3739,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨Z173,Z1370,Z2329,Z3806⟩,⟨Z575,Z1510,(R (R Z2694 u114 114) u120 120),Z3956⟩,⟨Z949,(R u98 Z1836 98),Z3003,Z4165⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2114 u97 97),Z3496,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u7 Z303 7),Z1406,Z2374,Z3854⟩,⟨(R u79 Z648 79),Z1542,(R u119 Z2738 119),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u82 Z998 82),(R Z1900 u97 97),Z3113,(R u82 Z998 82)⟩,⟨(R Z1230 u120 120),(R u98 Z2161 98),Z3578,(R Z1230 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z1436,(R u48 (R Z2459 u16 16) 48),Z3895⟩,⟨(R Z695 u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 (R u119 Z2846 119) 127),Z4076⟩,⟨Z1051,(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z1051⟩,⟨Z1274,(R u48 Z2228 48),Z3639,Z1274⟩⟩,⟨⟨(R u79 Z539 79),Z1478,Z2623,Z3925⟩,⟨(R (R u80 Z829 80) u112 112),Z1789,(R (R Z2959 u123 123) u125 125),Z4127⟩,⟨(R u18 Z1089 18),(R (R Z2063 u112 112) u120 120),Z3333,(R u18 Z1089 18)⟩,⟨(R u82 Z1316 82),(R Z2271 u112 112),Z3760,(R u82 Z1316 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
