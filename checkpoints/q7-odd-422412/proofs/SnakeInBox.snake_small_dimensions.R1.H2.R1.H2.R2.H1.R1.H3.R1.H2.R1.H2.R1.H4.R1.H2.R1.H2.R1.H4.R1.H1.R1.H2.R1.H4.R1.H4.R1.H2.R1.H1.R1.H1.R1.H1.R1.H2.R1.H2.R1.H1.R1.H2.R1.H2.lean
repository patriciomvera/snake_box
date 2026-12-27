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
private def s2577036 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 835662) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3473719)) (node (lf 3422773267) (lf 136901614280857) (lf 8389369885) (lf 3506539)) (node (lf 120409073868947) (lf 12953559217) (lf 68726792478765) (lf 10201415704)) (node (lf 11879653543) (lf 5436448843) (lf 1121530463204868280) (lf 16643981358))) (node (node (node (lf 4764917767) (lf 14630600794) (lf 4764917767) (lf 4764917767)) (lf 3825639445) (lf 972895731106496662) (lf 3547567)) (node (lf 30238247673863) (lf 103916399648939) (lf 778319) (lf 3252619)) (node (lf 1286289) (lf 1679561) (lf 1990771) (lf 15369207836)) (node (lf 58827026554891) (lf 8707854109071898132620) (lf 139104597409980) (lf 105565599039546))) (node (node (node (lf 2885902347) (lf 16643981414) (lf 2885902347) (lf 2885902347)) (lf 1396146674501730326) (lf 136903762043081) (lf 3277139)) (node (lf 14429642887) (lf 68723570860077) (lf 827491) (lf 83572547584016)) (node (lf 1466531) (lf 1646665) (lf 66528306159701) (lf 1597603)) (node (lf 12685025453) (lf 50033618231379) (lf 3293443) (lf 117660629778496))) (node (node (lf 774704907479523466) (lf 66524279136281) (lf 121510733373595) (lf 3440993)) (node (lf 32437539397643) (lf 139101174472885) (lf 66527500755017) (lf 136349106503696)) (node (lf 56628003282983) (lf 14564270217) (lf 9298276040562678857908) (lf 16644333688)) (node (lf 12953460909) (lf 133605092909203) (lf 3260709) (lf 1597541)))) (node (node (node (node (lf 1597575) (lf 16912449614) (lf 1597575) (lf 1597575)) (lf 102816619585683) (lf 1761367) (lf 3391803)) (node (lf 12013723795) (lf 136901614182553) (lf 139103053766861) (lf 3309933)) (node (lf 51129237069845) (lf 581699) (lf 16980484301) (lf 10469269532)) (node (lf 12416589993) (lf 7315529805) (lf 68727329366109) (lf 12214362166))) (node (node (node (lf 11208417415) (lf 835685) (lf 11208417415) (lf 11208417415)) (lf 12685058227) (lf 5973401685) (lf 3260741)) (node (lf 10256777027746147745798) (lf 103366643826842) (lf 6241853521) (lf 3187075)) (node (lf 1581201) (lf 1876173) (lf 1666395641519816754) (lf 136349911810076)) (node (lf 94569476931722) (lf 5302214727) (lf 1139544861982818492) (lf 117660227125306))) (node (node (node (lf 13624254603) (lf 16912449642) (lf 13624254603) (lf 13624254603)) (lf 828762948696850582) (lf 136903761928345) (lf 3424599)) (node (lf 1253401) (lf 35738221912093) (lf 1876195) (lf 100065222246416)) (node (lf 1384611) (lf 5973352521) (lf 112434676557187076642734132) (lf 14362632278)) (node (lf 15906349229) (lf 63228026216531) (lf 3482023) (lf 12885737536))) (node (node (lf 3154255879) (lf 66524816023593) (lf 990912328639266970) (lf 3342691)) (node (lf 10404368996933625331722) (lf 139100905971869) (lf 16712016073) (lf 10939990040)) (node (lf 56628540137479) (lf 50033081294923) (lf 66527500640313) (lf 12482723886)) (node (lf 12953460881) (lf 8929206032956583854226) (lf 3260711) (lf 868419)))) (node (node (node (node (lf 1335443) (lf 14362132566) (lf 1335443) (lf 1335443)) (lf 6863008549520194945170) (lf 12617996333166656897094) (lf 3522875)) (node (lf 14161436819) (lf 1531963) (lf 139103053652125) (lf 3391859)) (node (lf 10478164998020038606868) (lf 1630403) (lf 1135037413527748780) (lf 102265050841116)) (node (lf 15637749897) (lf 14027432139) (lf 14020102025498824900668) (lf 119858981978166))) (node (node (node (lf 92919001391241) (lf 16241279077) (lf 92919001391241) (lf 92919001391241)) (lf 16443187381) (lf 66526426882073) (lf 3424585)) (node (lf 14429659287) (lf 1548349) (lf 1585337443887579216) (lf 3416479)) (node (lf 105563586494608) (lf 56630151028807) (lf 134156727894226) (lf 12214255651)) (node (lf 4094042157) (lf 5436465225) (lf 1056893) (lf 12483084346))) (node (node (lf 909820593553113227) (lf 100617260679318) (lf 1794139) (lf 3359067)) (node (lf 12416393367) (lf 106115557187765) (lf 57731273482311) (lf 13087408144)) (node (lf 1482921) (lf 99135754527527676485877768) (lf 139104664576213) (lf 1335397)) (node (lf 3288719399) (lf 102157552558725185994768402) (lf 3490065) (lf 138551351017536))) (node (node (lf 3288473613) (lf 106115288719529) (lf 6241869901) (lf 3506535)) (node (lf 14698127515) (lf 9298023808193998979228) (lf 59930565173323) (lf 105563317338136)) (node (lf 100066766635142) (lf 58829174300683) (lf 13872528070709319761976) (lf 639022)) (node (lf 63225878454323) (lf 7852433491) (lf 3457327) (lf 16643981379)))) (node (node (node (node (lf 73735) (lf 138552827412566) (lf 73735) (lf 73735)) (lf 3825639475) (lf 119311441748119) (lf 3408193)) (node (lf 954862087519248530) (lf 1414163272303001642) (lf 1135028616763637916) (lf 3539315)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 1908945) (lf 10469621788)) (node (lf 58827026571307) (lf 14027432077) (lf 139104664527037) (lf 12214681654))) (node (node (node (lf 1138699) (lf 16912449637) (lf 1138699) (lf 1138699)) (lf 31339772796951) (lf 5973286937) (lf 3440975)) (node (lf 12282159251) (lf 68723839311931) (lf 63229100089443) (lf 3441023)) (node (lf 417827) (lf 56630687883271) (lf 1099011914909499570) (lf 12885426211)) (node (lf 11879686315) (lf 14027432081) (lf 1056833) (lf 138550948364346))) (node (node (lf 95118293049483) (lf 35737953558569) (lf 12765570287955625000986) (lf 3244381)) (node (lf 7969822186296669536392) (lf 139100906021045) (lf 1612345848116297766) (lf 15369109520)) (node (lf 1876149) (lf 13490512009) (lf 139104664330421) (lf 1335402)) (node (lf 26941189365777) (lf 133605092925651) (lf 3293467) (lf 14362894422))) (node (node (lf 1204243) (lf 136901614297257) (lf 8389369941) (lf 3359083)) (node (lf 14698111123) (lf 1441222253865304120) (lf 1630362445917274154) (lf 117657945423896)) (node (lf 7046766631) (lf 119860459299010) (lf 136904835801273) (lf 1876014)) (node (lf 63225610002451) (lf 14564368595) (lf 3326259) (lf 14362001486))))) (node (node (node (node (node (lf 1138823) (lf 868430) (lf 1138823) (lf 1138823)) (lf 102816619602099) (lf 14564368533) (lf 3506487)) (node (lf 5570256915) (lf 106115288604825) (lf 105181121517887267174711324) (lf 3539307)) (node (lf 120409073868939) (lf 12953526449) (lf 59930564993069) (lf 133051108442136)) (node (lf 12416524455) (lf 6241755211) (lf 136904768684216) (lf 16912449582))) (node (node (node (lf 10134560903) (lf 133055537627226) (lf 10134560903) (lf 10134560903)) (lf 7852204085) (lf 118761685827734) (lf 3178821)) (node (lf 47832447000599) (lf 103916399648923) (lf 6376087639) (lf 3375481)) (node (lf 1581213) (lf 1745097) (lf 64329148424243) (lf 10469818396)) (node (lf 58827831861259) (lf 44535523139655) (lf 139104597278908) (lf 12482797626))) (node (node (node (lf 5033385995) (lf 16912449638) (lf 5033385995) (lf 5033385995)) (lf 1396146124410372118) (lf 119311441666201) (lf 3293523)) (node (lf 14429905047) (lf 68723570860061) (lf 860261) (lf 85771570872336)) (node (lf 1859747) (lf 5436416071) (lf 66528306159669) (lf 639011)) (node (lf 11879686285) (lf 63227757764691) (lf 3326211) (lf 119859653066816))) (node (node (lf 918820095555379338) (lf 35737953542169) (lf 120960977617098) (lf 3490145)) (node (lf 50031738724379) (lf 106115557073053) (lf 66527500754985) (lf 138548129792016)) (node (lf 56628540153895) (lf 15638012041) (lf 2039929) (lf 16912449571)) (node (lf 11879686289) (lf 8929206034056162730178) (lf 3309861) (lf 1876163)))) (node (node (node (node (lf 1204363) (lf 119861129461846) (lf 1204363) (lf 1204363)) (lf 133603213631667) (lf 48934106587207) (lf 3440955)) (node (lf 14161207443) (lf 7084382990303170461848) (lf 121510733389981) (lf 3342701)) (node (lf 51131384569883) (lf 614467) (lf 16980484269) (lf 10940022812)) (node (lf 15637815465) (lf 5436448781) (lf 68727329366077) (lf 13087719478))) (node (node (node (lf 13355901063) (lf 1876070) (lf 13355901063) (lf 13355901063)) (lf 12148170901) (lf 5973401673) (lf 3293509)) (node (lf 10268893331) (lf 103366643761306) (lf 12987084340327049003088) (lf 3219847)) (node (lf 10537345169) (lf 1876181) (lf 1666395641519685682) (lf 138548935098396)) (node (lf 102266058326154) (lf 12322848423588720623686) (lf 1056863) (lf 119859250413626))) (node (node (node (lf 11476885643) (lf 136355683172466) (lf 11476885643) (lf 11476885643)) (lf 101167352135846) (lf 1117012018962530504) (lf 3473751)) (node (lf 48932092846089) (lf 68723839311917) (lf 1908965) (lf 102264245534736)) (node (lf 1417379) (lf 7047094345) (lf 139104933028083) (lf 14630469667)) (node (lf 8707709976289488486540) (lf 50033618214931) (lf 3514795) (lf 12885770304))) (node (node (lf 5301985297) (lf 66524816023577) (lf 120410617757850) (lf 3408231)) (node (lf 10537361555) (lf 139100905906333) (lf 16712016041) (lf 10200924184)) (node (lf 88858040197222780681601030) (lf 58829174317131) (lf 13872528070710125199448) (lf 12885426222)) (node (lf 1466419) (lf 1744981) (lf 3359023) (lf 1597546)))) (node (node (node (node (lf 1597587) (lf 14362165334) (lf 1597587) (lf 1597587)) (lf 8929043885775664726162) (lf 12617996333166656897046) (lf 3277117)) (node (lf 15944596496403) (lf 33539064487979) (lf 1135028616763703500) (lf 3424627)) (node (lf 10478164998020038606860) (lf 1663171) (lf 1941737) (lf 105563585773596)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 14020102025498824769596) (lf 12214640694))) (node (node (node (lf 900803498022609030) (lf 16242221170) (lf 900803498022609030) (lf 900803498022609030)) (lf 16443220149) (lf 8120901717) (lf 3162443)) (node (lf 100615582834823) (lf 35738222026805) (lf 1585337443887546448) (lf 3359103)) (node (lf 1335331) (lf 56630687948871) (lf 134156727894194) (lf 12215148598)) (node (lf 3288702989) (lf 5436465169) (lf 8658067521) (lf 12483117114))) (node (node (lf 1155085) (lf 1515577) (lf 51133398278219) (lf 3391835)) (node (lf 119307280507017) (lf 106115557187757) (lf 57731273482279) (lf 9664315408)) (node (lf 1876137) (lf 14027399367) (lf 139104664576181) (lf 835619)) (node (lf 1360113478899417126) (lf 102158438002440724053245970) (lf 3162391) (lf 639043))) (node (node (lf 5436219409) (lf 106115288719513) (lf 8389369947) (lf 3211625)) (node (lf 120407060603019) (lf 1581121) (lf 59930564976683) (lf 10201096216)) (node (lf 1384489) (lf 99739700883462732043010058) (lf 136905641238745) (lf 14362001454)) (node (lf 63225475784723) (lf 7852466261) (lf 3522863) (lf 16644595832)))) (node (node (node (node (lf 188423) (lf 14630559834) (lf 188423) (lf 188423)) (lf 4094074931) (lf 118761685926086) (lf 3440961)) (node (lf 1237015) (lf 1414163272303001626) (lf 1135028616360984732) (lf 3277173)) (node (lf 1269911) (lf 1646787) (lf 1908913) (lf 117658213859356)) (node (lf 58827831877675) (lf 15906611405) (lf 139104664395965) (lf 133053121708086))) (node (node (node (lf 221195) (lf 16913309820) (lf 221195) (lf 221195)) (lf 31339772698647) (lf 8120901657) (lf 3457359)) (node (lf 14429642899) (lf 33539064504349) (lf 106994141370980030466244642) (lf 3473791)) (node (lf 811043) (lf 98530627489893313900199942) (lf 133605831098546) (lf 12886237248)) (node (lf 12684992683) (lf 14027399313) (lf 3162371) (lf 12885450816))) (node (node (lf 112710479126669) (lf 35737953558553) (lf 12765570287955624935450) (lf 3318163)) (node (lf 1269787) (lf 103916399599773) (lf 1612345848116068390) (lf 9664512016)) (node (lf 1026919682631073954) (lf 14564335817) (lf 9298276040563618513076) (lf 16241279011)) (node (lf 35737416622121) (lf 133605361361107) (lf 3490077) (lf 14630469699))) (node (node (lf 1812127763) (lf 136901614297241) (lf 6241820701) (lf 3391851)) (node (lf 12550627467) (lf 1441222253865304112) (lf 1630361895557480490) (lf 119856968712216)) (node (lf 3825606697) (lf 112163810721930) (lf 136905574121688) (lf 835630)) (node (lf 63225878437907) (lf 14832804051) (lf 3359031) (lf 14630469710))))) (node (node (node (node (node (lf 1204359) (lf 16241279054) (lf 1204359) (lf 1204359)) (lf 133602945179827) (lf 16443482325) (lf 3522871)) (node (lf 5570453523) (lf 136902151184553) (lf 139103053766869) (lf 3178861)) (node (lf 8043618171440365453450) (lf 106115490054320) (lf 13429720636300764741676) (lf 136349643374616)) (node (lf 11342766217) (lf 7315497035) (lf 1121530463204868280) (lf 102266795671606))) (node (node (node (lf 11208302727) (lf 136354072559706) (lf 11208302727) (lf 11208302727)) (lf 7852236853) (lf 118211594469526) (lf 3195205)) (node (lf 47832446984211) (lf 102816351084699) (lf 6376087631) (lf 3424633)) (node (lf 1253521) (lf 1876169) (lf 63228563054643) (lf 10469851164)) (node (lf 102815948431499) (lf 5436465227) (lf 139104060407996) (lf 13087752250))) (node (node (node (lf 10403029131) (lf 16241279082) (lf 10403029131) (lf 10403029131)) (lf 101717107957911) (lf 136903762043033) (lf 3342675)) (node (lf 118209782145159) (lf 35738221977629) (lf 893029) (lf 10939924496)) (node (lf 434221) (lf 5973286983) (lf 112434528969722038816768052) (lf 1335374)) (node (lf 15906250925) (lf 63228026200147) (lf 3350935) (lf 12885729344))) (node (node (lf 918828892453707914) (lf 66524816023605) (lf 120960977617050) (lf 3514795)) (node (lf 50031738707987) (lf 139101174472877) (lf 13282128667113555558440) (lf 85772107743256)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 66528306077785) (lf 16912769148)) (node (lf 12953460905) (lf 8043744303020015894674) (lf 3326245) (lf 835651)))) (node (node (node (node (lf 1335435) (lf 14362124374) (lf 1335435) (lf 1335435)) (lf 133602945163411) (lf 48934106587159) (lf 3473723)) (node (lf 12013756563) (lf 9150418326558640242840) (lf 139103053766813) (lf 3285391)) (node (lf 51131384569877) (lf 680003) (lf 15906480301) (lf 10469359644)) (node (lf 12416524425) (lf 7315628109) (lf 68727329235005) (lf 12214452278))) (node (node (node (lf 13356032135) (lf 868453) (lf 13356032135) (lf 13356032135)) (lf 16443154611) (lf 8120901719) (lf 3342661)) (node (lf 118207768879251) (lf 846779546229620890) (lf 1585318752055656528) (lf 3375485)) (node (lf 12953297049) (lf 1026937276964864194) (lf 1666395090623021106) (lf 376867)) (node (lf 1417261) (lf 1712209) (lf 25636634718) (lf 12483076154))) (node (node (node (lf 13624369291) (lf 138554706460786) (lf 13624369291) (lf 13624369291)) (lf 101167352135830) (lf 977398781112287384) (lf 3490135)) (node (lf 10330573028832560988180) (lf 68723839311901) (lf 1941733) (lf 105562780467216)) (node (lf 1482915) (lf 7047159881) (lf 136905641320661) (lf 14631067738)) (node (lf 26941189349415) (lf 63227757748243) (lf 3547567) (lf 133053792796736))) (node (node (lf 5301985291) (lf 106115288719541) (lf 1810525) (lf 3424615)) (node (lf 10537361547) (lf 7084401006900703232156) (lf 136904835670185) (lf 100065759117336)) (node (lf 100616656707719) (lf 58829979639883) (lf 13872528070710125199416) (lf 548910)) (node (lf 32439284441139) (lf 5973385299) (lf 3408175) (lf 16241279043)))) (node (node (node (node (lf 873787397950750854) (lf 133055269191766) (lf 873787397950750854) (lf 873787397950750854)) (lf 8929061900174174208146) (lf 12617996333166656798742) (lf 3350935)) (node (lf 29139004497941) (lf 33539064422427) (lf 995415378645057692) (lf 3473779)) (node (lf 14832345243) (lf 1728707) (lf 1941713) (lf 10469531676)) (node (lf 1400875) (lf 15906480331) (lf 14020102025498287898684) (lf 15369420854))) (node (node (node (lf 900812294115631238) (lf 16643981413) (lf 900812294115631238) (lf 900812294115631238)) (lf 1499191) (lf 5973385241) (lf 3244363)) (node (lf 118207768879239) (lf 35738222026797) (lf 1585337443753328720) (lf 3383707)) (node (lf 319523) (lf 47834057990151) (lf 134156727763122) (lf 12482723875)) (node (lf 7315267629) (lf 5436448785) (lf 1056889) (lf 133053390143546))) (node (node (lf 86321394720907) (lf 35737953558581) (lf 51133398278171) (lf 3490139)) (node (lf 14563877013) (lf 139101174472891) (lf 57731273252903) (lf 117657408552976)) (node (lf 1482925) (lf 14564270279) (lf 139104933028053) (lf 1335398)) (node (lf 1450033) (lf 102158438020455122562727954) (lf 3424537) (lf 1597518))) (node (node (lf 10035389090457605734408) (lf 136902151184567) (lf 6241869853) (lf 3309929)) (node (lf 120409073885339) (lf 35738222010417) (lf 1630362445917470794) (lf 13087473688)) (node (lf 3288670247) (lf 99740291233316286277107722) (lf 136905641238713) (lf 14630469678)) (node (lf 32439284424723) (lf 5973385237) (lf 3162419) (lf 16912449603)))) (node (node (node (node (lf 319495) (lf 15369715802) (lf 319495) (lf 319495)) (lf 7852171315) (lf 972895731106496662) (lf 3506497)) (node (lf 30238247673875) (lf 1414163272302936090) (lf 778331) (lf 3309941)) (node (lf 1261718) (lf 1679555) (lf 15906709713) (lf 119857237147676)) (node (lf 32438747488267) (lf 14832738445) (lf 139104127525053) (lf 136351656640566))) (node (node (node (lf 352267) (lf 868454) (lf 352267) (lf 352267)) (lf 1396146674501828646) (lf 136903762043093) (lf 3490127)) (node (lf 118209782145171) (lf 68723570860085) (lf 125359560868002) (lf 3506559)) (node (lf 1368227) (lf 118210990497927) (lf 2007157) (lf 1597475)) (node (lf 11611234445) (lf 114912656949392) (lf 3187075) (lf 13087801408))) (node (node (lf 112711552868493) (lf 66524816023607) (lf 12765570287405265141786) (lf 3375457)) (node (lf 32437539397651) (lf 139100906021037) (lf 1612345298024710182) (lf 9664544784)) (node (lf 1368103) (lf 15638077641) (lf 9150688575524852891828) (lf 16241680498)) (node (lf 35737416622097) (lf 133605361377491) (lf 3178789) (lf 14631329882))) (node (node (lf 3422740499) (lf 106115288703129) (lf 8389369933) (lf 3441003)) (node (lf 14698111115) (lf 1441222253865271344) (lf 1941613) (lf 10201374744)) (node (lf 7046832169) (lf 119860392116362) (lf 136905574121656) (lf 868398)) (node (lf 92484965266054652776169490) (lf 16443416787) (lf 3408183) (lf 827470))))) (node (node (node (node (node (lf 1335431) (lf 16643981390) (lf 1335431) (lf 1335431)) (lf 133603213615283) (lf 16443416725) (lf 3359035)) (node (lf 10403111059) (lf 136902151184537) (lf 121510733455517) (lf 3244397)) (node (lf 1286173) (lf 1597507) (lf 13429788191944442740780) (lf 138548666662936)) (node (lf 15637749927) (lf 6241787981) (lf 2072701) (lf 105565330604086))) (node (node (node (lf 13355786375) (lf 138553095848026) (lf 13355786375) (lf 13355786375)) (lf 12416622771) (lf 1777753) (lf 3227973)) (node (lf 47832446984199) (lf 103366643826858) (lf 6376054863) (lf 3449251)) (node (lf 1581209) (lf 1745101) (lf 1666395641519816786) (lf 133051376877596)) (node (lf 102266125508770) (lf 5436465223) (lf 1139544861982818492) (lf 12482887738))) (node (node (node (lf 11476770955) (lf 16643981418) (lf 11476770955) (lf 11476770955)) (lf 100617327796375) (lf 136903762026649) (lf 3359063)) (node (lf 7896026202252887867526) (lf 68723839311925) (lf 958565) (lf 9664053264)) (node (lf 10773348927599370633250) (lf 7047028807) (lf 112434676543674628493180980) (lf 14362001443)) (node (lf 12684992653) (lf 63227623530515) (lf 3449251) (lf 15369502784))) (node (node (lf 3154255883) (lf 35737953443865) (lf 120960977551514) (lf 3539297)) (node (lf 50031738707979) (lf 139101174472861) (lf 13282196222757233557544) (lf 10200834072)) (node (lf 56628003266567) (lf 1663051) (lf 66528305946681) (lf 12214255662)) (node (lf 11879653521) (lf 8929188018558074372242) (lf 3211559) (lf 1597542)))) (node (node (node (node (lf 1597579) (lf 15369683030) (lf 1597579) (lf 1597579)) (lf 133603213598867) (lf 47834326425623) (lf 3506491)) (node (lf 14161240211) (lf 9150449853405299277976) (lf 139103053717661) (lf 3482023)) (node (lf 10478020865789331144716) (lf 811075) (lf 139104127393965) (lf 100066027552796)) (node (lf 15637881001) (lf 6241755149) (lf 14020102025498824900700) (lf 117659958689846))) (node (node (node (lf 92918464454791) (lf 1876074) (lf 92918464454791) (lf 92918464454791)) (lf 12685090997) (lf 5973401625) (lf 3211591)) (node (lf 12282175639) (lf 102816283967642) (lf 1585337443887579224) (lf 3391869)) (node (lf 12953297041) (lf 1630279) (lf 134706483585203) (lf 1335342)) (node (lf 4094009387) (lf 5436465229) (lf 8658067577) (lf 15369453626))) (node (node (node (lf 13624500363) (lf 138555109113976) (lf 13624500363) (lf 13624500363)) (lf 101167352037526) (lf 1117012018828214424) (lf 3539287)) (node (lf 10330573028832560988168) (lf 95509714816837451367415836) (lf 2007269) (lf 9664225296)) (node (lf 1417385) (lf 7047028745) (lf 136905641320629) (lf 1876003)) (node (lf 3288719403) (lf 63228026183699) (lf 3383707) (lf 136352327729216))) (node (node (lf 5301985287) (lf 136901614297269) (lf 6241869909) (lf 3457383)) (node (lf 12550643867) (lf 9298010295745849426076) (lf 1117020815994978472) (lf 102264782405656)) (node (lf 92370185240710) (lf 50033081278475) (lf 13872528070710125068344) (lf 1597486)) (node (lf 63225610018867) (lf 6241820755) (lf 3440943) (lf 16241942642)))) (node (node (node (node (lf 1105927) (lf 136353804124246) (lf 1105927) (lf 1105927)) (lf 1482805) (lf 12617996332616565440534) (lf 3375425)) (node (lf 954862087250813074) (lf 32439015923739) (lf 1135028616763703452) (lf 3506547)) (node (lf 14832607389) (lf 1859779) (lf 1941681) (lf 13087506460)) (node (lf 32438747504683) (lf 14832771277) (lf 139104664527069) (lf 12214648886))) (node (node (node (lf 900812294652502150) (lf 16644874360) (lf 900812294652502150) (lf 900812294652502150)) (lf 31339772796967) (lf 8120901705) (lf 3359055)) (node (lf 118209782161559) (lf 35738222026781) (lf 1859683) (lf 3408255)) (node (lf 352291) (lf 56630151012359) (lf 1099011914909499570) (lf 12483584058)) (node (lf 7315365933) (lf 5436416017) (lf 8658034753) (lf 136351925076026))) (node (node (lf 95117487743115) (lf 66524279136309) (lf 12765570287955625001034) (lf 3539291)) (node (lf 14564139161) (lf 103916399665309) (lf 1612345848116297798) (lf 119856431841296)) (node (lf 1876141) (lf 15638012103) (lf 139104933028021) (lf 868387)) (node (lf 35737416622125) (lf 120410953392339) (lf 3490073) (lf 14362001475))) (node (node (lf 936845489248239752) (lf 101717107875993) (lf 68725718605853) (lf 3342697)) (node (lf 12550627475) (lf 11806492703664571351088) (lf 1630362445917470762) (lf 10201186328)) (node (lf 2751782921) (lf 120410282221707) (lf 136905641107641) (lf 827438)) (node (lf 63225878470707) (lf 7852499029) (lf 3277107) (lf 16913031292)))) (node (node (node (node (lf 581639) (lf 14630568026) (lf 581639) (lf 581639)) (lf 4094107701) (lf 118761685926038) (lf 3522881)) (node (lf 47830433718291) (lf 1414162721943142426) (lf 778327) (lf 3342709)) (node (lf 1286297) (lf 1745091) (lf 129757943038128) (lf 10469810204)) (node (lf 58827831894059) (lf 15906480269) (lf 139104597410012) (lf 138550679928886))) (node (node (node (lf 614411) (lf 16241279078) (lf 614411) (lf 614411)) (lf 1396146674501828630) (lf 119311441764505) (lf 3162451)) (node (lf 12282159239) (lf 33539064438813) (lf 1876069) (lf 3539327)) (node (lf 1400995) (lf 109964519030918) (lf 68727597867123) (lf 1335363)) (node (lf 15906218155) (lf 1728595) (lf 3285391) (lf 12885540928))) (node (node (lf 112711552966797) (lf 66524279136297) (lf 121510733439131) (lf 3408225)) (node (lf 50029725442067) (lf 139100906021021) (lf 1908841) (lf 133050571571216)) (node (lf 30239724216359) (lf 15638143177) (lf 9298262528114529304756) (lf 16643981347)) (node (lf 35737416572945) (lf 120410953375891) (lf 3195173) (lf 1876035))) (node (node (lf 5570224147) (lf 136902151184565) (lf 6241755165) (lf 3457387)) (node (lf 14698373275) (lf 12953559225) (lf 68726792478797) (lf 10201382936)) (node (lf 7046897705) (lf 1679437) (lf 136905573990584) (lf 16241279022)) (node (lf 92487031301390908245950482) (lf 14832836821) (lf 3424567) (lf 1876046))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeaa428c3dd0835 0xc3c26b48538942 0x4ec26c48558612 0xd6c1964857826a) (w 0x216e21d86fe90b3 0x187a42ec6b50c2d 0x216c420461f8b9a 0x217e06d82a890b7)) (q (w 0x186c430c6a70d49 0x2196221832c90c7 0x1a94433c6a70cc1 0x173c35985ac8d4b) (w 0x21a635a86b28b9f 0x12cc435c5ad0cba 0x181e35a860690db 0x51c315865b0bc5))) (q (q (w 0x19ba438c31910df 0x21d626e88738b92 0x16b4434c8690d45 0x17ae42e85ea90ef) (w 0x174243cc2530499 0x5940e945d18cca 0x21f635e85ac90f7 0x21fe2d685cd0d7d)) (q (w 0x52440c11f0e35 0x17d2441c141041e 0x7fc2ee85f58d52 0x30c08e41ff828e) (w 0x221e12e823c910b 0x1582444c2b905ed 0x9401b488b8462 0xd4c1ad8422911b)))) (q (q (q (w 0x22461138210911f 0x224e0dd81bf0b41 0x160a44ac6070c2d 0x9f40ad4897888a) (w 0x2266274857a84fb 0x226e3ec87490029 0x1874331c6650cc5 0x18ea44fc4b1113b)) (q (w 0x199431e463b8d1e 0x171e2e385fe8c7b 0x17fe35786b10c31 0x1974328c6b50ca1) (w 0x172e2e5860e9143 0x1952451c6b10c11 0x16e43d045cb8b96 0x229e2dc87c2914b))) (q (q (w 0x1d363ee874d0029 0x22a63b287f70029 0x1cee3de873b0029 0x1cde3d287370029) (w 0x181235cc6b90b59 0xa0c13e487f90fe 0x10fe21f886484fb 0x522f8c5c90be1)) (q (w 0x118a432c0f901fa 0x17ea455c313062a 0x218c2b745fb8d6a 0x22b62fd861690c7) (w 0x133c2cf48af8482 0x1a9c32448b1899a 0x191e35a86469167 0x1cce3c587330029))))) (q (q (q (q (w 0x18e22f9c5cd0be5 0x97440b48b59166 0xcb245bc7c10f1e 0x10b43ce48b98912) (w 0x191c32e48bb8f1e 0x1aba45fc415117b 0x61c0ad48c18d62 0x231613d824c9187)) (q (w 0x178410085bf0bed 0x203c3a4815a8b7f 0x1d2631183188bef 0x231e09f8141054d) (w 0x232626684cf0b41 0x56a13ec8c704fa 0x17923b2c83b0eca 0x21ba2e2c1470b8a))) (q (q (w 0x15fa110c3190442 0x6e415345e58a96 0x230a437c2d3060a 0x15fc2c184cf0a9e) (w 0x133c29948c3827a 0xa9a465c4c9118f 0xbea466c2a90096 0x3fc08e48cf913a)) (q (w 0x234e1ef841e91a3 0x235609e814104a1 0x3fc07d80f70e99 0xc4418a842491af) (w 0x236e2a5853291b3 0x197431bc6b50c6d 0x194e358865291bb 0x1f3a46fc54b0af5)))) (q (q (q (w 0x1e72470c5b90b6a 0xf2440f48e38b6a 0x1caa473c83f11cb 0x1aca474c2b9056e) (w 0x1ace2d682fb10ba 0xadc391485d859a 0xadc3da48eb8f62 0xf243e648ed8e4e)) (q (w 0xb343c148ef8f86 0xb3442448f18e1a 0x1dbc00a48f38e4a 0x235400a48f58e5e) (w 0x1d1400a48d591b2 0x16d442047458faa 0x1324267853091ef 0x5be09e816e91f3))) (q (q (w 0xa9a35ec6650d79 0x15f247dc2d10406 0x1e0247ec4cb099e 0x19e247fc773085a) (w 0x3c408e46798d6a 0xb0c0cf829c8d6b 0x53c0aa828c9203 0x24160ee82fc9207)) (q (w 0x182c483c6a70d25 0x242e2e686989213 0x24362c985ff05f1 0x243e34886b10bf9) (w 0x244606080bb0029 0xaa2489c4cd0a21 0xbe248ac227045e 0x1aa42dd49178c2e)))))) (q (q (q (q (q (w 0x51c00085dd1233 0x24760cc81a11237 0x1a4248fc43b0add 0x1ac433549218d62) (w 0x49c37b49238d22 0x9743e549258f7e 0x16ec0004927908e 0x228c33545bb8b7a)) (q (w 0x19ae29e85908b7b 0x17b2494c53f0a55 0x1826304892b8d62 0x1c12496c3fb0935) (w 0xa72497c25b04ba 0x24c617c8895912a 0x794177c2ef0609 0x24d60a781511267))) (q (q (w 0x24de3db819f0f01 0x1e3249cc4a11009 0x1284403493b8942 0x24fe2508808927b) (w 0x1fea4a0c0ff08c9 0x9024a1c49d0942 0x7dc14f494582ca 0x17362e68610928f)) (q (w 0x247a308c53f0b25 0x2ec08e491f84c2 0x252e04d811c9293 0x13724a6c0b90239) (w 0x181c356494f82ca 0x17262e4860092a3 0xbf24a9c49f0ff1 0x1a942b8495584ba)))) (q (q (q (w 0x256629e859e92af 0x256e29e82b10b45 0x25763de825d0fe5 0x118c45cc4851171) (w 0x258625087d492bf 0x15724a9c4a112a5 0x22b411f49638802 0x24ac34848ad85f2)) (q (w 0x149c27e89588d23 0x256629e85a29257 0x404232496588da 0x19fe347867e92cf) (w 0x25a627d868f8c1a 0x25ae2d282330b3d 0x15722e4c5c90cdd 0x19be2d2859f0466))) (q (q (w 0x67c26e85bd128d 0xa6a2dec4b902ca 0x67c27c496d83ee 0x19ee358867a92df) (w 0x12843a249718bfa 0x98409386f892e7 0x25de11a88b712eb 0x1a3e14e868f09ed)) (q (w 0xc124bcc3fd07cd 0x12e427d497b84e2 0x25fe27e85a492fb 0x1a4e34986a70cf9) (w 0xa624c0c52709ea 0x12843d349838b9a 0x261e0b2823c930b 0x11aa4c4c4050b49))))) (q (q (q (q (w 0x20024c5c313062a 0x1284492498d8942 0x249649e825d04c2 0x188c31fc6a90c7d) (w 0x264626f84d6931f 0x2022319c6a90c65 0xb542d149938a7e 0x265e26f857a932b)) (q (w 0x1b324ccc2610f9d 0x12843df499b80d6 0x267e1ee846a933b 0x1c4a336c6a70cd9) (w 0xb421249a18586 0xffc19649a38052 0x1814485852c934b 0x472485c2430972))) (q (q (w 0x1ac3df49a781f2 0x10041b0832c9353 0x26b60e082ec9357 0xa3a4d7c1eb04a1) (w 0x67c3d049b1829e 0x160c118855e9367 0x12e43e549b58af6 0x24ac27a49b78f92)) (q (w 0x26e62e482409257 0xa2a4ddc53d0af5 0x19fc27c49bd844e 0x27060c1816e937f) (w 0x524e1c251049a 0x188a374c6f50dd2 0x188e18c80011232 0x24660f681f51235)))) (q (q (q (w 0x27162cd82330ac1 0x26d20a4c1490029 0x14ca4e3c57b099e 0x82c12849c9896e) (w 0x273610582ae9397 0x16924e7c1d50a3d 0x10042cf49d18562 0x27562e6829a93a7)) (q (w 0x275e36981dd0ee1 0x27662cd823305e1 0x200a25ec4c90979 0x12843b849db8942) (w 0x16c42dc87d093bb 0x233e46784ae93bf 0x125e24b83270931 0x14c224cc3dd083d))) (q (q (w 0xf6c23289e1880a 0x13b4220857a93c7 0x15ec0c7857e93cb 0x10941aa841e93cf) (w 0x16fe2df814693d3 0x27ae1cb839d00ed 0xe4e235839308c9 0x15ba4f6c20b0a75)) (q (w 0x14fc434c5ad10d2 0x27c643584ae93df 0x115c4f9c6530d6d 0x16c423989f58b5a) (w 0xdbc31149f7893a 0x1341bd436986d2 0xbe21b7c46508c6 0x15724fcc5b3059a))))))) (q (q (q (q (q (q (w 0xbe24fdc22d0a5e 0x1442431c5b710c6 0x3fc15445118736 0x13ec14b852c93fb) (w 0x105445e84b293ff 0xf2c1e08622917b 0x8b411982a69403 0x2816239845a9407)) (q (w 0x281e22c88a1095d 0x195429386650d2d 0x282e10585329413 0xeaa43fc87f047d) (w 0x12ba46ec4b311ba 0x27c2324c64910ce 0xec4259486788ea 0x283e21d84ae941b))) (q (q (w 0x5ba508c46d13e1 0x1af43264a138302 0xccc20a86bd8b5a 0x1ade35b85ac942b) (w 0x1c3250bc48113e1 0x11cc23a878305be 0x1abc35886b69433 0x93a50ec58f1437)) (q (w 0x27c213bc16d04ee 0x18b418c4a1f88e6 0x1ac432f84ae8c5b 0x14742bd465f8d5e) (w 0x1936332864c8d5f 0xa7c358c5cd0d7d 0x1dbc4324a218b5a 0x187c4fc48658e5e)))) (q (q (q (w 0x48c3b54a238cce 0x18163108604944b 0x188620d802b083d 0xc12513c27b0afd) (w 0x16c43c14a2983ca 0x188419f841a9457 0xb4015824e945b 0x28c613c8582945f)) (q (w 0x934519c02902dd 0x5445194a358496 0x14ca519c24b049a 0xc6251bc54f040a) (w 0x8cc15446278c4e 0x28ee2a5859e9473 0x1cbe3b7872f1221 0x1daa488c5770499))) (q (q (w 0x14f42c94a3d91e2 0x109405b844e947f 0x18ac18c4a418836 0x14ec11685608c57) (w 0x1aec2d64a438a62 0x13740bc84e68d77 0x2b4375417989ae 0x2916213843b083e)) (q (w 0x15fa4c7c98f0631 0x199432a4a47888e 0x2926081846a8cab 0x12ba358c6b10b59) (w 0x36c08e4a239446 0x1ac6358829a9497 0x11b4239859f0f05 0x21ae43584b0949b))))) (q (q (q (q (w 0x27ce2d689f308b1 0xeaa0c7c18f0609 0xa743b44a4f8666 0x294e35e841094a3) (w 0x223252ac2750afd 0x50c25e4185830a 0x8560a08214897b 0xf920b8c13d02e1)) (q (w 0x133c2ae43e5862a 0x157e267855e8abb 0xfa2109c1410425 0x4fc0d343e9862a) (w 0x6a609f81a8834f 0xf9a1f1c31507c5 0xc4419f43e7862a 0x156e267855a867f))) (q (q (w 0x222a108c1410421 0x133c2b0488b899e 0x6ae09f81aa8ac3 0xde21bdc31306f5) (w 0xc4c1be43798626 0x13be26584ee86fb 0x26aa446c1411121 0xc544bc4891899e)) (q (w 0x258e267896292f3 0x27124d5c4cf13f5 0x130c27249c5880a 0x151e263854689cb) (w 0xdca1bac30b06e9 0x130c27343738616 0x1526263854889cf 0x8022a2c4c70a89)))) (q (q (q (w 0x4e40fe42018272 0x5ae09a816a83fb 0x1412283c4c50a0d 0xc341ea4505898a) (w 0xf4618683d087ab 0xcea1e9c30d07a5 0x4ec25d433b8612 0x247e2da891e8977)) (q (w 0x2812059c0b304ed 0x25dc40b4277893a 0x7fe09c81fe92ef 0x22f248ec1371239) (w 0xc2c1b448bd893e 0x233e2dc88ce86d3 0x287a46ec4a111b9 0xc3450049fb893a))) (q (q (w 0x281624e8a069403 0x242ec5b310b9 0x170c00045c18b82 0x170e2ee81468003) (w 0x51a2eec5df028d 0x178c0a345df8bc2 0x17863128318828f 0xd4218cc6290631)) (q (w 0x1afc2d643518c62 0x175635385d48b5b 0x175a1a8c6a706a1 0x19942ed45d78cca) (w 0x174e35485d28bb7 0x17822eec6ab0bb9 0x1a8431345e18d56 0x17a634685e88bc7)))))) (q (q (q (q (q (w 0xc622efc68d0bbd 0x196c2ec43198d1a 0x189632d86428bb3 0x18aa2e0c65b0b81) (w 0x18542fc46278cb6 0x630a80008bf3 0x5209ec13d0029 0x50c00a414d829a)) (q (w 0x4ce09980148287 0x5209fc13f0029 0x52c00a41418282 0x185639f80148297) (w 0x52314c7510029 0x1d7400a462b8eaa 0x190e38580148c63 0x5232dc7610029))) (q (q (w 0x1b1400a46658eb2 0x1e003815a802b 0x56a006c00d02b5 0x1d040ad40118022) (w 0x130418784ba82b7 0x1a3618b84bc8977 0x2712350c3fd1355 0xc5c0a146a7899e)) (q (w 0x4ce39e81328287 0x18a230ac3070c29 0x1f8c0ad46298fc2 0x18ae3f3862a82b7) (w 0x190a318c7ef0c61 0x1fcc32d46438e2e 0x19963f586648cb7 0x222200ac6d10029)))) (q (q (q (w 0xb5413e46a98b66 0x1aae2d889fa84fb 0x223235fc36d149d 0x1c0a046c5848a) (w 0xadc17c46d1801a 0x1cfe32986b68e17 0x14ca3a0c36d13e9 0x21c23a8c3e50122)) (q (w 0xc123aac4e109c6 0x2fc50947598aea 0x6a23aec24d0496 0x270412847618096) (w 0x1404589c28fc7 0xaa40dd81a89113 0x2c04789ab855e 0x27162e786169383))) (q (q (w 0x27d607f837708cd 0x27824fdc605047d 0xff429d49e187f6 0x3bc1544a078a66) (w 0x287e16585c49427 0xbf2527c08b07c9 0x185c17d4a57938a 0x296e000864494b3)) (q (w 0x34008800711e9 0xa9c287876094bb 0x297e2d2850f8552 0x2722530c0050209) (w 0x1cfc22d49c983d6 0x16544a8829c94c7 0x83405c824c92a3 0x299e0f5887894cb))))) (q (q (q (q (w 0x1c32534c2d50b49 0x241c31c4a6b81e2 0x286c2c946398a4e 0x115c32a867094db) (w 0x19c61b6833309ae 0x1de413f828514b9 0x27164e282f894df 0x115c29384f10b1d)) (q (w 0xff42d14a719182 0x29d6129830494e7 0x149a53bc0a30825 0x189c33a4a798a7a) (w 0x29f6000867694f7 0x141628286270d11 0x29fe2ee867309c9 0x104427a867f0c95))) (q (q (w 0xf241b683330972 0x2a0607f84668c97 0x107c310808711e9 0x2a0e2318465009a) (w 0x15542cf4a8587ae 0x2a261df841e950f 0x164c129853d0afd 0x1aca546c9f91517)) (q (w 0x9d42c14a8f8572 0x222604888889523 0xaa2549c2330ab9 0x115a54ac0db03d6) (w 0x2a4c2d24a099412 0xefc20d4a938b3e 0x29763bc8a5c952f 0x16921e9c98f07a5)))) (q (q (q (w 0x139250cc46d1432 0x1396434856b02fe 0x1df41b684b909e9 0xbe43b54a9989fa) (w 0x2a76058841e9537 0x12441964a9f877e 0x2a7c3a04aa1891e 0x2a962e2868a9547)) (q (w 0x29724e9c3ff13a5 0x274c5494aa783c6 0x27fe4ff845c9553 0x108c20d808b07d1) (w 0xecc09286c69557 0x198c21d86eb0962 0x2ab64f8878110fa 0x28f608f81271479))) (q (q (w 0x1bac23a811f0e19 0x2abe55687810876 0x28b254cca990ef5 0x167c19189d307fa) (w 0x1de43b78a990cde 0x1dea54cc7830a42 0xf242088ab18666 0x193433d8a990ee6)) (q (w 0x11cc236887d0d6e 0x108a54ccaaf155a 0x2a8c3be4aad8162 0x23fc213843b0dd6) (w 0xbf43b54aa38f02 0x27c2559c1d503d2 0x6c20a4aa39546 0x88c2a34335866a)))))))) (q (q (q (q (q (q (q (w 0xf642984ab58ae2 0x2ad42b54ab78aa2 0x8941738a9a956b 0x21a429e85470b46) (w 0x2ae62d6861f0f06 0x1dac135812b0dd5 0xecc3638ab9025e 0x1a6c55a84d10756)) (q (w 0x2adc19683410632 0x1df425e836d09ea 0x1de43b784fd0a12 0x11b43bf876d0eee) (w 0x11d4386846f08e2 0x1ae443084730f06 0x21f431e86b70cf6 0xeb44e74ab98ef6))) (q (q (w 0x137c25982fb1577 0xb9c29e876b0ad6 0x2ae42d28a4d0562 0x21f430f88610cc6) (w 0x11b43c085ad0d72 0x11cc3c184750e1a 0x2a665578a991546 0x2ae627e84f90ef9)) (q (w 0x169450c82b114a1 0xec4500803d1572 0x114c22a83350756 0x22cc33d863d0822) (w 0x1ae435b887d0b9a 0x1dcc3bd83330b5a 0x11b439687771532 0x2a8c239878308e2)))) (q (q (q (w 0x2dc2114a51955e 0x2a8e2a985329533 0x2abe3b7850906dd 0x5dc00c823b02d5) (w 0x13841a884db0ae2 0x1ddc2f483190762 0x66430866d0eda 0x189c0a382cb1449)) (q (w 0x16440bf84e1043e 0xf5429f89ef0ad6 0x11f438680190c82 0x13f455787830902) (w 0x1dd4396876d0eee 0x1adc460886108da 0x105403f83ef077e 0xccc35c88b30822))) (q (q (w 0xe1c1c183aa82ef 0x2a4c193836e8477 0x5ac26e43518ede 0x1dac25c825d066a) (w 0x147c36381e90efa 0x23fc3c083ad0766 0x20b5c7730666 0x17a61d5803f0036)) (q (w 0x1054208807f02d6 0x1cb43b9833311fe 0x178431685e70eda 0x15ac0bf84df09c2) (w 0xd443c1853f13de 0x6432083d50a42 0xfbc03f81770476 0x18f42088415077e))))) (q (q (q (q (w 0x21f4459866d10c2 0x1db43bb83330d72 0x11b452887750f02 0x51a00cc8ff0ee6) (w 0xbf410b82c904d2 0x79c3b58a5d05f6 0x1cb43bb81d503d2 0x105403f83d482d7)) (q (w 0x17a432241778822 0x104420a807f07aa 0xf561d484f48593 0x189a2f3c39506f5) (w 0x218427245e98762 0xff454944e58d72 0x13921a8c3510b3e 0x1dea272c5e10ce6))) (q (q (w 0x263c0bb40198032 0x5ae0f1816a8c8b 0x120a4c7c0f108c9 0x14c2241c5e30cb2) (w 0x2141e84659877e 0xbea1e8c5290a4e 0x51c1658591036a 0x4bc3b542cb84ca)) (q (w 0x1ddc1d986c70596 0xb2e240870d0e5a 0x12e41d5803f06e9 0x18fc16583d109a2) (w 0x178c31387490c6a 0x14fc2b584e309c2 0x187c3b6877713de 0x1ae443089070b5a)))) (q (q (q (w 0x21f431e86b71182 0x263a165c47908fa 0x1204386846d07ba 0xec416584e486eb) (w 0x11e423e876d0eee 0xdd43bf84b30a7e 0x102452887750f02 0xb2e43e86630032)) (q (w 0x12e427a83a50965 0xd4427e877d0ef6 0x198c35b867b08da 0x1dd4165878310fa) (w 0x147a1a8c52114a2 0x137c1b7850902d6 0x120c313869d156a 0x11b43b687770ede))) (q (q (w 0x29aa0b5c7830eea 0xecc363816b08f6 0x1e041d683b1075e 0x1dfc1ee846d08ca) (w 0x1cbc212416b8eea 0x1340b583ab065e 0xf74231846506ce 0x18f416583510efe)) (q (w 0x1ae443e861f10c2 0x1dd400c846d0b5a 0x12e43be416b94a2 0x1ae448383d10ef6) (w 0x11f429f87490c7e 0x10dc204876d0eee 0xcbc21142cb8866 0x149c2b280b109ae)))))) (q (q (q (q (q (w 0x2a4c284836f077e 0x109c3c0876f150a 0xd463be84b90a42 0x13961c6838309e9) (w 0x241c33683510ee9 0xb2c3c1877b0d72 0x1bac528801908da 0xb2e3c0816b0876)) (q (w 0x1dfa1a8c3dd1505 0x5ac21383510596 0x29443ba846d0032 0x2274257401993e2) (w 0x21452d416b85f2 0x5a4293852907a2 0x135c26e80390aca 0x2dc19788f50ece))) (q (q (w 0x291420f841b0c42 0x10b4213872d0eda 0x21621d86eb0866 0x170c1b5850309e9) (w 0xe400085bb0c5a 0x1d9c47a81f902c6 0xcdc21180b7016a 0x150c26b84d9065e)) (q (w 0xf7c293852d0aca 0x1db43bb8085077e 0x10cc21b84270e5a 0x12e421d86eb0eea) (w 0x19b4483867b0ef6 0x1dfc3be86b90d6e 0x29443c0801911fe 0x2141ee8a9c810b)))) (q (q (q (w 0x29443ba88ff084e 0x1e0400c843b0dd6 0x21629e85328033 0x2d615782dd0351) (w 0x28ca0b4c2d50555 0xaa2165c5611116 0x8a4109450381ea 0x1cbe15782ab0c6b)) (q (w 0xbf244ec1eb047d 0x23c1f348f58c2e 0x23412648ff88ce 0x28ce1998410944b) (w 0x164a522c3bf0821 0x2444e04a518ace 0x2aaa52dc3e71383 0x14aa535c32306a6))) (q (q (w 0x119a541c1eb077e 0x2c0478a8586f6 0x92a557c36f07ce 0x12dc0424ab98416) (w 0x21a44ad82f8810b 0x1c341df898e957b 0x27c445984810822 0xbe24c7c3330d72)) (q (w 0x121c1964abf84a6 0xcf421144878916 0x2b0e13a83049583 0xd9c562c58909e9) (w 0x3c431f846707a2 0x12a43868749131e 0x1db43bb848108f2 0x1ae448384b90eea))))) (q (q (q (q (w 0xebc1d886b70cf6 0x1e0c4788a8c931f 0x16b430f86b71182 0x4a43b548f18e1a) (w 0x27c4213812111e2 0xecc363898f11e3 0x149a4c7c0190f06 0x119c1df8367158a)) (q (w 0x120438680f108ca 0x2a344c784b0951b 0x21f4483867b0cc6 0x1dec25c86b90d6e) (w 0x263e3c1877d0eea 0x1b1c24081210e19 0x1e0c00c88f10766 0x1dfa478c3b30d8e))) (q (q (w 0x14242cf498f931e 0xefc29e836f151b 0x24aa562c52d0a52 0x119423383bf06ce) (w 0x94c385876a9257 0x1d9c05f824d0252 0x3fc432876903ee 0x7ac090870d1256)) (q (w 0x241c33d861f158a 0x12e435c86b70b5a 0x1dbc1d986c70ef6 0x89c10a4ac58efa) (w 0x1dca563c251049e 0xb426e84230666 0x1d9c05f825102ba 0x14a2564c1eb03ee)))) (q (q (q (w 0x1da4564829b12b6 0x36c07f8865084e 0x19ec331892b0966 0x21f433689071146) (w 0x1dec25c86b90d6e 0x1dd43be877f158a 0x23c42584865931e 0x11b4478c87d0cc6)) (q (w 0x263e213857e92b7 0xbe44f88ac584a6 0x94c559851e9593 0x13a42bd85830b2e) (w 0xeb41d984270d8e 0x6423684b113e2 0x16b430f887d0cc6 0x1dbc432895b1172))) (q (q (w 0xcb2432c7750ef2 0x12aa4adc441087a 0xcb2559c4790852 0x2162565c449088e) (w 0x26d242cc3ff072e 0x118a566c32309d2 0x8bc52e48ff91fe 0x2b461438582959f)) (q (w 0xbea569c2b905f1 0x9bc2be4ad58572 0xb642d14ad78aae 0x2341094ad98aae) (w 0x149a56dc2a70556 0x12e456ec6b9120e 0x2b8626f84da95bf 0x157a571c26f0afd))))))) (q (q (q (q (q (q (w 0x6242c14ae58466 0x292e04d8a4a95cf 0xcc402084ff0c45 0x135c27d84f5066e) (w 0x19ec13b877b0972 0xf141e786550cda 0x1d0443e86b90d6e 0x1dfc396876d0eee)) (q (w 0x2194239877d06da 0xc8c5164ae989be 0xefc1e48773136a 0x643bc876f0e82) (w 0x2194239877d0efe 0x24dac78315d2 0x1da44ff81a3079e 0x11c42378a190c5a))) (q (q (w 0x13ec396876d0eee 0x1d024ffc4f509fa 0xcc43b989ff152e 0x135c1978333066e) (w 0x241c33d877b0972 0x1ae435b86550cda 0x1df41b6877f10fa 0x2a5e26f89b510ca)) (q (w 0x7dc3b382751535 0x14f412985290526 0x28643b4857b0b06 0x12e427a84fb09fa) (w 0x185c483867b0ef6 0x1dfc2e786b90d6e 0x26d4432877d06da 0x1da24daca970032)))) (q (q (q (w 0x14a40f58297055e 0x36c0ca857b0a7a 0x241c33d845b09f6 0x21f435c86b70caa) (w 0x2a5c4da877b0972 0x1df41b6877f0032 0x109c355429790ca 0x233a50cc297136b)) (q (w 0x28644324a978572 0x28ce1e48a329433 0xa5c54dc42713e1 0xcdc19889fe852f) (w 0x27fa574c4b906da 0xeac26e83b1003a 0x28643c1829715d2 0x19ec3be836d0972))) (q (q (w 0x18f432a866d120e 0x1dec43e86b90d6e 0x28ca14bc77f10ca 0x244429946bd8d7a) (w 0x24462a78ae290cb 0x147a4ffc8b91475 0x14362868a1983c6 0x168a519c5091499)) (q (w 0x82c42f4a4d8392 0xae4328876908b6 0x12bc486865d0562 0x9d4375876b085e) (w 0x160c29e825304f6 0x11cc00c82970af6 0xe6c1ca846290bf 0x2ba62448a3a95c7))))) (q (q (q (q (w 0x2b8e1ee8ae312b5 0x9ec375842f0965 0x2bb610582a895d7 0x1dd4213837513e1) (w 0x14c21bac297136a 0x1dec25e8333148a 0x2ace55982c8948b 0xebc4f884790c89)) (q (w 0x1dec1998ab30762 0x21f432e863d0c9a 0x26d41ba87730b9e 0x1cb43b687770f06) (w 0xdd621382970a42 0x14c41df8a330e81 0x1de43b7895b097a 0xa5c1ba80190a96))) (q (q (w 0x29143b949b58efa 0x1dbc43e864d136a 0xdd400c854b084e 0x2b8c57449b5852e) (w 0xefc5294a3392b6 0x1dec25e83330a62 0x26d43ba8a330ee6 0x1dbc21383750a96)) (q (w 0xdd600c82970ef2 0x1df43a083bf1459 0xdd400c876f09d2 0x26d63c1877308e6) (w 0xeac1f6834507a5 0x62455343458956 0xeb41d9851f0d8e 0x13fc13b8083068a)))) (q (q (q (w 0x13f43be836d0e82 0x160c29e854f0b1e 0x18f432a89b50af6 0x173c43e865d0d5a) (w 0xa5c290876d0eee 0x1e0c23983750032 0xec00e8622868b 0xf041e583b1075e)) (q (w 0xdb43a086bf04ee 0x21f432a863d08e6 0xccc26d877d0783 0x137c35c877b0cda) (w 0xf2e396876d0eee 0xf0429d81eb0479 0x94c3b3877b097a 0x1d041df858310be))) (q (q (w 0x1ae42e3877d06da 0x1cb43b687770ede 0x11cc1ba8019052e 0xd163c183450796) (w 0x17141e0c2c705f1 0x9ec3b5876702c6 0x6b431686eb050e 0x10ac214842f06fe)) (q (w 0x89c208832d14ba 0x14cc12983bf07b6 0x1de43b7857f0a62 0x64396876d0eee) (w 0xd143ba878306ea 0x16421e5c333052e 0x10bc27886eb147a 0x1cb43b682c90756)))))) (q (q (q (q (q (w 0x1df423c86ad0a42 0xf2c3c1853d09ae 0x12f426f833309b6 0x13ac3bd86b90cda) (w 0x23c423683510ee6 0x185c43e863d0c9a 0xdd41a287750b9e 0x1dbc00c84e9052e)) (q (w 0xec425486448593 0x1ddc3bd83330592 0x21f432685210eda 0x1dcc3c1847d08f2) (w 0x1dd4478846d06a2 0xb261ba8297068a 0x8f412080a50401 0xae416385c502ea))) (q (q (w 0x1dac0d682fd05f2 0x17e4144828714ba 0x10ac217862d0dd6 0x1ddc57587670966) (w 0x185c290872d0eda 0x1ae42e385cf0cba 0x160c129857b0a9e 0x11b41a887730592)) (q (w 0x23c43c1847908fa 0xd1400c83750eea 0x2ac40bb42c9852e 0xec425483190c82) (w 0x11f41a887730592 0x23c4326846d08f2 0x14843b6877710fa 0xdd41a287750f06)))) (q (q (q (w 0xb7c24a42c9852e 0xd162a58a3b0b42 0x1d021a8c50b0b41 0x1dbc3be84bd0cb2) (w 0x6416482970a96 0xcb42848a3a8797 0x1dd2255c3db1172 0x12f429884ab0796)) (q (w 0x15ec3bc876f09d2 0xa5c1ba82c90a96 0x72456743cb8032 0xf2c2368a3b0b46) (w 0xb242a589e70afe 0x6600c829706ea 0xc1214bc7510a61 0x82c51a42c985a6))) (q (q (w 0x6600c877086eb 0x5ba1e5c3fd0659 0x155419644bd89d6 0x13fe2178a7689e3) (w 0x18f645c8a870659 0x169a396c53d0b09 0x1a9425745a78d42 0x18be2f0862e8d4b)) (q (w 0x1d4617282e114b9 0x13623bbc3230929 0x8fa0b1c4e302c6 0x8640ff45238a46) (w 0x217e19784d68433 0x1516313869d0a89 0x14c2478c22507e6 0x28f61ec89b58a9a))))) (q (q (q (q (w 0x163e2ca88f10b1d 0x112a478c3e1083d 0x1192225c321064e 0xf6c2d185390546) (w 0x189c34e45398aa2 0x294e01f84f8948b 0x13ea53bc42d0965 0xfe41f44a878346)) (q (w 0x1a5e3268696954f 0x2a4e19385091525 0x2ab2558c3c90825 0xf242084aad887e) (w 0x21de43b85709567 0x18b22e5c5cb0539 0x15ea0fec1fd0bf2 0x155c2bf45f98b2e))) (q (q (w 0x1d441cd85a0959f 0xd7c2758573065a 0x2b8e1ff87790ede 0x16942d1850909e1) (w 0x1dbc27484eb0ea2 0x101419644f18ef2 0x13c43a883970b42 0x1dbc1ae851d09d6)) (q (w 0x1664182451d8ef2 0x1d443ac85a095d3 0x1d6627585130a36 0x29bc52e85570af9) (w 0x15f2575c1e103ca 0x2bac2858a6f15d2 0x167c42c857a95d3 0x116c45084ac95df)))) (q (q (q (w 0x1c343b480e308ea 0x21642d282e705aa 0x1dac3bc876f084e 0xeb42d887830b72) (w 0xf2453587728e1b 0x11b41cb8a09065a 0x160c14287510b4a 0x15543bf84b90e1a)) (q (w 0x147c577853d0a96 0xdb43ac8aeb15d2 0x1e043c1877b0efa 0x16e42da85b10ed6) (w 0x1dc43ba87790ede 0x29ae061828a8e1b 0x62578c5cd0539 0x2ba428f470d8e1a))) (q (q (w 0x13c62788ae995d6 0x12b419980a3117d 0x13c45718ae8917f 0x16d43c085b90ed6) (w 0xdba278c5b10f06 0x2b8e284832d07f2 0x1d9c34c81f713a9 0x12e410a824d0a4e)) (q (w 0x36c1df83df0832 0x118c3bd877d0ed2 0x14f42bb88ff08ce 0x1dfc15882e105aa) (w 0x28ec2d2859f0722 0x2164571863d13a6 0x1e043c184f106b6 0x16e42da85b10ed6))))))))) (q (q (q (q (q (q (q (q (w 0x1c3400c87790ede 0x21662da878089e3 0x1e043c1875915d1 0x16e42da85b10ed6) (w 0x28ac00c47598032 0x275614285828f07 0x160a3a8c5a50ea2 0x14743a8850b14de)) (q (w 0x1a640fb89fa8ea3 0x84c15485270ed2 0x26c05d811b077e 0x1dfc1a9888f0836) (w 0x10bc45f47698ece 0x1d9c25c87690ee6 0x9d43bd877d0efe 0x152c2ab859b04a6))) (q (q (w 0x15ec2c186eb0a7a 0x14741d6877115a2 0x1dac3a888b908da 0x1de43c184f10b72) (w 0x643ac870d0ede 0x157a00cc01910b2 0x1bae2be851d8802 0x92c12780b90429)) (q (w 0x1d4607184588e1b 0x1d66014808b0279 0x1b223b3c0c10239 0x11cc54b47698242) (w 0xe2c1fa82208ed7 0x44c088817b0366 0x6ce2408a228223 0x1bb2110c26b0f39)))) (q (q (q (w 0x227c56a438b8162 0x10ec1c543f588e6 0x7fa1c5c79d1176 0x9ac0b541ff8102) (w 0x9941e0416b8876 0xbe411185928783 0x76c2e14223858e 0xe24283476f83ae)) (q (w 0xacc13182f88f07 0x75c0ed814690b3 0x22fe07f846a913f 0x27ee2e782b714b1) (w 0x1e54008800d0e65 0x28ae07a82aa9447 0x14c2511c0071445 0xf9252cc40107f2))) (q (q (w 0x8a42d14a6f87f2 0x293e1fc8a4e952f 0x228625788a108ad 0x288a522ca451569) (w 0x83c1544a238f2a 0x81c2a7853295a3 0x2ba6035878c95c7 0x2bce15380fb0351)) (q (w 0x29e257ac0e31201 0xac433e85a3120e 0x2bde45c846494f3 0x84a491c9230a4d) (w 0x243c1204af9845a 0x160c29e82530a4e 0x1d64211490f8af6 0x172426e47598836))))) (q (q (q (q (w 0x2bee1c883bc8b93 0xbea4d3c0bb134d 0x96c4564895912a 0x91c15748ad8b56) (w 0x22be45782fc95fb 0x50257fcaa70845 0x8b41084b018112 0x4c2581c53b0a62)) (q (w 0x1642181c27b0606 0xd5419f4b058a02 0x14ea583c425083e 0x8b429d4b0987ba) (w 0x246a585c3dd0a62 0x84429d4b0d835e 0x113a587c3dd1616 0x10042bb833d01ae))) (q (q (w 0xf742988425083e 0x304128824f042a 0x3f407c89729623 0x96c4574b139286) (w 0x12e42e48242915f 0x1826304829c8b93 0x2c5637c80bb0dd1 0x60c58bc2150499)) (q (w 0x2c66563816f02a2 0x59e0b381611235 0x168c2d0839b0929 0x2c7629982a31637) (w 0x2c7e14e89090a4d 0x14aa590c4b90a4d 0x7dc14d89099212 0x2c8e3cc87b3108a)))) (q (q (q (w 0x167c158853d163d 0x23f441b4b1f8b4a 0xc24317833a964b 0x18be490852a8677) (w 0x74a593c5fd03ee 0x7dc11e4b298be6 0x2cb611685a09657 0x246a2f5c5eb03a5)) (q (w 0x25a2597c30f0982 0x78416449698972 0x2cce25087fe9663 0x2cd61af83570845) (w 0x2c4259bcb0f1271 0x2b1c12882050d1a 0x120416189509623 0x29e440449518b56))) (q (q (w 0x12844a884f70d1e 0xeb403b86d28d1f 0x12d40ea807100a6 0x176c33181d30226) (w 0x2404306860f0be2 0x2c7c49f84810586 0x67c25c868f09fa 0xf74213893913b6)) (q (w 0x1d644c683bf08be 0x574012802d1346 0x27744b085ab1622 0x1e9c07e8b1301b6) (w 0x3c4250871901fe 0x2632029c943023a 0x241c29681138972 0x27740cf89470c16)))))) (q (q (q (q (q (w 0xf7449c89db03ee 0x2cda25ac943077e 0x26344ed868d0b7a 0x250c25a8425065e) (w 0x24ec25087a713ba 0x47406d80ff00a6 0x14e4a189a71286 0xa44061868d161d)) (q (w 0x12d64a180530176 0x17222dec4a10ded 0x106c197898d02ca 0x2ccc4ee896112b6) (w 0x24ec49c81f70136 0x13ea2e4c0530186 0x8fc300867f0226 0x24e40fb85c9124a))) (q (q (w 0x26c4ee819f096a 0xd9c1c980c31276 0x14c08d846b13b6 0x1a344f041139286) (w 0x22b44ce82d50936 0x8a415881170426 0x261415782ab03d6 0x11941c9804f0226)) (q (w 0x46c04d894308d6 0x3044b980c31276 0x14c05885bd0176 0x26340b2890a8227) (w 0x27740f584b593b6 0xefc061893b0136 0x44c1ee893900a6 0x184449f45bd9286)))) (q (q (q (w 0x185c17c899d05aa 0x16ac2fe85fb1182 0xbfc14545ab8562 0x17262bf89e7045e) (w 0x2632347c59b15c9 0x24f449285ab128a 0x1a3c2e4846d13ba 0xabc154804f08ce)) (q (w 0x46c058809b0b7a 0x3044b980c31276 0xf5c02984190176 0x250c08983dd1272) (w 0x26c25a89dc8b57 0x16ac4c281f7077e 0x250c08983dd1272 0x14e02980c31276))) (q (q (w 0x14c2089c1dd15a9 0x123423344b58a96 0x2e444d45ab81e2 0x2d415445bd817e) (w 0xf9c1fd8466816b 0x2c06345c99492 0x16f408e468f8006 0x92c05f8b00915b)) (q (w 0xfec1f34901849e 0x12145398af69217 0xbba492c98b0646 0x5bc0a8814f0302) (w 0xbbe126824b017e 0xa62029c05312a5 0x13da15ec1ed057a 0x208449cc19f0972))))) (q (q (q (q (w 0x24f60ae89ae9277 0x14a249fc4b91041 0x152c50549438972 0x25461518466928f) (w 0x13c23b4c06b0ed1 0x120425744f1930e 0x6260c4857c92a7 0x16024b0c0ff0555)) (q (w 0x16b22c0c35b06ba 0x260e15c89739306 0x20cc00680070c61 0x340038736930b) (w 0x3fc15749878f5e 0x26761e48a04931b 0xfa24c3c011130d 0x1cea4d3c45f07f6))) (q (q (w 0x1f1c003800d0022 0x14cc503888a935f 0x2ac07b811c9117 0x276e06b8a9c8157) (w 0x1cea352c6a50add 0x1f024eec0f701f6 0xa9a524c7c90666 0x23c29a4a73845e)) (q (w 0x2b9616e8ada94f3 0x1572588c3fb07c9 0x224c0d449899312 0x2936526859e9127) (w 0x29ca589c6a108be 0x26242ad4a73844e 0x11cc23a872a8ab7 0xb406b87589313)))) (q (q (q (w 0x3dc152813f04a2 0x2c7e05788d90096 0x2cce394843b0dc9 0x2cde412843b0df5) (w 0x1e9a59ccb3509dd 0x15dc2984b3b80d6 0x11d43884b3d883e 0x2d061f08b06967f)) (q (w 0x2bfe4d1802d15fd 0x2d0e235839306f5 0x1a5a2c0c311a9 0x1b225a3c27f050a) (w 0x84c1544ae995d2 0x2c06580811c9693 0x2d225a5c0fb1109 0x12044134b49922a))) (q (q (w 0x1fea4c4c9890e3a 0x20125a6c6d700d6 0x1ac37049939326 0x2d4610982ae969f) (w 0x2ac25a9c54b0b41 0x12e43cb46498c92 0x2d5e16c82a696ab 0x2b425acc2df0551)) (q (w 0x117c5884a7994f2 0xe5c45c849495a3 0x5e25adc4051542 0x22d41d54b5d8666) (w 0xb7c51543ab8822 0x28ae16a8304916b 0x2d6e2d08b5b0b49 0x16825afc4ef0a3d))))))) (q (q (q (q (q (q (w 0x27c25b0c55705b2 0x2d960298b638b72 0x116a205c40b02f1 0xeec1964b6786da) (w 0x2dae07a846496d3 0xcfa491c92309ad 0x2db61f48aab000a 0x168a3b5c0530ed5)) (q (w 0x256c5374b6f85d2 0x2dce0cf84f696e3 0xb222fac5f50b85 0x9d412542c984ea) (w 0x16e412d8a5696eb 0x12e443a86ba96ef 0x298e0718a6290eb 0x2c925bcc13d1201))) (q (q (w 0x10bc3824b7b885a 0x10ec37c4b7d885a 0x2e06048821496ff 0x4f25c1c22d0a5e) (w 0x205a5c2c0f901fa 0x1fe25becb7d16fe 0x92a5bfc6f7085e 0x235444d4b87845a)) (q (w 0x106c1ab8a2c9713 0x2e3621787029717 0xf2455886970a59 0x3ec07b8b888d2f) (w 0x19925c7c0c3110a 0x20bc5a3800d0022 0x160a5a3c28504fe 0x2ba25c8c41b06ae)))) (q (q (q (w 0xbb42d24b938776 0x293a02dc39f00b6 0x23c4d3439f8832 0x14462668510934f) (w 0x2b522dec0c30b79 0xee42864a4f8b66 0x1b4600886d08a1b 0x2ac2308c5af0c21)) (q (w 0x129435f4ab18946 0x2b361928acc8d7f 0xf0256ac0530031 0x221445643c18b5e) (w 0x2cbe09d8b2e915b 0xbe25b8c31516e1 0x11045c84b958b72 0xdbe455836e9723))) (q (q (w 0xf4a521c8f91485 0x131c2a243d3861a 0x12ae18a84aa8a8b 0x249235ec4a50d79) (w 0x16bc4f749258656 0xcd6253833493df 0xfd2486c5b31219 0x16d40b543f5893a)) (q (w 0x88e2d9822282d7 0x59a29cc4850a71 0x130c3aa4167826a 0xeae25383aa8eab) (w 0x16a557c8ab155d 0x129c338405b80ba 0x19c60ad86d080bb 0x2aca27fc49f09fd))))) (q (q (q (q (w 0x83c53c46d18946 0x44e2d9811294f3 0xfd23a0c4a50e81 0x16cc54743f58b72) (w 0x260e2d98982951f 0x16a325c4a70c95 0x1ebc4c3405b873a 0x281c2b08532873b)) (q (w 0x2436166890c930f 0x2672559c46d08c9 0x13625cbc47501c6 0xc5304b998972) (w 0x1b1c1d9877094c3 0x20241d986e28d8f 0x1b0c1d987189737 0x2e7e1368304973b))) (q (q (w 0x12ea5d0c33309b5 0x23410a4ba38cd2 0x854002816e974b 0x20241998842974f) (w 0x2eae19f84229753 0x14ea5d6c0eb0239 0x8b45d24baf811e 0x15f25d2c11d049a)) (q (w 0x2fc58b4bb18a36 0x1c340c0816f000a 0x2ed617685a29767 0x1c00680110cb5) (w 0x2e45124bb7906e 0x226c2de88d8944b 0xdb422e4bb98012 0x205429f88189777)))) (q (q (q (w 0x2efe1b684fa977b 0xda5e0c3fd083d 0x784164403786c6 0x23ec3b082a88593) (w 0x25ea1b1c2d102aa 0x2dc126476183ca 0x25ee105888a91f7 0x149a5e1c50b0b49)) (q (w 0x156c1a84bc58792 0x60455c4bc78a16 0x14fc41d4bc986ea 0x72a41dc8371066) (w 0x440a1406380c6 0x2f2e2648007001a 0x157a5e6c2030ce1 0x177c30943fd87fa))) (q (q (w 0x2f3e1ee85308c27 0x119a5e8c3dd0c41 0x82c1534bd381ea 0x2ae4014824c97ab) (w 0x2f341264ab98416 0x1682014c02902da 0x269c2d1455b8ab6 0xd544d24bd78d42)) (q (w 0x269620f842511b2 0x160a5ecc45f07c9 0x157a1aec35d06b6 0x2aca2afc20b0406) (w 0x286c3084ab3877e 0x1bac5484a1b8b5e 0x10b44f84a9189d6 0x15f428e858297b7)))))) (q (q (q (q (q (w 0x8fe0fb823e8a3b 0x282a5eec2d90551 0x13c4cf4a399472 0x30458a4bdf8096) (w 0x2fc3744b158812 0x270429a4be18172 0xefc484829e97c7 0xa7e233846301b6)) (q (w 0x4400680070cc9 0x1c09f4909905e 0x1c3a24be58022 0x2f9e3ff8011001a) (w 0x2fa640081650f19 0x2fae004815d1202 0x43c04a80931235 0x183c2ed806700e2))) (q (q (w 0x147a038c1d9053a 0x24e1bd85090722 0x22e42cd85810a3d 0x38c3fd84670b3a) (w 0x49c37b807101b6 0x1ff43a187ff0da6 0xb9c38c82b10fa6 0x24049828502e6)) (q (w 0x200c3b8819f002e 0xb845f381e509d6 0x1c616a87a705ca 0xe1420783f10675) (w 0x90c2968529068e 0x137426c84fb09ee 0x21cc33f85c7120e 0x12e414c860d0c16)))) (q (q (q (w 0x1a3446d880503ee 0x5b43c682111002 0x1e9c40187fd02ba 0x36c3044093802e) (w 0x1c45f5811d03a6 0x24c0c9802f0046 0x200c3b887a7033e 0xa140f282b105aa)) (q (w 0xb845f3874509d6 0x1ac3a2407185ca 0x2dcc34985288127 0x43e0fb80958972) (w 0x5ce294869103a5 0x1c5f3806b0029 0x2bac2ab8011001a 0x78428d8b250afa))) (q (q (w 0x158c514830503d2 0x18261d484fa8b03 0x1834439867f09ba 0x12e40b2819f0532) (w 0x2974315890917ce 0xb541ce82b103ee 0x2f2c33888db130a 0x2c94008800d000e)) (q (w 0x160417082e50ac6 0x18341258a228c1b 0x19c40088007027a 0x56c2b18b25001a) (w 0x18362c082e105ca 0x2ec0c98ba502e1 0x49c002844d0066 0x147c1ae832d0772))))) (q (q (q (q (w 0x160c2cc854b0aaa 0x54c16a80130afa 0x18340f2858109d6 0x1a462a5857c82e3) (w 0x1b2a349ca7b09cd 0x12e440f491b9676 0xa7427d80e31046 0x199c32e85cd0cf2)) (q (w 0x28a423a84ac9453 0x1443b38148895b 0x4140018b069453 0x1ac3654aeb87d2) (w 0x1ac59086de9677 0x20fc0fb829e97d7 0x182c4838beb0f2e 0x118c1df8b3b053a))) (q (q (w 0xa7c0cf8b3a853f 0x3f41df80711646 0x46c5d28aeb08c6 0xc741cc8a2901b6) (w 0x69c00c83bd089a 0x147c1ae8afb0b06 0x14f42cd85990aaa 0xb5415881270afa)) (q (w 0x7942c082e705ca 0x1834275869102e2 0xee4196407180a6 0x16642aa851f06ba) (w 0x13ac0f281530b02 0x1fac2be81a78c1a 0xa7e30684eb00e2 0xe6630684eb0af9)))) (q (q (q (w 0xdb4213819f0959 0x1cdc32185830032 0xeb41b787450e9a 0x2418a800f063a) (w 0x166c2cc81a70a3e 0x14c038829f0732 0x160417382d50562 0x13ac348817103ca)) (q (w 0x25c411e40718c1a 0x29720b8c16516e6 0x1c4142827f0a16 0x7dc25c8170834f) (w 0xa7e16a82a682e3 0x69c3158171073a 0x242446d8631027e 0x343388011000e))) (q (q (w 0x142c5118bcb02b6 0x9fc12984cd09fa 0x69e038828504ea 0x139c1c283f114f5) (w 0x14b4294834702fa 0x74c26c84dd09f6 0x17c425c819f02e2 0x2484300867f10e6)) (q (w 0x5940fb823d0bfa 0xe741cccb4702e3 0x18ac46d8985053e 0x50409f86290c2a) (w 0x9d451182530ac6 0x9fc142815b1796 0xe644c244ad80e2 0xa441ccc88d11b6)))))))) (q (q (q (q (q (q (q (w 0x9d451182530ac6 0x1c413f82851796 0x180616a85a08b03 0x1f7c41585810f5e) (w 0x12b400384cf097e 0x69c038828504fe 0x18041cc839c895b 0x133c25f87df1056)) (q (w 0x94c2b184ad001a 0x2f2c13a8a23034e 0xe66038827f050a 0x5c424a8bcf1065) (w 0x158c17389090b3e 0x2f2c13a8a2304a6 0x20ac3ef84bf0652 0x132c2bd832b089a))) (q (q (w 0x18041ce8287064a 0x69c1cc8011099e 0x1684038827f050a 0x69c1cc8011099e) (w 0x2974038828504fe 0xa1e038828504fe 0xe5c2aa81230929 0xb942d085750a3e)) (q (w 0x69c14381e100e2 0x2d240488b42864b 0x258407f81a50552 0x2d4c0388275064a) (w 0xc960d3828705ca 0x1eca031c1ab00c5 0x243c29584b903ee 0x1b7c03588048357)))) (q (q (q (w 0x17f449081ab0733 0x8fa0d5c1650482 0x6ac3d8883f164e 0x11ac04d83bf1726) (w 0x12b602481ab823a 0x12b40e5804f0355 0x125403180fd0a3e 0xe5c0948123077a)) (q (w 0x15dc2aa81e10a3e 0x94c2d0853d0aea 0xb945a9807104ea 0xc9456a81a7050e) (w 0x1e140cf879880c7 0xb9403185a480e3 0x21aa031c1a7050e 0x10ec4f841a78b6a))) (q (q (w 0x14c37781ab8b6a 0x14c0d58702850f 0x190c23a874c8357 0xef62da886c864b) (w 0x18aa256c06b0db1 0x20ac0068011000e 0x180600889848b03 0x2102305cb290b59)) (q (w 0x1192306c79d02ca 0x1b661ee8393134a 0x243e1ab835f10a1 0x25c61a9835b10a1) (w 0xf60e9803d1619 0x221c26c853d1391 0x21842e3866d0ada 0x27261038aa2930b))))) (q (q (q (q (w 0x1ec514c1f50485 0x277c2ab88e080f7 0x1c6c24685a294bb 0x263a53dc8191016) (w 0x132c2bd498f8a7a 0x97452b4aeb899e 0xa041448be694af 0x26c60aa89b095f7)) (q (w 0x19822e5c5cb08b5 0x187c5ca45d58baa 0x2c3623c86268cc3 0x287a591c26b1729) (w 0x11e43164a1f858e 0xfcc2a24b2788fa 0x283621b8a0c9653 0x1c32586c47d1619))) (q (q (w 0x95c2e24b3b8a42 0x20c1e94b4784be 0x2fae33f84f69727 0x1c6a5f6c1290da9) (w 0x29444f84bef8902 0x2c9c528c5cf0d5a 0xf0417c8a0d0b8a 0x245a5f8c5cf0cba)) (q (w 0x2fc248bc5cf14a2 0x16b2528c5cf0c2e 0x14c2e74af195e2 0xe8e1d184d697e3) (w 0x2fce29d8a0707c9 0x1c6c24083b310d5 0x2fde1d986d497eb 0x13ce2ca84f308b5)))) (q (q (q (w 0xba617482eb0bed 0x15225fcc4750ea1 0x14c2d643f187e2 0x2ff617c861f17f7) (w 0x1ac25ffc54b0b45 0x11d44354c0183ee 0x19ae27e866a9807 0x1dbc2e9801b0151)) (q (w 0x8f412081ed03ea 0x49437c40a982ca 0x44c17c86d504b6 0x16cc2d6861f0572) (w 0x16b430f8ac88ba7 0x13741a384e69593 0x1ec3584c0589b2 0x1ee2d6860503ea))) (q (q (w 0x2dca2e9c5d31031 0x14c2e94c0789fa 0x1f043b9878f0f52 0x30260f486d48ba7) (w 0x57e12f815f0479 0x2165b980850b21 0x120443583b30ff1 0x4a409186d50e36)) (q (w 0x174c40c85b100a6 0x174e0cf897284bf 0x19a400f84bb09b9 0x45d181628977) (w 0x1fe20b1c1f51232 0x2a417b466980d6 0x16b430f86051646 0x203440b88b70b72)))))) (q (q (q (q (q (w 0x1e3c3e080530e8e 0x204c0f585d292e7 0x137c26c84b711b6 0x19b40b2854b0afa) (w 0x17025d1c78f0d72 0x65c605c1470036 0x7dc14c8243033a 0x96412a8ba3102a)) (q (w 0x187c3028b9504a6 0x1adc2d6807b1146 0x14c3a3880d0fae 0x25cc3c781650b72) (w 0x1f0412f87730f52 0x2e8e2dc8bfc92e7 0xfc629483f10a59 0x151a4b9c9731021))) (q (q (w 0x10ec48f8b6307ee 0x76c2e2869f0152 0x221c595829303a6 0x1ae42f9860510c2) (w 0xad42dc81650b5a 0x205c45b88110566 0x161c02987c112e6 0x1ea43c7877304be)) (q (w 0xa5a054c80d0e8e 0x2ffc247848d0d1a 0xfdc5024c0d8a96 0x14f42a48a7b07e6) (w 0x6c2e0807f0a56 0x74c34f819d052a 0x96417a81470b8a 0x20540fb8b2b0486)))) (q (q (q (w 0x24842f98605181a 0x1f5c0b286b70b5a 0x14c2c38747101a 0xacc15a82b10b72) (w 0xa562b182b70e36 0x20424bfc48d12fd 0x1f044b980a9052a 0x97c3b9878f0f52)) (q (w 0x58c0ec8bec8153 0x1d1c40687d70036 0x25d4120403b8076 0xa740e9803b03b3) (w 0x2d1c25d403b82ca 0x65c0b1801b0482 0x20343eb803b033a 0x76201dc1650e8e))) (q (q (w 0x58e0cf829d1496 0x6740cb82571815 0xa640af823d0486 0x5943a3880d0fae) (w 0x7640fb803a83b3 0x17cc302866d02c6 0x16b435c807b1146 0x16d440881650d6e)) (q (w 0x14c3b9878f0f52 0x2fb201dc8170152 0x6c48c406780ce 0x20343eb824100ce) (w 0x22e42d1407b8e8e 0x97c031803a82c7 0x65c0e9403b8152 0x151a12bc1b103b3))))) (q (q (q (q (w 0x15b42b8869d0866 0x1ec033817d0b82 0x75453a82410036 0x7b40fa829303a6) (w 0xac42c387470fae 0x218440b85b50a42 0x2882033c16504ae 0x90c409819f1496)) (q (w 0x1ae42f9860500ce 0x14c40b85b50b5a 0x244108406782ca 0x1ea4031806680f7) (w 0x1e3c01d80a904be 0x25dc595403b8ee6 0x205c2da85ad0c0a 0x59401d881500c6))) (q (q (w 0x97c3b9878f0f52 0xee40880a900a6 0x1b52033c5510b45 0xae45d140a980d6) (w 0x2fba0f6c8190f52 0x2c3444f4257823e 0x14c12b891684bf 0x20643d482b90b72)) (q (w 0x205c0f6826b0df2 0x9bc13c85f683db 0xa561dc8b6884af 0x12ee2be866b0a3d) (w 0x14142b8c19f0531 0xfcc2a28145043a 0x23042ca85930712 0x185c30c83490c0e)))) (q (q (q (w 0x16e417d83f50ed6 0x17da0a2c4730572 0x1b542cac1e703c6 0x14c547466b80d6) (w 0x14345b4851e8ed7 0x14cc042857509fa 0x230414c81eb140e 0x185c30c86070cf2)) (q (w 0x203c129825705f2 0x67c01d82b90fb2 0xd6c22640858f52 0x2bc2758a310976) (w 0x7ac1268a35140e 0x186430388c10532 0x20410c435b8c2e 0x2ca210cc29d0532))) (q (q (w 0x88c2c983b1075e 0x12ee2dc84b1095e 0x120430cc1210e35 0x198c35684bb0cf3) (w 0xbe410c860f0c0e 0x75c36a808506b6 0x19ac3b581dd03b6 0x1dcc3fc8813033e)) (q (w 0x20343eb868d146e 0xae42dc8053046a 0x7b42b187a91032 0x2b22042c03b0a42) (w 0x19d21adc5b9147e 0x13646028347161a 0xd6a25dc4b910ea 0xae42dc85cf0d5a))))))) (q (q (q (q (q (q (w 0x12ec021816686b7 0x19ec336829d09f6 0x7c42e681db03ae 0x2a3c35b86b903f6) (w 0xd6c0cf85d30b5a 0x1f5c40888130972 0xae42dc8053101a 0x1ea43b988150ac6)) (q (w 0x1f0404281ed1032 0x8c411785a0810b 0xd6e25c852c83db 0x1a445ff835f1541) (w 0x81455144bb8bca 0x245e10c82f88cd7 0x141a4b9caa50a0d 0xd4412b4975870a))) (q (q (w 0x1f64407854b0976 0xe140b08972940b 0x17c45b984fb03a6 0x12e435b86bb0cf6) (w 0xacc38d8a05102a 0x1acc15882b5056e 0x161c01d8747101a 0x141a51fc7a9033e)) (q (w 0x1714525c3850d16 0x1b5253acb7309f6 0x19ec27d412b8256 0x2dca53dc4b90d6e) (w 0x12e453d85c51496 0x228c33d891703e2 0x1adc0ed81d70c2e 0x20442e986b30b9e)))) (q (q (q (w 0xec11a8747101a 0x1dcc3d4819f0b72 0x1ac09586f8922f 0x1b52095c2fd04d6) (w 0x1fe409581dd0242 0x16e402985cf0c2e 0x1ea415b871b102e 0x204c2c389170ee6)) (q (w 0xe94436412b80a6 0x28c440a842714f6 0xba413c84eb0d22 0xba63d4819f0076) (w 0x12bc12984270bc9 0x198c30b846d05f2 0x142c30786071476 0x19ac0f582ed0532))) (q (q (w 0x181e15885b911b6 0x245e2e286771809 0x7ec0f8866d02ce 0x29ec2e986b906e2) (w 0xba430388150972 0x1acc0ed81d70ff2 0x20343eb88110d1a 0x158c2dc803b0e8e)) (q (w 0x1ea43b9819f0256 0x1f0402980851026 0x25fc5b942e98562 0x1adc1b6867b1016) (w 0x281440a84b914f6 0x181e3d4819f0076 0xd4428982570d21 0x2dca12bc54b16a6))))) (q (q (q (q (w 0xdac33d81f112e6 0x12e453d86b70ba6 0x1c6c15b8257102a 0x1fe40ed81d70c0e) (w 0x1d1c4068811147e 0x1ea40cf85870076 0x4ac3b982e91026 0x2143e085b900a6)) (q (w 0x8a4117824a810b 0x95e08f86f88257 0x1c32174c36d12dd 0x1aac3e146078aae) (w 0x7744aa496f8fa2 0x10b41d9880692ab 0xbc24bfc4af0962 0x281615482af0376))) (q (q (w 0x105a51fc5c1113d 0xbf2525c309061a 0xb3a0efc25903be 0x11cc2c942cf8c26) (w 0x2a9616687188c27 0x1b82564c333129d 0x25fc2578b29885a 0x1ca45ce8a7692ff)) (q (w 0x213c5cd8a76968f 0x25fe4bf8b470902 0x157a53bc3b30db5 0x185c4824b47880a) (w 0xecc3fd4b698b9e 0x12bc259847317db 0x27c41d98b7e97df 0xd7c2264c0b90d6)))) (q (q (q (w 0x30362bf857d07fe 0x1bb2536c47314d9 0x1bc2110c92f0442 0x1b5a497c92f1332) (w 0x26a436649998766 0x56c0068be49353 0x2f9626685a082b7 0x303e2ab82810afd)) (q (w 0x1692608c54b052d 0x2a841968c138a12 0x305e04d88c4982b 0x30660f181e70ce1) (w 0x20ca433c42d10cd 0xccc43a4c1b91f2 0x20cc3004c1d82ca 0x307e03586d68c03))) (q (q (w 0x1b22610c2dd1785 0x774611c6e104ba 0x179a612c2fb05f2 0x11cc36b45e7809e) (w 0x189c44f4c278dc6 0x11fc23d862c9853 0x1f6c3a087e89857 0xb142e24c2d861a)) (q (w 0x30c62dc87c0985f 0x1c625e1c2eb1785 0x5da619c7fb01c6 0x130c2b54c358686) (w 0x2f3451a4c37898e 0x345e68bdc9873 0x30f611686709877 0x1c3261fc2b10395)))))) (q (q (q (q (q (w 0x24dc4234187830e 0x3106001833e926f 0x310e167821b110d 0x1372622c1651741) (w 0x26442c14c478666 0xb5e16b85f69323 0x2024624c06b0dc5 0x1e3412e88069897)) (q (w 0x288c12e8bb6989b 0x313e03586c29447 0x3400380110c85 0x10ac1d8886c98a3) (w 0x31560f186d298a7 0x21c262bc5b913f5 0x316640d874b0fb6 0x316e42484731041))) (q (q (w 0x14c429980911119 0x39e07385c098bb 0x39a2e0c4eb0d21 0xb7433840e581ca) (w 0x317e23a871281cf 0x31860cf80e30539 0x2e62631c1b902b5 0x7943384c6582ca)) (q (w 0x2f1a633c2d51192 0x2fd440c4c6985ca 0x18c4234bf58daa 0x10b44344c6b9092) (w 0xb941708bca98db 0x1edc0cf884698df 0x31ce0cf86dc98e3 0x2092119c2330a65)))) (q (q (q (w 0x211c427872915ea 0x2fd43fc4c758f6e 0x31de213842097eb 0xc1263cc9390e45) (w 0x30342d14c7b83c2 0x1c3a64c7d8aae 0x201a63fc011001a 0x31fa640c6f70876)) (q (w 0x10ec3db4c7f903a 0x1b8421d86c09907 0x12bc2588c810766 0x321e1378ace990b) (w 0x213a644c15b053d 0x1bba645c7070876 0x12043944c839906 0x1c642408808991b))) (q (q (w 0x12bc2398b9a991f 0x11cc6454c918966 0x10bc40c4c93990a 0x32344274c958e0e) (w 0x324e6498c90991b 0x246a64bc0ef0555 0x4ac3864c998252 0x205c5de85929937)) (q (w 0x28dc3384c9d9032 0x19c264fc68d146a 0x19c446d4ca1964a 0x329652c82969947) (w 0x179452c84ed0899 0x31bc52c44ed8d22 0x30341af8bff089a 0x1a462a586910bca))))) (q (q (q (q (w 0x2c1a634c15518d1 0x31be1278425005a 0xdf252cca591485 0x93c1d0816f0006) (w 0x10645b88519092e 0x15f417181c70392 0x7845c1830514aa 0x9d447e8c9f146a)) (q (w 0x2cdc5f741c787c2 0x32146498c27104e 0xdf6193844e85c7 0x93413a868d12f5) (w 0xecc36f43a18416 0x67c424497b900a 0xb458c4b718f72 0x30e25c1c889158e))) (q (q (w 0x2fbe13a88fd0592 0x2a421b1c20306c5 0x31ea548c27102a2 0x223c5ad4c2785ca) (w 0x223e28581e10a3e 0x30e633880071385 0x19ac61c82e5111d 0x18c59c88d90d1a)) (q (w 0x10941aa844e911f 0x28442d14b39883e 0x2cfe59f87aa9423 0x2f064b18bc10ab9) (w 0x93412781811799 0x60616a88c91456 0x147a63dc2711871 0x2a445f74187830e)))) (q (q (q (w 0x327e016816e9927 0x2e9e51a8ba70e19 0x329e36585d30db9 0x2fd2654c4b91255) (w 0x2fd62e7865d12fe 0x71a390c72118a1 0x71e0618c6f07ba 0x329c605806b191d)) (q (w 0x2b0c15881eb038e 0x8142b18ca103c2 0x22b20e3c12305de 0xf740b78003020a) (w 0x10240618c6f049e 0x71c5fa8a6594ca 0x53c49941c78246 0x48c1778205038e))) (q (q (w 0x2e6c2408b9c838f 0x2b0e4f8886d1267 0x8a4182822d1761 0x48c1778935174e) (w 0x322c2408b3285df 0x173c32e8ac3190a 0x71c09182ef126b 0x1bbc21787a8838f)) (q (w 0x1b94217871a85df 0x49c09481c69587 0x2ec614387b6838f 0x9cc49ac1231269) (w 0x71e09481c704ea 0xc841ae89130a3d 0x2f2427588c3089a 0x9d45f782c916ea)))))))))) (w 0x261c50380c3015e 0x82c1b1868d0742 0x1b84035880684e7 0x593))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,770094),(20,68915671629080378624761991),(27,1049431082355728518),(29,117660227911766),(30,3367548648892260790728930442054176270729756678),(41,95),(45,76472122120488911333630093),(46,2170475350252355925755882562535503),(49,16980582593),(51,1139544311153205436),(56,837769589873303595),(61,950361788171845811),(66,117660630597718),(73,657601420891381777),(74,287236849716500806075570077743),(84,963849490866495535),(85,12550611091),(89,100616656593031),(90,1139513522008572042),(114,122407096840672632358789126),(115,76472970657206052846985384),(135,287236849716500806075570118703),(136,25942769225122153660684405521167855167062856146970),(137,11806479192865622056977),(149,103916131229862),(153,80273610948643),(158,873790146729820294),(159,873792345753075846),(160,873796743799586950),(161,124804368777350),(162,20771621605572304174734622122035249199),(163,14905419600110310195234),(164,873791246241448070),(165,873793445264703622),(166,873797843311214726),(173,1026919682631098536),(175,11437526291494759424041),(177,76473561128674390548431036),(179,2089335797133173826439968242941962),(180,1139516821147566234),(181,4464535454784581763097),(183,11275657350),(184,19940752678828459972228400124432670767),(185,287236849347309189185243791398),(187,6937420966373282454330931436748870),(188,891425031574011810672575840326),(192,76471679376112044857458838),(194,109962371203209),(195,4908927494653252579604073066922153),(196,1121530463204548777),(199,1049444828667314345),(211,66526762467408),(212,11544125578),(213,1089954680828477532),(217,38690238337073308825485341),(227,76169447916704234488971311),(236,11142099159290017587238),(239,11806492703664235683857),(246,139104060121269),(254,16617053857906804222975521130776256530),(255,282280554095039643588122443803),(256,11289920815357093109778),(264,837769598330101906),(265,1089971177462849682),(266,1089973376486105234),(268,52174511276858908223245567086349860904),(272,1116992773347090489),(273,14020966716625669070901),(281,1094498966950027442),(285,12322848430735546228806),(287,11437499272096421175318),(299,117658280968216),(303,20771215905378286088261154794421739554),(313,1135040709713682615),(315,1558314196654440474),(318,9334921798841869369497),(323,837753101695549498),(330,1026937277300359313),(331,9003105606939157643476),(335,1139516821147631786),(350,11585118260682304167978),(356,136349106503727),(357,9298276040561604878514),(359,2515266397298923014271456770277404),(363,64684505060910222651138134),(369,871585959134110364018242748510),(372,109411771653779054783848495),(375,963872585039945786),(385,9187311815255613735056),(396,14794739153262386675778),(402,8043483057952845250653),(410,1540279456911450119),(413,247614002861602096447494873094),(415,13423403142),(418,626472924476854018960980017339),(424,139104597016749),(429,13651108587333000773682),(433,106115422937269),(436,2028466290842674116885172300431366),(439,120960977617100),(441,12175256455500821782538),(442,1094477526137757864),(444,14631403723),(445,13691871370),(446,1117012018358452376),(453,1116992773280178230),(457,120410617782426),(460,133050571571247),(462,837768498281513018),(463,119861331779735),(465,108202698242201285848326219),(469,26599578134329822517215302),(478,66526762434640),(480,1441220608355999797),(485,9039931532844889342146),(488,916177787583101432530488442964),(489,282280555275775397087943393298),(490,13355929156955920785479),(497,1089990970954121427),(498,981902380739747986),(499,1089988771796639890),(500,1089990970819895442),(504,921139219441970303187357696050),(506,4612095889978306289712),(510,1135041812513841332),(517,59822521210096064536819649945113616456),(543,8412692696941886718105),(549,136354006221005),(577,2515266406971510306941989988876316),(579,8412710713539151020189),(587,138553297944732),(588,1094495120471548054),(597,76473745663674071132037320),(598,125903745703983),(602,1139547611231699154),(605,626472924476817976968210743453),(606,136904835391622),(626,1630361895557636173),(627,1621361843598065704),(630,626472924476808980763803721880),(631,136355079848104),(632,93699757370984193409343538),(633,517286689427102108695301729244003095109658),(639,1540278906819895321),(641,986391685037965469),(642,269902968788159846498022473772),(643,1639378441399271468),(646,127557107556497),(647,9335119967121279770802),(648,138554371711148),(654,9298280542513306992820),(657,93696068076206599713513494),(668,9335147000265996673211),(674,297140974714950986839901093940),(675,13724936101522781667380),(676,13724936103172250435636),(685,9335169527061367193780),(686,1117027414004367540),(687,9298262511619103187123),(688,1135043461982617780),(696,11585037196439035723823),(704,98967590600806),(711,4237315833064303522959802078134545244209348674),(714,963869288183242838),(723,76473708738656327737770163),(725,139102919409821),(726,28992077918),(733,14351864145614343323654),(734,100615448510550),(735,2312442300355490579888528234397714),(736,1139547611231355049),(737,14315123789751604543522),(738,15089887040847405711394),(739,3449143),(740,599229175598864247485581377675),(741,232760536037143348928926007322),(742,3547451),(743,27717009502),(744,3514641),(745,38689574254271261716135983),(746,2892057),(747,3514649),(748,3318043),(749,3514653),(750,14499591230488700059682),(751,14794739135668052885538),(752,14499591248083033849922),(753,14647165200672710262850),(754,1139547611231617208),(755,15906463915),(756,122407428963142850071593026),(757,1445681871819456550),(760,3481903),(761,3547439),(762,11326751249810657181730),(763,963869287847886934),(764,9335174027911947329752),(765,3383607),(767,3121473),(768,1089970077414260850),(770,3547447),(771,626472924550667999259517182118),(772,13355924648407215956010),(773,4722789847626051567654),(774,1116992771199459367),(776,14020088512500852293692),(777,14020102025498824761404),(778,80273610948675),(780,117657475661852),(783,3547457),(784,118761685926023),(785,2028448957264014187361744988487686),(786,3318099),(787,14942313105852063088706),(788,80273610948709),(789,80273610948710),(790,15052993570294320398402),(791,1878064824006098994),(792,1089951383434608754),(793,3187019),(794,1089975025887764626),(795,3383631),(796,1508769654561849426),(797,3481935),(798,626472924218563573681246240962),(799,3187027),(801,702641815480746012),(802,3813582614325309221811945441273082303073534018),(803,3383639),(804,316947410142773538019747749910),(805,284758853980834210783664201807),(806,3514711),(808,3383643),(809,3416411),(810,3514715),(812,134156727894099),(813,1116972981198831736),(815,1715941833081323608),(816,238048629981240),(817,3514721),(818,80273610948714),(820,117653515919377),(821,1139544311555612853),(822,3449191),(823,76473708765686722736128212),(824,1026919683100868776),(828,963850043239669846),(829,3416427),(831,3481963),(838,227),(839,963870386017198219),(840,626472924476754926023403176088),(841,297137347420983308888509530152),(843,284755831186615783449415794710),(848,136355885244595),(850,38690090862203211298308152),(851,136355885326525),(852,11806479192865622130736),(853,8389353560),(855,1121530463540412625),(856,4722789854223926706202),(857,576512433712496688),(858,14698127510),(859,27918336094),(860,28186771550),(861,28455207006),(862,38689869442725882091987023),(863,100949254004974105169363023),(866,837771247530205330),(867,9664340014),(872,12618090910408166268998),(876,8966144560948835467414),(884,684627416971264024),(885,76171514204269013099806900),(901,11806492703664504242205),(902,8929061902373466046630),(912,810742502202245148),(918,1121523865061097589),(919,8929066404872709161106),(921,819735405792378934),(923,837749804301860922),(925,864771402066083904),(927,23287824478),(928,4722848418613416312911),(930,80273610948686),(932,14315123807345938333762),(934,981864992377716826),(936,104575551798932480008347677),(938,2454431560583041301546289728946210),(940,7969961822627082592394),(942,101167352135857),(944,106115490046121),(946,1135006073687965820),(947,14429667463),(948,819741449146253359),(949,68723839295536),(951,117269494144196338226946082),(955,995415378108162204),(961,1639378441399312428),(1009,833266548324089990),(1053,1135043461781430389),(1064,1094495120471548102),(1065,1504246261309063238),(1066,196819561537603),(1067,196819561537571),(1068,11806492703664504217625),(1069,136349643227225),(1070,563001634830286877),(1071,1612398074985767010),(1072,3449209),(1073,4464634531777360658488),(1074,75264598406563314047271062),(1075,4722911470107711168541),(1076,4722911482202540408888),(1077,70375053164624),(1078,70375053131856),(1079,869297544769192109),(1080,2028448957264014187371642338213922),(1081,3481959),(1082,38689869460746878073749542),(1083,4722911475605470642232),(1084,100617260548153),(1085,11142297321521979711530),(1086,28723642462),(1087,4722789852024635015190),(1088,117658012532764),(1089,8965991420966902775942),(1090,14429905050),(1091,11437526296992653131814),(1092,14161469587),(1093,9298276039463032791218),(1094,837771247731761298),(1095,626471110534627685467914829974),(1096,1103501219409182857),(1097,139104596877450),(1098,38688024574646132289126426),(1099,1121523864993988761),(1100,136905573990601),(1101,963850593868234838),(1102,1396214294534086678),(1103,122105197422654854925770786),(1104,38689094629935190389702730),(1105,3416379),(1106,105565599572026),(1107,119859653386330),(1108,1134987379708313724),(1109,14765744323),(1110,100615649837142),(1111,38688024552122086167093270),(1112,16980418780),(1113,3449175),(1114,1139531114798727325),(1115,9150548936445525671993),(1116,9335079443522806939842),(1117,1117010367546597430),(1118,4722762847470978908182),(1119,120410617757883),(1120,3416445),(1122,1121496924475826326),(1123,133606032556210),(1124,16980418748),(1125,16309330098),(1126,103366643826827),(1127,3468402265405987979312),(1128,14698373270),(1129,986407080079573139),(1130,7932924192900087103622),(1131,102814740168794),(1132,14430003350),(1133,1139547611231699122),(1134,4722762843622621134918),(1135,1139547611231748312),(1136,16644571265),(1137,136351656714294),(1138,981847947531182163),(1139,1089990963436904531),(1140,1134992872366907451),(1141,837755299443515453),(1142,8929061886975671803965),(1143,8929206021953145167936),(1144,1094493471136465043),(1145,1134992875118403645),(1146,1855553419583356976),(1147,16644055142),(1148,16309330130),(1149,968375087236792473),(1150,16711983288),(1151,8929215044004330766538),(1152,873799495061913738),(1153,1116994424628682904),(1154,11806492703664302841873),(1155,3449203),(1156,98967590600810),(1157,1089992620221554834),(1158,4612208486566060294173),(1159,1094502817254269129),(1160,1121529912375042229),(1161,138554371571884),(1162,102816753819802),(1163,59485386955573298366970991795922845730),(1164,16616688732438838669006218255830958086),(1165,102264245534767),(1166,2170465435547780508135207559380998),(1167,1693419988129865753),(1168,3416435),(1169,35063091988392191936053318),(1170,1139531116543705242),(1171,1116998267818156087),(1172,13651153631026661179442),(1173,7505387898412236316570225952514146),(1174,1135028616293875868),(1175,1116998270905163831),(1176,38688024574646132825997338),(1177,1134992877668769873),(1178,76171477090060498575032414),(1179,136351925076011),(1180,109412029912708484048576559),(1181,896334479143021898660829421615),(1182,100615380688935),(1183,981847947598389338),(1184,120960977617083),(1185,13651113095330943262770),(1186,11437445227251558113302),(1187,9335174031210079281335),(1188,14429667475),(1189,1261591),(1190,12282183827),(1191,13208332681418425950255),(1192,8117553791813956362419),(1193,12987084357369613451293),(1194,96718788480624496352813073),(1195,13023977843318680387640),(1196,139102986403957),(1197,9187505488733838868674),(1198,1116999922856960055),(1199,76472970792326687528386754),(1200,120409141239978),(1201,1117027414004408500),(1202,139100838338653),(1203,990912328639144083),(1204,11621966739224950030378),(1205,139104060407989),(1206,11585073225236054728730),(1207,1135026965750415424),(1208,1094495120404390089),(1209,307042076661049923723839471650),(1210,1639378441399263276),(1211,1117010361103884343),(1212,1103514963975757970),(1213,133050571571281),(1214,13355960682153647882282),(1215,871585959133831136442225246295),(1216,35063092006408789468790858),(1217,4612109392530448465962),(1218,69955552220664109067963232467118645286),(1219,9298276039463032750258),(1220,138553096110173),(1221,14698438810),(1222,120409074057386),(1223,136901546647641),(1224,108208048306936699987705926),(1225,1135040155125456974),(1226,1139544860908855483),(1227,136905573990505),(1228,981863889644429391),(1229,864770298594459695),(1230,38689869393186286190911514),(1231,1094495120404332698),(1232,7084252354570109820987),(1233,118211594215559),(1234,8412710711340798935190),(1235,133055739748507),(1236,105562780467247),(1237,102816283836554),(1238,7084401006900703273116),(1239,864790096045736000),(1240,1116998273120706712),(1241,7084387452663326171179),(1242,1121529913046376658),(1243,105560834596928),(1244,1616823056242884630),(1245,136904768684149),(1246,7084382990303103352984),(1247,1914089222441615402),(1248,14161502355),(1249,100617260548230),(1250,576512433712496696),(1251,9298280542513307254996),(1252,1139544311555645621),(1253,1094477526070509718),(1254,1094477526070542490),(1255,129757943038001),(1256,139104060407869),(1257,139104060383445),(1258,1121523865061171369),(1259,79170072223793),(1260,9039899997201130422428),(1261,118211594363033),(1262,864793943195304000),(1263,16913006721),(1264,133605831188693),(1265,1094498968963555482),(1266,1121530462063894697),(1267,136905573990569),(1268,118211594494102),(1269,995408229403074696),(1270,1094498968359362743),(1271,4612231017210527285304),(1272,70375053164632),(1273,4722789871818260496410),(1274,990912328303599755),(1275,68725584314442),(1276,1441220604597829661),(1277,4722789856972705759261),(1278,120409141239986),(1279,626472924476854024459007885506),(1280,2028466291749516060052333485178886),(1281,134702725243050),(1282,76169411027718040785748122),(1283,133605831123122),(1284,287236849347507371761057022026),(1285,1099011914909311159),(1286,12987084355170590122057),(1287,12987084355170590228505),(1288,9335151482968795234392),(1289,103366643826845),(1290,38689426680334067081797654),(1291,576529478089113629),(1292,1062977069368320145),(1293,4612231017210527318076),(1294,4722929496601989464156),(1295,123617277192009961460531234),(1296,4722789853673566847002),(1297,74960116241692341310070841),(1298,101167351947411),(1299,1121530462130856089),(1300,11437247068317056942099),(1301,1139516821147680944),(1302,972895731106513090),(1303,109413756493959),(1304,1121523865061089449),(1305,626472924476817990714052501698),(1306,101167352135848),(1307,1121529913046130869),(1308,73450582312183786861117594),(1309,1139547611231781084),(1310,1121529913046393045),(1311,16616688747293212372292601787174699014),(1312,74961333870937287085834423),(1313,9298276039463033012434),(1314,4192714342501109059612010883309064809450373186),(1315,1121530461929537689),(1316,963875878675734592),(1317,1540282755446235158),(1318,139104597278893),(1319,1441220604597854256),(1320,1427417853996022260253841507317552833334935586),(1321,1630362445917011979),(1322,1121530462130938039),(1323,4722911470105966075952),(1324,9298276039463033053394),(1325,1089988771796639931),(1326,134703060787329),(1327,9335043405927614472370),(1328,981886983818403975),(1329,38689094629935189449990173),(1330,73450176479311115513561244),(1331,100615380738099),(1332,1139540462862344379),(1333,64986847187275520993853591),(1334,4722929496601049915452),(1335,981904030141407378),(1336,4650209049288385189583074884517069763633700946),(1337,102816753819818),(1338,4036603678768488501333539082732380446903304226),(1339,79171682967631),(1340,1099011912359174291),(1341,38689869460746878073782314),(1342,13318846477486608433158),(1343,259998239548003133278107533346),(1344,120960977551547),(1345,1666447872617250931),(1346,990912328236220554),(1347,13355924648406880313355),(1348,118761685434451),(1349,940909693458729988909940834361),(1350,139104597278925),(1351,563001634830377008),(1352,9298280542510689738921),(1353,1139547061408727245),(1354,103366642786331),(1355,1139544860908757171),(1356,972895730301067417),(1357,119305602318428),(1358,118761685926041),(1359,118761685459027),(1360,9335079443521531822237),(1361,1139544311555596466),(1362,702630266581557309),(1363,1089990971155439762),(1364,9335169527061367455961),(1365,8929206035155875692742),(1366,8412683683694915371161),(1367,8929215044004330766540),(1368,12618090910408166268950),(1369,120406858768467),(1370,7627107077052457967525339046019156),(1371,1139544311555875029),(1372,1094477526137757831),(1373,129757941997617),(1374,6490997537324055928356931486883896),(1375,1441253594174595132),(1376,972895730502123655),(1377,963856092365529116),(1378,136905572950073),(1379,8929061901822569136274),(1380,108202661326189092844003375),(1381,9187505488733100589209),(1382,1135044011537137865),(1383,1139547609419415733),(1384,995413179554291858),(1385,11806492736650255753272),(1386,46),(1387,1139547610493149365),(1388,1139547609687875765),(1389,8929070911221921120426),(1390,4722888963654916227154),(1391,38689906390266022139248722),(1392,1612416766616059942),(1393,1121529913046163637),(1394,76473487157030168680571050),(1395,1121523865061040297),(1396,100065222246447),(1397,16711983320),(1398,1094478076094898330),(1399,626472924513747514806054297794),(1400,4722789854223926640666),(1401,846779546229637275),(1402,94905289007702009469853725),(1403,76472970792326687394119834),(1404,1103514961828012178),(1405,1121498023584800846),(1406,6899906535768877908119),(1407,73148055835466941607329927),(1408,873796744336457862),(1409,8966135548799832473746),(1410,114852675792886373519163437),(1411,118211594076294),(1412,1094498968963571890),(1413,1094498968963571893),(1414,14942425704639981224002),(1415,73450582456316567458594962),(1416,995415378779332754),(1417,76473708662090184122540187),(1418,968357492902936600),(1419,73146875104243433853862034),(1420,8929061901821495361670),(1421,9335151499467107565724),(1422,5132053817913626334644123978662043),(1423,64986662719836433367130265),(1424,13651113095330943262802),(1425,1441218405574606873),(1426,15369437304),(1427,15053106169082238533698),(1428,1116971878398484496),(1429,11437499272096421175334),(1430,1139540460714762419),(1431,29922832695026112912244742),(1432,106115422945453),(1433,1116978479696125980),(1434,128107534688406),(1435,1117012564556595289),(1436,9150553451042148909206),(1437,6863017558368784269427),(1438,75264598406562216347639958),(1439,981886983817895994),(1440,1094492917018550406),(1441,120410617364618),(1442,968374534997622918),(1443,9298262516566905512115),(1444,73146948904731627220058258),(1445,118210050842763),(1446,119856431841327),(1447,1116971880478793775),(1448,73146911988722732079726738),(1449,1139547611231781052),(1450,819718361281486902),(1451,1139513522210095274),(1452,1139513522008596634),(1453,76473265980763713637466300),(1454,7302553858654304753029742290657352),(1455,9150648024434629542056),(1456,1139547610761617589),(1457,51683221241921),(1458,6174736449),(1459,104576031423286146071388186),(1460,4722789856972504424465),(1461,990912328639144093),(1462,73148055839996933675049160),(1463,1139544860908757149),(1464,1135009369000632363),(1465,13355929156955920621615),(1467,423374102792110105),(1468,7158165463545855164550),(1469,125906430140503),(1470,136353804386393),(1471,117657945448526),(1472,1089987120784113843),(1473,8929174500610688868502),(1474,986394982230483078),(1475,1103483076057931942),(1476,6752183951195412414550),(1477,1049457474863251650),(1478,1089954680358510679),(1479,968376736503873622),(1480,1121514518809747640),(1481,282280555275775397087943393307),(1482,175926223011896),(1483,38689869388681037228761117),(1484,13208386729564038815782),(1485,138548129792081),(1486,85771571306524),(1487,869298094457921712),(1488,13208337187767973437478),(1489,4362567736),(1490,9039994569494434865302),(1491,8929061902373466046632),(1492,138546787311687),(1493,972895730435014790),(1494,10537320595),(1495,1094498966211616915),(1496,1116994972370567226),(1497,8929061902373466046641),(1498,626471412470831097305934168220),(1499,1116991675178483832),(1500,878302542450212950),(1501,104576031423285595711594522),(1502,9298249001915302977622),(1503,13355924648408021327914),(1504,9150688575523980214422),(1505,139102986281117),(1506,13651113095330339184727),(1507,9335169527058145902765),(1509,124806650757288),(1510,8412557571359201657000),(1511,1099011914909573335),(1512,1094495120471548039),(1513,990912328102273181),(1514,1094478076094898346),(1515,76473708765672976156090523),(1516,8154424767462272884882),(1517,576527279065890903),(1518,1139513522210095258),(1519,1094495120404078731),(1520,824242304827080728),(1521,1099011912291991699),(1522,139104597352636),(1523,98967590600782),(1524,100060793004071),(1525,1914089222441812010),(1526,119852807888913),(1527,1121502422638190760),(1528,3383424),(1529,8966135553199758000274),(1531,963849490866511951),(1532,12765570287405265018909),(1533,3539072),(1534,70373106745400),(1535,1139547611231649980),(1536,38689869402176441069002778),(1537,576512435457490973),(1538,108816532174561988472799270),(1539,13356510121307851415599),(1540,963876435008339984),(1542,9187577548526832779416),(1543,1139547609419391129),(1544,76473745663672971553325268),(1545,139102986543292),(1546,76472970760795992041685149),(1547,1121496924475826199),(1548,1026919683100909713),(1549,15369650290),(1550,2596433187819015579085188584890415),(1551,981863889644412975),(1552,139102986395821),(1553,9150404794861318774800),(1554,792356585258722914493996171311),(1555,139101174431917),(1556,16617053857906804223007045228454862882),(1557,15052993575241854238749),(1558,981855093685608515),(1559,1012665177679282903948303024157),(1560,117660630130774),(1561,981870485908709403),(1562,56831352556529929865878990329846833225),(1563,1693423836756484184),(1564,8412539555310954938518),(1565,626466575550026989830371754123),(1566,1103507265045233832),(1567,8707655931444491026493),(1568,13423403147),(1569,28317977034201835197020367066700613680192880394268),(1570,108202698242195238399959087),(1571,13208332681419566997542),(1572,1134986279256711215),(1573,138548129792047),(1574,1116992768381034553),(1575,702640712008982556),(1577,576512435189047369),(1578,97318389530640),(1579,423374103060545565),(1580,539769061058762446553242501160),(1581,138553095700573),(1582,9003105606937009922230),(1583,864776896603971648),(1584,94904624852840719457837085),(1585,1026919682966642856),(1586,108203104088588605979025455),(1587,76471679376109845565808812),(1588,1139547061408506029),(1589,106111194562666),(1590,4722911482202540400696),(1591,968389380955103382),(1592,1116994970222714923),(1593,648550785088839696),(1594,777502516148421481818412220463),(1595,968389381894357081),(1596,896315740792817874105564258332),(1597,68915892994512863303663766),(1598,76473745533047689356681368),(1599,981883686357368922),(1600,136349643120718),(1601,1116994972370542650),(1602,106394622395774244099965020),(1603,1139547609419407541),(1604,626466575771405937512113602728),(1605,1135043455740772441),(1606,1135043456009175133),(1607,138548934844494),(1608,106394769933689238382665816),(1609,9298280542510689771703),(1610,1135024764043100249),(1611,103366643761309),(1612,106115354804271),(1613,8929075414271926919334),(1614,7707939646129764596837884078243900),(1615,13356040359),(1617,626472924476817994559859818664),(1618,9003105606939157668054),(1620,7505387898412236316570225952514151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577036,get4 s2577036 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577036 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc0938c931269 0x64401b41c7838e 0x9ce0588b14806f 0x2ee21aec0af17c1) (w 0x10245c743a1801e 0x24d624e8bf89187 0x28e258ac06318d1 0x12845064a398406)) (q (w 0x28360318a908943 0x1412548c155178d 0x83c5f14505898a 0x25ce262897296eb) (w 0x29b248cc1391231 0x16c40d94a6d8b62 0x192624e86488367 0x27c2253c4a71839))) (q (q (w 0x127c4bf4b8f8b62 0x25fe61b8a44893f 0x12821d0c0130741 0x16c430944a18b6a) (w 0x12962528b668c27 0x1a5a4aac5b712a9 0x16dc52b44a38946 0x127624e8a6c8d2f)) (q (w 0x4fa0e3c129038d 0x2a12522c0bf0172 0x2d0c1f383fb064e 0x1fb436887d694af) (w 0x2bfc46146d18612 0x319a461c0c301fe 0x5a415481b90406 0xa9a536c1c705aa)))) (q (q (q (w 0x156c0e281a918ce 0x29b407d82d506c6 0x71c03181c71456 0x6fe0df815a838b) (w 0xc9444d899d0c61 0x267607d80db11ae 0x6fc153850b1799 0x9c413682750ab6)) (q (w 0x71c16a88c9038a 0x29b63388c88838b 0x18043908b970739 0x28d21cecc7f0bee) (w 0x1c92390c5a1045a 0x208a542c72718f2 0x2a1423a881f1276 0x1c8628b87209277))) (q (q (w 0x15745084a85873a 0x79454289250e42 0x49c5be8123184e 0x1c860e281c7060a) (w 0x2846236855d0b45 0xeb40c384fd1275 0x1adc4368b3f0cf6 0x20420c3cb7d13e2)) (q (w 0x26c20988131952 0x22244bd816d1632 0x19ec23283bf0e1a 0x21b423688b3120e) (w 0x61c4f886b90d6e 0x2df439082e10602 0x7140918129024e 0x12e4315493b838e))))) (q (q (q (q (w 0x24ac008800d000e 0x11b4483867b1162 0x24244f886b90d6e 0x71449d839d0c02) (w 0xb840938b7d0246 0x460e3872105ca 0x28422a0c54110e1 0x2a441ce89f1124a)) (q (w 0x44138826d05fe 0x2df409181c5038e 0x3e458b4011824e 0x48c0a881e5030e) (w 0x714008811b024e 0xb845428b9e830f 0x49c5be8123073a 0x61c0e38c27038a))) (q (q (w 0x11b44588006873b 0x85412489f102de 0x2a4c2ac8aae842b 0xb844f8846d0b46) (w 0x2df41ce80f9042a 0x714008811b024e 0x460c381c7184e 0x2edc2fb895918d9)) (q (w 0xbfc4f8846d1522 0x44129827104da 0x18c0e3812716fa 0x1a345f94011838e) (w 0x82c15480ff01ee 0xccc322411b85aa 0x1b3c36d86d318a6 0x27c443683870daa)))) (q (q (q (w 0x14ca0c3c87d0c9a 0x174c0f5851f0b32 0x71615883011006 0x200c2688c070b49) (w 0x137c3208177038a 0x20043e9897f0632 0x61c1d983b70ff2 0x11d423d82c9186e)) (q (w 0x1a8c326867b08da 0x27c41d68387173a 0x21b42e7887d0d6e 0x1a3448d85210b0e) (w 0x4408d81290246 0x46e0938b7d038e 0x9d4348868d09d9 0x71c00881270236))) (q (q (w 0x46e0dc81a88023 0xb544648c7b0301 0x53c4478a908303 0xb5446483630302) (w 0x9345c08c6e8303 0xbfc5f28c38830f 0x61e5e0818704e2 0x2e7c12685171659)) (q (w 0x2c540c3826d05c2 0x38c39241878302 0x2d342e986b1038b 0x14bc58d82b11236) (w 0x1a3455b824d03d6 0x133c58d421587ba 0x85413882ff111e 0x61c55b8b3907ba)))))) (q (q (q (q (q (w 0x49c09481230d1a 0x71c00880c30302 0x29c2008c1c700c6 0x147a0c0c6531242) (w 0x149427d418789be 0x8561998806838f 0x128a136c3150a61 0x38c39542718972)) (q (w 0xbfe1df8b6a84eb 0x10545588333103d 0xe7652587d686c7 0x128e39180e3103d) (w 0x2062268c42d0f51 0x4400c4525885a 0xc4418f8a408ab3 0x134e269860a8b33))) (q (q (w 0x2882322c4271511 0x13443db4691833e 0x1b3e23a882489a3 0xcbc296893d09b9) (w 0x1c8620f8423077e 0x166618d83150b31 0x26723d4c0bd11a5 0x28e44c3487181de)) (q (w 0x270a469c20b0d1a 0x1aca484c209017a 0x2c9c5868a1f113e 0x2a0c4e1492593e2) (w 0x1f0429f80b7083e 0x2e22495c7d10f9a 0x109c495493b816e 0x1384492492b885a)))) (q (q (q (w 0x11cc32f8612927b 0xbe415c87b48cbf 0x119a4acc5670a7e 0x13c5058bf30b36) (w 0x25ee15482af0d1a 0x25fe15582dd1875 0x25ea324c4750c91 0x69461d497b8416)) (q (w 0x2c4bd497f92fe 0xaa4104813e92f7 0x3bc321499d8556 0xbea508c0fb01ee) (w 0x148458c45eb8bd6 0x10b420f80849473 0x16f446a4a41884e 0x104c04248d581f2))) (q (q (w 0x24ee49d86e89497 0x5240a680c9051d 0x10242cc893b16f2 0x24ee62f87c28b33) (w 0x2672538c48d08c9 0x2eec3df4a8385be 0x1d52542c7cb0f86 0x2c8c42c8877056a)) (q (w 0x2a262e7861704d6 0x1b8255fc2b1157d 0x191422c4aff8242 0x191643e865513e2) (w 0x192258bc97b11a5 0x19263e187cd1296 0x29241d9836d0755 0x1b343e083c90f7e))))) (q (q (q (q (w 0x192438987cb0242 0x1f343e187c1085a 0x1fe40928bf68757 0x69c4f8842d16fa) (w 0x19260578130834f 0x1c9c21686bd0e31 0x2c8e23a87230e36 0x19343fd894b06c5)) (q (w 0x202c411842d10fa 0x69e58b81a71646 0x11c203c4070231 0xaac154822d0aba) (w 0x324423682df0b46 0x4842e7865d13e2 0x2c5c0d3811f16fa 0x2cb619988048abb))) (q (q (w 0x1b5c1358b690ee9 0x48408f855d0df6 0x2c5c2ac83ab034e 0xc8c1fc8baa834f) (w 0x22140d343ab87d2 0x1f044338712834f 0x4e409d852c8abb 0xf3c1c481fc90cf)) (q (w 0xb1c0c08a1d0a52 0x1adc64e8525177a 0x173c35686b9120e 0x60640a880d0fae) (w 0xf3e21d892b0de1 0x602018c03100ed 0x10dc40888130972 0x27c4435842d0866)))) (q (q (q (w 0x2f6c44d492b9312 0x10b440a4b17864a 0x2d44c4892b13e2 0x8d42ae8b170412) (w 0x24242cc455d8522 0x1f441e786aa9213 0xd0c2a181fc9257 0x104403c8add0a5a)) (q (w 0x210c45484b90792 0x11c462d8819109a 0x1aac3688c3708de 0x21f432689f1077a) (w 0x7f635c890710c2 0x11cc25c818110d5 0x149440888151026 0x7f42168433086e))) (q (q (w 0x241c2ac82351256 0xf241ad41818d72 0x1fbc0f5862b03fb 0x2d400987d90fd6) (w 0xa442ae81811506 0x1ae448385591212 0x21d43e54181834e 0x26aa1adc7c90f9a)) (q (w 0x6060d381810416 0xf042b582691279 0x1ae4430853f13de 0x1d322aec5cf0c2e) (w 0x6060c081a7129a 0x2ac420a8b2d107d 0x2c620d3cb190136 0xeac58346d18186))))))) (q (q (q (q (q (q (w 0x4e451087348757 0x7c5004909826e 0x104c1a184551212 0x1c1a22ac085082a) (w 0x252c22a492b823e 0x1ae44308c3708e2 0x21f432689f1077a 0x156401c8085085a)) (q (w 0x1acc132889e88ab 0x221422a493d938a 0x222458344558302 0x69a541c0bd1403) (w 0x21f43268085129a 0x22b20d3c5590302 0x69e22a81a70812 0x30c2118b831481))) (q (q (w 0x69c213842d010a 0x14ea0d3c1810ab2 0x1cdc456c20d1112 0x4cc5444b078d1a) (w 0x2e41ae839d0e76 0xd7643e864d0136 0x12bc238846f023a 0x22b431585cf0cba)) (q (w 0x11540d38b070d1a 0x1662544c5590302 0x115454488ad915a 0x2a262ac81a70d1a) (w 0x2a2421688ad0109 0x604346855908aa 0x189c49e41a7834e 0x1fec1f582b118a6)))) (q (q (q (w 0x13dc27e866f0b4a 0x11b41c3819f0972 0x27c443688210cf6 0x1f6c2ae88270d6e) (w 0x207c40e874b1036 0x6421688230f56 0x11562ac87c3010a 0x97a337c181034e)) (q (w 0x2a3c1e08a1b086e 0x173c30b82b90aba 0x19bc54186d0927b 0x189461a466f8302) (w 0xf040ed889f124a 0x21b44f88a8f08f2 0x19342e78617085a 0xbd4269462590fa))) (q (q (w 0x13f4636856b16e6 0xac42d185a50a7a 0x19ec2e786a3085a 0x7fa269c19f0d6e) (w 0xa74132826903ae 0x134c4e286b30ba6 0x18944138821033e 0x16b44f885cd08da)) (q (w 0x1eac3a5881b0fb6 0x136a0ffc42d0a42 0x1f6c3aa8c590686 0x7fc00c49c58e96) (w 0x207c3e18235010a 0x8640e689c483ff 0x11e417c81d703b6 0x206c15c8a8f0782))))) (q (q (q (q (w 0x1ae433685cf0c2e 0x21b41c385ad0b9a 0x185c55e49c593e2 0xbd43054a838b9e) (w 0x93c0f5815d0ba6 0x2dc129819f11f6 0x2a0c13586fb11f7 0x11b44e288271042)) (q (w 0x15643e1823513e2 0x164a4e2c81f0a42 0xbe444f8567161a 0x185c15c8a8f0782) (w 0x2a2621b85cf0d5a 0x2da458d81210dad 0x20842e988fb0562 0x1f0c4e181eb0d42))) (q (q (w 0x2a2441383d90ab2 0x271459b80c31482 0x206c3ed87c30032 0x15640ff87ab0e96) (w 0x19bc44281fe91f7 0x6062ac8181034e 0x2674027800b0b91 0xbfa0d3c98b12c2)) (q (w 0x27c456e871308da 0x1f243e584b9142e 0x14fc0c085590f9a 0x1f2a17fc5590f9a) (w 0xefc3e4866f95be 0x1f0437880b7083e 0xbfc213842d0876 0x15643e687d10a7e)))) (q (q (q (w 0x20542ae881885ff 0x104c1ce88110e8e 0x1fb43ad8a50873b 0x24924cec53f1326) (w 0x14ac1a587ed0eb6 0x241c436899d0ad6 0x75c3518c370d72 0xbe413286b303b6)) (q (w 0x10422b5c5cf0c2e 0x7ac2b588191752 0x13c15582af0562 0x22a22b5c87d0c9a) (w 0x4cc30a86310aba 0xefc4e0856b0c56 0x1a8c2328467186e 0x644f885cf08da))) (q (q (w 0x18c22b5c2ff0302 0x18ac09986150aba 0x22142b541338c52 0x164c12f86b28ad7) (w 0x20345de83c10562 0x14940d387470fae 0x1ab430b8437085a 0xbfc2b588850b9e)) (q (w 0x1c8217fc0190302 0x149625c866d120e 0x241c33d8ca90f95 0x27c435c86b708da) (w 0x1be22b5c7c90f9a 0x47404d80af0826 0x50405a47218c9a 0x1c861df8720924b)))))) (q (q (q (q (q (w 0xc636f80310e05 0x14ac09d830f0a81 0xcb41a080310a5a 0x75c0ee872107ae) (w 0xac40f586b303aa 0x13c02482ab055e 0x9a4135892512fe 0x30dc1df89c104ca)) (q (w 0x119c54988b11506 0xeb4351890708ca 0x21f435c846d070e 0x262c4f8886d0b9e) (w 0x60417f80190ad6 0x149435c40318ab2 0x1f0437887cb016e 0x9a621387c90f9a))) (q (q (w 0x18fc1e884b91025 0xbe42b382650ede 0x173c35c8617120e 0x205440682b10d66) (w 0x11440d388110e8e 0x9a44428433085a 0xc4216843b0032 0x19ba018c1810ab2)) (q (w 0x27c42368465077e 0x1f343e883cf0a7e 0x9a63e486b9120e 0x19341ce809b1631) (w 0x173c3518c3710fa 0x2c44283bf0032 0x1564018818104d2 0x24a409c855c85ff)))) (q (q (q (w 0x2dc453d8848873b 0xf0412f439d873a 0x1d4c3d88843149e 0x21343ad862484bf) (w 0xd0c12f839d0f6a 0x27c404284110612 0x21f4326861710da 0x1a8c61b86b9120e)) (q (w 0x4cc454439d8b9e 0xd9c17f839d07be 0x11b42328467077e 0x9a400c845113e2) (w 0x4ce0c085590062 0x1ec43da8b210f65 0xbfe4ac85930572 0x2b74211856510bd))) (q (q (w 0x212438384b9016e 0x11b417f8843109a 0x109c2358467077e 0x19b42e786ad0c2e) (w 0x1eca1cec6b9120e 0xc3c26084b9127a 0xf3e49485270272 0x20c43f6875b1511)) (q (w 0x130412f45258f6a 0x149429383cf061e 0x185c21b895905fe 0x1ae448385cf0d5a) (w 0x2dc44be884885ff 0x320a1e7c843109a 0x11b405b8a1b0572 0xbfc1df84651482))))) (q (q (q (q (w 0xe741b383cf0a4a 0x21421d86b70cf6 0x640998559085a 0x15640c0803104d2) (w 0x1c0c65487008267 0x2dc52542698dfe 0x222458c40b78136 0xe761168a9685ff)) (q (w 0x9ac13480b705fd 0x11b42328a83077e 0x19340c0856b13e2 0x19ec35c890710fa) (w 0x156401881330d6e 0x109c3d486d0816f 0x156405b842d010a 0x362018c1810062))) (q (q (w 0x292205bc35506b2 0xc24042833304be 0x1d0c31287a68267 0x4cc1848ba90f7e) (w 0x193461b84110686 0x27c443686170d46 0x10b422885cf10fa 0x1efa099c019010a)) (q (w 0x252c209425f9492 0xf74469813284d3 0x14842ac8465077e 0x107a099c1810062) (w 0x2141ee82ff8186 0xf3e4f88427085a 0x11b40c0803111a6 0x25ea099c5590266)))) (q (q (q (w 0x82c4e680b517be 0x19341348084886f 0x156421b83dd10fa 0x2142168465077e) (w 0x4cc21b846507ba 0x9a62ac81810062 0x10dc134846d079d 0x15640c080310266)) (q (w 0x1f4424087128063 0x60607e88d48267 0x21c2134c42d010a 0xc42ac80fb0b32) (w 0x226a1e7c03101ee 0x156407d84378b32 0x3dc1e7842d0062 0xf3e01880ff0062))) (q (q (w 0x11561e78b2308a9 0x1154292c0c30755 0x1af43a2445593e2 0x1d34318862b086e) (w 0xc42ac845501da 0x10b42928084886f 0x10de2ac83cf086e 0x21c04687e31449)) (q (w 0x14965f686d688ab 0x10de0188455086d 0x7ac1298b850491 0xd7435882f91156) (w 0x11fc15b846d0c2e 0x190c4f885cf08f6 0x3c439b873b0c56 0x2bc2124c0db01fa)))))))) (q (q (q (q (q (q (q (w 0x1cec315819f09a6 0xc21aec6650e6e 0xf3c2ac84370492 0x92621b803101f2) (w 0x1f320c0c4090301 0x1f2c3e487a11272 0x9240c0803088ab 0xc42ac8269086e)) (q (w 0x1662124c437079e 0x281c04783e501f6 0xc42ac820b13da 0x2622134c68d0492) (w 0x1c921e7c8a901da 0x7ac0768b3f0d22 0xf3c1ae8bf307cb 0x11b406d86ab0d1a))) (q (q (w 0x640ff89f108ea 0x31b20ffc085085a 0x23c29b853d10f2 0x1a340ff808d010e) (w 0x9240188559010a 0xf944e1408784d2 0x36c2ac80c3115a 0x191423a80190d1a)) (q (w 0x21c01880db0186 0x21e134824911f6 0xc20ffc08d175d 0x1892134c08701fe) (w 0x1cdc39d86290c2a 0x36c07e89091152 0x2c4c5da43cf88a2 0x104c04d89c30d42)))) (q (q (q (w 0x1340798463077e 0x27c4459846d06ba 0x19ac21680db0d72 0xc42908087079e) (w 0x21434682490ab2 0x6042ac82690032 0x924346808703fe 0x12e45df40318062)) (q (w 0x1f2c043c7bf009b 0x1e02079c7cd0f86 0x9a601882498592 0x1ca45be847516c5) (w 0x9a40908125110a 0xc441285590f9e 0xd7644281a684d3 0x26c40b82150829))) (q (q (w 0x49408e888516fa 0x1acc32681dd0dc2 0x1f3c1ae82b110fa 0x16ea10ac7810ab2) (w 0x104c3b78339079a 0x205c62b8859082a 0x1ca43828b7d0136 0x484092811d110a)) (q (w 0x21f430b864d0492 0x212c10a87b70b9e 0x9a441a87f10ebe 0x15643e7865b0072) (w 0x85601888410f02 0x1b6219cc0310591 0x2854403435d8186 0x49408e8b7d0136))))) (q (q (q (q (w 0x8541ae88170672 0x9a442088370f02 0x59a10ac94d0062 0x29345da416783e2) (w 0xce60028ac684d3 0x14ea1aec0bf0239 0x2d2106c20d07c2 0x40c2e443cf8412)) (q (w 0xddc23141038016 0xc54188841a86ef 0xc9c1ca88fe87cb 0x944057828e872b) (w 0x52409e814116f2 0xd5c19f4437829a 0xd5e1ef8966867f 0x521bbc37706dd))) (q (q (w 0x11403040158126 0x1860b28886808b 0xdba049c1ef110d 0x10c437b43df87f2) (w 0x2ee05d88f089a7 0x15fc4f389bd0a65 0x157635785a88a83 0xc5c18a80131605)) (q (w 0x159e49787868acb 0x212440484a5104d 0x9d613a88268ad7 0xfd22d4c3bf0e81) (w 0x1d043e586dd0766 0x172609086ca87eb 0x172a30ac0530e7d 0xdb402980e30586)))) (q (q (q (w 0x5ac0ee81448c4b 0x47c09086f70da6 0x14c15c87d30ffa 0xc841918492828b) (w 0x148423681448c53 0x14c00c87fb092e 0x1d0436e41458f7e 0xefc60f83f503ba)) (q (w 0x125c2368121145a 0x640a289df0c52 0x48436643f580a6 0x125c322c06b0c87) (w 0x5141fa80530032 0x28b20a2c4970246 0x11b442488090b52 0x5144ef88270c52))) (q (q (w 0x15120a2c4970246 0xfcc1d783b10446 0x1aac435861f1182 0x14c2d686b7093a) (w 0xfd62758a3087e7 0x8422d4c1151109 0x14c4299827f07c2 0x21aa337ca550afe)) (q (w 0x19643a0469180a6 0x1a860298b8e8cb3 0x11b40a286af884e 0x1c8612d82188da3) (w 0x1f4239fc127089d 0x1b44213846d16c6 0x125c0918053028a 0x9ac0cf8930828b)))))) (q (q (q (q (q (w 0x1c6437b8803056e 0x1b463df88071866 0x14c3a087510e49 0x107c0618b028ea3) (w 0x194c3a847a98176 0x16823a8c0530d6e 0x24d23f1c51f135a 0xa741df860f0caa)) (q (w 0x1b4415b819f153a 0x1efc61987191006 0x108a307c8e10ff6 0x221406181051882) (w 0xadc12e82f8820b 0x20943e1871d0f22 0x4145f886170ea2 0x1ea424a83bf0642))) (q (q (w 0x11b4307868d156e 0xa4400c80bb11c2 0x283c380460f80a6 0x21f43a08663108e) (w 0x32045b146d180a6 0x14c23687bf023e 0x1b4623686d0906f 0x14c3e18b3716c5)) (q (w 0x47c470846d0da2 0x1ea4368c3bf106e 0xa440a2860f0d1a 0x1fec49a87188c1f) (w 0x2c0c044853a8f53 0xc843bb4837883e 0x3160628ac08eef 0x1a34082888d0a65)))) (q (q (q (w 0x1ddc2f2854b0176 0x217e0a2860f0522 0x2e2c29983e10d89 0x217c5508b350d1a) (w 0x15ec57585e50522 0x183e0a2860f0a96 0x2c6c17081050421 0x14c41f08533156e)) (q (w 0x51430782910d1a 0x48c30741058eee 0x1bea082c10505c3 0x20943c8891f024e) (w 0x1a8c32a87a90ea2 0x1b1602985cf10fa 0x147a3a8c5b5100d 0x2eda0c7cb5f031e))) (q (q (w 0x63c0f281e10b6a 0x1ddc2368b5b0d8a 0x14f43468837077e 0x154c3538597099e) (w 0xa443078145020a 0x1d84061888e8d8b 0x1a9c267860f0d8a 0x4161708145020a)) (q (w 0x4142a5868d0cdd 0x4160a282910c1e 0x41423688e11535 0x14c4f842e180a6) (w 0x19be06d88848c1f 0xffc3bb873f05c1 0xb861708123020a 0x8442bc84eb14c9))))) (q (q (q (q (w 0x14c411483e10fc6 0x2c6c148868d11b6 0xe6c1cb81450a96 0x41417083ff092a) (w 0x1cfe02984ae8d8b 0xb840a280630d89 0x1f1c33086568d8b 0xdb415882e708ae)) (q (w 0x20bc46483bf04a6 0x20743ff88f911fa 0x51423686c51542 0x14c08282e10882) (w 0xc7418f8492820b 0x4141d08564828b 0x1aca082c4090522 0x82c16542e180a6))) (q (q (w 0x2a9440442cb9416 0x209c2d987c285cf 0x1b6c0b286c88743 0x1d042138a9e8caf) (w 0x1e9c3d98bb113e2 0x1b44521466180a6 0x1ace34689e1092e 0x1bdc5bb812113ad)) (q (w 0x1b1602987bf0f1a 0xfcc21a81b70a09 0x212441687010b1e 0x30b43a088c10692) (w 0x14c35b89f110d6 0xfce4ef85630a42 0x14161df8a9b1459 0xfce02989df07e6)))) (q (q (q (w 0xfcc368c1211351 0x18a423680190d8a 0x1a344f0849306fe 0x14c3598497023e) (w 0x21921f9c4970b52 0x6dc2fa45a9873e 0x28742c9820109c6 0x261c29e82170ada)) (q (w 0x9040f5807d0a66 0x230435185c7110e 0x173c35c825d02ca 0x1dd416587910d6e) (w 0x2784290846d104a 0x1eac413874b1036 0x14c1d0881f0f86 0x10d41118c28836f))) (q (q (w 0x1bec5bb8b630872 0x1f0c3a5881b0fb6 0x230430b811f00a6 0x80602986b70b9e) (w 0x15d415381b90a3d 0xfd463f837505b6 0x82c4f68a0b0b52 0xe6c3ba82010f22)) (q (w 0x2b8c249837f072e 0x209c3d583a1036e 0x11b434689e107e6 0x125c0918497020a) (w 0x8062d88808836f 0x1d9a156c1950559 0x4b414642cb81de 0xe8612e898486eb))))))) (q (q (q (q (q (q (w 0xfce1fd83ff1459 0x124e23688a50cc1 0x152c3d9868d0cb1 0x6dc23688a50926) (w 0x124e08287a70f56 0x14c0828c990031 0x2da436d44978926 0x14c35c44e380a6)) (q (w 0x199435388cc8b53 0x108c1df833d0e82 0x7ac04d85330a76 0x16a42e388870482) (w 0x1a3423684e302ca 0x2ee5a6899b0176 0x14ec302809b1139 0x1d041df85ad134a))) (q (q (w 0x1a5a271c05308da 0x61c1d045f580a6 0x2fa434b86b903aa 0x1efc403878d1002) (w 0x1d02314c05311c2 0x188a282c0530a0a 0x1bc036807d0866 0x221c12084e1095e)) (q (w 0x18742fd83a10cc6 0x59417e86170c36 0x27aa257c05304ba 0x2d7c36e81918322) (w 0x12bc0ea81dd0a3e 0xe6c1cb837f08da 0x14c41687570032 0x141441e87cb108e)))) (q (q (q (w 0x1b5a30dc8e108da 0x77428f8b5f0322 0x1f0c40f84af03aa 0x186c40d874b104a) (w 0x643148c2d06fe 0x12541cb839b0eee 0x11b40db868d156e 0x1e620c8c05311c2)) (q (w 0x18a40c887910a0a 0x11b43bb88e10032 0x2adc24a839b072e 0x64602981b70d1a) (w 0x185c3028c4305f1 0x173c2d681db03ae 0x201c6268be90d2e 0x12be02987fd0e86))) (q (q (w 0x18144aa84f10db5 0x321405d86670c3e 0x47c154812103d6 0x238416f846d01de) (w 0x14c12e8019036e 0x6dc16f88c91542 0x165c60c851e8177 0x1b84298853b1716)) (q (w 0x1ac1df83ad084e 0x211c3a0886b13e2 0x6425780bb104a 0x41c2c3810508da) (w 0x64416f88c911c2 0x125c0db868d1392 0xe2c4d2401980a6 0x1e643a083bf13e2))))) (q (q (q (q (w 0x11b400c87910f1a 0xb7c46488e10922 0x14c0db8191092e 0x138c08f892e8033) (w 0x1efc3e3868d0f96 0x1e1c3e188e10922 0x660db81910032 0x29b205dcbf10cb9)) (q (w 0xe6c0c781e503c2 0xfcc4e48495072e 0x6dc16a88c90d1a 0x1ddc24b8019031f) (w 0x12be02989f28323 0x6600c81230321 0x2c742a0839f0239 0x152c34683f30a62))) (q (q (w 0x6dc00c84970eee 0x236c0738b1a8323 0x152c24b868d07e6 0x39e3bb81b70032) (w 0x39a271cbcb1945 0x2bac2f289e70502 0x642a58191088a 0x6dc00c8063036e)) (q (w 0x15040688b3481cf 0x256c2bd84bb0d1a 0x12442a582df1192 0x34616f88c91542) (w 0x9fc0df811502d1 0x2a8425d89e501a2 0x123c16f83451192 0x642a580e70922)))) (q (q (q (w 0x129200cc1b7092e 0x16dc28240d18cde 0x11b43d087a70f6e 0x4143d987ab0eee) (w 0x14c062803081cf 0x64422182868323 0x2a843db87a10b6e 0x41423687af01ce)) (q (w 0x26c2073c019036e 0x16640d48ab9163e 0x1a9c5768bd50096 0x39c346820d1416) (w 0x16d42ac404b8032 0x6402580530f6e 0x1ddc0c740e7820a 0xaa408a804b01ce))) (q (q (w 0x39c16a80190416 0x932025c1b70096 0x1a344a340e7873e 0x4540318492822b) (w 0x660db80190096 0x21fc434809b18ed 0x1ef44ae85b700a6 0x4c4f687330622)) (q (w 0x14ec0f58009001e 0xc5c18a85310a7a 0x4b4227404b8fe6 0xc7c18d83e5092a) (w 0x14c42a5804b063a 0xc5c18a87a5028a 0x201a00cc1050032 0x14c352404b9326)))))) (q (q (q (q (q (w 0x4b60298410822b 0x116a0a2c0530965 0x14c22c418f80a6 0x6de02984568323) (w 0x10520dfc0530961 0x14c20b420d80a6 0xa1e02984128503 0x2172188c05308b9)) (q (w 0x14c467431b80a6 0xd1602989ee863b 0x21a21cfc05310fd 0x14c35b441180a6) (w 0x1056029887c8827 0x282220bc0530d75 0x14c510444380a6 0x5de0298176889f))) (q (q (w 0x5aa11dc0530475 0x14c436416b80a6 0x116602984f088af 0x298a22dc0531305) (w 0x14c43a445d80a6 0x125e0298adc8927 0x27ea258c05316ed 0x14c50e44b380a6)) (q (w 0x13c60298a1a8977 0x172a282c0530d61 0x14c1de459980a6 0x13ce02984f2877b) (w 0x300a2d6c0530ba5 0x14c53d45cb80a6 0x174e029860a8b9f 0x2bc20d9c0530365)))) (q (q (q (w 0x14c642460b80a6 0x18760298c568c37 0x42314c0531801 0x14c1b1401180a6) (w 0x1966029895286c7 0x21da171c05305c5 0x14c50b466180a6 0x156602985588ccf)) (q (w 0x2da2018c0530061 0x14c1ad466f80a6 0x1a5e0298a8486b7 0x2a0a32fc0530cbd) (w 0x14c45046a580a6 0x14e02982148d63 0x1bac10ac4eb13a9 0x18c0a884eb050a))) (q (q (w 0x9b618b826c850b 0x28ec2a58509065a 0x193410646b39162 0x1ae634685308d6f) (w 0x1aca073c0e70a6d 0x15c229bc54b1132 0x1f2c38987a10586 0x38c2cc46b38fa2)) (q (w 0x10d421c862c8b33 0x1b16118828a8d77 0x1c341378b870afd 0x15fc27483ca8dd7) (w 0x6b430043cb8b06 0xebc23881be8e1b 0x1d860028a008e97 0x113a3d4c1d70431))))) (q (q (q (q (w 0x16dc35247c7833e 0x18b41a58ab48fc7 0x76c13285c50d3e 0x1a94351838703ae) (w 0x2fc422b860f05c2 0x1fb441885b90b0e 0xac41f584270eb6 0x1a9620083ff0b46)) (q (w 0x136c22981cd09f1 0xd0c1a5812d02ee 0x1dbc44f863f0c4e 0xe1c17c8263107e) (w 0x185c439867f0c9a 0x105422b860f05c2 0x20543818bf1082e 0x1a94425895b088e))) (q (q (w 0x168c27e82b10b72 0x1fbc41988450b3e 0x109c3ad87ed1062 0xffc20083eb064e) (w 0x111e23981b68803 0x1f0a229cab91185 0x14fc3e846a59562 0x3dc229824e8a7f)) (q (w 0xf2425744538182 0x217e1e4831090bb 0x26ba02ec4b900b9 0x5c43c348658b72) (w 0x1eec3e487cb0f9a 0x21920b8c5b90f8a 0x21a60ac815302ae 0x2192435c5b90f79)))) (q (q (q (w 0x277c5b085a105ba 0x1f22438c4eb10db 0x166438948758b72 0x16e43e545998b72) (w 0x21e65398ada90ef 0x115243ec4e90bf1 0x16e43c344558b72 0x223e2dc87cc90ff)) (q (w 0x5c413c826f10c9 0x20842b881c49133 0x15c632a84a4838b 0x1efc07980e30d02) (w 0x41424885b90e26 0x21a447089df12b6 0x67c23688a710d6 0x16e43df40f390ee))) (q (q (w 0x22762dc87c4820b 0x4d418683cd14f9 0x4b40bc806d003a 0x17cc459866d03a6) (w 0x67c22a86830cfa 0xa4444e88e10ac6 0xccc43b888f0972 0x32920bcc10510ea)) (q (w 0x229c325888f0a96 0x414470842713be 0x13c08144559862 0x2aba325c1a90207) (w 0x2232450c54b0b2e 0x89c048886504f2 0x23844ef88db0a62 0x22ae13c8864911b))))))))) (q (q (q (q (q (q (q (q (w 0x15f4129888d1131 0x2b5434688e10ac6 0x40c4494899914a 0x29cc4558ada8207) (w 0x142c557859d0206 0x40e4ef88e11142 0x193c302845910fd 0x282c0f583bf025a)) (q (w 0x94c08188db0a62 0x142c450857d1132 0x1a34470842713be 0x41443a8c310666) (w 0x23840c4886c8207 0x53c32589608313 0x21940dc896088b3 0x152c557859b08b2))) (q (q (w 0x23844ef8b610312 0x70444c41b98206 0x5e42a58b5308b3 0x147c0ea81b9114a) (w 0x110461884550206 0xc84191834106be 0x1a34470842713be 0x40e56a887710ea)) (q (w 0x167c52685131131 0x21ac43489df1172 0x256c0798a8c82f3 0x23844ef817908aa) (w 0x21d4346886b10d2 0x3ce4528ad510ee 0x147c0f5875d10fd 0x223c284810f012a)))) (q (q (q (w 0x152c2b98577065a 0x2294079853d0aaa 0x21ac43488e113be 0x40c56a887710ea) (w 0x1bc1988622812b 0x19b40e984dd0342 0x1a0c33e83c50be6 0x12e41b684f51302)) (q (w 0x27d407f89aa81e7 0x1eec07987c31172 0x2274082886b10d2 0xdfc56a887710ea) (w 0x7e42dc81d513be 0x2b5443a81650272 0x19fc1ea84dc81e7 0x3cc294869510e6))) (q (q (w 0x4143ae887f02ca 0x21dc43a84b915aa 0x22e44a885a481e7 0x13d41b3836d114e) (w 0x7ac29486950cfe 0x142425c851f01e6 0x15cc2bb832d111e 0x277c29e85550a96)) (q (w 0x414435886911c2 0x254081887710ea 0x146c28b818881e7 0x2384438851e82f3) (w 0x11541ff83de8313 0x624284895b065a 0x40c04a80f302f2 0x21ac43488e113be))))) (q (q (q (q (w 0x25643b88750d1a 0x229c0cf836d0b31 0x11b42488489114a 0x167c0c4832d0562) (w 0x147c2b9835f0b42 0x414435886911c2 0x13f44e98ad510ee 0x1682079c9df012a)) (q (w 0x146c4ef817908b2 0x5940fb81728207 0x5cc5d9887e82e7 0x75456a88a5033e) (w 0x5ce43a888f0972 0x30640bcc5b91351 0x257a0d0c8690313 0x229c1df8c310882))) (q (q (w 0x2efc2938ac906ce 0x19ec490866d09f6 0x5940e985ed0bde 0x21a40d0875d10fe) (w 0x75456a810510d6 0x12e42bb85570a7a 0x3cc081854b111e 0x23844ef809509fa)) (q (w 0x5e20d0c87710ea 0x2b54572886503ce 0x155c2a5857702e6 0x40c29e89df11c2) (w 0x21dc079809509fa 0x1d720b9c1a1032a 0x155c2bb81730312 0x25427e80f30206)))) (q (q (q (w 0x21a447089df15aa 0xa740cf8876812b 0x252079c8a50562 0x25414a89d30a2a) (w 0x5e44ef886b10d2 0x28c3c3409595aa 0x28c3ce41038de2 0x8842b341738e0a)) (q (w 0x1afc25c86388313 0xf943ec41a18792 0x137412989b88373 0x28b40b284b91722) (w 0xcbc56a87cb0f92 0x25420f809b0836 0x30c3c388e10443 0x6e42dc87c1083e))) (q (q (w 0x6e61e483bf012a 0x882198cb8b0af5 0x30c1f2887f0b72 0x1ae2110c095083e) (w 0xd7e4ef888f0a96 0x6e61df81b911c2 0x1694447896901e5 0xc9c284819f0a6e)) (q (w 0x2541b7887710ea 0x119406d846306ce 0xdba1e2c8a513be 0xf1456a43df8a12) (w 0x78c18143c59282 0xdec02780490396 0xd941dd81308397 0x2fc19c802d004a)))))) (q (q (q (q (q (w 0x11ac07c80fd0296 0xfd413d88650396 0x155c2cd825302e2 0x158c2bd858315aa) (w 0x13a446f848d0912 0x21ac43483c51172 0x9645289df012a 0x277c52e81ed0b09)) (q (w 0x5e456a41cb812a 0x238401288a682f3 0x2d0a0f6c3bf0372 0x11ac16e8961009e) (w 0x13c5a8430381fe 0xfd45a183398016 0x3fc235830310ca 0x13a446f81cb03da))) (q (q (w 0x21ac43483c51172 0x6e44708095114e 0x13a42fc89df077e 0x21ac45383c51172) (w 0xefc0dc88e110d2 0x21f20dcc09513be 0x944ef88e1012a 0x21ac43483c51172)) (q (w 0x11ac07f89df11c2 0xce41fa886483db 0x22e427488df0606 0x277c04a886b10d2) (w 0x9447083c508c2 0x21a445c84e90396 0xf14244837b10d6 0x17e40f689df11c2)))) (q (q (q (w 0x277c1e288b909d2 0x21ac43488e1012a 0x14f425c8980804b 0x21dc27e857b10ea) (w 0x238404a88df111e 0x15ea0f6c9df06ce 0x2b52181c8e1012a 0x229443a887f021e)) (q (w 0x165c4328a8107ea 0x7b4181853d0aae 0x238404a88df111e 0x277c43b850b09fa) (w 0x59a087c1b90a26 0x136427d80810086 0x21cc33f80f30532 0xc2434c86950b9a))) (q (q (w 0x2b544918527033e 0xb7425c81ad114a 0x14f443b88650562 0x2a344b585a5111e) (w 0x18f445c84ab10ea 0x238426f84e909d6 0x277c44e886b10d2 0x59e286817881e7)) (q (w 0x108c2c18aad14d5 0x70428f8353155e 0x72c04a88df0b4a 0x59c31e8323029e) (w 0x21a443588e113be 0x222444283e682f3 0x160c56a825302e2 0x238404a88df0ac6))))) (q (q (q (q (w 0x7b64d3817193be 0x59c31e832302f2 0x25446f886b10d2 0x59e45289df11c2) (w 0x237c452848503d9 0x7b647089df012a 0x155417680f102e1 0x59c0f6859f0b4a)) (q (w 0x43c07981cb114a 0x277c47081b9004a 0x270457c89aa82cf 0x2a0443283f50672) (w 0x25446f859f02f2 0x6e401280f30396 0x3fc47089df021e 0x3140a0417982ce))) (q (q (w 0x2d2415483f512fe 0x160c4e08a5b0b36 0x22e424288df0af6 0x3cc0b380ff02f2) (w 0x2544ef8025021e 0x21ac43488e10372 0x5c44d588a4804b 0xfa4062c00b0122)) (q (w 0x25446f83fb134e 0x312079c9df11c2 0x167c2aa83e9011e 0x277c470809511be) (w 0xf8a062c02501e6 0x43e2aa80f396da 0x2544ef8a3b0b3e 0x238406284e9004a)))) (q (q (q (w 0x643468c1082cf 0x13a40b383fb01e6 0x238404a89df018a 0x22342f240c5804a) (w 0x3ce470809513be 0x2154188833701c9 0x195434e84d710ae 0x19f434085490cda)) (q (w 0x223c25c84f51302 0x85c56c88a501e6 0x1a341f5855507f6 0x13ac196886510ea) (w 0x277c2c384df09d2 0x23842b1886b10d2 0x2602072c87706da 0x223c1b684b91376))) (q (q (w 0x277c470809511be 0x21dc072887501e7 0x31427e850b0a12 0x9445381b913be) (w 0x7040c38922818b 0x30c429e88650666 0x8842d2859f12d6 0x21dc25c81b913be)) (q (w 0x2384062835f10ea 0x30c429e81a081cb 0xeb40b3c2210b3e 0x21d445389df01ca) (w 0x2384062835f10ee 0x59c4ef40e5804a 0xd7c43b8875114e 0x59e01288e1018a))))))) (q (q (q (q (q (q (w 0x59c1d68ae70a3d 0x238404a80e509d6 0x14f44cb805c81cb 0x11b411084431862) (w 0x21dc1b684b901ca 0x21d445381b9012a 0x9447080c506be 0xccc1988c3080bb)) (q (w 0x14f433e866d09ae 0x3cc4c084f509be 0x13f443b836d0972 0x3141af887500ba) (w 0x23844358025114e 0x147a012c1b9012a 0x94082405d8bf2 0x2565f888f4804b))) (q (q (w 0x642062c0fb12fd 0xf2414040e58792 0x1405f8ac681e7 0x1a344f08c10820b) (w 0x142c51d89ff0032 0x237c48884e917ce 0x59e1fa87ff0faa 0xb7438c8c610f4d)) (q (w 0x1fe20b8c2b105d6 0x5e61df83c905fe 0x1684137817117cd 0x5e424b853d0afe) (w 0x22e20b8cbfb0b9a 0x5e62bd859f09d2 0x15d428f866f18a9 0x2f9c0f58a3504a6)))) (q (q (q (w 0x5e429e85570a52 0x16a448381710ff6 0x1f5440187710972 0x20141fa88010ffe) (w 0xac45fe416782ce 0x15fc129835102e3 0x5e61fa8c8717ce 0x25cc0ed81610ba5)) (q (w 0x67c5b984fb070a 0x5863b884130cf6 0x200c25c852903e2 0x1d0c2c385a9120e) (w 0x15d451a4187835a 0xa54294805d03d6 0x16a4369890703c6 0x1ffc40184b90cde))) (q (q (w 0xb743b8850b0b4a 0x152c40281870f4e 0x20040bc853d0aaa 0x1f541fa8c8717ce) (w 0x142c5ad8166830f 0x1f541fa8c8717ce 0x94c2c184e90ffe 0x59e01287bf030e)) (q (w 0x59c16e81610f4d 0x61c13188030972 0x6b440087430b0e 0x1efc0bc854b100a) (w 0xfd46438be7004a 0x14a448385a882c3 0x12e451a81eb02cf 0x58437b827b1006))))) (q (q (q (q (w 0x201429e83f51002 0x943df81790a96 0x103c21087f882c3 0x135c1cf832f0136) (w 0x15ec2bf84df04a6 0x5e61df85a90cda 0x5e20c3c3df0b3d 0x7dc294852d0a7a)) (q (w 0x1e342d489071002 0xb820bcc02502c2 0xdbc2758391139e 0xac416e8be708c6) (w 0x5e43d383df0b4a 0x14f424b83bf0aae 0x68640287bf004a 0x1dc41978be90925))) (q (q (w 0x1fe440288011556 0x15540d087fb0792 0x2014012853d092e 0xfc51f41a182c2) (w 0x13ec0e98493003e 0x2b6c3b8819517d2 0x7e40f781a10b36 0x1ff429e85570a52)) (q (w 0x241c40087430fa6 0x17c4209867b0b52 0x1efc3c68025082e 0x20140bc87a702c2) (w 0x13645f4877082f3 0x20040bc857b09be 0x940b085a90cda 0xd4416e821082f3)))) (q (q (q (w 0x14cc6078afb0122 0x17942a585410a62 0x12e40bc409182c2 0x20043468091100a) (w 0x31343df40919006 0x5e6326828082c3 0x104a0d0c60517f5 0x26fc20b41b98c5e)) (q (w 0x7b6239873e8397 0x17da108c2db05ad 0x160a110c2d105a6 0xc12140c57b0d8a) (w 0x19fc20b42d784fe 0x17945658c0c85ff 0x1be404d88ae8607 0x1c6c12d82568673))) (q (q (w 0x1e3c18d809504af 0x6860d0823c8637 0x1f42df435383d6 0xd9610d85be86bf) (w 0x16821c8c475031d 0x29fa1e2c2d91406 0x8dc60243e382fa 0xfae130841087d3)) (q (w 0xbf412bc2cd04ad 0x2e521fdc78f05f6 0x96c35d840f943e 0x120438d811f0df2) (w 0x1f5c3a3880d08fa 0x2afc2bf441b8f1e 0x30aa210c5550b46 0xbe408f871b185e)))))) (q (q (q (q (q (w 0x205c45b8b7d0942 0x75c20d88190842 0x1f5c3a3880d03b6 0x203c3ec82950ee6) (w 0x106e179842708da 0x17d440c8421102d 0x185c3c7841b0636 0x1f6414a8bf10cba)) (q (w 0x109c348846d101e 0x2df218dc3ad08ae 0x28ac0318b1504fa 0x1204097871a84fb) (w 0x1f040f4827d1032 0xec34884570636 0x3022054c0a9075a 0x16a2097c77300d6))) (q (q (w 0x204c63281e98cda 0x14441ca427d902a 0x72456d431b9226 0xdb4405831b02aa) (w 0x13f427b84f5032a 0x204c25c87f90076 0x105c33f88151022 0x4bc1fd87c08637)) (q (w 0x206418d851f03aa 0x204413e84df0ff2 0x2fc430b878f0ee6 0x1b541e28594825f) (w 0x145c0e9806b032a 0x20440b287f903aa 0x147c27e83d48637 0x1fe401d812f0636)))) (q (q (q (w 0x59440984930972 0x204413e84df102a 0x2fec2f9878f0ee6 0x1fe405484170cfe) (w 0x16d440b40a98ee6 0x942d8881900c6 0x259420840a98152 0xa0c5be85b50c1e)) (q (w 0x17dc0f2830504a6 0x18c40b803b05aa 0x309c0938902825f 0x29e456841e580c6) (w 0x154c5ee89950a6a 0xb540f2812f040e 0x72a097c03b0152 0x170445b41cb86da))) (q (q (w 0x2bcc15441e584a6 0x4bc0f280a884fb 0x1e3c1a9827c83cb 0x7940b880250076) (w 0x20444e481650bee 0x2a43c787730d1a 0x4bc3e080250076 0x14ec0ff8bd882e3)) (q (w 0xa5428f41e58552 0x75436a84df0507 0x1a8c17e89050ada 0x7ac11e85fb0c2e) (w 0x1a34408816503ca 0x15443b98817116e 0xd445a985a50a7a 0x1f640b882dd0a16))))) (q (q (q (q (w 0xec054880f0f1e 0x4be09787c1004a 0x5c63c784eb12ed 0x22dc2bf84270cb1) (w 0x79609788190b62 0x5c411082110e36 0x1974302823d04a6 0x5945f88bfb03d6)) (q (w 0x1a3440887730a66 0x20642d880a90f1e 0x1b520b8c03b025e 0x1ab42c9806b0cf2) (w 0x16c4108c7f917e2 0x14f4158812f1032 0x19620b8cad502e2 0x48c5be871b12ae))) (q (q (w 0xc141298817024e 0x137c09788190b62 0x27e430c422182e2 0x19bc5f886d50c2e) (w 0x1f0409788190b62 0x88456a82a9916e 0x12dc0f484d88443 0x17c06a811883d3)) (q (w 0xcb437c80f5090e 0xfe4537825b0e36 0x2cc42bf87c103ca 0x7ac107823d04a6) (w 0x1e3c3ec85330a62 0x17dc2748171101e 0x13ac054803b15c6 0x35617a821080bf)))) (q (q (q (w 0x35417d82cd1101 0x16c43c7825b0df2 0x1c6a06ac12f1032 0x8f44fc81eb1426) (w 0x15d459887c101aa 0x17dc302805f0a7a 0x2b8c5fd86170cba 0x1e3c0b2868d17e2)) (q (w 0x4bc40c85b10152 0x204427581710076 0x2b8a02fcad50442 0x95c33740d583d2) (w 0x78436a87c105c2 0x59406a85f70b2a 0x2a43c788110ee6 0xec09788190b62))) (q (q (w 0x17c0c581d509be 0x20440b285d281ab 0x17dc10382a7032a 0x2a43c782a903c2) (w 0xec09788190b62 0x17c0c581d502e2 0x47202fcad501aa 0x1c6c077811f0672)) (q (w 0x5942d882e1059a 0x1e3c01d812f1032 0x35623986908153 0x49437c825b0341) (w 0x77436a81650b62 0x1e3c09788190152 0x19a436a40a983d6 0x2a43e081718252)))))))) (q (q (q (q (q (q (w 0x20642d88bfa8153 0xac4509418b825e 0x47c37c825b05f2 0xec09788190b62) (w 0x160a01dc61f0f1e 0x27e412988b70d5e 0x1f0401d871b0902 0x187c02f812f1032)) (q (w 0xee05481710316 0x554346823304f9 0xec408405f840e 0x23bc34b403b8ee6) (w 0xf241b683108153 0x1e443c68799025f 0x62e1c0837282e3 0x686214842b0c59))) (q (q (w 0x7962d884810d21 0x182a0f4c0e30721 0x1052108c0e3056e 0x2642110c3330d6e) (w 0x16a4110866d084e 0x1c92119c3330972 0x13ea12bc84908ee 0x9743d042a985fe)) (q (w 0x7dc22742ff8f6e 0x1b0413086e08637 0x21140cf85d28673 0x27045a143538f6a) (w 0xe62080c00b0202 0xb7c64b43738252 0xe5612d82408723 0xf56233892d08d5)))) (q (q (q (w 0x59a1fdc9070a51 0x28345f741678972 0x106c01282328837 0x91404d862b0cca) (w 0x82c10486310b7a 0x8ce10481410faa 0x200c40081fd0ff1 0x30320fec7fb100a)) (q (w 0x17fc3094421968e 0xfe42bf444385f6 0x1b021f3c3fd07ce 0x2acc14343fd885e) (w 0x113e2d488b30c1e 0x6a2079c33301e5 0x1f020dec077037a 0x2fc11944558d4a))) (q (q (w 0x14241dc851e8467 0xd8406988910066 0x250c39240338326 0x2d1c203855e81a7) (w 0x108420181188327 0x30c16d8059089a 0x13a411980fb015e 0x82c28e84eb0ce2)) (q (w 0xd86101824511fa 0xffc232837900a1 0x8241f380fb064e 0x19c411981a50186) (w 0x80c47e851d09d6 0x1dd2028c20b048a 0x1dcc3be877b04e2 0x88436a42718efe))))) (q (q (q (q (w 0x239c14343278db6 0x15c09843798442 0x2bc1b0844d00a2 0x8cc061841b09d2) (w 0x23f428e84eb0ce2 0x14610582450406 0xd86105841b0c91 0x16616d80590325)) (q (w 0x306402b851900ed 0x19c400180af006e 0x15fc02c83610406 0x1474275867100a2) (w 0x91447e82030416 0x1f02028c23301f6 0x185c0fe837905f6 0x16a45f888b3120e))) (q (q (w 0xac44ec8941004a 0x30c04d82ab0722 0xc9a02bc42700c6 0x16a448381fd00d6) (w 0x15c15081a704e2 0xcc4bc81d503ce 0xfd4012857d084e 0x314031814f09d6)) (q (w 0x23f406180fb00a2 0x26c104820b03d6 0x3c0018247048a 0x9420a40338466) (w 0x15e1b187fa80a3 0x1b0a02cc1d50129 0x16d408a4193859a 0x1d440318200822b)))) (q (q (q (w 0x60c48a815a834f 0x153c07389108413 0x832073c26f040a 0x69c00842058146) (w 0xcc12741a795aa 0xb401589ca8467 0x8245e588c68057 0x60c10589cd0376)) (q (w 0x9341288aed045e 0x59c3e641bb8416 0x59e01287cb0f92 0x13c05a839d0425) (w 0x3fc54089c10e5e 0x55457242099282 0xc8c2aa8162848b 0x91e216873e82c7))) (q (q (w 0x1b72119c2330495 0x9c63f581dd0506 0xa0e0b682790465 0x242150c2df0a05) (w 0x1224549409180c6 0xd862d98ad285b7 0x58a0f6c5b103d9 0xf943ac41638656)) (q (w 0xc62da803086c7 0x18921bcc5b10cbd 0x2c1e743e788ee 0x100e1f28a2c879f) (w 0x2d6a1f2c3e51715 0xc8c1f944079192 0xf2e18a83ca87e7 0x199a1f1c4c307c5)))))) (q (q (q (q (w 0x16e4221441b8b62 0x9c60ea82708843 0xe82087c573021d 0x9417d43a18b6e) (w 0xc7c0b1444385e6 0xc62b1803082c7 0xfca1adc02506b5 0x2f43b0431f863e)) (q (w 0x9c64178270817b 0x2f2a087c54b021d 0xb662d182dd05b2 0x26521f9c4c309b1) (w 0xb04582444d8a7a 0x1e045a781a688b3 0x16d42ac44618252 0x574119446188c2))) (q (q (w 0x32540f28ac288c7 0x4a4371448588ae 0x69c031848780d6 0x16c400841a788c2) (w 0x183a008cad5034e 0x1bea0d3c4571266 0x6fc2178c9508e6 0x1eda230c409028a)) (q (w 0x14ea248c6ef04d6 0x28c21f0c3e1041e 0xfb41e9450392b6 0x72433845118106) (w 0x144e46d8bff1476 0x28ea17fc2ff0f09 0xd820e4cbff0392 0x11cc404451584ba)))) (q (q (w 0x14d621d86f08a33 0x23a438882cd0f71 0x14ee2a98b6e8a6f 0xf8a28cc5190ff5) (w 0xccc09643e38eaa 0x152613382fc8a83 0x153e233890b08d5 0x154607e80f90e75)) (q (w 0x21604280110075 0xa1c3cb80a30dfd 0xec459345538a82 0x4422abc73f028a) (w 0x152c4f341118692 0x1c6415b87be8ab3 0xabf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1581239),(10,657604719695413295),(12,133605495619799),(18,1572993),(20,68915671629080378624761991),(21,1094484123408851079),(24,12282019961),(25,1121499123834839191),(27,128103306305670),(29,14362787926),(30,3367548648892260790728930442054176270729756678),(34,774704908217745549),(37,1135043461780512846),(38,109412029908202684592807978),(40,3506368),(41,1116993323237687424),(43,103371200875430372879032342),(44,97315369525304),(45,76472122120488911333630093),(46,76473745614130626738913456),(47,16308986037),(48,93696215596106098189680687),(49,16980582593),(51,1139544311153205436),(56,837769589873303595),(61,950361788171845811),(66,14362820694),(67,896326621125189899971633610794),(72,139104932790350),(73,93696215650149293718151206),(74,70373106712624),(84,104581012602687376757096474),(85,12550611091),(89,100616656593031),(90,1139513522008572042),(91,7416487435122425118868),(93,2891904),(94,14429905043),(98,9335079424828693086347),(104,104580016320834680574926927),(105,111831394220984981646622748),(106,70377133531216),(114,12765664863547799822362),(115,9187573047676252905653),(121,103367400792108542871592982),(128,14698373267),(129,7084369463005371957271),(130,1089973376687325319),(135,76473745672684019098738888),(136,3166841946426044148030950735741819418986127386),(137,11806479192865622056977),(138,544999332760977464),(141,11879669898),(149,103916131229862),(150,1540279456911474758),(151,104576326629737570555781146),(153,1135012669683376192),(158,873790146729820294),(159,873792345753075846),(160,873796743799586950),(161,124804368777350),(162,193522637144144),(163,14905419600110310195234),(164,873791246241448070),(165,873793445264703622),(166,873797843311214726),(173,1026919682631098536),(175,11437526291494759424041),(176,1116998272918601785),(177,1139547609620979900),(179,1089976670725079090),(180,1139516821147566234),(181,544986136809275417),(183,11275657350),(184,104580126996799920915529754),(185,9150404799263056519191),(187,846853145309220565352855535686),(188,1932092074401251350),(192,986406528176316550),(194,109962371203209),(195,1139544860909068498),(196,1116998272919207993),(197,12175256457150223441930),(199,1558296054712582170),(200,1558296054712647706),(201,5756032738067560767504),(208,15052993573043837698114),(211,1134992877669056600),(212,11544125578),(213,1089954680828477532),(217,562998336295469085),(219,1558296054712647754),(220,576524531696025650),(221,1094477526070411414),(222,7674638262215566770312),(223,193522637176912),(226,6369216404555770883881873751531547),(227,109412029908191688335450154),(228,1139547611231649965),(229,4722852930459380867114),(236,11142099159290017587238),(239,11806492703664235683857),(242,8389263389),(244,1558295503815794717),(246,193522435842136),(254,13651680605516021219378),(255,133605830647955),(256,16912490574),(258,12617969311017995788313),(260,9335142493367834206390),(262,1540279456911376406),(264,4722776346173823598621),(265,1089971177462849682),(266,136903694753961),(268,52174511276858908223245567086349860904),(272,4722830402015615115286),(273,14020966716625669070901),(281,1121499123901980838),(285,1504253408134668358),(287,11437499272096421175318),(290,9335142475223409205418),(291,1585337445699518551),(292,16644178040),(299,1134992875118633051),(303,117660629655616),(308,76473561092630749182853276),(310,16376553667),(312,71335183601334722020909103),(313,118207634554904),(314,9298140883638609731611),(315,1558314196654440474),(318,103366643826860),(320,75264192533143952200892568),(321,1121499123834757255),(322,136905439584425),(323,1540279456911474710),(330,1026937277300359313),(331,9003105606939157643476),(335,1139516821147631786),(336,1139531114798792861),(340,576519582752784426),(342,846779546229489707),(350,11585118260682304167978),(356,136349106503727),(357,118210050629767),(359,2515266397298923014271456770277404),(363,1121502422705283248),(364,9335151504415446753448),(365,1139547061408719053),(368,70373106745392),(369,106394770402113081545195648),(371,1134992873239355453),(372,109411771653779054783848495),(375,963872585039945786),(383,9150449853955188408377),(385,42041886290877463574036334810712522936),(392,1558295504352788506),(396,14794739153262386675778),(397,4722884429266077171738),(398,414379548592275504),(399,14832820437),(402,8043483057952845250653),(403,64682844588185025314471952),(408,9187577545778121031874),(410,1540279456911450119),(412,9150269686871960772624),(413,247614002861602096447494873094),(415,15637995654),(418,563016481593032760),(424,139104597016749),(425,73146874852003912710742054),(427,990912328974688403),(429,1089976667638071334),(430,12282183815),(431,2312442300355490579888528234397719),(432,1441220604597854264),(433,972895730300936330),(434,2312442301262406305528384630046738),(436,2028466290842674116885172300431366),(439,120960977617100),(441,133053859905583),(442,74960522092585459421347997),(443,120960977617035),(444,563013731203350588),(445,13691871370),(446,1117012018358452376),(453,1116992773280178230),(456,139100771664029),(457,120410617782426),(458,11437274089914821189654),(460,133050571571247),(462,139102986346675),(463,576491542320398358),(464,1042418959786412277015595376678),(465,108202698242201285848326219),(469,8929206034601757261958),(478,8120893520),(480,1441220608355999797),(482,1139540460647653546),(485,9187505488183814619320),(487,1139513522344116371),(488,916177787583101432530488442964),(489,282280555275775397087943393298),(490,9298145413631751454874),(495,1139541012618371282),(496,1094498968694907027),(497,20106703297252134850209573165670432802),(498,128107601912018),(499,37782879876059936313393181),(500,7302553858654304744000000899833896),(501,4722911482202137485337),(504,921139219441970303187357696050),(505,1612345298226266150),(506,136903694672041),(509,1896079222515712050),(510,684626314170916880),(512,76473487292155195501846575),(513,118761685926088),(515,9335115465721481019580),(517,59822521210096064536819649945113616456),(519,1012731670813146649329471389730),(520,576527280542253112),(521,3408000),(522,3506304),(523,3473536),(525,8389328925),(528,4612208486016304513072),(539,74960559017599351705911430),(543,8412692696941886718105),(545,175926223011888),(547,1558314196654506058),(549,136354006221005),(550,1139531664957333621),(551,8080367529002049134614),(553,7932942225992777425031),(554,846816881224440323224990384150),(555,8590655568),(556,114852675792886373519155245),(557,562985691509047338),(558,4722780864068108902429),(560,106394770266968807229284432),(561,1121499123901980711),(577,2515266406971510306941989988876316),(578,9298122869241979863120),(579,1135013217291591727),(584,9150422813657874776121),(585,4722884455657577693222),(587,576524531696156754),(588,1094495120471548054),(590,68727262109756),(591,106394770402078996147732567),(592,193522167308361),(593,981870487519322139),(594,12765628834750780792858),(595,316947410622438421332469669935),(597,76473745663674071132037320),(598,125903745703983),(599,576511335945879578),(600,35737819283481),(601,576496490391142429),(602,1139547611231699154),(605,576529479565672540),(606,136904835391622),(616,1117010367815032890),(617,684613669787197518),(625,76473745663674068514472104),(626,1630361895557636173),(627,1621361843598065704),(630,626472924476808980763803721880),(631,136355079848104),(632,563016481593065532),(633,63145347830456800377835441619514777626),(639,1540278906819895321),(641,616564265674340709086543667369),(642,576493741612089370),(643,1639378441399271468),(646,127557107556497),(647,9335119967121279770802),(648,282280555386464868729455443995),(649,626472924476817994562544238760),(650,11806479223652350386231),(652,138553095594062),(654,9298280542513306992820),(657,93696068076206599713513494),(658,119856431841361),(666,864774699459747904),(667,1135009371148263485),(668,9335147000265996673211),(669,1139544311152943261),(671,9298023770806375309376),(672,12618036865563303231567),(674,297140974714950986839901093940),(675,13724936101522781667380),(676,11806492703663765921817),(679,8929210537655118545042),(680,986393881913376832),(681,103369872876489152425246799),(683,1010265462251925879489613652034),(684,1139547611231617193),(685,9335169527061367193780),(686,76473745668173272511553724),(687,864776895597092923),(688,1135043461982617780),(690,133603750527158),(693,12766281925968196763674),(696,15827788350986566361114),(704,98967590600806),(711,4237315833064303522959802078134545244209348674),(723,76473708738656327737770163),(724,3440768),(725,139102919409821),(726,4722848401019082522671),(733,14351864145614343323654),(734,100615448510550),(737,14315123789751604543522),(738,15089887040847405711394),(739,3449143),(740,102265117949968),(741,70374851739677),(742,3547451),(743,4722884455657577725994),(744,3514641),(745,576487143736950822),(746,2892057),(747,3514649),(748,3318043),(749,3514653),(750,14499591230488700059682),(751,14794739135668052885538),(752,14499591248083033849922),(753,14647165200672710262850),(754,1139547611231617208),(755,15906463915),(756,122407428963142850071593026),(757,38688024574640084908064806),(760,3481903),(761,3547439),(762,66524816007216),(763,963869287847886934),(765,3383607),(768,1089970077414260850),(770,3547447),(771,626472924550667999259517182118),(772,13355924648407215956010),(773,576493741612023834),(774,1116992771199459367),(775,8590688344),(776,14020088512500852293692),(778,2842752),(781,12987624804171660656732),(782,35738087718941),(783,3547457),(784,118761685926023),(787,14942313105852063088706),(788,4722884429816101527578),(789,80273610948710),(790,15052993570294320398402),(793,3187019),(794,1089975025887764626),(795,3383631),(797,3481935),(798,626472924218563573681246240962),(799,3187027),(801,105563652882448),(802,864777445420040239),(803,3383639),(806,3514711),(808,3383643),(809,3416411),(810,3514715),(811,819734300173066256),(813,1116972981198831736),(816,576527279736946744),(817,3514721),(818,80273610948714),(819,70377133506589),(821,1139544311555612853),(822,3449191),(823,576496490189807633),(829,3416427),(831,3481963),(838,227),(839,963870386017198219),(840,8590688336),(841,297137347420983308888509530152),(848,8389361752),(851,136355885326525),(852,11806479192865622130736),(853,8389353560),(856,4722780864069048614986),(857,777502514082242013876017578031),(858,14698127510),(861,15052993573043099418649),(862,38689869442725882091987023),(867,9664340014),(871,1117012562409136157),(872,105563652882479),(876,8966144560948835467414),(884,684627416971264024),(885,75264561468022127991382182),(901,11806492703664504242205),(902,1089970077145382957),(912,427413596380040555867525794764878065762329),(918,1121523865061097589),(919,8929066404872709161106),(921,819735405792378934),(923,837749804301860922),(925,864771402066083904),(927,193522637176920),(928,4722848418613416312911),(930,80273610948686),(932,14315123807345938333762),(933,1585337443686146125),(934,981864992377716826),(936,16644055118),(938,2454431560583041301546289728946210),(946,1135006073687965820),(947,14429667463),(948,819741449146253359),(949,68723839295536),(951,117269494144196338226946082),(955,121510666248348),(961,1639378441399312428),(980,3501372181545292233666771310758920959759302696),(995,4722848400468722704410),(1009,9335043359741414219832),(1051,73450582442805770187129014),(1053,1135043461781430389),(1064,1094495120471548102),(1065,1504246261309063238),(1068,11806492703664504217625),(1069,136349643227225),(1070,4722884447410435317786),(1071,12765664862997775466522),(1072,3449209),(1073,4464634531777360658488),(1075,203417369329699),(1079,869297544769192109),(1081,3481959),(1084,8929070911222122463402),(1085,11142297321521979711530),(1089,8965991420966902775942),(1090,14429905050),(1091,11437526296992653131814),(1092,14161469587),(1093,9298276039463032791218),(1098,38688024574646132289126426),(1099,1121523864993988761),(1101,963850593868234838),(1103,122105197422654854925770786),(1105,3416379),(1108,1134987379708313724),(1112,16980418780),(1113,3449175),(1114,1139531114798727325),(1116,9335079443522806939842),(1117,1117010367546597430),(1118,4722762847470978908182),(1119,120410617757883),(1120,3416445),(1122,1121496924475826326),(1124,16980418748),(1125,16309330098),(1128,14698373270),(1131,102814740168794),(1132,14430003350),(1133,1139547611231699122),(1134,4722762843622621134918),(1135,1139547611231748312),(1137,136351656714294),(1138,981847947531182163),(1141,837755299443515453),(1142,8929061886975671803965),(1145,1134992875118403645),(1147,16644055142),(1150,16711983288),(1152,873799495061913738),(1154,11806492703664302841873),(1155,3449203),(1158,4612208486566060294173),(1159,1094502817254269129),(1163,59485386955573298366970991795922845730),(1164,2028404386284037923462673126735878),(1165,102264245534767),(1166,2170465435547780508135207559380998),(1168,3416435),(1170,76471716269583697118838918),(1171,1116998267818156087),(1173,138549002207256),(1175,1116998270905163831),(1178,1558295504352665629),(1179,136351925076011),(1181,981890282352779328),(1183,981847947598389338),(1186,11437445227251558113302),(1187,9335174031210079281335),(1188,14429667475),(1189,1261591),(1191,13208332681418425950255),(1194,11806461178466844139537),(1197,9187505488733838868674),(1199,76472970792326687528386754),(1200,120409141239978),(1201,1117027414004408500),(1202,139100838338653),(1206,11585073225236054728730),(1207,1135026965750415424),(1208,1094495120404390089),(1209,37480722140563735033741346),(1210,1639378441399263276),(1219,9298276039463032750258),(1220,138553096110173),(1222,120409074057386),(1223,136901546647641),(1226,1139544860908855483),(1228,981863889644429391),(1231,1094495120404332698),(1232,7084252354570109820987),(1233,118211594215559),(1234,8412710711340798935190),(1236,105562780467247),(1237,102816283836554),(1239,864790096045736000),(1241,7084387452663326171179),(1242,1121529913046376658),(1243,105560834596928),(1249,100617260548230),(1251,9298280542513307254996),(1253,1094477526070509718),(1256,139104060407869),(1261,118211594363033),(1262,864793943195304000),(1264,133605831188693),(1265,1094498968963555482),(1268,118211594494102),(1270,1094498968359362743),(1275,68725584314442),(1276,1441220604597829661),(1278,120409141239986),(1282,76169411027718040785748122),(1285,1099011914909311159),(1288,102814740168732),(1292,1062977069368320145),(1295,123617277192009961460531234),(1297,74960116241692341310070841),(1299,1121530462130856089),(1300,11437247068317056942099),(1301,1139516821147680944),(1303,109413756493959),(1305,626472924476817990714052501698),(1306,101167352135848),(1307,1121529913046130869),(1308,6863013036624933077107),(1310,1121529913046393045),(1313,9298276039463033012434),(1314,873798944500670602),(1315,1121530461929537689),(1318,139104597278893),(1319,1441220604597854256),(1321,1630362445917011979),(1323,8929210537651897254026),(1324,9298276039463033053394),(1327,9335043405927614472370),(1328,981886983818403975),(1331,100615380738099),(1332,1139540462862344379),(1335,981904030141407378),(1336,1139531116342124698),(1338,4036603678768488501333539082732380446903304226),(1339,79171682967631),(1344,120960977551547),(1347,13355924648406880313355),(1349,940909693458729988909940834361),(1350,139104597278925),(1352,1139547061408465069),(1353,1139547061408727245),(1354,103366642786331),(1356,972895730301067417),(1358,118761685926041),(1360,9335079443521531822237),(1361,1139544311555596466),(1363,1089990971155439762),(1364,9335169527061367455961),(1367,8929215044004330766540),(1368,12618090910408166268950),(1369,120406858768467),(1371,1139544311555875029),(1373,129757941997617),(1377,963856092365529116),(1378,136905572950073),(1379,8929061901822569136274),(1380,108202661326189092844003375),(1381,9187505488733100589209),(1382,1135044011537137865),(1383,1139547609419415733),(1386,46),(1387,1139547610493149365),(1388,1139547609687875765),(1389,8929070911221921120426),(1392,1612416766616059942),(1393,1121529913046163637),(1396,100065222246447),(1397,16711983320),(1399,626472924513747514806054297794),(1402,94905289007702009469853725),(1403,76472970792326687394119834),(1404,1103514961828012178),(1406,6899906535768877908119),(1407,136349978918928),(1408,873796744336457862),(1409,8966135548799832473746),(1412,1094498968963571890),(1413,1094498968963571893),(1414,14942425704639981224002),(1415,73450582456316567458594962),(1416,995415378779332754),(1418,139104462839981),(1421,9335151499467107565724),(1426,15369437304),(1427,15053106169082238533698),(1428,1116971878398484496),(1429,11437499272096421175334),(1431,29922832695026112912244742),(1433,1116978479696125980),(1435,1117012564556595289),(1436,9150553451042148909206),(1437,6863017558368784269427),(1438,75264598406562216347639958),(1439,981886983817895994),(1440,1094492917018550406),(1441,120410617364618),(1442,968374534997622918),(1445,118210050842763),(1449,1139547611231781052),(1450,819718361281486902),(1451,1139513522210095274),(1452,1139513522008596634),(1454,7302553858654304753029742290657352),(1455,9150648024434629542056),(1458,6174736449),(1464,1135009369000632363),(1465,13355929156955920621615),(1466,134156727574675),(1469,125906430140503),(1470,136353804386393),(1471,117657945448526),(1478,1089954680358510679),(1481,282280555275775397087943393307),(1482,175926223011896),(1484,13208386729564038815782),(1485,138548129792081),(1486,85771571306524),(1488,13208337187767973437478),(1489,4362567736),(1490,9039994569494434865302),(1491,8929061902373466046632),(1492,138546787311687),(1494,10537320595),(1503,13355924648408021327914),(1504,9150688575523980214422),(1505,139102986281117),(1506,13651113095330339184727),(1510,8412557571359201657000),(1511,1099011914909573335),(1512,1094495120471548039),(1513,990912328102273181),(1515,76473708765672976156090523),(1519,1094495120404078731),(1523,98967590600782),(1524,100060793004071),(1525,1914089222441812010),(1526,119852807888913),(1528,3383424),(1529,8966135553199758000274),(1533,3539072),(1534,70373106745400),(1535,1139547611231649980),(1538,108816532174561988472799270),(1542,9187577548526832779416),(1543,1139547609419391129),(1544,76473745663672971553325268),(1545,139102986543292),(1546,76472970760795992041685149),(1547,1121496924475826199),(1548,1026919683100909713),(1549,15369650290),(1552,139102986395821),(1553,9150404794861318774800),(1554,792356585258722914493996171311),(1555,139101174431917),(1557,15052993575241854238749),(1559,1012665177679282903948303024157),(1563,1693423836756484184),(1566,1103507265045233832),(1567,8707655931444491026493),(1570,108202698242195238399959087),(1571,13208332681419566997542),(1572,1134986279256711215),(1573,138548129792047),(1575,702640712008982556),(1582,9003105606937009922230),(1585,1026919682966642856),(1586,108203104088588605979025455),(1589,106111194562666),(1591,968389380955103382),(1592,1116994970222714923),(1593,648550785088839696),(1594,777502516148421481818412220463),(1598,76473745533047689356681368),(1599,981883686357368922),(1600,136349643120718),(1601,1116994972370542650),(1603,1139547609419407541),(1605,1135043455740772441),(1606,1135043456009175133),(1607,138548934844494),(1613,8929075414271926919334),(1615,13356040359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577036 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a22b3c19f1005 0x182a054c0250c2a 0x96c3e1456d833e 0x2a540dc457b8df6) (w 0x1c4a2c2c3c910ba 0x984135870f0022 0x165e0028b408b2b 0x115c5ce84750a49)) (q (w 0x165437245258c1e 0x16662908acc8b2b 0x9643b781d90b85 0x29451441d984aa) (w 0x166e1df81b6814b 0x16761c0838909e9 0x1564575822f09c5 0x2e52117cbff0bca))) (q (q (w 0x19a271c7cf125e 0x8dc3544067891e 0x2fc42d685d30c2e 0x15fa247c2b9033e) (w 0x16c425d45b398ba 0x2ffc4a382ec8977 0x1ec2176c66b0392 0x1e622dbc7b30972)) (q (w 0x10b422b45b996aa 0x17060cf887a8b7f 0xc0a117c1c9045d 0xecc22b43038a96) (w 0x6f608d81bc8bcb 0x17b642182cd0e45 0x206c4188bc51019 0x2d922f7c4c70982)))) (q (q (q (w 0x75461f45f9885e 0x6ea2ffc2fd05f2 0x27b45f9808f0116 0x327c211408b8416) (w 0xe5c1cd851e811f 0x182e52c86208737 0x3ae07680eb0cb5 0x100a309c4451539)) (q (w 0xc8e191843d07b2 0xf6632e863710a5 0x352076c0ed0239 0x98c5fe40d58b62) (w 0x20c43ad85c5143e 0x16be2d786668c2b 0x2ea1b9c3730efd 0xf8a05dc373004a))) (q (q (w 0x8940d883f70696 0x2ff404a84110cc2 0x2ec39f8145070e 0x9ac01287ed0eb6) (w 0x2ee21d83730f9a 0xfdc1a583af07c5 0x198422b82250362 0x2ff40d580950822)) (q (w 0x9ac01287ed0eb6 0x6ae381843b0f9a 0x2f4a05dc0bb0e05 0x15242e243e3891a) (w 0x163c1118501113e 0x1dfc41887ed0eb6 0x15261b987cd004a 0x2b3c2e284eb0e19))))) (q (q (q (q (w 0x94c13382630b06 0x4622c7c8310eb6 0xc8404b837b00aa 0x123460a835717a6) (w 0x85c162872701ea 0x254158889f02c6 0x1524426858f17fa 0xebc35d8627108a)) (q (w 0x10d421c88c10c2e 0x104c5f88691084e 0x1fb43ad88050c1e 0x1dfc3f788331062) (w 0xdcc3e68703004a 0x205202ac0bb1096 0x1f3438180550bf2 0x163c426405586e6))) (q (q (w 0x189c44f854905fa 0x20c43f6875b0d76 0xdcc3e680250efe 0x10e421a84271096) (w 0xe041c484f8812f 0x2164422819f012e 0x1a4433f88c10c2e 0x183c20b841317e2)) (q (w 0x943bf80550f6a 0x2ec1b987cd0e06 0x67c1c887b480ab 0x1c9c42684f9032a) (w 0xe0c23f847d071a 0x26c12d8944812f 0x3fc442811d0f36 0x2fec30287cd107e)))) (q (q (q (w 0x4663bf8373004a 0x227c2598a4f0905 0x189c08c87b510b2 0x2e3421c8815012e) (w 0x20c43f6875b086a 0x15422887cd0e06 0x105c33f8bfb0c3e 0xdcc012877f108a)) (q (w 0x94c0ae86ea812f 0x12c417e83530f36 0x945fd861f0f9a 0x86208cc77f06e6) (w 0x2f0c300416385ea 0xd84476884d190e 0x1e6c1fa816317fa 0xa443e680251062))) (q (q (w 0x25cc5298b2e8703 0xd8460281f50036 0x96c0b2823d0482 0x177441f86730702) (w 0x1d6c08c81d703b6 0x1734302884b1062 0x105c33f85a90cda 0x2164422819f0522)) (q (w 0x1f343bf8bfb0c3e 0x213200dc373004a 0x2ff41b082b11826 0x58a08cc7cd004a) (w 0x75c0ed811904b6 0x173430f87cd1062 0x67c1b9802517f6 0x213208cc77f108a)))))) (q (q (q (q (q (w 0x293c15888ed182a 0x256c220811905f6 0x1f343f78833087a 0xdcc0128bfb0c3e) (w 0x181c2d141638522 0xac4129815d109a 0xbf41a98a4f0f36 0x187c3e684b105f6)) (q (w 0x1dfc1b9802517f6 0x100455743538522 0xe061b987cd0efe 0x213415c872106c1) (w 0x75c0ed81190702 0x67c00d816306a6 0x21143e6884b1062 0x945fd85cd0c3e))) (q (q (w 0x155a00dc77f06e6 0x9441887ed0c2a 0x105433188050f9a 0x1dfc0ed81d7004a) (w 0x82208cc3730f9a 0xefc2a088150a06 0x13ac28f83df0a12 0x2b644028c210c02)) (q (w 0x75441f8119109a 0x193442587ef1066 0xe1c00d87b5082a 0xdcc0128457075a) (w 0x6544b0411988da 0x94c119815d0ba6 0xbec17e879b0562 0x6c3da81190962)))) (q (q (q (w 0x11b404b8457070e 0x212c38187cd00aa 0x945fd861f0176 0x72a02ac77f06e6) (w 0x86c11e8805039a 0x2ff40eb81db059e 0x21145fd86050962 0xa4416f85a509fa)) (q (w 0x1c9c23688310eb6 0x96c239884d08ea 0xdcc01287cd0efe 0x1aec1d88456812f) (w 0xacc44f85c50c4e 0x12c45fe81d703b6 0x25c3da880504b6 0x1fb43ad846f08e2))) (q (q (w 0x943e6877f1062 0x86c11e409786e6 0x18b441f85c502ca 0x171c1d781d703b6) (w 0x12c45fe84350872 0x1d6c30785a90d22 0x1dfc12d88310fda 0xdcc01287cd0e06)) (q (w 0x1c0c4118097100a 0x287c35d409780aa 0x15d41a840bb83da 0x157208cc50b0a3e) (w 0x115c2aa846d084e 0x4641d682950d22 0x76c15880bb109a 0xbf45ca860103aa))))) (q (q (q (q (w 0x1d6c129826f04f2 0x1fbc41988310fda 0x105433187cd0efe 0xdcc0128bf10c2e) (w 0x2e3421c8b928177 0x1cfc3a084a5086a 0x142c2d2846d108a 0x1d2c32a88310c02)) (q (w 0xdcc01284150cc6 0x1c0c02a8823100a 0x139c0e68ba082c7 0x140c33981cb102a) (w 0x147c60985e109fa 0x11b423783b1107e 0x15543078457052a 0xfd42be8427108a))) (q (q (w 0x20cc41887ed09d6 0x1d2c2d4866d0fde 0x212c01284150cc6 0x1f343bf81db03aa) (w 0xba4167420986e6 0x109c307884508ea 0x58c10b8c8712e6 0x20c43ad82b10412)) (q (w 0x212c05d84170cfe 0x1054331874b0356 0x25c3cd8805004a 0x213438180551046) (w 0x1f343bf81db03ae 0x11bc2f4416386e6 0x171435d860f08ae 0x58c17c8263113e)))) (q (q (q (w 0x1fb43ad81d703b6 0x1d2c5f886171062 0x1c0c3bf84150cc6 0x201402a88230f9a) (w 0x74a0b1c373004a 0xad40d787b508c6 0x6be1b987cd0efe 0x115c23783b10c59)) (q (w 0x198c3a586bb0c1e 0x6bc17041d3882a 0x17c43e6877f03ae 0x6be1b98025082e) (w 0xbf45ca8a1f02c5 0x185c3ad85c504c6 0x1fb441881d317e2 0x198c3a580bb035e))) (q (q (w 0x212c4118025082a 0x25c3cd88050356 0xdcc3e6870300aa 0x76c133809480ab) (w 0x943bf8055012f 0x1561b987cd0e06 0x32c35d838f00e9 0x10542e8869108ae)) (q (w 0x208c00d82ce80eb 0x11bc23c847b08da 0xedc35d86270c1e 0x17140a38075076a) (w 0x98c3cd884b035e 0x12c4170825304d6 0x20c43f6875b0cde 0x1f3436f81dd004a))))))) (q (q (q (q (q (q (w 0x154381877f06e6 0x99c33786de8037 0x1dfc38180550036 0x6e1b980250f9a) (w 0x156199842d0419 0x1dfc1cc81250035 0x2ff42ed81108037 0x120420a841b03ca)) (q (w 0xd342b4869280eb 0x179c2d240bb82fe 0x58e23a860e8197 0x8120d5c2610481) (w 0x10c43f141af8862 0x2774442420584d6 0x38c38942098022 0x7cc1e3852c842f))) (q (q (w 0x1a1434385bb0bc6 0x6d40be850712e6 0x174c1a3803f003e 0x248420b88731732) (w 0x12e415483850826 0x940c48bfc807f 0xae4545836083e7 0xbe627e82e884cf)) (q (w 0x7dc59581cd0531 0xbf6584801a85f7 0xd1e2da80630e09 0xd1c46881630df5) (w 0x26c0318b7d0dca 0x58c3c843478246 0x44091870f11a2 0x2df41a380a311c6)))) (q (q (q (w 0x4404d803b00c6 0x904035833882c7 0xccc106864f0c0a 0x984403434782ca) (w 0x15bc236844c869b 0x1a8c3a888070e7e 0x90430185fb0cc6 0x2b540b28347069a)) (q (w 0x4401d806316fa 0x20021a6c12902c6 0xd3447b86db0bca 0xd360318b7d0252) (w 0x58c09483470ded 0x2df456a834d0dfe 0xd1e008803b00c6 0x1e3419983b31179))) (q (q (w 0x238c3cb81290d92 0xec5be8163068e 0x58e093801100c6 0xd21a3c5b10dc5) (w 0x107406c80b7004e 0xd1c0358200806b 0x133c61e40b78252 0x4a42da82c88403)) (q (w 0x921a3c063004a 0x2efc63f40b7816e 0xdd4613434d97ce 0x18c0088155029e) (w 0xdce58a827c86a7 0x2b540128347016d 0x181405bcbfb004b 0x1d042c48496868f))))) (q (q (q (q (w 0xdb420b867f09ea 0x165c00d4375804a 0x195c0358be88703 0xe2657085828707) (w 0xed419d83831002 0x10d421c842f0cda 0x106c2d481e5084e 0x1b4c03486f70ffa)) (q (w 0x4438c8809004a 0x49c031812304fe 0xe0c1c486da80d3 0x794213866d074e) (w 0x121c361841b0b52 0x9fc008806900d6 0x4a401280630246 0xfac4b2860e80d3))) (q (q (w 0x1b8c13fc0250876 0xce4360843b068a 0x6c008806b0d92 0x12c64781148673) (w 0x320437b826104fe 0x48c09383390f1a 0x1a400882c90602 0xf7400d404b8252)) (q (w 0x81e103801a80d3 0x6a180c5330035 0x220c00d43398a62 0xbde01282f68677) (w 0x512109c5210425 0x9439f4145804a 0xe262a5801a868b 0x6a1c6c0250add)))) (q (q (q (w 0x14bc00d438f87b6 0xe6601285908723 0x164a0dfc025037d 0x82c00d43a7804a) (w 0xed62a6801a8417 0x6a107c20f0035 0x14844b143c7933e 0xf7629089c687b7)) (q (w 0x6a200c0250c1d 0x290c00d441d93c6 0x113601288dc8863 0x6a1cfc025073d) (w 0x2adc00d44639396 0x12ce0128bf0890f 0x16a2208c0250821 0x9420944e7804a))) (q (q (w 0x105601284148827 0x1d0220bc025082d 0x278400d44f9804a 0x141e51e801a8a07) (w 0x2aba297c8510035 0x28cc00d45318a42 0x12ae255801a8a67 0x1af214bc2970035)) (q (w 0x14845544549804a 0x15362908a928a97 0x6a2aec02510b1 0x2c3c00d45398a72) (w 0x15be585801a8ad3 0x6a2bac521158d 0x9422b457d928e 0x1626571801a88af)))))) (q (q (q (q (q (w 0x11722c7cb3d0035 0x94249445d804a 0x125e01284968927 0x6a2c8c88b0035) (w 0x261c00d459391b6 0x16a65e8801a8b2f 0x1a422d8cbcf0035 0x148441d45b5804a)) (q (w 0x17762908a908ba3 0x6a2f1ca0b0035 0x14845d245e996a6 0x17e6551801a8be3) (w 0x2f5a2adc5210ab5 0x2c0c00d45fb8a42 0x181e5ef801a8c03 0x6a282c0250a09))) (q (q (w 0x1b6400d460f92e2 0x18665ba801a8c2b 0x13ca311c90f0035 0x942d644f3804a) (w 0xb8601282e08b5b 0x6a312cbff0035 0x2fcc00d462f946e 0x172e01285ca8c63)) (q (w 0x174a2e7c0250b9d 0x9461b45d3804a 0x18e601289048c6f 0x127a0efc02503bd) (w 0x94253449f804a 0x186e012861a894f 0x2e9a314c0250c51 0x14845e046498a42)))) (q (q (q (w 0x19662908c9a8c97 0xb8a32dc5211629 0x13b400d42e3804a 0x197e012866089db) (w 0xd6a330c0250cdd 0x942f5435b8a42 0xb6e29082da8bd7 0x1ac21d5c5210755)) (q (w 0x940294667804a 0x7fe0ff801a80a7 0x6a00cc0190035 0x148431a4669906e) (w 0xe861d0801a8c6b 0x6a257c025095d 0x148414245658aca 0x4162908104850b))) (q (q (w 0x295a335c02510b9 0x148443c466f8a42 0x19e62908ada8ce3 0x6a04ac0250129) (w 0x12d400d467d9822 0x9b6136801a896b 0x2be2341c8df0035 0x9418d46858a42)) (q (w 0x1a1e012870a8637 0x882348c0251849 0x941544221804a 0x72e01281ca8553) (w 0x91a02fc05f0035 0x942274247804a 0xc9e0128326889f 0x1472230c02508c1))))) (q (q (q (q (w 0x14840fe451d8a42 0x59e290816683fb 0x6a242c0250909 0x148439741bb8376) (w 0x1a562908aa68d27 0x6e20d3c025034d 0x232c00d41b9804a 0x116601284588d2f)) (q (w 0x6a073c0e70035 0x1484122402b8056 0x1a664da801a848b 0x6a2a7c5210a9d) (w 0x9429241c98392 0x2a629080a88a4b 0x6a29dc53b0035 0x9410845138a26))) (q (q (w 0x1a9601287c68423 0x6a1f5c02507d5 0x942ab45598ab2 0xf861f0801a8aaf) (w 0x1622c2c0250b09 0x19c00d4059804a 0x25e012809680cf 0x15b2181c3030035)) (q (w 0x14842f7456d804a 0x74e01281d28bdf 0x6a117c22f0035 0x942ff44998932) (w 0x16ce2d9801a8bff 0x123a305c60b0035 0xbb400d448f804a 0x179601285e485db)))) (q (q (q (w 0x6a03ac02500e9 0x22c00d43238646 0x22e01288948037 0xfa2dfc0250b7d) (w 0x94133403f804a 0x99e2908372804b 0x1b32025c5210095 0xadc5d143739846)) (q (w 0x1abe33184148a43 0x21e3e480870f85 0x1052358c93b0949 0x104a2b8c4770ae2) (w 0x96c5d146b78ca6 0x1af60348b428d73 0x106a35fcb450e65 0x13cc14e46c5884e))) (q (q (w 0x11de07184770586 0x1efc279c3b30b69 0x1b6623689d08dab 0x2faa36fc1cb0f19) (w 0x1c4a375c4170972 0xf9e3e587bf07ce 0x39a36fc6df0f31 0x12cc30b40e78d1a)) (q (w 0x1c9424987228df3 0x1ecc24987b08e07 0x1c3649a87288e17 0x1e12390c1250dad) (w 0x1c9e3d987b118ca 0x59a397c46d0801 0x100239fc78703ee 0x1a6c1f84741967e)))))))) (q (q (q (q (q (q (q (w 0x1d460fb86a48e97 0x1cba3acc41b0f3d 0x1b14387475b884e 0xb542878a688d8b) (w 0xd5c1098a5e8a1f 0x1e543c5895b15b2 0x115c55d82e08ebb 0xac4284859f0ae6)) (q (w 0x84c28787870eba 0x256c56c842706ae 0x10021abc7950f16 0x109c1ab879108ea) (w 0x109c3ac870f0eb6 0x109c20043578e1e 0x1c3c21385ae8a1f 0x55413e45af8f3a))) (q (q (w 0xb544ca83db045a 0x1f8a2d7c5af0f3e 0x1e2c3ca843f0312 0x15343c3879d084e) (w 0xd5c2d786c50f3e 0xb6c3c843578eb6 0x25ca2d7c7850422 0x25c375826303ae)) (q (w 0x1cc43cb8ba30c3a 0x1e641bf8785056e 0x11143768ad500e2 0x1c43cf870f0b5e) (w 0x7ca2d7cad506ae 0x1e2c3ca895b087e 0x1e1438782b705e6 0x1b142d741f386ae)))) (q (q (q (w 0xc841be41f383e6 0x62c3aa83a285e7 0x13d40d1819b0a86 0x1e5c2dc86eb07a2) (w 0x139c483866d0e62 0xc6432084170cfe 0x1e243c987490c66 0xd0421384570812)) (q (w 0x16e427a418b8f32 0xf5c4af83670f32 0x13f4179818b065a 0x11fc23d87910a96) (w 0x19fc3cf846d08ea 0x1e7420b841b0802 0x1e14213878b0f2a 0x32638780c906ae))) (q (q (w 0x109c20d80630f3d 0x32438781f30f0e 0x32409386ec8193 0x14c2064c1f30f0e) (w 0x324225836f07f2 0x1c3c23a879108da 0x1e5c2dc8b5c8317 0xec3c984e70cda)) (q (w 0x19d43c685630192 0x1e4c3c683b10c4e 0x62c23d847f0f12 0x1abc3878427028a) (w 0x22cc27340c98a1e 0xbda0d1cab10317 0xefc19c41f38df2 0x110c0ef8c2e8673))))) (q (q (q (q (w 0x1ca43e786e10342 0x10b43f888350ebe 0xd0625984010c2e 0x1eda1abc42d0801) (w 0x1ca43e7861d12c2 0x78463181c106ae 0x55c0a7815503aa 0x105a0f0c48d08da)) (q (w 0x137c622837d90e6 0x201c16483bb0a3e 0x8d401d87811082 0x49c14643a38a16) (w 0xd5c1d1428d984e 0x11b411a803b03c2 0x25820f0c1571172 0x147c353860118c6))) (q (q (w 0x183c2d882fd0112 0x78403489a50c46 0x55411a88b90d1a 0x12242858157029e) (w 0xc4c45f856483c3 0x78611a81e1062a 0xd5e30081ff08c9 0x104412e825f0259)) (q (w 0x139c45982350076 0xe8e11a803b085a 0x2e540ec806f0b75 0x1f3c3db806d014a) (w 0x20d43af88070c1a 0x17cc30f82350fe2 0xec1d180b70c0a 0xefc034823515aa)))) (q (q (q (w 0xb94158868d06ae 0x8d46108a4d0a7a 0x78628581e10b4a 0xb962748aef0a3d) (w 0x122413681c10c7a 0x7840e483890bd2 0x22e20f0c50b02ae 0x704285815705ca)) (q (w 0x36c235426d86a2 0xc5418987a50c52 0xd4415882dd04da 0x102c1e8426d83c2) (w 0xc642f086410ce6 0x19fc24b859d07da 0x10041a4866d120e 0x16d427384170972))) (q (q (w 0xc1c3f087eb0fce 0x94c2ff42e58ac6 0x318c0e185830d9a 0xeb41d9851f03c6) (w 0x55c0a781550b6a 0x70e05b861f09d2 0x14f417288b90122 0x55c228846d04da)) (q (w 0x9b60f0865b0a16 0x11b413684270689 0x2862136c4b30cba 0x36c31442e58776) (w 0xc5418987a508d2 0x36c1df8af68633 0x1c9c0fb86290a56 0x8d426f84e915aa)))))) (q (q (q (q (q (w 0x241c336853d02ae 0xac4526831909ce 0x9b4610850b0b4a 0x16b4138435183c2) (w 0x8d40fb873f0886 0x1b2c0ee82e086af 0xa5456a83570f42 0x187c18c83510a3e)) (q (w 0x70429e8555016e 0x16946108a4d0562 0x196c285815704da 0xbfc5d141c183c2) (w 0x20f218cc7a104db 0x16b449b87cb00c2 0x173418c81f70532 0x8d456a80b70c0a))) (q (q (w 0x177416e82b10cb6 0x156a030c1e10382 0x2d7a0e0c15505ba 0x78624a87770772) (w 0xb920e2c5ad0389 0x7dc1fd431989d2 0x1f9c3d284b909ce 0x142c0e143518fd6)) (q (w 0xaa20e1c09100c6 0x129425c80db055a 0x1f9c1a8821306da 0x2a8400987dd0fd6) (w 0x194c2d0853d0386 0x55c0aa82350826 0x184175850b0bd2 0x143c0488bc308da)))) (q (q (q (w 0x2102048cbc308da 0x17720e1c7b70b82 0xea156c09105d6 0x12cc32e82470032) (w 0x142c15685a508da 0xd4611a806105d6 0x6426f8c450075 0xb9611a82e5100e)) (q (w 0x77c12a85c1059d 0x1a44370863903ba 0x187c2f9866d05ca 0x210460a80b709ce) (w 0x1d7c3f987cf108e 0x161c56a8351106a 0x1840d68157046a 0x16940338091020e))) (q (q (w 0xd4c175850b055a 0x8d4031828c80cf 0x2092048c14f02aa 0x1b3c39441df8e1a) (w 0x1e9a146c5b50b7e 0xab63df87190a42 0xfc2172c2b70c51 0x171434d867707d2)) (q (w 0xbae12a82590bbe 0x1e9c56a81cf177d 0x1ecc3d582eb012a 0x6b42c387ad0e6a) (w 0x19fc27389070cda 0x245a1a8c061082e 0xfcc0b2835383b6 0x6b404a8ad502ca))))) (q (q (q (q (w 0xfca1abc4e70cda 0x7bc1ab82eb046e 0x168429e85290272 0x6b42c3835105ba) (w 0x139c483866d0a16 0x15cc08783e4846f 0x174c13884e9021f 0x9142c281950076)) (q (w 0x14f42aa8ad502ca 0xb742d285a108da 0x8dc25c85b71042 0x1842b1850b046a) (w 0x2efc0ca8678846f 0xb7425c87bf0f96 0x8dc3e187a10f96 0x105c33f8155046a))) (q (q (w 0x1e8211bc0610122 0x70417f82b11746 0xea0e0c50b0bba 0xa542c2851f021e) (w 0x16433086db0632 0x11b440f87e702ae 0x16842aa853d0b4a 0xea02cc2dd0a16)) (q (w 0x13e41df88e50c26 0x96c37f8801103e 0x16942368ad500b2 0x1ec441e87c905ba) (w 0x142c11a81c1046e 0x1f2202cc0610122 0x43e251872305ca 0x4dc40d893f05d5)))) (q (q (q (w 0x25b414c825d01c6 0x6b42c382b70d0e 0x2dc2e6861f03ee 0x43c27389070cda) (w 0x184033809100b2 0x168429e873e8383 0x1f0c07186290562 0x24428582350382)) (q (w 0x1c920e0c05900c2 0x14f406942378972 0xbaa069c50b0b42 0xac45d1825d046e) (w 0x1c24389871f01a6 0x19b4483810f0382 0x161c02c81f709ce 0x1840488067035a))) (q (q (w 0x34e10b87c280b3 0x43e39480e31049 0x1a3420084270b65 0x72423683890383) (w 0x43c12e8ba2842f 0x18411a80d3042e 0xa4402c809100ce 0x1f2c4938ba2821f)) (q (w 0x43c0488ad50ada 0xe2414881c0821f 0x8d408781c908da 0x78c0f0410f80b2) (w 0xb742d286cd0a06 0x53c3d0893b0daa 0xb820e0c68d0a16 0x13bc24a839b03aa))))))) (q (q (q (q (q (q (w 0x9b20e4c7770a06 0x1a340e081c91842 0x19c030814f046a 0x43e08780590122) (w 0x85a0e0c3410075 0x8d408785e905ba 0x702087c0590a16 0xdfc23681ad0032)) (q (w 0x2440f1823503aa 0x101424a839716be 0x1843bb814f0b42 0xac42f480670b4a) (w 0x16602c850b021e 0xac412c81db05ed 0x7bc0fc82a7123a 0x1852030c19503d6))) (q (q (w 0x15a417e81ff0112 0xaac303811a80cf 0x45412981891456 0x256c3ce86a70862) (w 0x14f43c58427087e 0x10743ca80670b62 0x119423683930d1a 0x306403b408980d2)) (q (w 0x2463ca83b30d92 0x12404883d9037d 0x1ccc19783590f1a 0x183c04485a90a5e) (w 0xe4c196846d06ce 0x1e2c20e8465078e 0xbf4107856f00d2 0x1263ca868d00ce)))) (q (q (q (w 0x1243ca80ff00cd 0x48406440498d1a 0x109c22b83b30d92 0x15dc1ed40898f1a) (w 0x32648384e68123 0x1982087c1dd0c39 0x9745ca411584d6 0x53e0bc84148237)) (q (w 0x3e607c80fd0e6d 0x3f629b89a10fa1 0x160425c83750ffd 0x17dc40e83c90eca) (w 0x178c0a9815902ae 0x7ca0bcc4c9099e 0x94c5bd41ad84a6 0x22cc0b28541047a))) (q (q (w 0x2b542c087ff0b8e 0xefc3ca85f709ce 0x306c2f185b103d6 0x54c26481590d2e) (w 0x18220e0c157099e 0xbc407a8693032a 0x594109849304fa 0x2b540ab8159046a)) (q (w 0x104c33d882f0972 0xac41298ba28393 0x54c4d7827d146a 0x2d920f0c15702b2) (w 0xdbc1ee846d084e 0x14b429483bf0ba2 0x7243ca81e103d6 0x40425c84e7120e))))) (q (q (q (q (w 0xca441785810ffe 0x7044d784cb0656 0x7060ac815702a6 0x11cc0bc80d10ffd) (w 0x54c3b281c1103a 0x104c329815902ae 0x1841a640d1905e 0x20bc25c84930042)) (q (w 0x1e540b2823d0482 0x26bc3ef84bf01a2 0x7040ac815702a6 0x19ec27385c715aa) (w 0x20ac25986170826 0x23f40688a2280c3 0x54c4d7806104a6 0x2c92030c15902ae))) (q (q (w 0x171c11e888704a6 0x2b542c0816509ce 0x55c0ac8153135e 0x1a5c2f181eb0f2a) (w 0x18626784c900c2 0x55c4d781ad0c91 0x116a068c15902a6 0x3440bcc69703d6)) (q (w 0x26bc15c848f0f2a 0x67c0ab815902a6 0x26ba068cad50f5e 0x55c0ac815302f2) (w 0x3a20bcc7af033e 0x227c1ea85d9020e 0xd9c021836d069a 0x19ec04081f101b6)))) (q (q (q (w 0x104c2d6856d0552 0x67c06881790972 0x2b5441785810ffe 0x1d9403087af0572) (w 0x26bc3a784bf0652 0x10e0ab815902a6 0x132c1708abb0b69 0x22c423682b1099a)) (q (w 0x54c4d780431192 0x1de2021c15702b2 0x1ffc0218129095a 0x1862df87ce8087) (w 0x20607e85370f41 0x225a068c1df0f6d 0xe0c2e940e989d6 0x54e021832c81fb))) (q (q (w 0x320abc0431171 0x10c003400d8086 0x566021895a800f 0x12aa0bcc0430a65) (w 0x10c56541ad8086 0x726021895e8383 0x2f320efc04315ed 0x10c01441e18086)) (q (w 0x7ce02186148053 0x30620adc04302b5 0x10c14a41ff8086 0x31602180c4841f) (w 0x144a10bc0430795 0x10c18142378086 0x10e0218066848b 0x8ca033c0a30355)))))) (q (q (q (q (q (w 0xa60aa826f0052 0xc2c56a819f0551 0x111a0d5c7a3061e 0x1372136c30d0616) (w 0x1db40b2827186fa 0xa5618783090fca 0x4b2064c0c90a59 0x62e18683090316)) (q (w 0x53c3798c170fe1 0xc240c5842f085a 0xa543c4820b061a 0x55c02d836e829f) (w 0x7fc3fa83ad00ee 0x35c09881b3089a 0x1f4c1288253044e 0xb40138a2f0e2a))) (q (q (w 0x3fc078842706aa 0x7cc24c84250302 0xc2c18480690186 0x1e2400887bb060e) (w 0x53c0d5405b852a 0x16e02d87d70fd2 0x2d620a7c1ab0fd1 0x36c38a814f0416)) (q (w 0x19540db831108ea 0x44186830b00a2 0xa543c4805b0fb6 0x8bc5468158829f) (w 0x109c01241818712 0x1fd435b826c8357 0x16e02d87db029e 0x16c186830f0191)))) (q (q (q (w 0x2bc462805b83d6 0x10b421787f10de6 0x32614a87890316 0x1f94187830904e1) (w 0x30c02d825102ba 0xa543c480c90fae 0x32624d836e80b7 0xaa20a7c53d1589)) (q (w 0x1b642b6418b936e 0x114438980d308ba 0x72c27e86d101a7 0x6020e5c36d033e) (w 0x1b441f341818032 0x72e0cf81cb0fa2 0x34a136c17d165d 0x67c1f387d106da))) (q (q (w 0x1a0432a81e881a7 0xdb406984fd05d2 0xa0c00340d38e26 0x2a605487c083d3) (w 0x1002138c39d0425 0xffc59c42838876 0x1a342764295883e 0x6d40ed897285bb)) (q (w 0xb9605c8bac836b 0x25c0eb821b0b89 0x12c40e9839f1746 0x16ea174c05b04b6) (w 0xbc602d806f00da 0x7a210dc21b0ede 0x14f418040298052 0x311c3a941e983d6))))) (q (q (q (q (w 0xff209ac1350276 0x4ee24281a70766 0xbde1d9842f0289 0x78600381e116ad) (w 0x110c5ca817b0431 0xa3a10cc61f0b9a 0x19a147c5930bf2 0x16c48e42ff82ca)) (q (w 0x602d80008607 0x189a183c05b0905 0x16c3a4430980b6 0xc3602d862c8617) (w 0x1512187c05b0b75 0x16c3aa431180b6 0xca602d8b0c8633 0x2c9a01ec05b0079))) (q (q (w 0x16c48c432b80b6 0xd0602d8c2a865b 0x6821a6c05b0d75 0x16c08841a180b6) (w 0xd4602d85568223 0x2ea0e9c05b03a5 0x16c03a40bb80b6 0xfe02d803e80eb)) (q (w 0x16e05b86050481 0x2ea048c2310121 0x4417640bb8986 0xbb600884368463) (w 0x211a133c2d504cd 0x1e643e587b30a2a 0x124c36d43559092 0x11921abc6dd0cae)))) (q (q (q (w 0xc3c185435980d2 0xe0e1f0804286eb 0x209c10881210e55 0xdf61be8b988423) (w 0xe321cdc06b15a9 0xce21c6c25d0a46 0xdc454343398a7a 0xa64020829a86e3)) (q (w 0xa6e4d987ca8083 0x1baa1d1c09b0485 0x10a41b443b9807e 0xb3403a82e086d3) (w 0xeee23687e280eb 0x303a1e5c15d06b5 0x5042cb43d1888a 0x1a5421241438286))) (q (q (w 0x34c3e543d58846 0x23644f4815281a7 0x2b6056838087b3 0x9cc0b2825b00b5) (w 0xbc42e1405b8136 0x160c0c6828084e7 0xd0c0a24037806e 0x11f419581a1041a)) (q (w 0x8360918724831b 0x7941d981290db9 0x158c091872518d6 0x67414e432b9006) (w 0x9fc3d982b101c2 0x21244518001132a 0xd2c29e846d0682 0x197c200841b0826))))))))) (q (q (q (q (q (q (q (q (w 0x20b43ab83bd07d6 0x211c21d826115aa 0x274050820d0656 0x49c38080110f32) (w 0x151c10e839e8143 0x33a070c3090d3a 0xd2c1a781450baa 0x10ec130865f01c2)) (q (w 0x1c0419588470142 0x20b40088799024e 0x834240847f08f6 0xcac423843b07d6) (w 0x443cc81270e02 0xcac423843b0802 0x211a067c1270e02 0x49c380832b0506))) (q (q (w 0x424086896c81c3 0x17f42eb88a3019a 0x9fa066c23f0c06 0x212406687b305aa) (w 0x28406780e10902 0x211c130843b041a 0x1e6409387010656 0x7c24940a18022)) (q (w 0xae435c401d803a 0x3365588824803f 0x1e343c885490f2d 0x3861dd8400819f) (w 0x1004208858d1745 0x8843e4410984d6 0x22cc1c68286821b 0x1a620a2c8610b8e)))) (q (q (q (w 0x18fc185419d871e 0x8ec23c83b102ee 0x100422b88b30c76 0x15a106c4e7082e) (w 0x28c45980578346 0x332067c0cf09ce 0x22cc22a88b3028a 0x5162a48998819b)) (q (w 0x8620d1c48d0a75 0x67c05b823b83ae 0x20d211fc2b90ed6 0xe940c742618c6e) (w 0x9ac343418f8b6a 0xcae0e782e084d7 0x1daa1a1c4d103d9 0xc221a5c0b70476))) (q (q (w 0x6820a3c14708de 0x11f40df434f8b8a 0xd341a84381875e 0xe0413185c5069b) (w 0x20424084f0871b 0xd421d2c7b90e22 0x10cc1a843bb8342 0xc361c084a1061a)) (q (w 0x36c1b381c70d49 0xefc0cf81df0392 0x726158856c838f 0x13dc0efc4b70601) (w 0x66c22c85010a7a 0x75c0cf82188337 0x2094097880687b7 0x4be029803101b6))))) (q (q (q (q (w 0xaa21cdc39b0dc5 0xfc414984f712ea 0xad42e2868b0d3e 0xace27389070566) (w 0xacc0be817506f9 0x5d625c8ba3012a 0x1c7c25c819f14e9 0x5f639287230e12)) (q (w 0x1e0c21983090d11 0x16d4200859d0692 0xf760fd800086fb 0x105432a8475031d) (w 0x131c2628398831f 0xc740cb81468733 0x13a402e408b8116 0xf5c21e840280bb))) (q (q (w 0x65e2208598828f 0x109c0d080251071 0x12cc35686170802 0xe240bc8330804b) (w 0x85c1f2417980d2 0x116c42142178b06 0x200c23b8718863b 0xed61da8a4687c3)) (q (w 0xf821f2c4d3100d 0xf8646086531146 0xf9e26184c109b1 0xf863fd83e11011) (w 0x170201fc03f129d 0xd0c3dc407380e6 0xfc5b943438f56 0xafc06e8272807f)))) (q (q (q (w 0x7dc2d687510576 0x201c28c824681bb 0xaee0ea80fc84e7 0x1e9a15fcc830e81) (w 0x1a3402143e187c2 0x836355820c87d3 0x42c2d643eb8666 0xe9a1f6cad50ea2)) (q (w 0x1204161841b131e 0x24d21f8c4b30d5a 0x10c3348b37077e 0x12d21f9c42716fa) (w 0x2dfa03dc59300f6 0x21409dc1a70276 0x1c44641841a87f3 0x11dc36b43fb8f72))) (q (q (w 0x17921ffc6e30d86 0x101636587a71906 0x1b0c59985e50e31 0x2840fb83ec8817) (w 0x101420a86630c36 0x4a409180630816 0x154c37b43ed824e 0x724363441d89fe)) (q (w 0xf7c23285a501b6 0x10c042841d077e 0xfb41f984570a4a 0x186c23684050816) (w 0x105432686550cc6 0x49c34680a10022 0x72603181230252 0x1c443d383b303c9)))))) (q (q (q (q (q (w 0x186a1efc7b90d96 0x69c2058c8b0902 0x14b41df840287db 0x1c8c56184b9032e) (w 0x2e6c2da4197884e 0xc6c14c82c30216 0x42e0fb80b70b9a 0x65a161c19f15a9)) (q (w 0x241c0d381f70216 0x13cc1f0410b89ce 0x1734209898907fe 0xf7c25986ad016e) (w 0x65c02183f8832f 0xf7c1f682c30216 0x72420a86550cc6 0x1a3409381290246))) (q (q (w 0xfb2085c0a10022 0x197a0cbc4150cc6 0x19e0d7806709aa 0x54a0d7c3bf0aa5) (w 0x7ac2d641c989d2 0x1e720cdc2c10336 0x1bb42f2843b00c6 0x4a4364878d024e)) (q (w 0x1e7a031c0110216 0x48c387806303ca 0x4a4364878d0766 0x14d2031c0110216) (w 0x484040410b823e 0xb0609086da83cb 0x5da161c1210dc5 0x29843b341778c7e)))) (q (q (q (w 0x7a60f4823c8637 0x181437b83e500cd 0x19e20a864d016e 0xf7e23682b10c49) (w 0x29409b80a70079 0xa4c0b2887b0486 0x131c2608528826f 0x6e426f872c8527)) (q (w 0x107c19783bf09b6 0x1814121809b0846 0x6e6273866d016e 0x6e21f0c6430e25) (w 0x6ac35541b9888a 0x12cc356861708e6 0x87c12c81368357 0x17cc170809510f6))) (q (q (w 0x160a09bc0b70c0a 0x7060e083b50392 0x5642cc814702a5 0x54e36a86cc828f) (w 0x41dd41c98266 0x87e1c080a5014e 0x1aa21ddc0a30e09 0x187c30285cd05f6)) (q (w 0xb0c04042fb8572 0x474092868e8587 0x47404d844e87cb 0x104430281e887e7) (w 0x7e43a541e9816e 0x2caa1fcc3030bbe 0x16b40b285c105ea 0x67c18e83ff83ee))))) (q (q (q (q (w 0x47c389431d83ee 0x102e09284e28807 0x1ce43df80dd0805 0x2dc302815f0f8a) (w 0x2b543d081f70f9e 0x1f2206ec0630f96 0x3740c48b2b02ca 0x2dc30287a1046a)) (q (w 0x1efa06ec06315aa 0xfa43e187cb0396 0x37456a87a1046a 0x494366415f80c6) (w 0xec2df87c900e6 0x1f3c3d0823502be 0x1f2c56a80b70be6 0x5940f4415f80c6))) (q (q (w 0x72e21d868d0f92 0x3740af81890de2 0x18c56a87cf046a 0xb3c0b2809281bb) (w 0x24e39a87ad0f62 0x24c59581210cad 0x2e8c3308587046a 0x75c05b860504ba)) (q (w 0x37456a85f503b6 0xdf43754093820e 0x138401083410606 0x1c2c03e81ef0b8a) (w 0x1ecc2db87110e4e 0x90444387350f5a 0x8d447581651656 0x2dc302825d1746)))) (q (q (q (w 0x104c33d84e70cda 0x24c2fa81db03ae 0x8606e8ad50b0e 0x1b4c36b82f90b49) (w 0x48402180190dba 0x382049cad5046a 0x24c01d815f885a 0x104c33d82350d1a)) (q (w 0x198401085c90562 0x37412e8ba315aa 0x1f409c821a8127 0xab412088870986) (w 0x139c47581650742 0x17d405b86051746 0x974031809315aa 0x2bfa010c02101ba))) (q (q (w 0xadc205407d83ba 0x774370807d0e52 0x1edc06e80630386 0x12cc30b8ad5108e) (w 0x8601080b70be6 0x16b43b781f505e1 0x77a03ec25505c2 0x13f42d68b7303d6)) (q (w 0x24e2d1859f0562 0xb3a06ec1a300f5 0x8f40d881db03de 0x2dc3028ba3012a) (w 0x6640eb887a8347 0x68c16283528363 0x16dc1758ba3012a 0x1eb439a85630b0e))))))) (q (q (q (q (q (q (w 0x139c483866d02ca 0x8405b85f30362 0x1ecc03187a10f62 0x16cc3ad839c8347) (w 0x70e1c4859300f6 0x8411a868d0346 0x5e60bc81808347 0xfa0c0c1a315a9)) (q (w 0x1f244db819f02ca 0x19ec33687390f96 0x241c0fb82930826 0x74404a403f89ce) (w 0xfc05b86051656 0x18c2c3818115aa 0xc3c17a80408347 0xec05380a5026e))) (q (q (w 0x1d5c38081d90372 0x8d40b283ff0486 0x2dc2e686050be6 0x139c48381f70526) (w 0x23aa020c25b04a6 0x20f437f85ad023e 0xfc0d1825b0082 0x6042c3806303ee)) (q (w 0x1a340e18ad50042 0x24a010c021046a 0x104c33d87cb0e5e 0x1f3c29f8166826f) (w 0x25416383528303 0x19b42598617172a 0x96448b41a389ce 0x5940d881a304aa)))) (q (q (q (w 0x1e842db87b10f72 0x18c39a87ad0f66 0x139c33680b70be6 0x162c5b941a38042) (w 0x59c4db803f0b5a 0x7dc209867b0f96 0x20f402082fa807f 0x46c0f286ca8083)) (q (w 0x1e840d1816792aa 0x84259861700c6 0x1041aa41a395aa 0x68c01f831d1092) (w 0x12cc30b823500c6 0x8405b86050be6 0x59c3db403f95aa 0x10601080630f42))) (q (q (w 0x90416381db06bd 0x185c5ca8095047a 0x59e05b86050966 0x14f4021849d0f55) (w 0x109c0d0857f0076 0x1a3411a87a706a2 0x95412c85c50cba 0x96c37781c106fe)) (q (w 0x6c40b382530f4a 0x5943d980b70be6 0x18c3d087b90f62 0x10401f87350f5a) (w 0x84259861715aa 0x1e9c03585c88083 0x2b5402080810343 0xf82020c0630042))))) (q (q (q (q (w 0x1f0c06a8af500e6 0x2b24037826c80e7 0x2943df806d188a 0x8d4021819b0076) (w 0x181425986ad0d1a 0x104c33d84e70cda 0xaf40b285f30b82 0x67c3e880b70b9a)) (q (w 0x18c3e480410f96 0x1cc01f8ad50042 0x1f2c3e487d10b9a 0x17cc56a804100c6) (w 0x202039c021016e 0x213c08d82ff1256 0x1cc05b86051086 0x8403184b30c2e))) (q (q (w 0x1a34021803b15aa 0x1c120cdc235007e 0x145400f8691024a 0x185c039819b0572) (w 0x2b5402082350966 0x2554161811a803f 0x12cc30b8073109e 0x46e56a802100c6)) (q (w 0x1454348812118e9 0x8d400f811b0572 0x2dc2e684b30c2e 0x1cc56a80410042) (w 0xcb40ec823c803f 0x2024036806f05e2 0x8d4021803b014a 0x1d8c302803f0d1a)))) (q (q (q (w 0x76c0d881651072 0x17cc02088490b82 0x844218073016e 0x774371821115aa) (w 0x21245b888430b82 0x10401080b70be6 0x92052c07315aa 0xe04036821f031a)) (q (w 0x20f440185c502ca 0x2dc302865d0eae 0xae41cc84150c9a 0x1dac0ed81d70d5a) (w 0x12cc30b836104aa 0x14f40c683a6804b 0x7ac11c85c50602 0xec01285ad0272))) (q (q (w 0x197434682350086 0xfc00f84150c9a 0x75c35682b90732 0x95456a876b03b6) (w 0x12cc30b80a506c2 0x8603980410042 0x1fea012c1ab1041 0x4e403e803f8356)) (q (w 0xd8401080250b5a 0x7c05282b90732 0x10425986ad0c2e 0x129200fc07315aa) (w 0x8627c83d30106 0x2fc08e812114c1 0x10e031829a8083 0x38c2e581110689)))))) (q (q (q (q (q (w 0xadc30e868708ea 0x185c20a86630bb6 0x3ac39480738966 0x14c41a875f104a) (w 0x2c44117407d8062 0x94424408394de 0x29615c834a804b 0xc2a071c5670f4d)) (q (w 0x81437b40eb85e2 0x3cc3a24111900e 0xb42ba411b8e9a 0x30c05e83d50756) (w 0x66e03189a8831b 0xae43088329113d 0xd020d1c76b0782 0x23c12741b98b8a))) (q (q (w 0x23e13d844501d2 0x1dac1b081d70719 0x7461c0834c8387 0x16fa0ecc65d05c5) (w 0x200c36e81df8766 0x9940da41e5908e 0x16ac38786870c3a 0x1341c283670f22)) (q (w 0x1e640388b7309f6 0x12840d1879f0b72 0x185c32e86ad0cfe 0x1e5c3ce84b3082e) (w 0x1e1439887930f1a 0x68e00f80630f0e 0x1c1442780970385 0x20d43e7875f100e)))) (q (q (q (w 0x7ec1ba41c38f6e 0xa0c1b884e508f6 0x1c4c3e586a50942 0x1f143df86f1136e) (w 0x14433187a10e72 0x7a620b867f00c6 0x1ecc392826b0e01 0x124464180e083eb)) (q (w 0x1b9404b817c83ef 0x15b40f882b5056e 0x7a40fa81f70d4a 0x2fc090811d01b6) (w 0x12cc30b8031002e 0x5f62c384170cfe 0xacc1b581b50885 0x1bac04b855d09f6))) (q (q (w 0x1c144238c710972 0x1f3c3af88071082 0x161c0be87b7106a 0x19fc259861700c6) (w 0x7d20bec125082e 0xfec06d81e90ada 0x2fc090811d0102 0x185c0318031002e)) (q (w 0x4940be81c30966 0x185c03180510cc6 0x43c392417d8966 0x43c38c41c38dba) (w 0x299c14c410f8da6 0x1ac36182b70d0e 0x185c0e1819f021e 0x43e05b85cd0966))))) (q (q (q (q (w 0xdec2d5819b1236 0x5f40188003017e 0xf720e1c2db0346 0x6043e5830d06e2) (w 0x1f143df87d1136e 0x19fc03187a10e72 0x47c2024181882e 0x43a0f4c063074a)) (q (w 0x2fc0c081e90d6a 0xb2401881c3002e 0x18c028866302fa 0x211a087cad50346) (w 0x6340428031025e 0x10403180510caa 0x45436940518346 0x51453b41158dee))) (q (q (w 0x4bc08f8114825f 0x10b42df85250336 0x63404280510592 0x14656a81a3021e) (w 0xafa087c309113d 0xbdc3664115824a 0x4be03187bf0de2 0x1bdc37d80f30dfd)) (q (w 0x1054326805681e7 0x7c3b4878c80af 0x3b45a2414595aa 0x882076c2e50186) (w 0x1d14374862b085e 0xe1c1e1830682fb 0x2ac414383b70226 0x2dfc369840108ae)))) (q (q (q (w 0x193430b87a70ffa 0x12cc32e812f082a 0xff41934181810a 0x41c090818100d6) (w 0xb9451c809b010a 0x2b540a2811f01da 0x11c401e808a81db 0x15740ee83b7013e)) (q (w 0x1fec2008457012e 0x2dfc37b86d30302 0x17cc30b87a70e86 0x12cc32e812f016e) (w 0x139c48385ef010a 0xff42a486d6807b 0x21401e806b0db6 0x47c06d80f1031a))) (q (q (w 0x484082815d023a 0x5140768017017e 0x1c9200bc10715aa 0x71c293403d82ea) (w 0x13a43cf85b90f32 0x15fc2c183f10a7a 0x1e4c39880730f22 0x241c20b867f0112)) (q (w 0xadc5d1825309ce 0x1443c280170e1e 0x7c031878715aa 0x1c6403987fa8113) (w 0x1922045c7a70e86 0xfd42bf8a35045a 0x15d41d483ca813f 0x18c3df80c3017a)))))))) (q (q (q (q (q (q (w 0x11ac444854e81db 0x5740828551020f 0xd9c076825f06b6 0x10c3e5818b010e) (w 0x10e20b867f00c6 0x14b2048c0910be1 0x9340f585050b6e 0x2a340408ba304a6)) (q (w 0xefc22f81590122 0xb44d180db0846 0x2f451c8575110a 0x22400b80630186) (w 0x24602884e7120e 0x173c1c281f10369 0x187425c8b730b5a 0x1c642af880301c6))) (q (q (w 0x18c3d387431002 0x173a05ec4170cfe 0x94c1b38095039a 0x2b5c07c8b3b020e) (w 0x135c0ae84df020a 0x16dc3d983330e16 0x21420b88730f62 0x19640578c7c81db)) (q (w 0x1c8a07cc24f1676 0x185c343871f007a 0xf620b867f0966 0xfbc036882d06e9) (w 0xccc2a08493079a 0x75c0f885c4820b 0xd0417085ad03b6 0x20a44758723107a)))) (q (q (q (w 0xe1c1d88335020a 0x1054326840108ae 0x21420b8873026a 0x27c07c815d084e) (w 0x4d4076803d04a6 0x21cc2b18587017a 0x2f60428043082e 0x3b638c841b1011)) (q (w 0x1bfc149838d1085 0x26c05781eb0442 0x3e6129824f0496 0x210c4248ba90925) (w 0x1c8c1998702820b 0x574082841b020f 0x109c076813501f2 0x76c0eb8253013e))) (q (q (w 0x2f404082e11746 0x19740318091010a 0x241c20b88730966 0x2b54044804309ce) (w 0x15a048c051002e 0x27c12784270136 0xf41778740817b 0x4d42b1825304f6)) (q (w 0x139c48385ef0116 0xf6042841710e6 0x9340f581c50a09 0x15c083809b056e) (w 0x2f4213815d0e82 0x27e05b85cd013e 0xf45d185870101 0x214045809f04a6))))) (q (q (q (q (w 0x10c048818d0bde 0x5c03184e7120e 0x5e044805115aa 0x76c0eb82650371) (w 0xadc30e8ba30802 0x22ec22b83b1007b 0x1e343c987310092 0x514387879d15aa)) (q (w 0x7c3c280630f0e 0x1cc3c84043802e 0x1cc43c280630f0e 0x1c3c021801f0f26) (w 0x7ca021c01f028a 0xfcc04240498186 0x2df400b80f10092 0x3c408f80170092))) (q (q (w 0xbcc1b740498086 0x1a463789db052a 0x5c02180c30932 0x11ec03f80ea80a3) (w 0x91c02a812d075e 0x97c03084a1085a 0x1efc3e787130f92 0x21403187390f8a)) (q (w 0x105432684b30cba 0x2df409282c880ab 0x1872030c085085a 0x246c0f282b707b6) (w 0x2dc00b801f173a 0xf601e859480e7 0x1a8c13081f701c2 0xadc3d4407f8966)))) (q (q (q (w 0x1ca434380970c3a 0x1fc3db870518e2 0x49408881350762 0x100422b846d00e6) (w 0x21400f806104c2 0x173425986a30c2e 0x15420b8873016e 0x5c024805115aa)) (q (w 0x4d401e8c8c80c3 0x3b413084010762 0x4945be8491090a 0x1a8c32e8085093e) (w 0x2e8c20b88730966 0x2b5402a80630102 0xf6028804900c2 0x1b541de810b1275))) (q (q (w 0xc402086cd0766 0xf403187bf0f9e 0x18e436e40498086 0x9441c882530126) (w 0x2cc0b68b39049e 0x246c2438031000e 0x2b545e1868d0592 0x19fc25986170a76)) (q (w 0x5c01e8019082e 0x48402180c30092 0x15608f81d880a3 0xf402881210966) (w 0x10403e811480a3 0x34418d803080c3 0x1494213841f077e 0x30c20a865500c2)))))) (q (q (q (q (q (w 0x10c01e804900a2 0x24c0b6820080a3 0x79448d8bc31202 0xc020846d04a6) (w 0x1974018824702be 0x21420b867f0966 0xb9434686310092 0x5c021803d15aa)) (q (w 0x10403e407380a2 0x2b5403987b70592 0x1ce0248043007a 0xd0c03e804100a9) (w 0x12cc32e803d00e6 0x10602480510086 0x184292842d0491 0x214021803d0082))) (q (q (w 0xa7201ec04900a2 0x18c040827516e2 0x1efc06987c28083 0x1e7a021c0630f42) (w 0x1c434680a501ba 0x1e4c3c280630f0e 0x5c01e8ad5003e 0x17a4114807a8093)) (q (w 0x1e7c27e84b70b26 0xf40d586df0552 0x1e140318787002e 0x7c3c6879906da) (w 0x2e541ef834480a3 0x2b54038805080ab 0x12600f80490f22 0xadc05b823b0c39)))) (q (q (q (w 0x1e1c00b8ad500e2 0x1c3c3c9878500c6 0x1b42024c01f0092 0x163c637405180c6) (w 0x172030c0c300d2 0x4dc0ab81ff084e 0x1e841c482310b26 0x1b3410780510c5e)) (q (w 0x18c3df8ad500d6 0x5c024868d033a 0x874188405d807a 0xe041d3842b0852) (w 0x4cc04086b30836 0x144389805d0fa2 0x2dc32e86ad0b9a 0x2b543df85630966))) (q (q (w 0x1a34030808500c6 0x14600b803d0092 0x2b5402886450085 0x1502021c0630f7e) (w 0xbbc3d88b651566 0x105432680850f4e 0x8dc13c84ec80a3 0x29202ec62f091a)) (q (w 0x7c3fe880901c6 0x174021805115aa 0x1a3403080f1023e 0x1c600b803d0092) (w 0x44c1cc8c730149 0x7c090839b0572 0x12cc356861715aa 0x47c02e804300a2))))) (q (w 0x124346806101e2 0x1760388017007a 0x117c122827b00a1 0x10c11884b50912) (w 0xf4024868d00c2 0x28c05d002e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(3,98967590600839),(6,98967590600843),(8,1581239),(10,657604719695413295),(11,13020643443),(12,121510666362994),(13,8338910223695779127410),(14,63229100089351),(15,1523767),(16,470969739487984211891736693267150813102152),(18,9298280529310710767675),(20,1121499123834781831),(21,896319142465953906),(24,12282019961),(25,1121499123834839191),(26,4381532852081048213366829793575056),(27,75263602129241702866690182),(29,14362787926),(30,16644587706),(31,9187460402150835232827),(32,777502515041472705712940867631),(33,13020643392),(34,774704908217745549),(36,13020643510),(37,869294245764030511),(38,109412029908202684592807978),(40,1139531115268620346),(41,136351724028038),(42,871606511057650844145277214776),(43,981847946591658006),(44,16979959863),(45,64985334342549956213530671),(46,120409543884957),(47,12550840434),(48,9187496482634095583346),(49,1581242),(51,614064203131269956691925860407),(52,120410953375858),(58,4612136414126534795290),(64,1135012671697158205),(65,76473745551076383328977010),(66,14362820694),(67,109415830320294435230318634),(71,1121514516997415062),(74,4362534960),(75,35737282355225),(80,1581162),(82,309519467896845666813166870570),(84,8043744292018456100890),(85,12550611091),(86,118207768846450),(90,1139513522008572042),(91,432),(93,472926894779105337),(98,1139513522344231051),(100,9298145418030335230108),(101,1139531665628430507),(102,69955653855569445169670854628402978838),(103,8043600134497370824729),(106,8389353552),(114,12765664863547799822362),(115,1121516166265086066),(116,1121514517064655001),(121,103371201042077302919462934),(126,819734300240240682),(128,14698373267),(129,7084369463005371957271),(132,563016479780904985),(134,7083946088905734357014),(135,2028448957264014182868043046445090),(140,76473745506026091659526317),(141,6937123870436884031633703570169878),(149,103916131229862),(154,196818420490275),(157,9298122869241979994199),(158,873790146729820294),(159,873792345753075846),(160,873796743799586950),(161,623996740358795194363834056818),(163,76171514100676874949116019),(164,873791246241448070),(165,873793445264703622),(166,873797843311214726),(167,136897050124345),(169,105562780696640),(172,1121515618656944322),(173,98967590625448),(175,1139477232017219640),(176,1116998272918601785),(177,139102583791803),(179,170160126987811076884640992269154600140834),(180,1139516821147566234),(181,544986136809275417),(183,11275657350),(184,104580126996799920915529754),(185,9150404799263056519191),(187,963220717927865925822547918918),(188,1139547609352388722),(190,5608467799828595400726),(194,109962371203209),(195,1139544860909068498),(196,1116998272919207993),(199,50033080901658),(200,1558296054712647706),(201,5756032738067560767504),(203,1135043456009437328),(208,102265117949999),(211,138548935262296),(212,11544125578),(213,1121465032799428667),(214,9335174018014933221490),(215,103370942922788600839594063),(216,91277847448042775972798509),(217,562998336295469085),(219,1558296054712647754),(221,842273745968218226),(222,936842740469153928),(223,23623073872),(224,9187397389696317464690),(228,1135012669683793984),(229,475405549297775278065744994329),(232,15054128499942016802841),(233,1837523629656104985),(239,66526292598801),(240,76471457997162163891142791),(242,136349106389079),(246,193522435842136),(249,986406526230118514),(254,13651572516919297294386),(259,102816485367922),(260,968376736503873600),(261,102816619585650),(262,37783138171014314575126598),(263,116562259886225),(265,819754100241612915),(266,136903694753961),(267,1121515068901130424),(268,8782565638935674197615565276020778),(272,463919145969901590),(273,14020966716625669070901),(280,76473745587108477003858034),(281,1121499123901980838),(283,76473745587108476802629746),(287,309519468155257713130929045551),(290,626472923665098192828168077426),(291,193522167414871),(299,1134992875118633051),(303,117660629655616),(307,1139516821147631731),(308,76473561092630749182853276),(312,9335043393282626437235),(313,12987642871351693992014),(315,1558314196654440474),(318,103366643826860),(319,1139514067938369561),(320,75264192533143952200892568),(322,136902151053427),(326,1117012564825006160),(327,626465971271593633750669525106),(330,9150580474289180573846),(331,9003029041347177382002),(335,1139516821147631786),(336,1139531114798792861),(349,819752448624549930),(352,10536927248),(357,118210050629767),(363,1121502422705283248),(364,9335151504415446753448),(366,76473745533045489326555250),(368,4362567728),(369,12987642871351694524560),(370,12282208403),(371,1134992873239355453),(372,2028466289331000243447085521903638),(374,9150458859502760444038),(375,963872585039945786),(382,1017933926738837618),(389,1747451636638908488),(396,299613227610234533879222730786),(399,14832820437),(401,136903627808882),(402,8043483057952845250653),(405,35738154819627),(408,9187577545778121031874),(412,124252666609747),(413,7158178972145177116786),(415,15637995654),(418,23623073880),(419,311),(423,247614909666638251466359636002),(427,6715263424403234742288),(428,990912328974418034),(430,12282183815),(433,972895730300936330),(434,2312442301262406305528384630046738),(436,16617195866965004757603847772827697158),(441,9150449851753615007760),(443,120960977617035),(444,563013731203350588),(448,193522435743821),(449,8338914727844826472562),(452,139104933027954),(453,1116992773280178230),(454,58488567363348641406917406917713477657),(455,120410819158130),(456,134704335839346),(457,120410617782426),(458,11437274089914821189654),(460,208915598712892),(461,138548129792079),(463,30790016974870),(465,1396198901304148006),(467,1711436585662906428),(469,8043748772530420236403),(474,1121513417552896114),(476,20605366676720917908702815054700265506),(477,9150269673679834505239),(482,1139540460647653546),(483,986406529451376754),(487,1139513522344116371),(488,1139547609352282265),(489,282280555275775397087943393298),(490,8043748798918967836787),(492,968390482211733654),(497,1139531115805499549),(498,963870386151366795),(499,196819494412326),(501,37783138184531710594179151),(502,12987642871347533774992),(504,1121497470674100253),(506,136903694672041),(508,2268186199260011093222982293004695722995455806136694095878),(512,753752),(515,9335115465721481019580),(519,1012731670813146649329471389730),(520,66528238829624),(521,416),(522,428),(525,8389328925),(528,4612208486016304513072),(551,986372986695770134),(553,7932942225992777425031),(557,562985691509047338),(560,12987642854854590390352),(561,842273746773524594),(579,1139534964968824946),(585,517972787932479526),(588,986407080079573106),(590,68727262109756),(591,12987642871347533709399),(592,193522167308361),(594,12765628834750780792858),(595,34760565381070958293868591),(599,50583642456090),(600,35737819283481),(601,413),(602,1139547610090717298),(605,68727262249052),(606,136904835391622),(627,420),(633,6174662673),(636,481935743771099215),(641,124259646742642),(643,1121520566459342962),(646,127557107556497),(648,282280555386464868729455443995),(654,9298280537012527595635),(658,119857237590104),(668,9335070435223637811314),(676,4243215057748501389391),(678,1139547059932209267),(679,8080637785666051260531),(681,103369872876489152425246799),(684,1139547609419292786),(688,1135043461982617780),(693,12766281925968196763674),(695,1017933926738862194),(696,4612167953620597448730),(701,8043645190834743615543),(702,9335174021861613166706),(708,1121520564580032626),(712,9298276030114432434290),(717,1558361475721683018),(723,76473708738656327737770163),(725,139102919409821),(728,1099002568590942322),(730,753744),(734,100615448510550),(735,8120885328),(739,3449143),(742,3547451),(753,1099002566443196530),(754,5906227217),(755,15906463915),(757,2398346971951317467174),(758,1134992874849968189),(759,1666451723256750181),(761,3547439),(762,66524816007216),(765,76473708626048742719709299),(770,3547447),(771,986406527370879090),(773,76171477238713925323776114),(774,1116992771199459367),(780,134152969150578),(783,3547457),(784,118761685926023),(789,80273610948710),(794,851280397144834163),(803,3383639),(805,9150688560678224183411),(806,3514711),(808,3383643),(809,3416411),(810,3514715),(815,66527433523256),(816,35737886384145),(817,3514721),(818,80273610948714),(819,414381199403401290),(821,517964540790104090),(822,3449191),(823,8080637759277235257459),(824,6936818046562150465651),(828,6936818044912748806259),(829,3416427),(830,76473745587107379573063794),(833,1139547610493419634),(834,1103481976277581939),(835,1441187618846343197),(838,227),(840,96723215973965195295293487),(841,6899902032168378056819),(848,8389361752),(851,136355885326525),(856,7018253522754801600073995938955290),(860,35738154885145),(862,986406526230020210),(863,968354193495605302),(912,119857035821072),(925,864771402066083904),(928,981886983817855034),(930,80273610948686),(946,1135006073687965820),(947,14429667463),(1009,9335043359741414219832),(1069,136349643227225),(1071,12765664862997775466522),(1073,4464634531777360658488),(1075,203417369329699),(1079,869297544769192109),(1090,14429905050),(1101,963850593868234838),(1108,1134987379708313724),(1114,1139531114798727325),(1119,120410617757883),(1120,3416445),(1122,1121496924475826326),(1128,14698373270),(1131,102814740168794),(1145,1134992875118403645),(1155,3449203),(1158,4612208486566060294173),(1170,76471716269583697118838918),(1181,981890282352779328),(1186,11437445227251558113302),(1188,14429667475),(1189,1261591),(1191,13208332681418425950255),(1200,120409141239978),(1207,1135026965750415424),(1220,138553096110173),(1222,120409074057386),(1236,105562780467247),(1237,102816283836554),(1243,105560834596928),(1249,100617260548230),(1261,118211594363033),(1275,68725584314442),(1276,1441220604597829661),(1278,120409141239986),(1282,76169411027718040785748122),(1288,102814740168732),(1299,1121530462130856089),(1301,1139516821147680944),(1308,6863013036624933077107),(1314,873798944500670602),(1332,1139540462862344379),(1336,1139531116342124698),(1344,120960977551547),(1356,972895730301067417),(1377,963856092365529116),(1386,46),(1396,100065222246447),(1406,6899906535768877908119),(1408,873796744336457862),(1421,9335151499467107565724),(1428,1116971878398484496),(1441,120410617364618),(1442,968374534997622918),(1445,118210050842763),(1464,1135009369000632363),(1470,136353804386393),(1482,175926223011896),(1486,85771571306524),(1489,4362567736),(1523,98967590600782),(1524,100060793004071),(1526,119852807888913),(1542,9187577548526832779416),(1552,139102986395821),(1570,108202698242195238399959087),(1572,1134986279256711215),(1573,138548129792047),(1575,702640712008982556),(1586,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577036 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5ec0eb8223069d 0xb84240841b0702 0x14404087b91746 0x1cd43d687a70e22) (w 0x21456a804300c6 0x197430b868d00c2 0x5c02484b30d5a 0x1002028c05d007a)) (q (w 0x94c13d86871586 0x8c42368489048a 0x185c34680610086 0xf400b80490966) (w 0x862030c05100ba 0x5c00f883916e2 0xfc439240718086 0x1c41cc80a5033e))) (q (q (w 0x2e8c170825303ae 0x17402880610102 0x18c25980b70d5a 0x5c56a8043003e) (w 0xfc4044051807a 0x1b5c0d586e2807f 0x5e4090803f00d6 0x5c56a80510086)) (q (w 0x20c25a405d807a 0x1c60908c4880c3 0x1ab415c83990149 0xfc0cf80710966) (w 0x68402e8061004a 0x144021801f0d1a 0x2b541728017007a 0x53c24e403f8092)))) (q (q (q (w 0x1eac3a087b91746 0x2040288043007a 0xbba02ec063007e 0x109c0bc8389144e) (w 0xfc028874100ba 0x17600b803d0092 0x9a434685030cf9 0x39c03181790712)) (q (w 0x126024803d002e 0x1040128399047d 0x173402e80490102 0x2b5425980b70d5a) (w 0x5c00f8063007e 0x5e0288043007a 0x21404d80af02f9 0x240078013168a))) (q (q (w 0x9600b801f0f16 0x1fac3fb819f08b5 0x28e44e184b503d6 0xc401287f315aa) (w 0x18c3de8315062e 0x1e2c00980090f4a 0xa4400bc01f002e 0x29c42f385a6803f)) (q (w 0xb7c1f182a1091a 0x5a012c01701ea 0x81c00b403d8406 0x1061688016807f) (w 0x5a021c33b002d 0x3ec00b404981fe 0x176152801680a3 0x5a031c2a3002d))))) (q (q (q (q (w 0x3dc00b407181de 0x1ee153801680e7 0x5a03ec2ab002d 0xabc00b407f85be) (w 0x20e10580168103 0x5a042c2d5002d 0x69400b408985a6 0x24646b80168117)) (q (w 0x5a049c86f002d 0x14e400b409f88c6 0x2ce2be8016814b 0x5a05eca69002d) (w 0x5a400b40d18b12 0x2d605a801681a7 0x5a06ec961002d 0x2ac00b40e19456))) (q (q (w 0x38e45a80168157 0x5a073c5e3002d 0x186400b40eb853e 0x3be492801681db) (w 0x5a078ca11002d 0x281400b40f58596 0x3e64d5801681ef 0x5a07dc671002d)) (q (w 0x2a0400b40ff8cf2 0x41e2298016820b 0x5a085c3cf002d 0xf1400b40c5818a) (w 0x44e13e80168223 0x5a080c101002d 0x22fc00b405f80be 0x4b61198016822b)))) (q (q (q (w 0x5a019c033002d 0x1a4c00b412f8376 0x4de4fe80168267 0x5a015c02b002d) (w 0x308400b414585b2 0x6e00d8016829f 0x5a0abc163002d 0x2d2c00b416384ce)) (q (w 0x5d6104801682d3 0x5a0bdc98d002d 0xa400b417d91a2 0x60657e80168053) (w 0xd9200bc1e1002d 0x7c0b3418b803e 0x16ac24680ca803f 0x182c0a1407f80fe))) (q (q (w 0x32e03483830ade 0x32c2b0850306ed 0x32e2b785b100d2 0x1e320a1c39b1011) (w 0x59e3cb8791009a 0x20943e1825d02bd 0x131c26284ba831b 0x6760fc80008337)) (q (w 0x202a0cfc1e51025 0x6863fd86d703be 0x57a0d1c4750cd5 0x69640387bf02c2) (w 0x10020d5c4750949 0x15c43a241b596fa 0x14406d80f10122 0x6ac38d40f180e6)))))) (q (q (q (q (q (w 0x6e6409880b0ff2 0x68e3fd81a30e31 0x33a03fc07f01c5 0x46c31540cf885e) (w 0x3ce06780f28237 0x36c048832501c9 0x396039805100e2 0x6ee1d987210df5)) (q (w 0x1f2a072c0e51135 0x89c1824087810e 0x1e620e1c6350426 0x22403e416782ce) (w 0x217c1b68256838b 0x15c43e841c78cd6 0x1f2c3df87c30e26 0x2fc08d85bc839b))) (q (q (w 0x95411e40bf8136 0xa24074411b83de 0x10602082d681d3 0x84c0e185170221) (w 0x1760b1808d00ba 0xfe2046c3b90925 0x73c2fa809502fe 0x19b46328907003a)) (q (w 0x46c046819909ce 0x7605b860502ca 0x103a012c02501c5 0x7440eb81db071a) (w 0x11ac027808081c7 0x54428e41119686 0x46e09684bd02de 0x5be41281ed109d)))) (q (q (q (w 0x3ba0bfc13f0265 0x5540d4419987ca 0x55607c81330426 0xa020e7cb0101f1) (w 0x74603b81e70a36 0x1fe03f848b028d 0x1fc098820f03a1 0x10641eb80b1006e)) (q (w 0x153c2358105023a 0x4cc0bf804f008e 0x18ac02d83aa806f 0x74a02dc6bf0e76) (w 0x1bc41218337033a 0x1f244db8165129e 0x2dc27386050cda 0x1f143c387bf0f86))) (q (q (w 0xba437f407f8e72 0x51e4148753103e 0x6765f483950ded 0x15ec12d804d0e01) (w 0x6740a381650482 0x19ec05b860502ce 0x654099404d8826 0xe403f804d028f)) (q (w 0x16c1d5809b0162 0x1b7201cc03715aa 0x77436986db094e 0x51c02dc16701fa) (w 0x19ec0bf83e51352 0xdc01c803b0826 0xe6080803795aa 0xf242398369036d))))) (q (q (q (q (w 0x1c1c05383b10a92 0x1bb437b86ff0df6 0x33c07984610dce 0x105433186550c9a) (w 0x1bfc253870080ff 0x7f406780a78dda 0x3ce01d84e7120e 0x3cc0f580b500fd)) (q (w 0xe427389070bde 0x1e405589490076 0xde56a80370016 0x10041c5894510b5) (w 0x62405b86050136 0x41408e846d0162 0x4cc0bf804f0a9e 0x2c4026403995aa))) (q (q (w 0x654043811d0136 0x104c33d8ad50266 0x2ca2026c0370072 0xa3429281a50766) (w 0x474063811f093e 0x1054331817f07ca 0x13401d80370072 0xdc00581ce806f)) (q (w 0x1400181548017 0x1644280038016 0x48409289890369 0xc422788168017) (w 0x26c057803316fa 0x153c027811d02f6 0xd7408088850cde 0x30c1d540318006)))) (q (q (q (w 0x204c0468810806f 0x60402b81950e8e 0x139c48385ef0136 0x109c096811d02ba) (w 0x3142c383f504f2 0x42c077803700a6 0x20201bc35d15aa 0xcc05f800d0116)) (q (w 0x47420a864d0172 0xdc08d826f04f2 0xb8a019c0030062 0x105433180af0016) (w 0xdc0028033023a 0xc1ae80030062 0x195425286648007 0x2443a28325082a))) (q (q (w 0x1cc038805101b6 0x1d438e40058092 0x3340af83ba8017 0xec2738b7d0312) (w 0x19ac0d088248063 0xac4089827108da 0x16401881250d22 0x5c405480b70c3e)) (q (w 0xc620a86550076 0x1efc3e186b10f95 0x1b9c25c801c8067 0x7637e87010dfe) (w 0x1a14138831f1635 0x7435c82b10226 0x1e6201bc58700b2 0x1e3438787910356))))))) (q (q (q (q (q (q (w 0x3a41e880068073 0x8f201bc059006e 0x44c13f81eb0c1a 0x62400e8ba30562) (w 0x762c380b70c0a 0x17ec0a8822b0069 0x109c08980ff01f6 0x49434885250562)) (q (w 0x2dc30f8071003a 0x1440d480c10092 0x14039803700b2 0x105432a80390066) (w 0x7606d804900e2 0x241c43384af0015 0x188201ac19b09ce 0x10042138035077e))) (q (q (w 0x1400e89890ad6 0x1c420a86550066 0x207a002c0db0092 0x137c2368c450cd6) (w 0x44c07d858304e2 0x1494213832b0562 0x33c053812500b6 0x19ec273866d0346)) (q (w 0xe401880590826 0x29c092805b032a 0x19ec01d81a3019e 0x105432a80330826) (w 0x15ac0e3800a803b 0x68c09a801d1312 0xcc002803b0bde 0x139c32a866d120e)))) (q (q (q (w 0x1c406d8ad5082a 0x16001804900e6 0xa428584070231 0x168c4ed82948017) (w 0x18c083864b0bf6 0xf540168251007a 0x8d402886bf0092 0x4c200ec0c300e6)) (q (w 0xa4047800b03c6 0xcf40838071003a 0xf54016825100c6 0x8d402886bf0092) (w 0x1c72005c0c300e6 0x23cc2b584a513f2 0x2e8c32a861f05ce 0x26240e68415016e))) (q (q (w 0x1afc08382530016 0x1cc038805101b6 0x1411a80030092 0x1cc02880e48017) (w 0x10bc0dd401d8092 0xd140dc866b0346 0x10543318655037e 0xbc0f38076805b)) (q (w 0xa341d684a90a4a 0xbe20a86550372 0x6a400b854d00ca 0x11b44c4814f0052) (w 0x105432a801d005a 0x14406d80050016 0xe001804900e2 0x55c09181290275))))) (q (q (q (q (w 0x2e00880058076 0x70c0ca81290575 0x4456a816301a6 0x3f40ea8040802f) (w 0x440ca808b02b6 0x340258040803b 0xa1400a801d038a 0x3656a80030252)) (q (w 0x1054331812307d9 0x5c094800d0006 0x2524006c003024e 0x4042f7807e802f) (w 0x241c00680790156 0x5c0ab803b09ce 0x363b380030022 0xec0ab81230275))) (q (q (w 0x4a40938011001a 0x3c4050400d8006 0x5340a580eb0eca 0xc0a0813f0292) (w 0x5e006807300a2 0x2fb200ec01100b9 0xcbc1df8357095e 0x16d421383d5083e)) (q (w 0x744c4856b0d42 0x30420a86550252 0x36c001801115aa 0x34024807300e2) (w 0x33c37d4017802e 0xec4c481270cd6 0x124038801702ae 0xc008800d01b6)))) (q (q (q (w 0x2e8c0c986e28007 0x5e129800d8cc2 0x14433280f11151 0x38c421401d80e6) (w 0x38c3cf402d9052 0x8da018c7930dda 0xe2416e8c0d028a 0x7cc0f583a28067)) (q (w 0x8201ac04905fa 0x25bc23984350872 0x18141c080350f86 0x105405b86550cc6) (w 0x1f4434687c902ca 0x1f1400187cb02f2 0x862048ad50f7e 0x840c481cb0f9d))) (q (q (w 0x1e1c3788ad50006 0x40c08687be8043 0x1bc4010803b085e 0x56428681308043) (w 0xa407a83630af2 0x5d404f824d0056 0x8404181690186 0x291409740298006)) (q (w 0xc041804902f6 0x26c024812e806f 0x1f2434682210036 0xc01487c1085e) (w 0xa601086f10f7e 0x5b4346828f0b21 0x30c0ba809f049a 0x97c0bb403d8106)))))) (q (q (q (q (q (w 0xebc23a847b0616 0x1c4c2df84010942 0x193433186cd0242 0xf43e084150bca) (w 0x1f1401487cf0876 0xc01086f10f7e 0x32408b80dc8043 0xd6435e8393009e)) (q (w 0xa60248069078e 0x62a01ec2c10bd9 0x8f404e813907ce 0x75c01e81650482) (w 0x12c433080970d72 0x18140018ad504b6 0xf6273866d016e 0x27dc13b83b10a21))) (q (q (w 0xe041b680d503da 0x1bf438387010df6 0x105432e8655007a 0x10620480030966) (w 0x14f4328859b0661 0x6cc4868617084e 0x1082025c47313f2 0x85c29e837f021e)) (q (w 0x109c21a84390afe 0x199c19c8378809b 0x12c1298263009a 0x1b24090870f059a) (w 0x1e441b6847300d6 0x1e4c3cc86ed0f3e 0x1a3456a80410e62 0xc0bc83230052)))) (q (q (q (w 0x1bdc01e878c8097 0x12e00181790096 0x191c30f865d00a9 0x156421385530c9e) (w 0x12d4129828b077e 0xb2019c03b0066 0x88430b865d0272 0x96c25984b1073e)) (q (w 0x7a016c42f0146 0xe040d884290176 0x17cc336820d09b6 0x139c19981650cc6) (w 0x1c0437f8415016e 0xb437e86e70e0e 0xfaa00fcad50006 0x1bb43cb879f085e))) (q (q (w 0x1a34019801f0f26 0x84025803b00be 0xd1c0ce402d8006 0xb437b878d0146) (w 0x84025803b15aa 0x37430386bc805b 0x26c1ec40338092 0x14240f58391073e)) (q (w 0x121c2d285a30226 0x1bda025c00300b2 0x1a340258041007a 0x2e8c15880330032) (w 0x10ec3f1403d8006 0x1e34376879d0062 0x185c04a803d0e62 0xcc00c84b30cba))))) (q (q (q (q (w 0xc56a8ba30562 0xc601681890042 0x89409a83191085 0x9cc1c383f70b1a) (w 0x104432f824703ae 0x5bc5d180950b7e 0x139c33684b30cba 0xf940d4403d95aa)) (q (w 0x2e8c15880dd0262 0xc4024802500b2 0x106010802d0312 0x7c4008067100d) (w 0xec0c480210082 0x61a00fc031005a 0x14f42368647035e 0x2e54431816b0c2e))) (q (q (w 0x5f401181bc8083 0x4c41f28199041e 0x29402082b101ba 0x424346879f004a) (w 0x7c3c686ed0f3a 0x8400180490202 0xb45be803b0312 0x57c0b9401f8062)) (q (w 0xac408981eb073e 0x8e01e80591746 0x8c3ce815f0079 0xc401d8b7d003e) (w 0x7e010802d0312 0x9343468183051d 0x7c04180c3013e 0x1a9c23340238006)))) (q (q (q (w 0xdc0bd8137009e 0x39c00d80b30092 0x7c04180230d1a 0x15dc1b140238006) (w 0x1a3401580e70b22 0x27c1268073027a 0x20c0b480c301f2 0x7542f540258006)) (q (w 0x4ac0c2807702ba 0x4c407b8321072e 0xe3c08281170936 0x65402780470562) (w 0xdc0bd81370222 0x2b5400180830092 0x86010801f0046 0x8400dc68d0035))) (q (q (w 0xc00f8023004a 0x94c0498112803f 0x86121824103d6 0x2c6a005c00b003d) (w 0x141c04283890b62 0x9600180288047 0x15c421a80df07a5 0xebc36b86c109f2)) (q (w 0x82014c3490766 0x2fa45f380891296 0x312c5ce819b0052 0x171c21382150252) (w 0x4427385b50802 0x262420480d10142 0x1a340118507004a 0x2b54001801f0246)))))))) (q (q (q (q (q (w 0xa40c887fa8043 0x15ac5ce83bf0336 0x194c21381290c42 0x104c2da8401003a) (w 0x28401080db0812 0x8c28380251312 0xc00f81230d1a 0x1600f8011000a)) (q (w 0xc01980850195 0x94c070401d8022 0x21405e804b0a2e 0x8409481968043) (w 0x7c091801d0032 0x2c00180050d1a 0x2b540948ae8800b 0x16002801f0022))) (q (q (w 0x6b422484e90d05 0x2e0028003096a 0x594306825d0f91 0x139c2e3839f0486) (w 0x7609280048023 0x18200fc11f0009 0x32005c0030016 0x3b4005402186e6)) (q (w 0x2e00181790712 0x160c06c8027067d 0x108c04c8153002e 0xc8c05684991312) (w 0x14058811f088a 0xc0688ad5003a 0x69a00bc68d0016 0xe4c1c8857f084e)))) (q (q (q (w 0x313a011c04901ee 0x14f41d382e7059a 0x8c1da8989052e 0x104c12988c10382) (w 0x2b5400281c9001a 0x5c0a1800301a2 0x47c00e868d0016 0xd449d400b800a)) (q (w 0x1e1c3e4815302ca 0x1a3427385c7003a 0xf6200bcad50006 0x169408985090722) (w 0xcc58d8019029e 0x187c00b86910562 0xc0588487016e 0x1a3456a801d000a))) (q (q (w 0x1b8200cc01f0016 0x3f403582f502be 0x2b5405b861f0d22 0xbc20684f88047) (w 0x1140cf8525031a 0x10c02c8011000e 0x1440f5803f0072 0x37403e807b01b6)) (q (w 0x1a441588023032a 0x104c05b86530c3e 0x6401d89a9034a 0x2b5400e8003003e) (w 0x13cc0b040078016 0x5c00689890042 0x2b54002811f0196 0x7400580070d1a))))) (q (q (q (w 0x7c24f400d8006 0x12cc32e800d0076 0x1e00e800b000e 0xac06b8a990035) (w 0x144024807305da 0x2bc097824d118a 0x1400180070106 0xc09380048007)) (q (w 0xa002c0090007 0x3c0014007862a 0x2e00980028013 0xa006c3130005) (w 0x1f84001400f8e7a 0x63c06f80008023 0x48437a871703a6 0x4543ee87d5024a))) (q (w 0x1c0018011001e 0x54036806f001a 0x2c00280090faa 0xad50006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2577036 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4108 u103 103) u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1260,(R u98 Z2157 98),Z3577⟩,⟨(R u1 Z423 1),Z1436,(R u48 Z2345 48),Z3808⟩,⟨Z663,(R u80 Z1646 80),Z2762,(R Z3935 u117 117)⟩,⟨(R u82 Z997 82),(R u34 Z1906 34),(R Z3121 u123 123),(R Z4032 u87 87)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4128 u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1302 18),(R Z2220 u123 123),Z3620⟩,⟨Z520,Z1478,(R u63 (R u48 Z2390 48) 63),Z3854⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1735 98),Z2912,Z3954⟩,⟨Z1039,Z1955,(R (R Z3225 u125 125) u128 128),Z4050⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4156 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1366 u31 31) u59 59),Z2257,Z3703⟩,⟨(R u79 Z556 79),Z1509,(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,Z2968,Z3992⟩,⟨(R u82 Z1113 82),Z2065,Z3325,Z4068⟩⟩,⟨⟨(R Z294 u66 66),Z1404,Z2311,Z3760⟩,⟨Z626,Z1539,Z2655,Z3916⟩,⟨Z924,(R u98 Z1840 98),Z3017,Z4014⟩,⟨(R u120 Z1223 120),Z2106,Z3493,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4113 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1273,Z2170,Z3591⟩,⟨(R u65 Z446 65),Z1440,Z2363,Z3816⟩,⟨Z678,(R u34 (R u1 Z1663 1) 34),(R u120 Z2793 120),Z3941⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),Z3194,Z4036⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4141 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1319 82),(R u48 Z2224 48),Z3637⟩,⟨(R Z534 u15 15),(R (R Z1496 u95 95) u125 125),(R u48 Z2446 48),Z3866⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1740 98),(R (R Z2934 u59 59) u61 61),Z3959⟩,⟨(R (R Z1072 u87 87) u117 117),(R u7 Z1971 7),(R Z3229 u128 128),Z4054⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4161 u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1388 u95 95),Z2269,Z3719⟩,⟨Z565,Z1514,(R u98 (R u82 Z2577 82) 98),Z3901⟩,⟨(R u82 Z901 82),(R u34 Z1810 34),Z2991,Z3996⟩,⟨(R u82 Z1120 82),Z2076,Z3335,(R Z4073 u115 115)⟩⟩,⟨⟨(R u7 Z306 7),Z1412,(R Z2327 u125 125),Z3774⟩,⟨(R Z640 u15 15),Z1545,(R u120 Z2690 120),Z3921⟩,⟨Z937,Z1854,Z3091,(R Z4018 u87 87)⟩,⟨(R u120 Z1228 120),Z2115,Z3503,(R Z4093 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4118 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1282,(R Z2191 u59 59),Z3596⟩,⟨(R u65 Z452 65),Z1447,Z2375,Z3835⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1689 65) 98),(R Z2804 u117 117),Z3945⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),(R Z3199 u61 61),Z4040⟩⟩,⟨⟨⟨Z184,Z4147,Z184,Z184⟩,(R u82 Z1329 82),Z2233,Z3654⟩,⟨(R u79 Z545 79),Z1500,(R u48 (R Z2459 u16 16) 48),Z3875⟩,⟨(R (R u80 Z829 80) u112 112),Z1752,(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨(R u18 Z1087 18),(R u48 Z2016 48),(R u63 (R u48 Z3267 48) 63),(R Z4059 u115 115)⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1393 u95 95) u123 123),Z2276,Z3733⟩,⟨(R u80 Z597 80),Z1527,Z2597,Z3905⟩,⟨(R u82 Z907 82),Z1824,Z2997,Z4003⟩,⟨(R u7 Z1135 7),Z2086,Z3397,Z4078⟩⟩,⟨⟨(R u7 Z356 7),Z1425,(R u48 Z2331 48),Z3791⟩,⟨(R u79 Z648 79),Z1552,Z2706,Z3925⟩,⟨(R (R Z969 u87 87) u115 115),Z1868,(R Z3096 u59 59),(R (R Z4022 u87 87) u103 103)⟩,⟨Z1242,(R u34 Z2125 34),Z3540,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4123,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u18 Z1290 18),Z2200,Z3615⟩,⟨(R Z510 u66 66),(R (R Z1469 u31 31) u61 61),(R Z2379 u112 112),Z3841⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),(R u120 (R u119 Z2891 119) 120),(R Z3949 u103 103)⟩,⟨Z1027,(R u98 Z1944 98),Z3221,(R Z4045 u117 117)⟩⟩,⟨⟨⟨Z194,Z4151,Z194,Z194⟩,Z1344,(R u48 Z2241 48),Z3683⟩,⟨(R u79 Z550 79),Z1504,Z2499,Z3883⟩,⟨(R u18 (R u1 Z838 1) 18),Z1766,(R Z2963 u125 125),Z3987⟩,⟨(R u82 Z1103 82),(R u120 Z2053 120),(R u63 (R u48 Z3274 48) 63),Z4064⟩⟩,⟨⟨Z281,Z1399,(R Z2299 u61 61),Z3745⟩,⟨Z615,Z1533,(R (R Z2616 u55 55) u59 59),Z3911⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),Z3010,(R Z4008 u117 117)⟩,⟨Z1185,Z2093,Z3447,Z4082⟩⟩,⟨⟨Z406,Z1429,(R u48 Z2341 48),Z3801⟩,⟨(R u79 Z657 79),(R (R Z1629 u16 16) u31 31),(R (R Z2724 u55 55) u61 61),Z3929⟩,⟨(R u18 Z974 18),(R (R Z1899 u103 103) u117 117),Z3117,(R Z4027 u87 87)⟩,⟨Z1251,(R u98 Z2145 98),Z3561,(R Z4103 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4109 u103 103) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1262,(R u98 Z2158 98),Z3578⟩,⟨(R u1 Z424 1),Z1437,Z2354,Z3809⟩,⟨Z664,(R u80 Z1649 80),Z2763,Z3937⟩,⟨(R u82 Z998 82),(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128),(R Z4033 u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4130,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨Z522,Z1479,(R u63 Z2394 63),Z3858⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1736 98),Z2922,(R Z3955 u115 115)⟩,⟨Z1043,Z1959,(R (R Z3226 u125 125) u128 128),Z4051⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4157 u115 115),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1367 u31 31) u59 59),Z2258,Z3704⟩,⟨(R u79 Z557 79),Z1510,(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1800 34),Z2969,(R Z3993 u103 103)⟩,⟨(R u82 Z1114 82),Z2067,Z3327,Z4069⟩⟩,⟨⟨(R Z295 u66 66),Z1406,(R (R Z2323 u111 111) u125 125),Z3762⟩,⟨Z628,Z1540,Z2656,Z3917⟩,⟨Z926,(R u98 Z1841 98),Z3071,Z4015⟩,⟨(R u120 Z1224 120),Z2111,Z3495,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1274,Z2172,Z3593⟩,⟨(R u65 Z447 65),Z1441,Z2364,Z3817⟩,⟨Z681,(R u34 (R u1 Z1666 1) 34),(R u120 Z2794 120),Z3942⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),Z3195,Z4037⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4142 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1322 82),(R u48 Z2228 48),Z3639⟩,⟨(R u79 Z539 79),(R (R Z1497 u95 95) u125 125),(R u48 Z2456 48),Z3868⟩,⟨(R u80 Z814 80),(R u98 Z1742 98),(R (R Z2935 u59 59) u61 61),Z3960⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z1979 u55 55),(R u63 Z3235 63),Z4055⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4165,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1389 u95 95) u123 123),(R Z2270 u112 112),Z3721⟩,⟨Z585,Z1515,(R u98 (R u82 Z2583 82) 98),Z3902⟩,⟨(R u82 Z902 82),(R u34 Z1811 34),Z2992,Z3997⟩,⟨Z1126,Z2077,Z3337,(R Z4074 u117 117)⟩⟩,⟨⟨(R u7 Z310 7),Z1413,(R (R Z2328 u111 111) u125 125),Z3786⟩,⟨(R u79 Z645 79),Z1546,(R u120 Z2691 120),(R Z3922 u87 87)⟩,⟨Z938,Z1855,(R Z3092 u59 59),(R Z4019 u87 87)⟩,⟨Z1235,Z2117,Z3536,(R Z4094 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4119 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1285,(R Z2193 u59 59),Z3602⟩,⟨Z460,Z1452,(R Z2376 u112 112),Z3837⟩,⟨(R Z695 u16 16),(R u98 (R u65 Z1692 65) 98),(R u120 (R u119 Z2886 119) 120),Z3946⟩,⟨Z1021,(R u98 Z1936 98),(R Z3200 u61 61),Z4042⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4148,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1332 82),(R u48 Z2235 48),Z3661⟩,⟨Z546,Z1501,(R u48 (R Z2460 u16 16) 48),Z3880⟩,⟨Z830,Z1763,(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨(R u18 Z1088 18),(R u48 Z2020 48),(R u63 Z3268 63),(R Z4060 u117 117)⟩⟩,⟨⟨Z247,Z1394,Z2281,Z3735⟩,⟨Z600,Z1528,Z2598,(R Z3906 u103 103)⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),Z2998,(R Z4005 u115 115)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2088,Z3422,(R Z4079 u103 103)⟩⟩,⟨⟨(R u7 Z363 7),Z1426,(R u48 Z2332 48),Z3794⟩,⟨Z653,Z1606,Z2710,Z3926⟩,⟨Z970,Z1874,Z3111,(R Z4023 u87 87)⟩,⟨Z1245,(R u34 Z2131 34),Z3543,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4125,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1293 18),(R (R Z2217 u111 111) u123 123),Z3616⟩,⟨Z512,(R (R Z1470 u31 31) u61 61),(R Z2381 u112 112),Z3847⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1730 98),(R u120 (R u119 Z2892 119) 120),Z3950⟩,⟨Z1032,(R u98 Z1948 98),Z3222,Z4047⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4152,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1349,(R u48 Z2242 48),Z3684⟩,⟨(R u79 Z551 79),Z1506,Z2513,Z3884⟩,⟨(R u18 (R u1 Z840 1) 18),Z1768,(R (R Z2964 u123 123) u125 125),Z3988⟩,⟨(R u82 Z1107 82),(R u120 Z2056 120),Z3317,Z4065⟩⟩,⟨⟨Z288,Z1400,(R Z2300 u61 61),Z3756⟩,⟨Z618,Z1534,(R (R Z2619 u55 55) u59 59),(R Z3912 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1836 98),Z3013,Z4011⟩,⟨Z1187,Z2096,Z3456,Z4083⟩⟩,⟨⟨(R u1 Z417 1),Z1430,(R u48 Z2342 48),Z3803⟩,⟨(R u79 Z658 79),(R (R Z1630 u16 16) u31 31),(R (R Z2726 u55 55) u61 61),Z3930⟩,⟨(R u18 Z981 18),(R (R Z1901 u103 103) u117 117),(R (R Z3118 u123 123) u128 128),(R (R Z4028 u87 87) u115 115)⟩,⟨Z1254,(R u98 Z2148 98),Z3572,(R Z4104 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4111 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1265,(R u98 Z2160 98),Z3579⟩,⟨(R u1 Z426 1),Z1438,Z2361,Z3810⟩,⟨Z669,(R (R Z1654 u95 95) u128 128),(R Z2776 u56 56),Z3938⟩,⟨(R u82 Z999 82),(R u34 Z1911 34),(R Z3123 u128 128),Z4034⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨Z528,Z1490,(R u63 Z2396 63),Z3860⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1737 98),Z2932,(R Z3956 u117 117)⟩,⟨Z1057,(R u7 Z1962 7),(R (R Z3227 u125 125) u128 128),Z4052⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4159 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1370,Z2259,Z3706⟩,⟨Z558,Z1512,(R u34 (R u18 Z2560 18) 34),Z3899⟩,⟨(R u18 Z894 18),(R u34 Z1801 34),Z2989,(R Z3994 u103 103)⟩,⟨(R u82 Z1115 82),Z2070,Z3328,Z4071⟩⟩,⟨⟨(R Z298 u66 66),Z1407,(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨Z637,Z1541,(R Z2670 u56 56),Z3918⟩,⟨Z935,Z1850,Z3085,Z4016⟩,⟨(R u120 Z1226 120),Z2112,Z3496,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1277,Z2174,Z3594⟩,⟨(R u65 Z449 65),Z1444,Z2365,Z3823⟩,⟨Z690,(R u34 (R u1 Z1668 1) 34),(R u120 Z2795 120),(R Z3943 u87 87)⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),Z3196,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4143 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1323 82),(R u48 Z2229 48),Z3641⟩,⟨Z542,(R Z1498 u125 125),(R u48 (R Z2457 u16 16) 48),Z3873⟩,⟨(R u80 Z815 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2938 u59 59) u61 61),(R Z3981 u87 87)⟩,⟨Z1076,Z2011,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4057⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4166,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1390 u95 95) u123 123),(R Z2271 u112 112),Z3722⟩,⟨(R Z588 u16 16),Z1516,(R u98 (R u82 Z2586 82) 98),Z3903⟩,⟨(R u82 Z903 82),(R u34 Z1813 34),Z2994,Z3998⟩,⟨Z1130,Z2080,Z3339,Z4076⟩⟩,⟨⟨(R u7 Z316 7),Z1421,Z2329,Z3787⟩,⟨(R u79 Z646 79),Z1547,Z2693,Z3923⟩,⟨Z951,Z1866,(R Z3093 u59 59),(R Z4020 u87 87)⟩,⟨Z1236,(R u34 Z2119 34),Z3538,Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4121,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1286,(R Z2195 u59 59),Z3613⟩,⟨Z471,Z1455,(R Z2377 u112 112),Z3839⟩,⟨(R u80 Z701 80),(R u98 (R u65 Z1694 65) 98),(R u120 (R u119 Z2888 119) 120),Z3947⟩,⟨Z1023,(R u98 Z1937 98),(R Z3201 u61 61),Z4043⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4149,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1341,(R u48 Z2236 48),Z3665⟩,⟨Z547,Z1502,(R u48 (R Z2461 u16 16) 48),Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),Z1764,(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨(R u18 Z1089 18),(R u48 Z2026 48),(R u63 (R u48 Z3270 48) 63),Z4062⟩⟩,⟨⟨Z275,Z1395,Z2283,Z3739⟩,⟨(R u80 Z604 80),Z1530,Z2604,Z3907⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),Z3003,(R Z4006 u115 115)⟩,⟨Z1182,Z2089,Z3434,(R Z4080 u103 103)⟩⟩,⟨⟨(R Z379 u16 16),Z1427,(R u48 Z2333 48),Z3799⟩,⟨Z654,Z1617,(R (R Z2721 u55 55) u61 61),Z3927⟩,⟨(R u18 Z971 18),Z1877,Z3112,(R Z4024 u87 87)⟩,⟨Z1247,(R u34 Z2132 34),Z3553,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4126,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1297 18),(R Z2218 u111 111),Z3618⟩,⟨Z515,(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3848⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u98 Z1731 98),(R u120 Z2897 120),Z3951⟩,⟨Z1037,(R u98 Z1949 98),Z3223,Z4048⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4153 u115 115) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1363 u31 31) u59 59),Z2252,Z3686⟩,⟨Z554,Z1507,(R (R Z2537 u115 115) u117 117),Z3885⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,Z2965,Z3990⟩,⟨(R u82 Z1108 82),(R (R Z2059 u103 103) u112 112),Z3318,Z4066⟩⟩,⟨⟨Z289,Z1401,(R Z2302 u61 61),Z3758⟩,⟨Z624,Z1535,(R (R Z2620 u55 55) u59 59),(R Z3913 u117 117)⟩,⟨Z917,(R u98 Z1837 98),Z3015,Z4012⟩,⟨Z1190,Z2102,Z3488,Z4084⟩⟩,⟨⟨(R u1 Z420 1),Z1432,(R u48 Z2343 48),Z3805⟩,⟨(R u79 Z659 79),(R (R Z1631 u16 16) u31 31),Z2753,Z3932⟩,⟨(R u18 Z983 18),(R (R Z1904 u103 103) u117 117),(R (R Z3119 u123 123) u128 128),(R (R Z4029 u87 87) u117 117)⟩,⟨Z1256,(R u98 Z2151 98),Z3574,(R Z4106 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4112 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1268,(R u98 Z2163 98),Z3589⟩,⟨(R u65 Z443 65),Z1439,Z2362,Z3813⟩,⟨Z671,Z1659,(R Z2779 u56 56),Z3939⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),Z3177,Z4035⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1316 82),Z2223,Z3635⟩,⟨Z532,(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3861⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z3958⟩,⟨(R (R Z1071 u87 87) u117 117),(R u7 Z1965 7),(R Z3228 u125 125),(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4160 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1381,Z2265,Z3716⟩,⟨Z562,Z1513,(R u34 (R u18 Z2561 18) 34),(R Z3900 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),Z2990,Z3995⟩,⟨(R u82 Z1119 82),Z2074,Z3333,Z4072⟩⟩,⟨⟨(R u7 Z303 7),Z1411,(R (R Z2326 u111 111) u125 125),Z3764⟩,⟨Z638,Z1542,(R Z2673 u56 56),Z3920⟩,⟨Z936,Z1852,Z3087,(R Z4017 u87 87)⟩,⟨(R u120 Z1227 120),Z2114,Z3500,(R Z4092 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4117,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1280,Z2185,Z3595⟩,⟨(R u65 Z450 65),Z1446,Z2374,Z3830⟩,⟨(R Z692 u16 16),(R u34 (R u1 Z1669 1) 34),Z2799,Z3944⟩,⟨(R u82 Z1011 82),(R u34 Z1923 34),(R Z3198 u61 61),Z4039⟩⟩,⟨⟨⟨Z173,(R Z4144 u117 117),Z173,Z173⟩,(R u82 Z1325 82),(R u48 Z2230 48),Z3644⟩,⟨(R u79 Z544 79),(R (R Z1499 u95 95) u125 125),(R u48 (R Z2458 u16 16) 48),Z3874⟩,⟨(R u80 Z817 80),Z1746,Z2948,(R Z3982 u87 87)⟩,⟨(R u18 Z1081 18),(R u48 Z2013 48),(R u63 Z3265 63),Z4058⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4167,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1392 u95 95) u123 123),(R Z2275 u112 112),Z3724⟩,⟨(R Z590 u16 16),Z1525,(R u98 (R u82 Z2587 82) 98),Z3904⟩,⟨(R u82 Z906 82),(R u34 Z1815 34),Z2995,Z4002⟩,⟨(R u7 Z1132 7),Z2083,Z3341,Z4077⟩⟩,⟨⟨(R u7 Z319 7),Z1424,(R u48 Z2330 48),Z3789⟩,⟨(R u79 Z647 79),Z1551,(R Z2697 u115 115),Z3924⟩,⟨(R (R Z966 u87 87) u115 115),Z1867,(R Z3094 u59 59),(R Z4021 u87 87)⟩,⟨Z1239,(R u34 Z2122 34),Z3539,Z4098⟩⟩⟩,⟨⟨⟨⟨Z88,Z4122,Z88,Z88⟩,Z1288,(R Z2196 u59 59),Z3614⟩,⟨(R Z509 u66 66),Z1464,(R Z2378 u112 112),Z3840⟩,⟨(R u80 Z713 80),(R u98 (R u65 Z1695 65) 98),(R u120 (R u119 Z2889 119) 120),Z3948⟩,⟨Z1025,(R u98 Z1942 98),Z3220,(R Z4044 u115 115)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4150,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1343,(R u48 Z2240 48),Z3680⟩,⟨Z548,Z1503,Z2488,Z3882⟩,⟨(R u18 (R u1 Z836 1) 18),Z1765,(R Z2962 u123 123),Z3986⟩,⟨(R u18 Z1094 18),(R u48 Z2029 48),(R u63 Z3271 63),Z4063⟩⟩,⟨⟨Z276,Z1398,(R Z2297 u61 61),Z3741⟩,⟨(R u80 Z610 80),Z1532,(R (R Z2615 u55 55) u59 59),Z3908⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),Z3004,(R Z4007 u117 117)⟩,⟨Z1184,Z2091,Z3437,Z4081⟩⟩,⟨⟨(R Z402 u71 71),Z1428,Z2339,Z3800⟩,⟨(R u79 Z656 79),(R Z1628 u31 31),(R (R Z2722 u55 55) u61 61),(R Z3928 u103 103)⟩,⟨(R u18 Z973 18),Z1887,Z3113,(R Z4026 u87 87)⟩,⟨Z1248,(R u34 Z2134 34),Z3559,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4127 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨Z516,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3849⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1732 98),(R (R u120 Z2911 120) u128 128),Z3953⟩,⟨Z1038,(R u98 Z1950 98),(R (R Z3224 u125 125) u128 128),Z4049⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4155 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1364 u31 31) u59 59),Z2253,Z3697⟩,⟨(R u79 Z555 79),Z1508,Z2541,Z3886⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1795 u103 103) u115 115),Z2966,Z3991⟩,⟨(R u82 Z1109 82),Z2064,Z3324,(R Z4067 u103 103)⟩⟩,⟨⟨Z293,Z1403,Z2309,Z3759⟩,⟨Z625,Z1536,Z2647,Z3915⟩,⟨Z922,(R u98 Z1839 98),Z3016,Z4013⟩,⟨Z1199,Z2103,Z3489,Z4088⟩⟩,⟨⟨(R u1 Z421 1),Z1433,(R u48 Z2344 48),Z3806⟩,⟨(R u79 Z660 79),(R u80 Z1644 80),Z2761,(R Z3934 u115 115)⟩,⟨(R u18 Z985 18),Z1905,(R (R Z3120 u123 123) u128 128),(R Z4031 u87 87)⟩,⟨Z1259,(R u98 Z2154 98),Z3575,(R Z4107 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
